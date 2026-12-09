import Mathlib.Data.Matrix.Block
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts

open Matrix

/-- A based length-2 chain complex `C₂ → C₁ → C₀` over `𝔽₂`: the basis of `Cᵢ` is `Fin (dim i)` and the differentials
`∂₂ : C₂ → C₁`, `∂₁ : C₁ → C₀` are matrices with `∂₁ ∂₂ = 0`. -/
structure CowtanBurtonD1.BasedComplex where
  dim : Fin 3 → ℕ
  d2 : Matrix (Fin (dim 1)) (Fin (dim 2)) (ZMod 2)
  d1 : Matrix (Fin (dim 0)) (Fin (dim 1)) (ZMod 2)
  comp : d1 * d2 = 0

open CowtanBurtonD1

/-- The matrix of the linear map sending the basis vector `a` to the basis vector `φ a`. -/
def CowtanBurtonD1.basisMatrix {m n : ℕ} (φ : Fin m → Fin n) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun j a => if φ a = j then 1 else 0

/-- A basis-preserving chain map `f : A → C` (Definition 3.4): in each degree its matrix maps basis elements to basis
elements, so it is given by functions `fᵢ` on the bases, and it commutes with the differentials. -/
structure CowtanBurtonD1.BPChainMap (A C : BasedComplex) where
  f : ∀ i : Fin 3, Fin (A.dim i) → Fin (C.dim i)
  comm2 : C.d2 * basisMatrix (f 2) = basisMatrix (f 1) * A.d2
  comm1 : C.d1 * basisMatrix (f 1) = basisMatrix (f 0) * A.d1

/-- A chain map of complexes of finite-dimensional `𝔽₂`-vector spaces is monic exactly when it is injective in every
degree; for a basis-preserving map this says that each linear map `basisMatrix (f i)` is injective. -/
def CowtanBurtonD1.BPChainMap.Monic {A C : BasedComplex} (φ : BPChainMap A C) : Prop :=
  ∀ i : Fin 3, Function.Injective (basisMatrix (φ.f i)).mulVec

/-- The identification `fᵢ(a) ∼ gᵢ(a)` on the disjoint union of the bases of `Cᵢ` and `Dᵢ`. -/
def CowtanBurtonD1.glue {A C D : BasedComplex} (φ : BPChainMap A C) (ψ : BPChainMap A D) (i : Fin 3) :
    Fin (C.dim i) ⊕ Fin (D.dim i) → Fin (C.dim i) ⊕ Fin (D.dim i) → Prop :=
  fun x y => ∃ a, x = Sum.inl (φ.f i a) ∧ y = Sum.inr (ψ.f i a)

/-- The basis of `Qᵢ = (C ⊕ D)ᵢ / fᵢ ∼ gᵢ` (Lemma 5.4: the basis-preserving choice of pushout). -/
abbrev CowtanBurtonD1.PBasis {A C D : BasedComplex} (φ : BPChainMap A C) (ψ : BPChainMap A D) (i : Fin 3) : Type :=
  Quot (glue φ ψ i)

private noncomputable instance pbasisFintype {A C D : BasedComplex} (φ : BPChainMap A C) (ψ : BPChainMap A D) (i : Fin 3) :
    Fintype (PBasis φ ψ i) := by
  classical
  exact Fintype.ofFinite _

/-- The differentials of `(C ⊕ D)`. -/
def CowtanBurtonD1.sumD2 (C D : BasedComplex) :
    Matrix (Fin (C.dim 1) ⊕ Fin (D.dim 1)) (Fin (C.dim 2) ⊕ Fin (D.dim 2)) (ZMod 2) :=
  Matrix.fromBlocks C.d2 0 0 D.d2

def CowtanBurtonD1.sumD1 (C D : BasedComplex) :
    Matrix (Fin (C.dim 0) ⊕ Fin (D.dim 0)) (Fin (C.dim 1) ⊕ Fin (D.dim 1)) (ZMod 2) :=
  Matrix.fromBlocks C.d1 0 0 D.d1

/-- The pushout differential `∂Q [y] = [∂ y]`: the column of the class `Y` is the image in `Q` of the column of a
representative of `Y`, where the image of a vector `v` has coefficient `Σ_{x ∈ X} v_x` at the class `X`. -/
noncomputable def CowtanBurtonD1.pushoutD2 {A C D : BasedComplex} (φ : BPChainMap A C) (ψ : BPChainMap A D) :
    Matrix (PBasis φ ψ 1) (PBasis φ ψ 2) (ZMod 2) := by
  classical
  exact fun X Y => ∑ x ∈ Finset.univ.filter (fun x => Quot.mk _ x = X), sumD2 C D x (Quot.out Y)

noncomputable def CowtanBurtonD1.pushoutD1 {A C D : BasedComplex} (φ : BPChainMap A C) (ψ : BPChainMap A D) :
    Matrix (PBasis φ ψ 0) (PBasis φ ψ 1) (ZMod 2) := by
  classical
  exact fun X Y => ∑ x ∈ Finset.univ.filter (fun x => Quot.mk _ x = X), sumD1 C D x (Quot.out Y)

/-- The largest Hamming weight of a row of `M`. -/
noncomputable def CowtanBurtonD1.maxRowWeight {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ (ZMod 2)) : ℕ := by
  classical
  exact Finset.univ.sup fun i => (Finset.univ.filter fun j => M i j ≠ 0).card

/-- The largest Hamming weight of a column of `M`. -/
noncomputable def CowtanBurtonD1.maxColWeight {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ (ZMod 2)) : ℕ :=
  maxRowWeight Mᵀ

/-- A family of codes is LDPC (Section 4.1): the Hamming weight of each column and row in each differential is bounded
uniformly over the family. -/
def CowtanBurtonD1.IsLDPC (d2w d1w : ℕ → ℕ × ℕ) : Prop :=
  ∃ w : ℕ, ∀ n, (d2w n).1 ≤ w ∧ (d2w n).2 ≤ w ∧ (d1w n).1 ≤ w ∧ (d1w n).2 ≤ w

/-- The (row, column) weight pairs of the two differentials of a based complex. -/
noncomputable def CowtanBurtonD1.weights2 (E : BasedComplex) : ℕ × ℕ := (maxRowWeight E.d2, maxColWeight E.d2)
noncomputable def CowtanBurtonD1.weights1 (E : BasedComplex) : ℕ × ℕ := (maxRowWeight E.d1, maxColWeight E.d1)

/-- Conjecture D.1, for a family of basis-preserving monic spans `C(n) ← A(n) → D(n)` parameterised by `n ∈ ℕ` whose
apex and feet are Z-type complexes of quantum LDPC codes: the family of pushouts `Q(n)` is also LDPC. -/
def wishpool_target_prop : Prop :=
  ∀ (A C D : ℕ → BasedComplex) (φ : ∀ n, BPChainMap (A n) (C n)) (ψ : ∀ n, BPChainMap (A n) (D n)),
    (∀ n, (φ n).Monic) → (∀ n, (ψ n).Monic) →
    IsLDPC (fun n => weights2 (A n)) (fun n => weights1 (A n)) →
    IsLDPC (fun n => weights2 (C n)) (fun n => weights1 (C n)) →
    IsLDPC (fun n => weights2 (D n)) (fun n => weights1 (D n)) →
    IsLDPC (fun n => (maxRowWeight (pushoutD2 (φ n) (ψ n)), maxColWeight (pushoutD2 (φ n) (ψ n))))
      (fun n => (maxRowWeight (pushoutD1 (φ n) (ψ n)), maxColWeight (pushoutD1 (φ n) (ψ n))))
