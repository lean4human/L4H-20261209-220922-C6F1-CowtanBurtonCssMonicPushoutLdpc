-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Information.CssMonicPushoutLdpc

open D5.S3.Quantum.Information.CssMonicPushoutLdpc

private def toUpstreamComplex (E : CowtanBurtonD1.BasedComplex) : BasedComplex :=
  ⟨E.dim, E.d2, E.d1, E.comp⟩

private def toUpstreamChainMap {A C : CowtanBurtonD1.BasedComplex}
    (f : CowtanBurtonD1.BPChainMap A C) : BPChainMap (toUpstreamComplex A) (toUpstreamComplex C) :=
  ⟨f.f, f.comm2, f.comm1⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro A C D f g hf hg hA hC hD
  exact result
    (fun n => toUpstreamComplex (A n))
    (fun n => toUpstreamComplex (C n))
    (fun n => toUpstreamComplex (D n))
    (fun n => toUpstreamChainMap (f n))
    (fun n => toUpstreamChainMap (g n))
    hf hg hA hC hD
