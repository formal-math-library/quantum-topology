/-
The curves that represent an essential loop.
-/
import Canon.Lemmas.MarkedSurface.Isotopy
import Canon.MarkedSurface.BandGraph.Loop

/-!
# The curves of an essential loop

A loop that is not contractible in the surface is not contractible in the complement of the
marked points either. So it is essential. Ambient isotopy is an equivalence relation, so the curves
that represent one essential loop are isotopic.

## Main results

* `MarkedSurface.IsEssentialLoopCurve.of_not_nullhomotopic`: loops that do not contract.
* `MarkedSurface.EssentialLoop.IsRepresentative.ambientIsotopic`: representatives are isotopic.
-/

open Set

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {M : Finset S}

/-- An injective circle in the interior, off the marked points, which is not nullhomotopic in the
surface is an essential loop. -/
theorem IsEssentialLoopCurve.of_not_nullhomotopic (f : C(Circle, S)) (hf : Function.Injective f)
    (hoff : ∀ z, f z ∉ M ∧ f z ∉ I.boundary S) (h : ¬ f.Nullhomotopic) :
    IsEssentialLoopCurve I M (range f) :=
  ⟨f, hf, rfl, hoff, fun g hg hn => h (by
    have e : f = (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((↑M : Set S)ᶜ), S)).comp g :=
      ContinuousMap.ext fun z => (hg z).symm
    exact e ▸ hn.comp_right _)⟩

/-- Two representatives of one essential loop are ambient isotopic. -/
theorem EssentialLoop.IsRepresentative.ambientIsotopic {ℓ : EssentialLoop I M} {L L' : Set S}
    (h : ℓ.IsRepresentative L) (h' : ℓ.IsRepresentative L') : AmbientIsotopic (↑M) L L' :=
  h.elim fun _ e => h'.elim fun _ e' =>
    ((equivalence_ambientIsotopic (M : Set S)).comap Subtype.val).eqvGen_iff.1
      (Quot.eqvGen_exact (e.trans e'.symm))

end MarkedSurface
