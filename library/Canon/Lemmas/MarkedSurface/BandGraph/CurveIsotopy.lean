/-
Isotopic curves represent the same arcs and essential loops.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve
import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.MarkedSurface.BandGraph.Collection

/-!
# Isotopic curves

On a surface with marked points, a curve isotopic to a representative of an arc or of an essential
loop is a representative, and any two representatives are isotopic.

## Main results

* `MarkedSurface.IsEssentialLoopCurve.image`: images of essential loops under homeomorphisms.
* `MarkedSurface.CurveClass.IsRepresentative.ambientIsotopic`: representatives are isotopic.
* `MarkedSurface.CurveClass.IsRepresentative.of_ambientIsotopic`: the converse.
-/

open Set
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- Two representatives of one class of curves are ambient isotopic. -/
theorem CurveClass.IsRepresentative.ambientIsotopic {a : CurveClass (𝓡∂ 2) M} {C C' : Set S}
    (h : a.IsRepresentative C) (h' : a.IsRepresentative C') : AmbientIsotopic (↑M) C C' := by
  rcases a with γ | ℓ
  exacts [Arc.IsRepresentative.ambientIsotopic h h',
    EssentialLoop.IsRepresentative.ambientIsotopic h h']

variable [IsManifold (𝓡∂ 2) 1 S]

/-- A homeomorphism that preserves the marked points carries essential loops to essential loops. -/
theorem IsEssentialLoopCurve.image {L : Set S} (h : IsEssentialLoopCurve (𝓡∂ 2) M L)
    {g : S ≃ₜ S} (hg : g '' (M : Set S) = M) : IsEssentialLoopCurve (𝓡∂ 2) M (g '' L) := by
  obtain ⟨f, hf, rfl, hin, hess⟩ := h
  refine ⟨⟨g ∘ f, g.continuous.comp f.continuous⟩, g.injective.comp hf, range_comp g f,
    fun z => ⟨fun hm => (hin z).1 ((mem_marked_homeomorph_iff hg _).1 hm),
      fun hb => (hin z).2 ((mem_boundary_homeomorph_iff g _).1 hb)⟩, fun u hu hn => ?_⟩
  let r : C(↥((↑M : Set S)ᶜ), ↥((↑M : Set S)ᶜ)) :=
    ⟨fun x => ⟨g.symm x.1, fun hm => x.2 (by
      have e := (mem_marked_homeomorph_iff hg (g.symm x.1)).2 hm
      rwa [g.apply_symm_apply] at e)⟩,
      (g.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact hess (r.comp u) (fun z => (congrArg g.symm (hu z)).trans (g.symm_apply_apply _))
    (hn.comp_right r)

/-- A curve isotopic to a representative of an essential loop is one. -/
theorem EssentialLoop.IsRepresentative.of_ambientIsotopic {ℓ : EssentialLoop (𝓡∂ 2) M}
    {L L' : Set S} (h : ℓ.IsRepresentative L) (hiso : AmbientIsotopic (↑M) L L') :
    ℓ.IsRepresentative L' := by
  obtain ⟨hL, rfl⟩ := h
  obtain ⟨g, -, -, hfix, rfl⟩ := id hiso
  exact ⟨hL.image ((image_congr (hfix 1)).trans (image_id' _)),
    (Quot.sound (r := fun L L' : {L : Set S // IsEssentialLoopCurve (𝓡∂ 2) M L} =>
      AmbientIsotopic (↑M) L.1 L'.1) hiso).symm⟩

/-- A curve isotopic to a representative of a class of curves is one. -/
theorem CurveClass.IsRepresentative.of_ambientIsotopic {a : CurveClass (𝓡∂ 2) M} {C C' : Set S}
    (h : a.IsRepresentative C) (hiso : AmbientIsotopic (↑M) C C') : a.IsRepresentative C' := by
  rcases a with γ | ℓ
  exacts [Arc.IsRepresentative.of_ambientIsotopic h hiso,
    EssentialLoop.IsRepresentative.of_ambientIsotopic h hiso]

end MarkedSurface
