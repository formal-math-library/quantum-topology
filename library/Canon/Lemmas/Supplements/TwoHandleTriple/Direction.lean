/-
The direction and the numbering of the circles of a Heegaard triple.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Published5.CircleTranslates

/-!
# The direction and the numbering of the circles of a triple

Attaching circles carry neither a direction nor a number.  The triple of a two-handle cobordism
stays one when the circles of its last family run backwards, and the intersection numbers of its
periodic domains do not change when these circles are renumbered.

## Main results

* `Supplements.TwoHandleTriple.isTwoHandleTriple_comp_inv`: circles run backwards.
* `Supplements.TwoHandleTriple.hasIntersectionPairing_comp_perm`: circles in another order.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

namespace Supplements.TwoHandleTriple

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d n : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- Attaching circles run backwards are attaching circles. -/
theorem isAttachingFamily_comp_inv (h : IsAttachingFamily c z) :
    IsAttachingFamily (fun i => c i ∘ Inv.inv) z := by
  obtain ⟨he, hd, hc, hz⟩ := h
  have hr : ∀ i, range (c i ∘ Inv.inv) = range (c i) := fun i => inv_surjective.range_comp (c i)
  have hs : Manifold3.circleSet (fun i => c i ∘ Inv.inv) = Manifold3.circleSet c :=
    iUnion_congr hr
  refine ⟨fun i => (he i).comp_diffeomorph
    ⟨Equiv.inv Circle, contMDiff_inv (𝓡 1) ∞, contMDiff_inv (𝓡 1) ∞⟩, fun i j hij => ?_,
    hs ▸ hc, hs ▸ hz⟩
  simpa only [Function.onFun, comp_apply, hr] using hd hij

/-- **The triple of a two-handle cobordism keeps its kind when the circles of its last family run
backwards.** -/
theorem isTwoHandleTriple_comp_inv (h : IsTwoHandleTriple a b c z n) :
    IsTwoHandleTriple a b (fun i => c i ∘ Inv.inv) z n := by
  obtain ⟨⟨hS, ha, hb, hc, hab, hac, hbc, habc⟩, σ, L, hL, hdis, hone, htwo⟩ := h
  have hr : ∀ i, range (c i ∘ Inv.inv) = range (c i) := fun i => inv_surjective.range_comp (c i)
  have hs : Manifold3.circleSet (fun i => c i ∘ Inv.inv) = Manifold3.circleSet c :=
    iUnion_congr hr
  have htr : ∀ {g : Fin d → Circle → S}, IsTransversePair g c →
      IsTransversePair g fun i => c i ∘ Inv.inv := fun hg i j s t e => by
    rw [Published5.crossingSign_comp_inv, neg_ne_zero]
    exact hg i j s t⁻¹ e
  refine ⟨⟨hS, ha, hb, isAttachingFamily_comp_inv hc, hab, htr hac, htr hbc, hs ▸ habc⟩, σ, L, hL,
    fun i j hj => hr j ▸ hdis i j hj, fun i hi => hr (σ i) ▸ hone i hi, fun i hi => ?_⟩
  obtain ⟨h2, F, hF, hF0, hinj, hrange, hoff⟩ := htwo i hi
  refine ⟨hr (σ i) ▸ h2, F, hF, hF0, hinj, hrange.trans (hr (σ i)).symm, fun p => ?_⟩
  simpa only [otherCircles, hr] using hoff p

/-- **The intersection numbers do not depend on the numbering** of the circles of the last
family. -/
theorem hasIntersectionPairing_comp_perm (σ : Equiv.Perm (Fin d)) {P P' : S → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z P P' q) :
    HasIntersectionPairing a b (c ∘ σ) z P P' q := by
  have hs : Manifold3.circleSet (c ∘ σ) = Manifold3.circleSet c :=
    σ.surjective.iUnion_comp fun i => range (c i)
  have ho : ∀ (T : Set S) i, otherCircles (c ∘ σ) T i = otherCircles c T (σ i) := fun T i => by
    refine congrArg (T ∪ ·) (subset_antisymm ?_ ?_) <;> intro p hp <;>
      obtain ⟨j, hj, hp⟩ := mem_iUnion₂.1 hp
    · exact mem_iUnion₂.2 ⟨σ j, σ.injective.ne hj, hp⟩
    · exact mem_iUnion₂.2 ⟨σ.symm j, fun e => hj (by rw [← e, σ.apply_symm_apply]), by
        simpa using hp⟩
  have hb : ∀ {Q : S → ℤ} {ja jb jc : Fin d → ℤ}, HasPeriodicBoundary a b c z Q ja jb jc →
      HasPeriodicBoundary a b (c ∘ σ) z Q ja jb (jc ∘ σ) := by
    rintro Q ja jb jc ⟨h0, h1, h2, h3, h4⟩
    rw [HasPeriodicBoundary, offTriple, hs]
    exact ⟨h0, h1, h2, h3, fun i => (ho _ i).symm ▸ h4 (σ i)⟩
  obtain ⟨ja, jb, jc, ja', jb', jc', hP, hP', rfl⟩ := h
  refine ⟨_, _, _, _, _, _, hb hP, hb hP', Finset.sum_congr rfl fun i _ => ?_⟩
  exact (Equiv.sum_comp σ fun j => jb i * jc' j * algebraicIntersection (b i) (c j)).symm

end Supplements.TwoHandleTriple
