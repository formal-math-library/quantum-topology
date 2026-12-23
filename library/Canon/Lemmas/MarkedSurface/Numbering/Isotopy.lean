/-
Numberings of curve diagrams of the closed disc are carried along by ambient isotopies.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Basic
import Canon.Lemmas.MarkedSurface.RoundCircle
import Canon.Lemmas.MarkedSurface.DiscParity

/-!
# Numberings and ambient isotopy in the closed disc

An ambient isotopy of the closed unit disc that fixes the marked points carries the numberings
of a curve diagram `K` to those of its image `K'`, by composition with the final homeomorphism.
The values at unmarked points of the unit circle do not change: such a point moves, during the
isotopy, along the unit circle and never meets a marked point, so it stays off the diagram, and
a numbering is locally constant off the diagram.  Hence every count of the numberings with
weights that are read off at unmarked points of the unit circle is the same for `K` and `K'`.

* `MarkedSurface.norm_homeomorph_closedBall_eq_one`: a homeomorphism of the closed unit disc
  maps the unit circle into itself.
* `MarkedSurface.apply_isotopy_eq_of_isNumberingAt`: a numbering has the same value at all
  positions of an unmarked point of the unit circle during an isotopy.
* `MarkedSurface.sum_numbering_of_ambientIsotopic`: the weighted count of the numberings is
  invariant under ambient isotopy.
-/

open Topology Filter Set Metric

namespace MarkedSurface

/-- A homeomorphism of the closed unit disc maps the unit circle into itself: a point of the open
disc has a planar chart, a point of the unit circle has none. -/
theorem norm_homeomorph_closedBall_eq_one (g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    {x : closedBall (0 : ℂ) 1} (hx : ‖(x : ℂ)‖ = 1) : ‖(g x : ℂ)‖ = 1 := by
  refine le_antisymm (mem_closedBall_zero_iff.1 (g x).2) (not_lt.1 fun hlt => ?_)
  refine not_exists_chart_closedBall_of_norm_eq_one hx
    ⟨g.transOpenPartialHomeomorph
      (subtypeChart (closedBall (0 : ℂ) 1) isOpen_ball ball_subset_closedBall (g x)), ?_⟩
  change (g x : ℂ) ∈ ball (0 : ℂ) 1
  exact mem_ball_zero_iff.2 hlt

/-- During an isotopy of the closed unit disc that fixes the marked points, a numbering of the
complement of a set that meets the unit circle in marked points only has the same value at all
positions of an unmarked point of the unit circle. -/
theorem apply_isotopy_eq_of_isNumberingAt {M K : Set (closedBall (0 : ℂ) 1)}
    {χ : closedBall (0 : ℂ) 1 → ZMod 3}
    (hKM : ∀ p ∈ K, ‖(p : ℂ)‖ = 1 → p ∈ M) (hχ : ∀ z, IsNumberingAt M K χ z)
    {h : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hc : Continuous fun x : unitInterval × closedBall (0 : ℂ) 1 => h x.1 x.2)
    (hM : ∀ t, ∀ x ∈ M, h t x = x) {x : closedBall (0 : ℂ) 1} (hx : ‖(x : ℂ)‖ = 1)
    (hxM : x ∉ M) (s t : unitInterval) : χ (h s x) = χ (h t x) := by
  have hP : IsPreconnected (range fun r : unitInterval => h r x) :=
    isPreconnected_range (hc.comp (continuous_id.prodMk continuous_const))
  refine eq_of_isNumberingAt hP ?_ (fun w _ => hχ w) (mem_range_self s) (mem_range_self t)
  rintro _ ⟨r, rfl⟩ hrK
  have h1 : h r x ∈ M := hKM _ hrK (norm_homeomorph_closedBall_eq_one (h r) hx)
  exact hxM ((h r).injective (hM r _ h1) ▸ h1)

/-- **Isotopy invariance of the count of numberings.**  In the closed unit disc, let `K` be a
curve diagram and `K'` a set ambient isotopic to it.  Composition with the final homeomorphism
of the isotopy is a bijection between the numberings of `K` and those of `K'`, normalised at an
unmarked point `b` of the unit circle, that does not change the values at unmarked points of the
unit circle.  So the sums over the two sets of numberings of a weight that depends only on the
values on a set `X₀` of such points are equal. -/
theorem sum_numbering_of_ambientIsotopic {R : Type*} [AddCommMonoid R]
    {M K K' : Set (closedBall (0 : ℂ) 1)} (hK : IsCurveDiagram M K)
    (h : AmbientIsotopic M K K') {X₀ : Set (closedBall (0 : ℂ) 1)}
    (hX₀ : ∀ x ∈ X₀, ‖(x : ℂ)‖ = 1 ∧ x ∉ M) {b : closedBall (0 : ℂ) 1} (hb : b ∈ X₀)
    (wt : (closedBall (0 : ℂ) 1 → ZMod 3) → R)
    (hwt : ∀ χ χ', (∀ x ∈ X₀, χ x = χ' x) → wt χ = wt χ')
    (hf : {χ | IsNumbering M K b χ}.Finite) (hf' : {χ | IsNumbering M K' b χ}.Finite) :
    ∑ χ ∈ hf.toFinset, wt χ = ∑ χ ∈ hf'.toFinset, wt χ := by
  obtain ⟨H, hc, h0, hM, rfl⟩ := h
  have hgM : H 1 '' M = M := by
    ext y
    exact ⟨by rintro ⟨m, hm, rfl⟩; rwa [hM 1 m hm], fun hy => ⟨y, hy, hM 1 y hy⟩⟩
  have hsM : (H 1).symm '' M = M := by
    rw [← hgM, ← image_comp, (H 1).symm_comp_self, image_id, hgM]
  have hsK : (H 1).symm '' (H 1 '' K) = K := by
    rw [← image_comp, (H 1).symm_comp_self, image_id]
  -- a diagram meets the unit circle in marked points only
  have hKM : ∀ p ∈ K, ‖(p : ℂ)‖ = 1 → p ∈ M := fun p hp hp1 =>
    by_contra fun hpM => (hK.norm_lt_one_of_notMem hp hpM).ne hp1
  have hKM' : ∀ p ∈ H 1 '' K, ‖(p : ℂ)‖ = 1 → p ∈ M := by
    rintro _ ⟨q, hq, rfl⟩ hq1
    have hq1' : ‖(q : ℂ)‖ = 1 := by
      have := norm_homeomorph_closedBall_eq_one (H 1).symm hq1
      rwa [(H 1).symm_apply_apply] at this
    have hqM := hKM q hq hq1'
    rwa [hM 1 q hqM]
  -- the values at the points of `X₀` do not change
  have hrefl : ∀ x, H 0 x = x := fun x => by rw [h0]; rfl
  have hval : ∀ χ, (∀ z, IsNumberingAt M K χ z) → ∀ x ∈ X₀, χ ((H 1).symm x) = χ x := by
    intro χ hχ x hx
    have hy1 : ‖(((H 1).symm x : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 :=
      norm_homeomorph_closedBall_eq_one (H 1).symm (hX₀ x hx).1
    have hyM : (H 1).symm x ∉ M := fun hm => (hX₀ x hx).2 <| by
      have := hM 1 _ hm
      rw [(H 1).apply_symm_apply] at this
      rwa [this]
    have := apply_isotopy_eq_of_isNumberingAt hKM hχ hc hM hy1 hyM 0 1
    rw [hrefl, (H 1).apply_symm_apply] at this
    exact this
  have hval' : ∀ χ, (∀ z, IsNumberingAt M (H 1 '' K) χ z) → ∀ x ∈ X₀, χ (H 1 x) = χ x := by
    intro χ hχ x hx
    have := apply_isotopy_eq_of_isNumberingAt hKM' hχ hc hM (hX₀ x hx).1 (hX₀ x hx).2 1 0
    rwa [hrefl] at this
  refine Finset.sum_nbij' (fun χ => χ ∘ (H 1).symm) (fun χ => χ ∘ H 1) ?_ ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hχ ⊢
    refine ⟨(hval χ hχ.2 b hb).trans hχ.1, fun y => ?_⟩
    have := (hχ.2 ((H 1).symm y)).image (H 1)
    rwa [hgM, (H 1).apply_symm_apply] at this
  · intro χ hχ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hχ ⊢
    refine ⟨(hval' χ hχ.2 b hb).trans hχ.1, fun z => ?_⟩
    have := (hχ.2 (H 1 z)).image (H 1).symm
    rwa [hsM, hsK, (H 1).symm_apply_apply] at this
  · intro χ _
    funext z
    simp
  · intro χ _
    funext z
    simp
  · intro χ hχ
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hχ
    exact hwt _ _ fun x hx => (hval χ hχ.2 x hx).symm

end MarkedSurface
