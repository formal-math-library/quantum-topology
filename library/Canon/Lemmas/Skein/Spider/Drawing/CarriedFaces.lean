/-
Homeomorphisms that carry drawn webs with their labels carry vertices and faces.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelHomeo
import Canon.Lemmas.Skein.Spider.Drawing.WebEdges

/-!
# Vertices and faces of drawings that are carried onto each other

A homeomorphism of the plane that fixes the upper half plane preserves orientation, and carries the
half plane without a diagram onto the half plane without the image. If it carries the labels of a
drawn web, it carries the vertices.

## Main results

* `Skein.WebDrawing.Numbers.image_outside`: it carries the faces.
* `Skein.PlanarWebSignature.CarriesLabels.image_nodes`: it carries the vertices.
-/

open Complex Set Topology Filter

namespace Skein

/-- A homeomorphism that fixes the upper half plane preserves orientation. -/
theorem isOrientationPreservingAt_of_fix {ψ : ℂ ≃ₜ ℂ} (hψ : ∀ z, 0 ≤ z.im → ψ z = z) (z : ℂ) :
    IsOrientationPreservingAt ψ z := by
  refine BordismPresentation.GenusZero.isOrientationPreservingAt_of_eventuallyEq_id ψ (p := I) ?_ z
  filter_upwards [continuous_im.continuousAt.eventually_const_lt (show (0 : ℝ) < I.im by simp)]
    with w hw
  exact hψ w hw.le

/-- A homeomorphism that fixes the upper half plane carries the half plane without a diagram onto
that without its image. -/
theorem WebDrawing.Numbers.image_outside {W W' : Numbers} {ψ : ℂ ≃ₜ ℂ}
    (hψ : ∀ z, 0 ≤ z.im → ψ z = z) (hD : ψ '' W.drawing = W'.drawing) :
    ψ '' W.outside = W'.outside := by
  have key : ψ '' {z | z.im ≤ 0} = {z | z.im ≤ 0} := by
    have h₁ {φ : ℂ ≃ₜ ℂ} (hφ : ∀ z, 0 ≤ z.im → φ z = z) (z : ℂ) (hz : z.im ≤ 0) :
        (φ z).im ≤ 0 := by
      by_contra! h
      rw [φ.injective (hφ _ h.le)] at h
      exact absurd hz h.not_ge
    refine Subset.antisymm (image_subset_iff.2 (h₁ hψ)) fun z hz =>
      ⟨ψ.symm z, h₁ (φ := ψ.symm) (fun w hw => ψ.symm_apply_eq.2 (hψ w hw).symm) z hz,
        ψ.apply_symm_apply z⟩
  rw [outside, image_sdiff ψ.injective, key, hD, outside]

namespace PlanarWebSignature

variable {S : PlanarWebSignature} {t : List S.Colour} {d d' : S.Web [] t} {ψ : ℂ ≃ₜ ℂ}

/-- From the vertices, and from no other points, one sees a label at the point itself. -/
theorem view_self_ne_empty_iff (d : S.Web [] t) {z : ℂ} : view d.1 z z ≠ ∅ ↔ z ∈ nodes d.1 := by
  refine ⟨fun h => by_contra fun hz => h (view_self d hz), fun h => ?_⟩
  obtain ⟨j, x, v, hx, hv, rfl⟩ := (mem_nodes_iff d).1 h
  exact Nonempty.ne_empty ⟨.inr v, (inr_mem_view_point_iff d hx).2 ⟨v, hv, 0, rfl, .inl rfl⟩⟩

/-- Vertices are carried to vertices. -/
theorem CarriesLabels.image_nodes (h : CarriesLabels ψ d.1 d'.1) :
    ψ '' nodes d.1 = nodes d'.1 := by
  have hD (d : S.Web [] t) : nodes d.1 ⊆ drawing d.1 := fun z hz => by
    obtain ⟨j, x, v, hx, -, rfl⟩ := (mem_nodes_iff d).1 hz
    rw [drawing_eq]
    exact ⟨j, (List.getElem?_eq_some_iff.1 hx).1, .inl rfl⟩
  have key (z : ℂ) (hz : z ∈ drawing d.1) : z ∈ nodes d.1 ↔ ψ z ∈ nodes d'.1 := by
    rw [← view_self_ne_empty_iff, ← view_self_ne_empty_iff,
      (h.view_eq z hz).self_of_nhdsWithin hz]
  refine Subset.antisymm (image_subset_iff.2 fun z hz => (key z (hD d hz)).1 hz) fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := h.image_drawing.symm ▸ hD d' hw
  exact mem_image_of_mem ψ ((key z hz).2 hw)

end PlanarWebSignature

end Skein
