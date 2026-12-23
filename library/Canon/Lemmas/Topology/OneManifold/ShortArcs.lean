/-
One-dimensional manifolds given by short arcs.
-/
import Canon.Lemmas.Topology.OneManifold.Boundary

/-!
# One-dimensional manifolds given by short arcs

In a Hausdorff space an arc through a point is given by a continuous injection of a closed interval
whose inner points have an open image.

## Main results

* `Topology.IsOneManifold.of_arcs`: such arcs make the space a one-dimensional manifold.
-/

open Set Real
open scoped NNReal

namespace Topology

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z]

/-- A part of an arc with an open image is openly embedded. -/
theorem isOpenEmbedding_comp_of_injOn {X : Type*} [TopologicalSpace X] {a b : ℝ} {g : ℝ → Z}
    {j : X → ℝ} (hc : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b)) (hj : IsEmbedding j)
    (hr : range j ⊆ Icc a b) (ho : IsOpen (g '' range j)) : IsOpenEmbedding (g ∘ j) :=
  ⟨(hc.domRestrict.isClosedEmbedding hi.injective).isEmbedding.comp
    (hj.codRestrict _ fun x => hr ⟨x, rfl⟩), by rwa [range_comp]⟩

/-- **Short arcs** around the points off `B` and half-open ones at the points of `B` make the space
a one-dimensional manifold with the boundary `B`. -/
theorem IsOneManifold.of_arcs {B : Set Z}
    (h₁ : ∀ x ∉ B, ∃ g : ℝ → Z, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = x ∧
      MapsTo g (Ioo (-1) 1) Bᶜ ∧ IsOpen (g '' Ioo (-1) 1))
    (h₂ : ∀ x ∈ B, ∃ g : ℝ → Z, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0 = x ∧
      MapsTo g (Ioo 0 1) Bᶜ ∧ IsOpen (g '' Ico 0 1)) : IsOneManifold B := by
  let j (t : ℝ) : ℝ := 2 / π * arctan t
  have hj : StrictMono j := arctan_strictMono.const_mul (by positivity)
  have hj0 : j 0 = 0 := by simp [j]
  have hr : range j = Ioo (-1) 1 := by
    rw [show j = (2 / π * ·) ∘ arctan from rfl, range_comp, range_arctan,
      image_mul_left_Ioo (by positivity)]
    congr 1 <;> field_simp
  have hr' : range (j ∘ ((↑) : ℝ≥0 → ℝ)) = Ico 0 1 := by
    rw [range_comp, NNReal.range_coe]
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hj0 ▸ hj.monotone hs, (hr.le ⟨s, rfl⟩).2⟩
    · intro ht
      obtain ⟨s, rfl⟩ := hr.ge ⟨by linarith [ht.1], ht.2⟩
      exact ⟨s, hj.le_iff_le.1 (hj0.trans_le ht.1), rfl⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨g, hc, hi, h0, hm, ho⟩ := h₁ x hx
    exact ⟨g ∘ j, isOpenEmbedding_comp_of_injOn hc hi
      (hj.isEmbedding_of_ordConnected (hr ▸ ordConnected_Ioo)) (hr ▸ Ioo_subset_Icc_self)
      (hr ▸ ho), ⟨0, (congrArg g hj0).trans h0⟩, fun t => hm (hr ▸ mem_range_self t)⟩
  · obtain ⟨g, hc, hi, h0, hm, ho⟩ := h₂ x hx
    have hj' : StrictMono (j ∘ ((↑) : ℝ≥0 → ℝ)) := hj.comp fun _ _ => NNReal.coe_lt_coe.2
    refine ⟨g ∘ j ∘ (↑), isOpenEmbedding_comp_of_injOn hc hi
      (hj'.isEmbedding_of_ordConnected (hr' ▸ ordConnected_Ico)) (hr' ▸ Ico_subset_Icc_self)
      (hr' ▸ ho), (congrArg g hj0).trans h0, fun t ht => hm ⟨?_, ?_⟩⟩
    · exact hj0 ▸ hj (NNReal.coe_pos.2 ht)
    · exact (hr'.le ⟨t, rfl⟩).2

end Topology
