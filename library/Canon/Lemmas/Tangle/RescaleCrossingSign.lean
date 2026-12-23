/-
The signs of the crossings of a rescaled tangle: a rescaling of boxes moves the plane of
projection by a product of two increasing diffeomorphisms of the line, so it keeps general
position and the signs of the crossings.
-/
import Canon.Lemmas.Tangle.RescaleDiagram

/-!
# The signs of the crossings of a rescaled tangle

A rescaling of boxes `(x, y, z) ↦ (f x, y, g z)` acts on the `(x, z)`-plane by the map
`(x, z) ↦ (f x, g z)` and keeps the depth `y`, so the results on tangles moved by a map of the
plane apply to it.

## Main results

* `TangleB.IsRescalingVia.isPlaneMove`: a rescaling of boxes is a move of the plane.
* `TangleB.IsRescaling.hasGenericProjection`: a rescaling keeps general position.
* `TangleB.IsRescalingVia.isPositiveCrossing_iff`: the positive crossings of the diagram of the
  rescaled tangle are the images of the positive crossings of the diagram of the tangle.
-/

open Set

namespace TangleB

variable {a c : ℕ} {T T' : TangleB a c} {f g : ℝ → ℝ}

/-- A rescaling of boxes `(x, y, z) ↦ (f x, y, g z)` moves the tangle by the map
`(x, z) ↦ (f x, g z)` of the plane, which is injective with positive Jacobian determinant. -/
theorem IsRescalingVia.isPlaneMove (h : T.IsRescalingVia T' f g) :
    T.IsPlaneMove T' (fun p => (f p.1, g p.2)) := by
  rw [h.eq_rescale]
  exact T.isPlaneMove_rescale h.diffeo_fst h.diffeo_snd h.fst_zero h.snd_zero

/-- A rescaling of boxes keeps a tangle in general position. -/
theorem IsRescaling.hasGenericProjection (h : T.IsRescaling T') (hT : T.HasGenericProjection) :
    T'.HasGenericProjection := by
  obtain ⟨f, g, h⟩ := h
  exact h.isPlaneMove.hasGenericProjection hT

/-- A positive crossing of the diagram of a tangle moved by a map of the plane is the image of a
positive crossing of the diagram of the tangle. -/
theorem IsPlaneMove.exists_of_isPositiveCrossing {ψ : ℝ × ℝ → ℝ × ℝ} (h : T.IsPlaneMove T' ψ)
    {x' : ℝ × ℝ} (hx : T'.IsPositiveCrossing x') : ∃ x, ψ x = x' ∧ T.IsPositiveCrossing x := by
  have hcar : ∀ j ∈ T.jets, j.1 ∈ T.carrier := by
    intro j hj
    rw [carrier_eq_image_jets]
    exact mem_image_of_mem _ hj
  obtain ⟨j₁', hj₁', j₂', hj₂', hp, ⟨hproj, hy⟩, hdet⟩ := hx
  obtain ⟨j₁, hj₁, e₁, hv₁⟩ := h.exists_of_mem_jets hj₁'
  obtain ⟨j₂, hj₂, e₂, hv₂⟩ := h.exists_of_mem_jets hj₂'
  have hpp : proj j₁.1 = proj j₂.1 := by
    apply h.proj_eq_of_map_eq (hcar j₁ hj₁) (hcar j₂ hj₂)
    rw [← proj_planeMove ψ j₁.1, ← proj_planeMove ψ j₂.1, ← e₁, ← e₂]
    exact hproj
  obtain ⟨A, hA, hdetA⟩ := h.2.2.2 _ (mem_image_of_mem _ (hcar j₁ hj₁))
  rw [hv₁ A hA, hv₂ A (hpp ▸ hA), det2_map] at hdet
  refine ⟨proj j₁.1, ?_, j₁, hj₁, j₂, hj₂, rfl, ⟨hpp, ?_⟩, (mul_pos_iff_of_pos_left hdetA).1 hdet⟩
  · rw [← hp, e₁]
    rfl
  · rw [e₁, e₂] at hy
    exact hy

/-- The positive crossings of the diagram of a rescaled tangle are the images of the positive
crossings of the diagram of the tangle. -/
theorem IsRescalingVia.isPositiveCrossing_iff (h : T.IsRescalingVia T' f g) (x : ℝ × ℝ) :
    T'.IsPositiveCrossing (f x.1, g x.2) ↔ T.IsPositiveCrossing x := by
  have hf := h.diffeo_fst
  have hg := h.diffeo_snd
  constructor
  · intro hx
    obtain ⟨y, hy, hpos⟩ := h.isPlaneMove.exists_of_isPositiveCrossing hx
    have e : y = x := Prod.ext (hf.strictMono.injective (congrArg Prod.fst hy))
      (hg.strictMono.injective (congrArg Prod.snd hy))
    rw [← e]
    exact hpos
  · intro hx
    have hinv : T'.IsRescalingVia T (Function.invFun f) (Function.invFun g) := by
      refine IsRescalingVia.of_forall hf.invFun hg.invFun (hf.invFun_zero h.fst_zero) ?_
        (hg.invFun_zero h.snd_zero) ?_ (fun i t => ?_) (fun j t => ?_)
      · rw [← h.fst_width, hf.invFun_apply]
      · rw [← h.snd_height, hg.invFun_apply]
      · rw [h.arc_eq i t]
        exact Prod.ext (hf.invFun_apply _).symm (Prod.ext rfl (hg.invFun_apply _).symm)
      · rw [h.circle_eq j t]
        exact Prod.ext (hf.invFun_apply _).symm (Prod.ext rfl (hg.invFun_apply _).symm)
    obtain ⟨y, hy, hpos⟩ := hinv.isPlaneMove.exists_of_isPositiveCrossing hx
    have e1 : f x.1 = y.1 := by
      rw [← hy]
      exact Function.rightInverse_invFun hf.2.2 y.1
    have e2 : g x.2 = y.2 := by
      rw [← hy]
      exact Function.rightInverse_invFun hg.2.2 y.2
    rw [e1, e2]
    exact hpos

end TangleB
