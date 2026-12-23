/-
Cubes in a drawn layer of a bordism.
-/
import Canon.Lemmas.Supplements.CollarDrawings.Layer
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Cubes in a drawn layer

A map of space into the layer between the heights `0` and `1` gives an oriented cube in a bordism in
which this layer is embedded.  A drawing in the layer then shows in the cube the part that is drawn
there.

## Main results

* `Supplements.exists_affineHeights`: smooth heights between `0` and `1` that are affine near
  `[0, 1]`.
* `Supplements.IsLayerChart.isOrientedCube`: cubes in the layer.
* `Supplements.IsLayerChart.part_image_sup`: **the parts of a drawing** inside and outside a cube.
-/

universe v u

open BordismB CategoryTheory DGGPR Function MonoidalCategory RibbonGraphB Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Supplements

/-- There is an increasing smooth function with values between `0` and `1` that is affine near
`[0, 1]`, with given values `a` at `0` and `b` at `1`. -/
theorem exists_affineHeights {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t, h t ∈ Ioo (0 : ℝ) 1) ∧
      ∃ ε > 0, ∀ t ∈ Ioo (-ε) (1 + ε), h t = a + t * (b - a) := by
  have hc : 0 < b - a := sub_pos.2 hab
  obtain ⟨s, hs, hsa⟩ : ∃ s > 0, s * (b - a) = a / 2 :=
    ⟨a / 2 / (b - a), by positivity, div_mul_cancel₀ _ hc.ne'⟩
  obtain ⟨r, hr, hrb⟩ : ∃ r > 0, r * (b - a) = (1 - b) / 2 :=
    ⟨(1 - b) / 2 / (b - a), div_pos (by linarith) hc, div_mul_cancel₀ _ hc.ne'⟩
  have hexp : ∀ t : ℝ, HasDerivAt (fun t => a / 2 * Real.exp t) (a / 2 * Real.exp t) t := fun t =>
    (Real.hasDerivAt_exp t).const_mul _
  have haff : ∀ t : ℝ, HasDerivAt (fun t => a + t * (b - a)) (b - a) t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const (b - a)).const_add a
  have hexp' : ∀ t : ℝ, HasDerivAt (fun t => 1 - (1 - b) / 2 * Real.exp (1 - t))
      ((1 - b) / 2 * Real.exp (1 - t)) t := fun t => by
    simpa using ((((hasDerivAt_id t).const_sub 1).exp).const_mul ((1 - b) / 2)).const_sub 1
  obtain ⟨φ, hφ, hdφ, hl, hr₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -s) (b := -(s / 2)) (by linarith) (f₀ := fun t => a / 2 * Real.exp t)
    (f₁ := fun t => a + t * (b - a)) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (by fun_prop) (by fun_prop) (fun t _ => by rw [(hexp t).deriv]; positivity)
    (fun t _ => by rw [(haff t).deriv]; exact hc) fun t ht => by
      have h₁ : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.2])
      nlinarith [ht.1]
  obtain ⟨h, hh, hdh, hl', hr'⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 + r / 2) (b := 1 + r) (by linarith) (f₀ := φ)
    (f₁ := fun t => 1 - (1 - b) / 2 * Real.exp (1 - t)) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) hφ.contDiffOn (by fun_prop) (fun t _ => hdφ t)
    (fun t _ => by rw [(hexp' t).deriv]; exact mul_pos (by linarith) (Real.exp_pos _))
    fun t ht => by
      have h₁ : Real.exp (1 - t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      rw [hr₁ t (by linarith [ht.1])]
      nlinarith [ht.2]
  have hm : Monotone h := (strictMono_of_deriv_pos hdh).monotone
  refine ⟨h, hh, hdh, fun t => ⟨?_, ?_⟩, min (s / 2) (r / 2), by positivity, fun t ht => ?_⟩
  · refine lt_of_lt_of_le ?_ (hm (min_le_left t (-s)))
    have h₂ := min_le_right t (-s)
    rw [hl' _ (by linarith), hl _ h₂]
    positivity
  · refine lt_of_le_of_lt (hm (le_max_left t (1 + r))) ?_
    rw [hr' _ (le_max_right _ _)]
    linarith [mul_pos (show 0 < (1 - b) / 2 by linarith) (Real.exp_pos (1 - max t (1 + r)))]
  · rw [hl' t (by linarith [ht.2, min_le_right (s / 2) (r / 2)]),
      hr₁ t (by linarith [ht.1, min_le_left (s / 2) (r / 2)])]

namespace IsLayerChart

variable {M N : ClosedOrientedManifold 2} {W : BordismB M N} {c : ℝ × ℝ × ℝ → W.carrier}
  {s : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem mdifferentiableAt (hc : IsLayerChart W c) {p : ℝ × ℝ × ℝ} (hp : p ∈ layer) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c p :=
  (hc.contMDiffOn.contMDiffAt (isOpen_layer.mem_nhds hp)).mdifferentiableAt (by simp)

/-- A map of space into the layer gives an oriented cube. -/
theorem isOrientedCube (hc : IsLayerChart W c) (hs : ContDiff ℝ ∞ s) (hsl : ∀ p, s p ∈ layer)
    (ho : ∀ p, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) s p)
    (hinj : Function.Injective s) :
    IsOrientedCube W.orientation (c ∘ s) :=
  ⟨fun p => (hc.contMDiffOn.contMDiffAt (isOpen_layer.mem_nhds (hsl p))).comp p
      hs.contMDiff.contMDiffAt,
    fun p => (hc.preservesAt _ (hsl p)).comp (ho p) (hc.mdifferentiableAt (hsl p))
      (hs.differentiable (by simp) p).mdifferentiableAt,
    fun _ _ _ _ e => hinj (hc.injOn (hsl _) (hsl _) e)⟩

variable {C : Type u} [Category.{v} C]

/-- A figure moved into the layer and then by the chart is moved by the composite map. -/
theorem image_map (hc : IsLayerChart W c) (hs : Differentiable ℝ s) (hsl : ∀ p, s p ∈ layer)
    (F : Figure C) :
    Figure.image (𝓡∂ (2 + 1)) c (F.map s) = Figure.image (𝓡∂ (2 + 1)) (c ∘ s) F := by
  refine Prod.ext ?_ (Set.ext fun w => ?_)
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    exact image_congr fun z _ => sigma_tangent_ext rfl (Prod.ext
      (mfderiv_comp_apply_of_eq rfl (hc.mdifferentiableAt (hsl _)) (hs _) _).symm (Prod.ext
      (mfderiv_comp_apply_of_eq rfl (hc.mdifferentiableAt (hsl _)) (hs _) _).symm rfl))
  · exact ⟨fun ⟨_, ⟨w₀, hw₀, e⟩, h⟩ => ⟨w₀, hw₀, by subst e; exact h⟩,
      fun ⟨w₀, hw₀, h⟩ => ⟨_, ⟨w₀, hw₀, rfl⟩, h⟩⟩

/-- **The parts of a drawing.**  The drawing `G` with the drawing `F` put into a cube, which meets
the cube only in points of `F`, shows `F` in the cube, and outside of it does not depend on `F`. -/
theorem part_image_sup (hc : IsLayerChart W c) (hs : Differentiable ℝ s) (hsl : ∀ p, s p ∈ layer)
    {F G : Figure C} (hF : ∀ z ∈ F.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hF' : ∀ w ∈ F.2, range w.1 ⊆ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hG : ∀ z ∈ G.1, z.1 ∈ layer) (hG' : ∀ w ∈ G.2, range w.1 ⊆ layer)
    (hpt : ∀ z ∈ G.1, z.1 ∈ s '' Icc 0 1 → z ∈ (F.map s).1)
    (hsq : ∀ w ∈ G.2, Disjoint (range w.1) (s '' Icc 0 1)) :
    ManifoldFigure.part (Figure.image (𝓡∂ (2 + 1)) c (G ⊔ F.map s)) ((c ∘ s) '' Icc 0 1) =
        Figure.image (𝓡∂ (2 + 1)) (c ∘ s) F ∧
      ManifoldFigure.part (Figure.image (𝓡∂ (2 + 1)) c (G ⊔ F.map s)) ((c ∘ s) '' Icc 0 1)ᶜ =
        ManifoldFigure.part (Figure.image (𝓡∂ (2 + 1)) c G) ((c ∘ s) '' Icc 0 1)ᶜ := by
  rw [Figure.image_sup, hc.image_map hs hsl]
  refine ManifoldFigure.part_sup ?_ ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.1, hF z hz, rfl⟩
  · rintro w ⟨w₀, hw₀, -, h⟩ x hx
    rw [h.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨w₀.1 q, hF' w₀ hw₀ (mem_range_self q), rfl⟩
  · rintro _ ⟨g, hg, rfl⟩ ⟨u, hu, hug⟩
    rw [← hc.image_map hs hsl]
    exact ⟨g, hpt g hg ⟨u, hu, hc.injOn (hsl u) (hG g hg) hug⟩, rfl⟩
  · rintro w ⟨w₀, hw₀, -, h⟩
    rw [h.range_eq]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨u, hu, huq⟩
    exact disjoint_left.1 (hsq w₀ hw₀) (mem_range_self q)
      ⟨u, hu, hc.injOn (hsl u) (hG' w₀ hw₀ (mem_range_self q)) huq⟩

end IsLayerChart

end Supplements

end
