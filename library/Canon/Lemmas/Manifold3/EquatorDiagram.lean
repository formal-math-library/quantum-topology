/-
The two great circles on the equator two-sphere of the three-sphere: a nice and admissible
diagram.
-/
import Canon.Lemmas.Manifold3.PointedEquator
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.HeegaardFloer.CliffordTorus

/-!
# The great circles of the equator two-sphere form a nice and admissible diagram

The equator map embeds the two-sphere into the unit sphere of `EuclideanSpace ℝ (Fin 4)`, onto
the common boundary of the two closed hemispheres, and it carries the two great circles of the
two-sphere to the great circles `x 1 = 0` and `x 0 = 0` of the equator two-sphere. The diagram
of the two great circles on the two-sphere is nice, and admissible with basepoints in two
opposite quarters, and both properties pass to images under embeddings. So the pointed Heegaard
diagram of genus zero with two basepoints on the three-sphere is nice and admissible.

## Main results

* `Manifold3.isNiceDiagram_greatCircles`: the two great circles of the equator two-sphere form
  a nice diagram, for every set of basepoints.
* `Manifold3.isAdmissibleDiagram_greatCircles`: they form an admissible diagram when two
  opposite quarters hold a basepoint.
* `Manifold3.exists_isPointedHeegaardDiagram_isNiceDiagram_isAdmissibleDiagram_greatCircles`:
  the three-sphere has a pointed Heegaard diagram with two basepoints that is nice and
  admissible.
-/

open Set Topology Metric Complex HeegaardFloer
open scoped RealInnerProductSpace

namespace Manifold3

variable {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {αY βY : Fin 1 → Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}

/-- The equator two-sphere, the image of the equator map, is the common part of the two closed
hemispheres of the three-sphere. -/
theorem image_sphereEquatorMap_univ :
    sphereEquatorMap '' univ =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0} := by
  ext x
  rw [image_univ, mem_range_sphereEquatorMap, mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

/-- The great circle `x 1 = 0` of the equator two-sphere is the image of the lower great circle
of the two-sphere under the equator map. -/
theorem eq_sphereEquatorMap_comp_lower
    (hα : ∀ i u, (α i u).1 = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hαY : ∀ i u, (αY i u : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im)) :
    α = fun i => sphereEquatorMap ∘ αY i := by
  funext i u
  refine Subtype.ext ?_
  rw [hα]
  ext k
  fin_cases k
  · change (u : ℂ).re = (αY i u : ℂ × ℝ).1.re
    rw [hαY, ofReal_re]
  · change (0 : ℝ) = (αY i u : ℂ × ℝ).1.im
    rw [hαY, ofReal_im]
  · change (u : ℂ).im = (αY i u : ℂ × ℝ).2
    rw [hαY]
  · rfl

/-- The great circle `x 0 = 0` of the equator two-sphere is the image of the upper great circle
of the two-sphere under the equator map. -/
theorem eq_sphereEquatorMap_comp_upper
    (hβ : ∀ j u, (β j u).1 = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (hβY : ∀ j u, (βY j u : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im)) :
    β = fun j => sphereEquatorMap ∘ βY j := by
  funext j u
  refine Subtype.ext ?_
  rw [hβ]
  ext k
  fin_cases k
  · change (0 : ℝ) = (βY j u : ℂ × ℝ).1.re
    rw [hβY, re_ofReal_mul, I_re, mul_zero]
  · change (u : ℂ).re = (βY j u : ℂ × ℝ).1.im
    rw [hβY, im_ofReal_mul, I_im, mul_one]
  · change (u : ℂ).im = (βY j u : ℂ × ℝ).2
    rw [hβY]
  · rfl

/-- The two great circles of the equator two-sphere of the three-sphere form a nice diagram,
whatever the basepoints: each of the four regions is a bigon. -/
theorem isNiceDiagram_greatCircles
    (hα : ∀ i u, (α i u).1 = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u).1 = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    (b : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsNiceDiagram
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0}) α β b := by
  obtain ⟨αY, βY, hαY, hβY⟩ := exists_sphere_great_circles
  rw [← image_sphereEquatorMap_univ, eq_sphereEquatorMap_comp_lower hα hαY,
    eq_sphereEquatorMap_comp_upper hβ hβY]
  exact ((isNiceDiagram_sphere hαY hβY (sphereEquatorMap ⁻¹' b)).image
    isEmbedding_sphereEquatorMap).mono (image_preimage_subset _ _)

/-- The two great circles of the equator two-sphere of the three-sphere form an admissible
diagram when there is a basepoint with `0 < x 0` and `0 < x 1` and a basepoint with `x 0 < 0`
and `x 1 < 0` on the equator two-sphere. -/
theorem isAdmissibleDiagram_greatCircles
    (hα : ∀ i u, (α i u).1 = !₂[(u : ℂ).re, 0, (u : ℂ).im, 0])
    (hβ : ∀ j u, (β j u).1 = !₂[0, (u : ℂ).re, (u : ℂ).im, 0])
    {b : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {w w' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hw : w.1 3 = 0 ∧ 0 < w.1 0 ∧ 0 < w.1 1) (hw' : w'.1 3 = 0 ∧ w'.1 0 < 0 ∧ w'.1 1 < 0)
    (hb : w ∈ b) (hb' : w' ∈ b) :
    IsAdmissibleDiagram
      ({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪x.1, EuclideanSpace.single 3 (1 : ℝ)⟫ ≤ 0}) α β b := by
  obtain ⟨αY, βY, hαY, hβY⟩ := exists_sphere_great_circles
  obtain ⟨q, rfl⟩ := (mem_range_sphereEquatorMap w).2 hw.1
  obtain ⟨q', rfl⟩ := (mem_range_sphereEquatorMap w').2 hw'.1
  rw [← image_sphereEquatorMap_univ, eq_sphereEquatorMap_comp_lower hα hαY,
    eq_sphereEquatorMap_comp_upper hβ hβY]
  have h : IsAdmissibleDiagram univ αY βY (sphereEquatorMap ⁻¹' b) :=
    isAdmissibleDiagram_sphere hαY hβY (j := 0) (w := q) (w' := q')
      ((mem_sphereQuarter_zero_iff q).2 hw.2) (by
        rw [zero_add]
        exact (mem_sphereQuarter_two_iff q').2 hw'.2) hb hb'
  exact (h.image isEmbedding_sphereEquatorMap).mono (image_preimage_subset _ _)

/-- The three-sphere has a pointed Heegaard diagram of genus zero with two basepoints that is
nice and admissible with respect to its basepoints: the two great circles of the equator
two-sphere, with the basepoints `(3 / 5, 4 / 5, 0, 0)` and `(-3 / 5, -4 / 5, 0, 0)`. -/
theorem exists_isPointedHeegaardDiagram_isNiceDiagram_isAdmissibleDiagram_greatCircles :
    ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (w : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsPointedHeegaardDiagram 0 2 H₁ H₂ α β w ∧ IsNiceDiagram (H₁ ∩ H₂) α β (range w) ∧
        IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) := by
  obtain ⟨α, β, w, hα, hβ, hw0, hw1, h⟩ := exists_isPointedHeegaardDiagram_greatCircles
  have h0 : (w 0).1 3 = 0 ∧ 0 < (w 0).1 0 ∧ 0 < (w 0).1 1 := by
    rw [hw0]
    refine ⟨rfl, ?_, ?_⟩
    · change (0 : ℝ) < 3 / 5
      norm_num
    · change (0 : ℝ) < 4 / 5
      norm_num
  have h1 : (w 1).1 3 = 0 ∧ (w 1).1 0 < 0 ∧ (w 1).1 1 < 0 := by
    rw [hw1]
    refine ⟨rfl, ?_, ?_⟩
    · change (-3 / 5 : ℝ) < 0
      norm_num
    · change (-4 / 5 : ℝ) < 0
      norm_num
  exact ⟨_, _, α, β, w, h, isNiceDiagram_greatCircles hα hβ _,
    isAdmissibleDiagram_greatCircles hα hβ h0 h1 (mem_range_self 0) (mem_range_self 1)⟩

end Manifold3
