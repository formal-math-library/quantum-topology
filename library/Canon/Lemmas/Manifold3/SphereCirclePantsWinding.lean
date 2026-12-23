/-
Winding about a basepoint on the Heegaard torus of the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.Manifold3.HandleslideDegree
import Canon.Lemmas.Manifold3.SphereCircleAnnulus

/-!
# Winding about a basepoint on the Heegaard torus of `S² × S¹`

The Heegaard torus of the product of the 2-sphere and the circle carries the two basepoints
`annulusMap (41 / 20)` and `annulusMap 1`.  On the torus without these two points there is a
continuous map to the circle which winds once along the circle of radius `1 / 4` about the
second basepoint and does not wind along the equators over the lowest and the highest point of
the circle.  So the equator over the lowest point is not moved to the equator over the highest
point by a handleslide over that small circle, although the three circles bound a pair of pants
on the torus: the pair of pants contains the first basepoint.

## Main definitions and results

* `Manifold3.SphereCircle.windingFunction`: a complex function on the space whose only zeros on
  the torus are the two basepoints.
* `Manifold3.SphereCircle.windingDirection`: its direction, a map to the circle.
* `Manifold3.SphereCircle.continuousOn_windingDirection`: it is continuous on the torus without
  the two basepoints.
* `Manifold3.SphereCircle.not_isHandleslide_of_hole`: no handleslide takes the equator over the
  lowest point to the equator over the highest point past the circle of radius `1 / 4` about
  the second basepoint.
-/

open Set Metric Topology unitInterval

noncomputable section

namespace Manifold3

namespace SphereCircle

open Circle (direction degree)

/-- A complex function on the product of the 2-sphere and the circle: on the half of the
Heegaard torus that the annulus covers it is `(z - 1) * conj (z - 41 / 20)` in the coordinate
`z` of the annulus, and on the other half the positive number `-Re ψ` is added, where `ψ` is
the point of the circle. -/
def windingFunction (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : ℂ :=
  (annulusInv p - 1) * (starRingEnd ℂ) (annulusInv p - 41 / 20) +
    ((max (-(p.2 : ℂ).re) 0 : ℝ) : ℂ)

/-- The function is continuous. -/
theorem continuous_windingFunction : Continuous windingFunction :=
  ((continuous_annulusInv.sub continuous_const).mul
    (Complex.continuous_conj.comp (continuous_annulusInv.sub continuous_const))).add
    (Complex.continuous_ofReal.comp
      ((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)).neg.max
        continuous_const))

/-- On the annulus the function is `(z - 1) * conj (z - 41 / 20)`. -/
theorem windingFunction_annulusMap {z : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) :
    windingFunction (annulusMap z) = (z - 1) * (starRingEnd ℂ) (z - 41 / 20) := by
  rw [windingFunction, annulusInv_annulusMap h1 h3,
    max_eq_right (by linarith [re_annulusMap_snd_nonneg z]), Complex.ofReal_zero, add_zero]

/-- On the Heegaard torus the function vanishes at the two basepoints only. -/
theorem windingFunction_ne_zero {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hp : p ∈ lower ∩ upper) (h1 : p ≠ annulusMap 1) (h2 : p ≠ annulusMap (41 / 20)) :
    windingFunction p ≠ 0 := by
  intro h0
  have hsq : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe p.2
    rw [Complex.normSq_apply] at this
    linarith
  have hy := Complex.abs_im_le_norm (p.2 : ℂ)
  rw [Circle.norm_coe, abs_le] at hy
  rcases le_or_gt 0 (p.2 : ℂ).re with hx | hx
  · -- over the right half of the circle the point is a point of the annulus
    rw [windingFunction, max_eq_right (by linarith), Complex.ofReal_zero, add_zero,
      mul_eq_zero] at h0
    have hA := annulusMap_annulusInv hp hx
    rcases h0 with h0 | h0
    · rw [sub_eq_zero.1 h0] at hA
      exact h1 hA.symm
    · rw [map_eq_zero] at h0
      rw [sub_eq_zero.1 h0] at hA
      exact h2 hA.symm
  · -- over the left half the function is not zero
    rw [windingFunction, max_eq_left (by linarith)] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
    have hn := norm_annulusInv hp
    have hr := radius_mem_Icc hy.1 hy.2
    have hn2 : radius (p.2 : ℂ).im ^ 2 = (annulusInv p).re ^ 2 + (annulusInv p).im ^ 2 := by
      rw [← hn, Complex.sq_norm, Complex.normSq_apply]
      ring
    generalize (annulusInv p).re = s at hre him hn2
    generalize (annulusInv p).im = t at hre him hn2
    have ht : t = 0 := by linarith
    subst ht
    have hs1 : 1 < s := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith
    have hs2 : s < 41 / 20 := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith
    have hrs : radius (p.2 : ℂ).im = s := by nlinarith [hr.1]
    rw [radius] at hrs
    have hy0 : 0 < (p.2 : ℂ).im := by nlinarith
    have hy1 : (p.2 : ℂ).im < 3 / 5 := by nlinarith
    nlinarith [sq_nonneg (s - 61 / 40)]

/-- The direction of the function `windingFunction`, a map to the circle; at the zeros of the
function the value is `1`. -/
def windingDirection (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) : Circle :=
  if h : windingFunction p = 0 then 1 else direction (windingFunction p) h

/-- The map `windingDirection` is continuous on the Heegaard torus without the two
basepoints. -/
theorem continuousOn_windingDirection :
    ContinuousOn windingDirection
      ((lower ∩ upper) \ range ![annulusMap (41 / 20), annulusMap 1]) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hne : ∀ p : ((lower ∩ upper) \ range ![annulusMap (41 / 20), annulusMap 1] : Set _),
      windingFunction (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ≠ 0 := fun p =>
    windingFunction_ne_zero p.2.1 (fun h => p.2.2 ⟨1, h.symm⟩) fun h => p.2.2 ⟨0, h.symm⟩
  refine (Circle.continuous_direction
    (continuous_windingFunction.comp continuous_subtype_val) hne).congr fun p => ?_
  rw [domRestrict_apply, windingDirection, dif_neg (hne p)]
  rfl

/-- On the annulus the map `windingDirection` is the direction of
`(z - 1) * conj (z - 41 / 20)`. -/
theorem windingDirection_annulusMap {z w : ℂ} (h1 : 1 / 4 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) (hw : w ≠ 0)
    (h : (z - 1) * (starRingEnd ℂ) (z - 41 / 20) = w) :
    windingDirection (annulusMap z) = direction w hw := by
  have h' := (windingFunction_annulusMap h1 h3).trans h
  rw [windingDirection, dif_neg (h' ▸ hw)]
  exact Circle.direction_congr _ hw h'

/-- Along a circle about `0` in the annulus that does not separate the two basepoints the map
`windingDirection` does not wind. -/
theorem exists_degree_windingDirection_circle {r : ℝ} (h1 : 1 / 4 ≤ r) (h3 : r ≤ 3)
    (hr : 0 < (r - 1) * (r - 41 / 20)) :
    ∃ a : C(Circle, Circle),
      (∀ u, a u = windingDirection (annulusMap ((r : ℂ) * (u : ℂ)))) ∧ degree a = 0 := by
  have hr0 : 0 < r := by linarith
  have hn : ∀ u : Circle, ‖(r : ℂ) * (u : ℂ)‖ = r := fun u => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr0.le]
  let g : Circle → ℂ := fun u =>
    ((r : ℂ) * (u : ℂ) - 1) * (starRingEnd ℂ) ((r : ℂ) * (u : ℂ) - 41 / 20)
  have hg : Continuous g :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).mul
      (Complex.continuous_conj.comp
        ((continuous_const.mul continuous_subtype_val).sub continuous_const))
  have hre : ∀ u, 0 < (g u).re := fun u => by
    have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply] at this
      linarith
    have hle := (abs_le.1 ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))).2
    have e : (g u).re = r ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) + 41 / 20 -
        61 / 20 * (r * (u : ℂ).re) := by
      simp only [g, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [e, hsq]
    nlinarith [mul_nonneg hr0.le (sub_nonneg.2 hle)]
  have h0 : ∀ u, g u ≠ 0 := fun u h => by
    have := hre u
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this
  refine ⟨⟨fun u => direction (g u) (h0 u), Circle.continuous_direction hg h0⟩, fun u => ?_,
    Circle.degree_direction_eq_zero_of_re_pos hg h0 hre⟩
  exact (windingDirection_annulusMap (by rw [hn]; exact h1) (by rw [hn]; exact h3) (h0 u)
    rfl).symm

/-- Along the equator over the lowest point of the circle the map `windingDirection` does not
wind. -/
theorem exists_degree_windingDirection_lowest :
    ∃ a : C(Circle, Circle),
      (∀ u, a u = windingDirection (equator (Circle.exp (-(Real.pi / 2))) u)) ∧
        degree a = 0 := by
  obtain ⟨a, ha, hd⟩ := exists_degree_windingDirection_circle (r := 1 / 4) le_rfl (by norm_num)
    (by norm_num)
  exact ⟨a, fun u => by rw [ha, annulusMap_quarter], hd⟩

/-- Along the equator over the highest point of the circle the map `windingDirection` does not
wind. -/
theorem exists_degree_windingDirection_highest :
    ∃ a : C(Circle, Circle),
      (∀ u, a u = windingDirection (equator (Circle.exp (Real.pi / 2)) u)) ∧ degree a = 0 := by
  obtain ⟨a, ha, hd⟩ := exists_degree_windingDirection_circle (r := 3) (by norm_num) le_rfl
    (by norm_num)
  exact ⟨a, fun u => by rw [ha, annulusMap_three], hd⟩

/-- Multiplication by a point of the circle has degree `1`. -/
theorem degree_const_mul (c : Circle) :
    degree ⟨fun u => c * u, continuous_const.mul continuous_id⟩ = 1 := by
  have h := Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle c) (ContinuousMap.id Circle)
    1 1
  rw [Circle.degree_const, Circle.degree_id] at h
  refine (congrArg degree (ContinuousMap.ext fun u => ?_)).trans (h.trans (by norm_num))
  simp

/-- Along the circle of radius `1 / 4` about the basepoint `annulusMap 1` the map
`windingDirection` winds once. -/
theorem exists_degree_windingDirection_hole :
    ∃ a : C(Circle, Circle),
      (∀ u, a u = windingDirection (annulusMap (1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ)))) ∧
        degree a = 1 := by
  let G : I × Circle → ℂ := fun p =>
    (((1 - (p.1 : ℝ)) * (1 / 16) : ℝ) : ℂ) - ((21 / 80 : ℝ) : ℂ) * (p.2 : ℂ)
  have hG : Continuous G := by fun_prop
  have h0 : ∀ p, G p ≠ 0 := fun p h => by
    have h1 : ‖((21 / 80 : ℝ) : ℂ) * (p.2 : ℂ)‖ = 21 / 80 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have h2 : ‖(((1 - (p.1 : ℝ)) * (1 / 16) : ℝ) : ℂ)‖ ≤ 1 / 16 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [p.1.2.2])]
      nlinarith [p.1.2.1]
    rw [← sub_eq_zero.1 h] at h1
    linarith
  have hc : Continuous fun u : Circle => direction (G (0, u)) (h0 _) :=
    Circle.continuous_direction (G := fun u : Circle => G (0, u)) (hG.comp (by fun_prop)) _
  refine ⟨⟨_, hc⟩, fun u => ?_, ?_⟩
  · have hu : (u : ℂ) * (starRingEnd ℂ) (u : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have hn : ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have hn1 : ‖(1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ ≤ 1 + 1 / 4 :=
      (norm_add_le _ _).trans (by rw [hn, norm_one])
    have hn2 : 1 - 1 / 4 ≤ ‖(1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(((1 / 4 : ℝ) : ℂ) * (u : ℂ)))
      rw [norm_neg, hn, norm_one, sub_neg_eq_add] at this
      exact this
    refine (windingDirection_annulusMap (by linarith) (by linarith) (h0 (0, u)) ?_).symm
    simp only [G, map_sub, map_add, map_mul, map_one, Complex.conj_ofReal, map_div₀, map_ofNat]
    push_cast
    linear_combination (1 / 16 : ℂ) * hu
  · have e1 : (⟨fun u => direction (G (1, u)) (h0 _),
        Circle.continuous_direction (G := fun u : Circle => G (1, u)) (hG.comp (by fun_prop)) _⟩ :
        C(Circle, Circle)) =
        ⟨fun u => Circle.exp Real.pi * u, continuous_const.mul continuous_id⟩ :=
      ContinuousMap.ext fun u =>
        Circle.direction_eq_of_eq_mul (h0 (1, u)) (by norm_num : (0 : ℝ) < 21 / 80) (by
          simp [G, Circle.coe_exp])
    exact (Circle.degree_direction_eq_of_homotopy hG h0).trans
      ((congrArg degree e1).trans (degree_const_mul _))

/-- **A pair of pants through a basepoint gives no handleslide.**  On the Heegaard torus of the
product of the 2-sphere and the circle, with the two basepoints `annulusMap (41 / 20)` and
`annulusMap 1`, let `c` be the circle of radius `1 / 4` about the second basepoint.  The diagram
with the lower circles `c` and the equator over the highest point of the circle is not obtained
by a handleslide from the diagram with the lower circles `c` and the equator over the lowest
point, whatever the upper circles are. -/
theorem not_isHandleslide_of_hole
    {c : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hc : ∀ u, c u = annulusMap (1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ)))
    (β : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    ¬ IsHandleslide 1 2 lower upper ![annulusMap (41 / 20), annulusMap 1]
      (![equator (Circle.exp (-(Real.pi / 2))), c], β)
      (![equator (Circle.exp (Real.pi / 2)), c], β) := by
  have hne : Circle.exp (-(Real.pi / 2)) ≠ Circle.exp (Real.pi / 2) :=
    exp_ne_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hrange : range (equator (Circle.exp (Real.pi / 2))) ≠
      range (equator (Circle.exp (-(Real.pi / 2)))) := fun h => by
    have hd := disjoint_range_equator hne
    rw [← h, disjoint_self] at hd
    exact (range_nonempty _).ne_empty hd
  rintro ⟨hd, hd', h | h⟩
  · obtain ⟨i, j, hij, hl, hdeg⟩ := h.2.exists_units_degree hd.lower_isEmbedding
      hd'.lower_isEmbedding continuousOn_windingDirection
    have hj : j = 0 := by
      by_contra hj
      exact hrange (hl 0 (Ne.symm hj))
    subst hj
    have hi : i = 1 := by
      fin_cases i
      · exact absurd rfl hij
      · rfl
    subst hi
    obtain ⟨a₁, h₁, d₁⟩ := exists_degree_windingDirection_hole
    obtain ⟨a₂, h₂, d₂⟩ := exists_degree_windingDirection_lowest
    obtain ⟨a₃, h₃, d₃⟩ := exists_degree_windingDirection_highest
    obtain ⟨ε₁, ε₂, ε₃, hε⟩ := hdeg a₁ a₂ a₃ (fun u => (h₁ u).trans (by rw [← hc]; rfl)) h₂ h₃
    rw [d₁, d₂, d₃, mul_one, mul_zero, mul_zero, add_zero, add_zero] at hε
    exact ε₁.ne_zero hε
  · exact hrange (h.1 0)

end SphereCircle

end Manifold3
