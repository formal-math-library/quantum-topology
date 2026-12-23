import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.GluedTube
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Squeeze
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# The exterior of a capped knot squeezed to one side

Where `x₀ ≥ -δ` the exterior of a tube that is standard over the cap is a cylinder. The squeeze
takes the whole exterior onto its part in `x₀ ≤ 0`, fixes the boundary torus over `Re z ≤ 0` and
flattens the rest of it to the plane.

## Main results

* `squeeze_standard_of_re_nonneg`
* `eq_of_squeeze_zero`
-/

noncomputable section

open Set Filter Topology Real

namespace Canon

open CapSqueeze

/-- The radius of the cylinder outside the standard closed tube of radius `η / √2`. -/
def cylinderRadius (η : ℝ) : ℝ := 1 / √(1 + η ^ 2 / 2)

lemma cylinderRadius_pos (η : ℝ) : 0 < cylinderRadius η := by
  unfold cylinderRadius; positivity

lemma cylinderRadius_lt_one {η : ℝ} (hη : 0 < η) : cylinderRadius η < 1 := by
  rw [cylinderRadius, div_lt_one (by positivity), lt_sqrt zero_le_one]
  nlinarith

lemma sq_cylinderRadius (η : ℝ) : cylinderRadius η ^ 2 = 1 / (1 + η ^ 2 / 2) := by
  rw [cylinderRadius, div_pow, sq_sqrt (by positivity), one_pow]

lemma axisRadiusSq_standard_discShrink (η : ℝ) (z : Circle) (w : ℂ) :
    axisRadiusSq (standardTubeMap (z, discShrink η w)) =
      1 / (1 + η ^ 2 / (1 + Complex.normSq w) * Complex.normSq w) := by
  rw [axisRadiusSq_standardTubeMap, normSq_discShrink]

/-- The shrunk plane fills the open disc of radius `η`. -/
lemma exists_discShrink_eq {η : ℝ} (hη : 0 < η) {b : ℂ} (hb : Complex.normSq b < η ^ 2) :
    ∃ w, discShrink η w = b ∧
      Complex.normSq w = Complex.normSq b / (η ^ 2 - Complex.normSq b) := by
  have hd : 0 < η ^ 2 - Complex.normSq b := by linarith
  refine ⟨((1 / √(η ^ 2 - Complex.normSq b) : ℝ) : ℂ) * b, ?_, ?_⟩
  · have hn : Complex.normSq (((1 / √(η ^ 2 - Complex.normSq b) : ℝ) : ℂ) * b) =
        Complex.normSq b / (η ^ 2 - Complex.normSq b) := by
      rw [map_mul, Complex.normSq_ofReal, ← sq, div_pow, one_pow, sq_sqrt hd.le, one_div,
        inv_mul_eq_div]
    rw [discShrink, hn, ← mul_assoc, ← Complex.ofReal_mul,
      show 1 + Complex.normSq b / (η ^ 2 - Complex.normSq b) = η ^ 2 / (η ^ 2 - Complex.normSq b) by
        field_simp; ring, sqrt_div (sq_nonneg η), sqrt_sq hη.le]
    have hs := (sqrt_pos.2 hd).ne'
    rw [show η / (η / √(η ^ 2 - Complex.normSq b)) * (1 / √(η ^ 2 - Complex.normSq b)) = 1 by
      field_simp, Complex.ofReal_one, one_mul]
  · rw [map_mul, Complex.normSq_ofReal, ← sq, div_pow, one_pow, sq_sqrt hd.le, one_div,
      inv_mul_eq_div]

/-- A tube map that is standard over the cap `-1/4 ≤ Re z` and in `x₀ ≤ -c` elsewhere. -/
structure IsCappedTubeMap (η c : ℝ) (f : Circle × ℂ → SphereThree) : Prop where
  eq_standard : ∀ (z : Circle) w, -(1 / 4) ≤ (z : ℂ).re →
    f (z, w) = standardTubeMap (z, discShrink η w)
  le_neg : ∀ (z : Circle) w, (z : ℂ).re < -(1 / 4) → (f (z, w)).1 0 ≤ -c

namespace IsCappedTubeMap

variable {η c δ : ℝ} {f : Circle × ℂ → SphereThree} (h : IsCappedTubeMap η c f)
include h

/-- The sign of `x₀` on the tube is that of `Re z`. -/
lemma sign (hc : 0 < c) (z : Circle) (w : ℂ) :
    ((z : ℂ).re < 0 → (f (z, w)).1 0 < 0) ∧ (0 < (z : ℂ).re → 0 < (f (z, w)).1 0) ∧
      ((z : ℂ).re = 0 → (f (z, w)).1 0 = 0) := by
  rcases lt_or_ge (z : ℂ).re (-(1 / 4)) with hz | hz
  · exact ⟨fun _ => by linarith [h.le_neg z w hz], fun h' => by linarith, fun h' => by linarith⟩
  · rw [h.eq_standard z w hz]
    have hs := sqrt_pos.2 (one_add_normSq_pos (discShrink η w))
    simp only [standardTubeMap, SphereThree.mk', PiLp.toLp_apply, Matrix.cons_val_zero]
    exact ⟨fun h' => div_neg_of_neg_of_pos h' hs, fun h' => div_pos h' hs,
      fun h' => by rw [h', zero_div]⟩

/-- The part `-δ ≤ x₀` of the exterior is the part of the cylinder. -/
lemma mem_exterior_iff (hη : 0 < η) (hη1 : η ≤ 1) (hδ : δ < c) (hδ' : δ ≤ 1 / 8)
    {q : SphereThree} (hq : -δ ≤ q.1 0) :
    (∀ (z : Circle) w, ‖w‖ < 1 → f (z, w) ≠ q) ↔
      q.1 0 ^ 2 + q.1 1 ^ 2 ≤ cylinderRadius η ^ 2 := by
  constructor
  · intro hout
    by_contra hlt
    push Not at hlt
    have hA : 0 < axisRadiusSq q := lt_of_le_of_lt (sq_nonneg _) hlt
    obtain ⟨⟨z, b⟩, hzb⟩ : q ∈ range standardTubeMap := by rw [range_standardTubeMap]; exact hA
    have hb : Complex.normSq b < η ^ 2 / 2 := by
      have h1 := axisRadiusSq_standardTubeMap (z, b)
      rw [hzb] at h1
      have h2 : cylinderRadius η ^ 2 < axisRadiusSq q := hlt
      rw [sq_cylinderRadius, h1, one_div_lt_one_div (by positivity) (one_add_normSq_pos _)] at h2
      linarith
    obtain ⟨w, hw, hwn⟩ := exists_discShrink_eq hη (b := b) (by nlinarith)
    have hw1 : ‖w‖ < 1 := by
      have : Complex.normSq w < 1 := by
        rw [hwn, div_lt_one (by nlinarith)]
        linarith
      rw [Complex.normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg _)] at this
      exact this
    have hz : -(1 / 4) ≤ (z : ℂ).re := by
      by_contra hz
      push Not at hz
      have h0 : q.1 0 = (z : ℂ).re / √(1 + Complex.normSq b) := by
        rw [← hzb]; simp [standardTubeMap, SphereThree.mk']
      have hs : √(1 + Complex.normSq b) < 2 := by
        rw [sqrt_lt' two_pos]; nlinarith
      rw [h0, le_div_iff₀ (sqrt_pos.2 (one_add_normSq_pos b))] at hq
      nlinarith [sqrt_pos.2 (one_add_normSq_pos b)]
    exact hout z w hw1 (by rw [h.eq_standard z w hz, hw, hzb])
  · intro hle z w hw e
    rcases lt_or_ge (z : ℂ).re (-(1 / 4)) with hz | hz
    · have := h.le_neg z w hz
      rw [e] at this
      linarith
    · have hN : Complex.normSq w < 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
      have h1 := axisRadiusSq_standard_discShrink η z w
      rw [← h.eq_standard z w hz, e] at h1
      have h2 : axisRadiusSq q ≤ cylinderRadius η ^ 2 := hle
      rw [h1, sq_cylinderRadius, one_div_le_one_div (by
        have := one_add_normSq_pos w; have := Complex.normSq_nonneg w; positivity)
        (by positivity)] at h2
      have h3 : η ^ 2 / (1 + Complex.normSq w) * Complex.normSq w < η ^ 2 / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (one_add_normSq_pos w) two_pos]
        nlinarith [mul_pos (pow_pos hη 2) (sub_pos.2 hN)]
      linarith

end IsCappedTubeMap

/-- The point over height `y` and angle `w` in which the squeeze flattens the boundary torus. -/
def wallPoint (η y : ℝ) (w : Circle) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, cylinderRadius η * y, √(1 - (cylinderRadius η * y) ^ 2) * (w : ℂ).re,
    √(1 - (cylinderRadius η * y) ^ 2) * (w : ℂ).im]

lemma wallPoint_injective {η y y' : ℝ} {w w' : Circle} (hη : 0 < η) (hy : y ^ 2 ≤ 1)
    (h : wallPoint η y w = wallPoint η y' w') : y = y' ∧ w = w' := by
  have h1 : cylinderRadius η * y = cylinderRadius η * y' := by
    simpa [wallPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) h
  have e := mul_left_cancel₀ (cylinderRadius_pos η).ne' h1
  subst e
  have hpos : 0 < √(1 - (cylinderRadius η * y) ^ 2) := sqrt_pos.2 (by
    rw [mul_pow]; nlinarith [cylinderRadius_pos η, cylinderRadius_lt_one hη, sq_nonneg y])
  refine ⟨rfl, Subtype.ext (Complex.ext ?_ ?_)⟩
  · exact mul_left_cancel₀ hpos.ne'
      (by simpa [wallPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h)
  · exact mul_left_cancel₀ hpos.ne'
      (by simpa [wallPoint] using congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h)

lemma standard_discShrink_val (η : ℝ) (z w : Circle) :
    (standardTubeMap (z, discShrink η (w : ℂ))).1 =
      !₂[cylinderRadius η * (z : ℂ).re, cylinderRadius η * (z : ℂ).im,
        cylinderRadius η * (η / √2) * (w : ℂ).re, cylinderRadius η * (η / √2) * (w : ℂ).im] := by
  have hw : Complex.normSq (w : ℂ) = 1 := Circle.normSq_coe w
  have hn : Complex.normSq (discShrink η (w : ℂ)) = η ^ 2 / 2 := by
    rw [normSq_discShrink, hw]; norm_num
  have hd : discShrink η (w : ℂ) = ((η / √2 : ℝ) : ℂ) * w := by
    rw [discShrink, hw, one_add_one_eq_two]
  have hs : √(1 + Complex.normSq (discShrink η (w : ℂ))) = 1 / cylinderRadius η := by
    rw [hn, cylinderRadius, one_div_one_div]
  ext i
  simp only [standardTubeMap, SphereThree.mk', hs]
  rw [hd]
  fin_cases i <;> simp <;> ring

lemma squeeze_standard_of_re_nonneg {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {z : Circle} (hz : 0 ≤ (z : ℂ).re) (w : Circle) :
    (squeeze δ (cylinderRadius η) (standardTubeMap (z, discShrink η (w : ℂ)))).1 =
      wallPoint η (z : ℂ).im w := by
  have hr := cylinderRadius_pos η
  have hv := standard_discShrink_val η z w
  set q := standardTubeMap (z, discShrink η (w : ℂ))
  have h0 : q.1 0 = cylinderRadius η * (z : ℂ).re := by rw [hv]; simp
  have h1 : q.1 1 = cylinderRadius η * (z : ℂ).im := by rw [hv]; simp
  have hq : q.1 0 ^ 2 + q.1 1 ^ 2 = cylinderRadius η ^ 2 := by
    rw [h0, h1]
    linear_combination cylinderRadius η ^ 2 * sq_re_add_sq_im z
  rw [squeeze_val_of_nonneg hδ hδ1 hr.le (cylinderRadius_lt_one hη) hq (h0 ▸ mul_nonneg hr.le hz)]
  set κ := cylinderRadius η * (η / √2)
  have hκ : 0 < κ := mul_pos hr (div_pos hη (sqrt_pos.2 two_pos))
  have h23 : q.1 2 ^ 2 + q.1 3 ^ 2 = κ ^ 2 := by
    rw [hv]
    simp only [Matrix.cons_val]
    linear_combination κ ^ 2 * sq_re_add_sq_im w
  rw [rescaleVector, h23, h1, sqrt_div' _ (sq_nonneg κ), sqrt_sq hκ.le, hv]
  have hk := hκ.ne'
  ext i
  fin_cases i <;> simp [wallPoint] <;> field_simp

/-- The squeeze sends a point to `x₀ = 0` only from the cylinder wall in `x₀ ≥ 0`. -/
lemma eq_of_squeeze_zero {δ r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : 0 ≤ r) (hr1 : r < 1)
    {q : SphereThree} (hq : q.1 0 < -δ ∨ q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2)
    (h : (squeeze δ r q).1 0 = 0) : 0 ≤ q.1 0 ∧ q.1 0 ^ 2 + q.1 1 ^ 2 = r ^ 2 := by
  rcases le_or_gt (q.1 0) (-δ) with h' | h'
  · rw [squeeze_of_le h'] at h; linarith
  have hq' := hq.resolve_left h'.not_gt
  have e : squeezeAbscissa δ r (q.1 0) (q.1 1) = 0 := by
    rwa [(squeeze_val hδ hδ1 hr hr1 hq' h'.le).1] at h
  have hs := abs_le.1 (abs_le_chordHalf hq')
  rw [squeezeAbscissa] at e
  have ha : 0 ≤ q.1 0 := e ▸ min_le_left _ _
  have hA : q.1 0 = chordHalf r (q.1 1) := by
    refine le_antisymm hs.2 ?_
    have := e ▸ min_le_right (q.1 0) (δ / (1 + δ) * (q.1 0 - chordHalf r (q.1 1)))
    nlinarith [div_pos hδ (by linarith : (0 : ℝ) < 1 + δ)]
  refine ⟨ha, ?_⟩
  rw [hA, sq_chordHalf (by nlinarith)]
  ring

end Canon
