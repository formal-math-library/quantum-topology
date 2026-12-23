import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Published3.Surface.OneHoledTorus

/-!
# Two models of the one-holed torus

A proof of the library removes from the torus `S¹ × S¹` the open square of the pairs `(u, v)` with
`Re u < 0` and `Re v < 0`; the official one-holed torus removes the open square of the pairs at
distance less than one from `(1, 1)`. A homeomorphism of the circle carries the one open arc onto
the other, and its square is a homeomorphism of the torus that carries the one surface onto the
other.

## Main definitions

* `Published3.Links.HoledTorus.circleHomeomorph`: the homeomorphism of the circle.
* `Published3.Links.HoledTorus.surfaceHomeomorph`: the homeomorphism of the surfaces.

## Main results

* `Published3.Links.HoledTorus.mem_oneHoledTorus_iff`: the homeomorphism of the torus carries one
  surface onto the other.
-/

noncomputable section

namespace Published3.Links.HoledTorus

/-- The square of the imaginary part of a point of the circle. -/
theorem im_sq (z : Circle) : (z : ℂ).im ^ 2 = 1 - (z : ℂ).re ^ 2 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

/-- The denominators of the Möbius transformations are positive. -/
theorem denom_pos {ε : ℝ} (hε : ε ^ 2 = 1) (z : Circle) : 0 < 2 + ε * (z : ℂ).re := by
  nlinarith [im_sq z, sq_nonneg (z : ℂ).im, sq_nonneg (ε + (z : ℂ).re)]

/-- The Möbius transformation of the circle with fixed points `1` and `-1` that moves `i` to a point
with real part `ε / 2`, for a sign `ε`. -/
def moebius {ε : ℝ} (hε : ε ^ 2 = 1) (z : Circle) : Circle :=
  ⟨⟨(2 * (z : ℂ).re + ε) / (2 + ε * (z : ℂ).re), √3 * (z : ℂ).im / (2 + ε * (z : ℂ).re)⟩,
    mem_sphere_zero_iff_norm.2 <| by
      have h := (denom_pos hε z).ne'
      have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk,
        div_mul_div_comm, div_mul_div_comm, ← add_div, one_pow, div_eq_one_iff_eq (mul_ne_zero h h)]
      linear_combination (1 - (z : ℂ).re ^ 2) * hε + (z : ℂ).im ^ 2 * h3 + 3 * im_sq z⟩

/-- The real part of the transform. -/
theorem re_moebius {ε : ℝ} (hε : ε ^ 2 = 1) (z : Circle) :
    (moebius hε z : ℂ).re = (2 * (z : ℂ).re + ε) / (2 + ε * (z : ℂ).re) :=
  rfl

/-- The imaginary part of the transform. -/
theorem im_moebius {ε : ℝ} (hε : ε ^ 2 = 1) (z : Circle) :
    (moebius hε z : ℂ).im = √3 * (z : ℂ).im / (2 + ε * (z : ℂ).re) :=
  rfl

/-- The transformations for the two signs are inverse to each other. -/
theorem moebius_moebius {ε δ : ℝ} (hε : ε ^ 2 = 1) (hδ : δ ^ 2 = 1) (h : δ = -ε) (z : Circle) :
    moebius hδ (moebius hε z) = z := by
  subst h
  have h1 := (denom_pos hε z).ne'
  have h2 : 2 + -ε * (moebius hε z : ℂ).re = 3 / (2 + ε * (z : ℂ).re) := by
    rw [re_moebius]
    field_simp
    linear_combination -hε
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [re_moebius, h2, re_moebius, div_eq_iff (div_ne_zero three_ne_zero h1), ← mul_div_assoc,
      ← mul_div_assoc, ← sub_eq_add_neg, div_sub' h1, div_left_inj' h1]
    linear_combination -(z : ℂ).re * hε
  · rw [im_moebius, h2, im_moebius, ← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    field_simp

/-- The transformations are continuous. -/
theorem continuous_moebius {ε : ℝ} (hε : ε ^ 2 = 1) : Continuous (moebius hε) := by
  have h : ∀ z : Circle, 2 + ε * (z : ℂ).re ≠ 0 := fun z => (denom_pos hε z).ne'
  refine Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : Circle => ((2 * (z : ℂ).re + ε) / (2 + ε * (z : ℂ).re),
      √3 * (z : ℂ).im / (2 + ε * (z : ℂ).re))) ?_) _
  fun_prop (disch := exact h _)

/-- The homeomorphism of the circle that carries the points with negative real part to the points at
distance less than one from `1`. -/
def circleHomeomorph : Circle ≃ₜ Circle :=
  (Homeomorph.neg Circle).trans
    { toFun := moebius (one_pow 2)
      invFun := moebius (ε := -1) (by norm_num)
      left_inv := moebius_moebius _ _ rfl
      right_inv := moebius_moebius _ _ (by norm_num)
      continuous_toFun := continuous_moebius _
      continuous_invFun := continuous_moebius _ }

/-- The arc of the points with negative real part goes to the arc about `1`. -/
theorem dist_circleHomeomorph_lt_iff (u : Circle) :
    dist (circleHomeomorph u) 1 < 1 ↔ (u : ℂ).re < 0 := by
  have h1 : dist (circleHomeomorph u) 1 = ‖(circleHomeomorph u : ℂ) - 1‖ :=
    Complex.dist_eq (circleHomeomorph u) 1
  have h2 : (circleHomeomorph u : ℂ).re = (2 * -(u : ℂ).re + 1) / (2 + 1 * -(u : ℂ).re) := rfl
  have h3 : 0 < 2 + 1 * -(u : ℂ).re := denom_pos (one_pow 2) (-u)
  have h4 : ‖(circleHomeomorph u : ℂ) - 1‖ ^ 2 = 2 - 2 * (circleHomeomorph u : ℂ).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    linear_combination im_sq (circleHomeomorph u)
  rw [h1, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, h4, h2, one_pow, sub_lt_comm, ← mul_div_assoc,
    lt_div_iff₀ h3]
  constructor <;> intro h <;> linarith

/-- **The one-holed torus.** The square of the homeomorphism of the circle carries the surface of
the proof onto the official one-holed torus. -/
theorem mem_oneHoledTorus_iff (q : Circle × Circle) :
    circleHomeomorph.prodCongr circleHomeomorph q ∈ oneHoledTorus ↔
      0 ≤ (q.1 : ℂ).re ∨ 0 ≤ (q.2 : ℂ).re := by
  rw [oneHoledTorus, Set.mem_compl_iff, Metric.mem_ball, Prod.dist_eq, max_lt_iff, not_and_or]
  exact or_congr ((dist_circleHomeomorph_lt_iff q.1).not.trans not_lt)
    ((dist_circleHomeomorph_lt_iff q.2).not.trans not_lt)

/-- The homeomorphism of the surface of the proof with the official one-holed torus. -/
def surfaceHomeomorph : Manifold3.HoledTorus.Surface ≃ₜ oneHoledTorus :=
  (circleHomeomorph.prodCongr circleHomeomorph).subtype fun q => (mem_oneHoledTorus_iff q).symm

end Published3.Links.HoledTorus
