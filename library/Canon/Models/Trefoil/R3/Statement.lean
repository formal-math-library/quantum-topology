import Canon.Models.Trefoil.R3.Raw
import Canon.Models.Trefoil.S3.Curve

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3

open Set
open scoped NNReal

/-- The squared norm of a point of `ℝ³` is the sum of the squares of its coordinates. -/
theorem norm_sq_three (x : ℝ³) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The squared norm of a point of `ℝ⁴` is the sum of the squares of its coordinates. -/
theorem norm_sq_four (y : EuclideanSpace ℝ (Fin 4)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The point given by inverse stereographic projection lies on the unit sphere. -/
theorem sig_mem (x : ℝ³) :
    (‖x‖ ^ 2 + 1)⁻¹ • !₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] ∈ 𝕊³ := by
  rw [mem_sphere_zero_iff_norm]
  have hpos : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have hv : ‖(!₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] : EuclideanSpace ℝ (Fin 4))‖
      = ‖x‖ ^ 2 + 1 := by
    have h2 : ‖(!₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1] : EuclideanSpace ℝ (Fin 4))‖ ^ 2
        = (‖x‖ ^ 2 + 1) ^ 2 := by
      rw [norm_sq_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (-4 : ℝ) * norm_sq_three x
    exact (pow_left_inj₀ (norm_nonneg _) hpos.le two_ne_zero).1 h2
  rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']

/-- Inverse stereographic projection `ℝ³ → S³` from the pole `(0, 0, 0, 1)`:
`x ↦ (2x, ‖x‖² − 1) / (‖x‖² + 1)`. -/
def sig (x : ℝ³) : 𝕊³ :=
  ⟨(‖x‖ ^ 2 + 1)⁻¹ • !₂[2 * x 0, 2 * x 1, 2 * x 2, ‖x‖ ^ 2 - 1], sig_mem x⟩

/-- Inverse stereographic projection is continuous. -/
theorem continuous_sig : Continuous sig := by
  refine continuous_induced_rng.2 ?_
  have hc : Continuous fun x : ℝ³ => (‖x‖ ^ 2 + 1)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => by positivity
  exact hc.smul (by fun_prop)

/-- (A1) Every parametrized knot is bi-Lipschitz onto its image: some `c > 0` bounds the
distance of images below by `c` times the distance on the circle. -/
def owed_biLipschitz : Prop :=
  ∀ f : Circle → ℝ³, IsRawKnot f → ∃ c > 0, ∀ z w : Circle, c * dist z w ≤ dist (f z) (f w)

/-- (A2) Along a smooth family of maps, the difference of a nearby map and a fixed one has,
uniformly, a small Lipschitz constant on the circle. -/
def owed_uniformC1 : Prop :=
  ∀ (I : Set ℝ) (F : ℝ → Circle → ℝ³), IsRawFamily I F →
    ∀ u₀ ∈ I, ∀ δ > 0, ∃ η > 0, ∀ u ∈ I, |u - u₀| < η → ∀ z w : Circle,
      dist (F u z - F u₀ z) (F u w - F u₀ w) ≤ δ * dist z w

/-- (A3) A map on a set of `ℝ³` with Lipschitz constant below `1/√3` is the displacement of a
homeomorphism of `ℝ³` on that set. -/
def owed_extension : Prop :=
  ∀ (K : Set ℝ³) (h : ℝ³ → ℝ³) (c : ℝ≥0), (c : ℝ) * √3 < 1 → LipschitzOnWith c h K →
    ∃ ψ : ℝ³ ≃ₜ ℝ³, ∀ x ∈ K, ψ x = x + h x

/-- (A) Isotopic knots are carried to one another by a homeomorphism of `ℝ³`. -/
def owed_ambient : Prop :=
  ∀ f g : Circle → ℝ³, RawIsotopic f g → ∃ ψ : ℝ³ ≃ₜ ℝ³, ∀ z, ψ (f z) = g z

/-- The ambient step follows from the bi-Lipschitz bound, the uniform closeness along an isotopy
and the extension of small Lipschitz maps. -/
def owed_ambient_of_pieces : Prop :=
  owed_biLipschitz → owed_uniformC1 → owed_extension → owed_ambient

/-- (O) A homeomorphism of `ℝ³` extends, through inverse stereographic projection, to one of
`S³`. -/
def owed_extend_sphere : Prop :=
  ∀ ψ : ℝ³ ≃ₜ ℝ³, ∃ Ψ : 𝕊³ ≃ₜ 𝕊³, ∀ x, Ψ (sig x) = sig (ψ x)

/-- (C1) Inverse stereographic projection carries the plane circle to the great circle. -/
def owed_sig_circle : Prop :=
  ∀ z, sig (circleR3 z) = TrefoilKnotTube.greatCircle z

/-- (C2) Some homeomorphism of `S³` carries the image in `S³` of the smooth trefoil onto the
`(2, 3)`-curve of the Clifford torus. -/
def owed_sig_trefoil : Prop :=
  ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range (fun z => sig (trefoilR3 z)) = range TrefoilKnotTube.trefoil

/-- If a homeomorphism of `S³` carries the image of `f` onto that of `g`, one carries the image
of `g` onto that of `f`. -/
theorem coarseEquivalent_symm {f g : Circle → 𝕊³} (h : ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range f = range g) :
    ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range g = range f := by
  obtain ⟨h, hh⟩ := h
  exact ⟨h.symm, by rw [← hh, image_image]; simp⟩

/-- Homeomorphisms of `S³` carrying the image of `f` onto that of `g`, and that of `g` onto that
of `k`, compose to one carrying the image of `f` onto that of `k`. -/
theorem coarseEquivalent_trans {f g k : Circle → 𝕊³}
    (h₁ : ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range f = range g)
    (h₂ : ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range g = range k) :
    ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range f = range k := by
  obtain ⟨h₁, hh₁⟩ := h₁
  obtain ⟨h₂, hh₂⟩ := h₂
  exact ⟨h₁.trans h₂, by rw [← hh₂, ← hh₁, image_image]; rfl⟩

/-- The bridge: from the named pieces and the theorem on the trefoil of `S³`, the smooth trefoil
of `ℝ³` is not isotopic to the plane circle. -/
theorem trefoilNotUnknot_of_pieces : owed_ambient → owed_extend_sphere → owed_sig_circle →
    owed_sig_trefoil →
    (¬ ∃ h : 𝕊³ ≃ₜ 𝕊³,
      h '' range TrefoilKnotTube.trefoil = range TrefoilKnotTube.greatCircle) →
    ¬ RawIsotopic trefoilR3 circleR3 := by
  intro hA hO hC1 hC2 hS hU
  obtain ⟨ψ, hψ⟩ := hA _ _ hU
  obtain ⟨Ψ, hΨ⟩ := hO ψ
  have hE : ∃ h : 𝕊³ ≃ₜ 𝕊³, h '' range (fun z => sig (trefoilR3 z))
      = range TrefoilKnotTube.greatCircle := by
    refine ⟨Ψ, ?_⟩
    rw [← range_comp]
    congr 1
    funext z
    simp only [Function.comp_apply, hΨ, hψ]
    exact hC1 z
  exact hS (coarseEquivalent_trans (coarseEquivalent_symm hC2) hE)

/-- The modulus `2 − √3` of the Möbius ratio on the torus of the trefoil. -/
def m0 : ℝ := 2 - √3

/-- The square of `√3` is `3`. -/
theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- `√3` lies strictly between `1` and `2`. -/
theorem one_lt_sqrt3_lt_two : 1 < √3 ∧ √3 < 2 := by
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have h := sqrt3_sq
  constructor <;> nlinarith

/-- The modulus `2 − √3` lies in `(0, 1)` and is the inverse of `2 + √3`. -/
theorem pin_m0 : 0 < m0 ∧ m0 < 1 ∧ m0 * (2 + √3) = 1 := by
  obtain ⟨h1, h2⟩ := one_lt_sqrt3_lt_two
  refine ⟨by unfold m0; linarith, by unfold m0; linarith, ?_⟩
  unfold m0
  linear_combination -sqrt3_sq

/-- The point `2 + e^{is} + √3` of the plane is not zero. -/
theorem two_add_exp_add_sqrt3_ne_zero (s : ℝ) :
    (2 + Complex.exp (s * Complex.I)) + (√3 : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.re_ofNat, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
    Complex.zero_re] at h'
  linarith [Real.neg_one_le_cos s, one_lt_sqrt3_lt_two.1]

/-- On the torus of the trefoil the Möbius ratio `(ζ − √3)/(ζ + √3)`, `ζ = 2 + e^{is}`, has
modulus `2 − √3`. -/
theorem pin_mobius_norm : ∀ s : ℝ,
    ‖((2 + Complex.exp (s * Complex.I)) - √3) / ((2 + Complex.exp (s * Complex.I)) + √3)‖
      = m0 := by
  intro s
  have hr := sqrt3_sq
  have hc := Real.cos_sq_add_sin_sq s
  have hN : ‖(2 + Complex.exp (s * Complex.I)) - (√3 : ℂ)‖ ^ 2
      = (2 + Real.cos s - √3) ^ 2 + Real.sin s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.im_ofNat,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    ring
  have hD : ‖(2 + Complex.exp (s * Complex.I)) + (√3 : ℂ)‖ ^ 2
      = (2 + Real.cos s + √3) ^ 2 + Real.sin s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.add_im, Complex.im_ofNat,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    ring
  have hDpos : 0 < ‖(2 + Complex.exp (s * Complex.I)) + (√3 : ℂ)‖ :=
    norm_pos_iff.2 (two_add_exp_add_sqrt3_ne_zero s)
  have hm := pin_m0.1
  rw [norm_div, div_eq_iff hDpos.ne']
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, hN, hD]
  unfold m0
  linear_combination (1 - (2 - √3) ^ 2) * hc + (2 * (2 - √3) * Real.cos s + 5 - √3 ^ 2) * hr

/-- On the torus of the trefoil, `u = M / m₀` with `M` the Möbius ratio satisfies the Blaschke
identity `(u − m₀)/(1 − m₀ u) = e^{is}`. -/
theorem pin_blaschke : ∀ s : ℝ,
    let u := ((2 + Complex.exp (s * Complex.I)) - √3) /
      ((2 + Complex.exp (s * Complex.I)) + √3) / m0
    (u - m0) / (1 - m0 * u) = Complex.exp (s * Complex.I) := by
  intro s u
  have hD := two_add_exp_add_sqrt3_ne_zero s
  have hr : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
  have hm0 : ((m0 : ℝ) : ℂ) = 2 - (√3 : ℂ) := by simp [m0]
  have hm : ((m0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pin_m0.1.ne'
  have hr0 : (√3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h1 : 1 - (m0 : ℂ) * u = 2 * (√3 : ℂ) / ((2 + Complex.exp (s * Complex.I)) + √3) := by
    simp only [u]
    field_simp
    ring
  have h1' : 1 - (m0 : ℂ) * u ≠ 0 := by
    rw [h1]
    exact div_ne_zero (mul_ne_zero two_ne_zero hr0) hD
  rw [div_eq_iff h1', h1]
  simp only [u]
  rw [hm0] at hm ⊢
  field_simp
  linear_combination (2 + Complex.exp (s * Complex.I) - √3) * hr

/-- Inverse stereographic projection puts a unit vector `x` of `ℝ³` at `(x, 0)`. -/
theorem pin_sig_unit : ∀ x : ℝ³, ‖x‖ = 1 →
    (sig x : EuclideanSpace ℝ (Fin 4)) = !₂[x 0, x 1, x 2, 0] := by
  intro x hx
  ext i
  fin_cases i <;> norm_num [sig, hx] <;> ring

/-- (C1) proved: inverse stereographic projection carries the plane circle onto the great circle,
point by point. -/
theorem sig_circle : owed_sig_circle := by
  intro z
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  have hn : ‖circleR3 z‖ = 1 := by
    have h2 : ‖circleR3 z‖ ^ 2 = 1 := by
      rw [norm_sq_three]
      show (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + 0 ^ 2 = 1
      linear_combination hz
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h2, one_pow])
  apply Subtype.ext
  rw [pin_sig_unit _ hn]
  ext i
  fin_cases i <;> rfl

/-- The first coordinate of inverse stereographic projection. -/
theorem sig_apply_zero (x : ℝ³) :
    (sig x : EuclideanSpace ℝ (Fin 4)) 0 = (‖x‖ ^ 2 + 1)⁻¹ * (2 * x 0) := rfl

/-- The second coordinate of inverse stereographic projection. -/
theorem sig_apply_one (x : ℝ³) :
    (sig x : EuclideanSpace ℝ (Fin 4)) 1 = (‖x‖ ^ 2 + 1)⁻¹ * (2 * x 1) := rfl

/-- The smooth trefoil scaled by `1/√3` is carried by inverse stereographic projection onto the
torus `|a| = √3/2`, `|b| = 1/2` of `S³ ⊆ ℂ²`. -/
theorem pin_radii : ∀ z : Circle,
    let y := (sig ((√3)⁻¹ • trefoilR3 z) : EuclideanSpace ℝ (Fin 4))
    (y 0) ^ 2 + (y 1) ^ 2 = 3 / 4 ∧ (y 2) ^ 2 + (y 3) ^ 2 = 1 / 4 := by
  intro z y
  set x : ℝ³ := (√3)⁻¹ • trefoilR3 z with hxdef
  set pr := ((z ^ 2 : Circle) : ℂ).re
  set pi := ((z ^ 2 : Circle) : ℂ).im
  set qr := ((z ^ 3 : Circle) : ℂ).re
  set qi := ((z ^ 3 : Circle) : ℂ).im
  have hp : pr ^ 2 + pi ^ 2 = 1 := by
    have := Circle.normSq_coe (z ^ 2)
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hq : qr ^ 2 + qi ^ 2 = 1 := by
    have := Circle.normSq_coe (z ^ 3)
    rw [Complex.normSq_apply] at this
    linear_combination this
  have hqr : -1 ≤ qr := (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _))).1
  have ha : 0 < 2 + qr := by linarith
  have hx0 : x 0 = (√3)⁻¹ * ((2 + qr) * pr) := rfl
  have hx1 : x 1 = (√3)⁻¹ * ((2 + qr) * pi) := rfl
  have hx2 : x 2 = (√3)⁻¹ * qi := rfl
  have h3 : ((√3)⁻¹) ^ 2 = 1 / 3 := by rw [inv_pow, sqrt3_sq]; norm_num
  have hn1 : ‖x‖ ^ 2 + 1 = 4 * (2 + qr) / 3 := by
    have hn : ‖x‖ ^ 2 = ((√3)⁻¹) ^ 2 * ((2 + qr) ^ 2 * (pr ^ 2 + pi ^ 2) + qi ^ 2) := by
      rw [norm_sq_three, hx0, hx1, hx2]
      ring
    rw [hn, h3, hp]
    linear_combination (1 / 3 : ℝ) * hq
  have hfirst : (y 0) ^ 2 + (y 1) ^ 2 = 3 / 4 := by
    have e : (y 0) ^ 2 + (y 1) ^ 2
        = ((‖x‖ ^ 2 + 1)⁻¹) ^ 2 * 4 * ((√3)⁻¹) ^ 2 * (2 + qr) ^ 2 * (pr ^ 2 + pi ^ 2) := by
      have hyx : y = (sig x : EuclideanSpace ℝ (Fin 4)) := rfl
      rw [hyx, sig_apply_zero, sig_apply_one, hx0, hx1]
      ring
    rw [e, hn1, h3, hp]
    field_simp
  refine ⟨hfirst, ?_⟩
  have hy : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 (sig x).2
  have hs := norm_sq_four y
  rw [hy] at hs
  linarith

end TrefoilR3
