import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.AxisProjection
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.Barycentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspPlane
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Probability.Distributions.Cauchy

/-!
# Barycentres high in a cusp with loxodromic image

When the image of a parabolic element is loxodromic, the measures of the points high in the cusp
give little mass to any set that meets few translates along the axis, so their barycentres tend to
the axis, uniformly in the base.

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.exists_height_dist_axisProjection_lt`
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal MatrixGroups

namespace Canon.UpperHalfSpace3

section Axis

variable {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) (y : UpperHalfSpace3)

include hl

/-- The form of the projection, and the products that it gives. -/
theorem lorentzPoint_axisProjection :
    ∃ s : ℝ, 0 < s ∧ s ^ 2 * (2 * formInner (lorentzPoint y) l₁.1 *
        formInner (lorentzPoint y) l₂.1 * formInner l₁.1 l₂.1) = 1 ∧
      lorentzPoint (axisProjection l₁ l₂ y) = s • (formInner (lorentzPoint y) l₂.1 • l₁.1 +
        formInner (lorentzPoint y) l₁.1 • l₂.1) := by
  set u := formInner (lorentzPoint y) l₂.1 • l₁.1 + formInner (lorentzPoint y) l₁.1 • l₂.1 with hu
  have hmem : u ∈ timelike := axisForm_mem_timelike hl y
  have hq0 := formInner_self_pos hmem
  have hq : formInner u u = 2 * formInner (lorentzPoint y) l₁.1 *
      formInner (lorentzPoint y) l₂.1 * formInner l₁.1 l₂.1 := by
    rw [hu, ← formBilin_apply]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, formBilin_apply,
      smul_eq_mul, l₁.2.1, l₂.2.1, formInner_comm l₂.1 l₁.1]
    ring
  refine ⟨(√(formInner u u))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hq0), ?_, lorentzPoint_rayPoint hmem⟩
  rw [← hq, inv_pow, Real.sq_sqrt hq0.le, inv_mul_cancel₀ hq0.ne']

/-- Against an ideal point the form of a point is that of its projection times the hyperbolic
cosine of the distance, up to an error that is small near the ends of the axis. -/
theorem sq_formInner_sub_le (η : IdealSphere) :
    let e := formInner (lorentzPoint (axisProjection l₁ l₂ y)) η.1
    let c := Real.cosh (dist y (axisProjection l₁ l₂ y))
    let A := formInner (lorentzPoint y) l₂.1 * formInner η.1 l₁.1
    let B := formInner (lorentzPoint y) l₁.1 * formInner η.1 l₂.1
    (formInner (lorentzPoint y) η.1 - c * e) ^ 2 * (A + B) ^ 2 ≤
      (c ^ 2 - 1) * (4 * (A * B)) * e ^ 2 := by
  obtain ⟨s, hs, hs2, hE⟩ := lorentzPoint_axisProjection hl y
  have hEt := lorentzPoint_timelike (axisProjection l₁ l₂ y)
  have hEE : formInner (lorentzPoint (axisProjection l₁ l₂ y))
      (lorentzPoint (axisProjection l₁ l₂ y)) = 1 := by
    rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]
  have hYY : formInner (lorentzPoint y) (lorentzPoint y) = 1 := by
    rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]
  have hc := formInner_lorentzPoint y (axisProjection l₁ l₂ y)
  intro e c A B
  set Y := lorentzPoint y
  set E := lorentzPoint (axisProjection l₁ l₂ y)
  set a₁ := formInner Y l₁.1
  set a₂ := formInner Y l₂.1
  set b₁ := formInner η.1 l₁.1
  set b₂ := formInner η.1 l₂.1
  set L := formInner l₁.1 l₂.1
  have hL : 0 < L := IdealSphere.formInner_pos_of_ne hl
  have ha₁ : 0 < a₁ := l₁.formInner_pos y
  have ha₂ : 0 < a₂ := l₂.formInner_pos y
  have hEx : ∀ x, formInner E x = s * (a₂ * formInner x l₁.1 + a₁ * formInner x l₂.1) :=
    fun x => by
    rw [hE]; simp only [formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hl1E : formInner E l₁.1 = s * a₁ * L := by
    rw [hEx, l₁.2.1]; ring
  have hl2E : formInner E l₂.1 = s * a₂ * L := by
    rw [hEx, l₂.2.1, formInner_comm l₂.1 l₁.1]; ring
  have hcv : c = s * (2 * a₁ * a₂) := by
    show Real.cosh _ = _
    rw [← hc, formInner_comm, hEx]
    ring
  set V := Y - c • E with hV
  set W := η.1 - (b₂ / L) • l₁.1 - (b₁ / L) • l₂.1 with hW
  have hVl : formInner V l₁.1 = 0 ∧ formInner V l₂.1 = 0 := by
    have e1 : ∀ x, formInner V x = formInner Y x - c * formInner E x := fun x => by
      simp only [hV, formInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1, e1, hl1E, hl2E, hcv]
    exact ⟨by linear_combination -a₁ * hs2, by linear_combination -a₂ * hs2⟩
  have hWx : ∀ x, formInner x W =
      formInner x η.1 - b₂ / L * formInner x l₁.1 - b₁ / L * formInner x l₂.1 := fun x => by
    simp only [hW, formInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hEV : formInner E V = 0 := by
    have : formInner E V = formInner E Y - c * formInner E E := by
      simp only [hV, formInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hEE, formInner_comm, hc]; ring
  have hEW : formInner E W = 0 := by
    rw [hWx, hl1E, hl2E, hEx]
    field_simp
    ring
  have hVW : formInner V W = formInner Y η.1 - c * e := by
    rw [hWx, hVl.1, hVl.2]
    simp only [hV, e, formInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hVV : formInner V V = 1 - c ^ 2 := by
    have : formInner V V = formInner Y Y - 2 * c * formInner Y E + c ^ 2 * formInner E E := by
      simp only [hV, formInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hYY, hEE, hc]; ring
  have hWW : formInner W W = -(2 * b₁ * b₂ / L) := by
    have : formInner W W = formInner η.1 W - b₂ / L * formInner l₁.1 W -
        b₁ / L * formInner l₂.1 W := by
      simp only [hW, formInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hWx, hWx, hWx, η.2.1, l₁.2.1, l₂.2.1, formInner_comm l₁.1 η.1,
      formInner_comm l₂.1 η.1, formInner_comm l₂.1 l₁.1]
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_right (formInner_sq_le_mul_of_orthogonal hEt hEV hEW)
    (sq_nonneg (A + B))
  rw [hVV, hWW, hVW] at h
  refine h.trans (le_of_eq ?_)
  have he : e = s * (A + B) := hEx η.1
  rw [he]
  have key : 4 * (a₁ * a₂) * s ^ 2 = 2 / L := by
    rw [eq_div_iff hL.ne']
    linear_combination 2 * hs2
  simp only [A, B]
  linear_combination -((c ^ 2 - 1) * b₁ * b₂ * (a₂ * b₁ + a₁ * b₂) ^ 2) * key

/-- The projection is at most twice the hyperbolic cosine of the distance as far from every ideal
point as the point is. -/
theorem formInner_axisProjection_le (η : IdealSphere) :
    formInner (lorentzPoint (axisProjection l₁ l₂ y)) η.1 ≤
      2 * Real.cosh (dist y (axisProjection l₁ l₂ y)) * formInner (lorentzPoint y) η.1 := by
  have h := sq_formInner_sub_le hl y η
  dsimp only at h
  set e := formInner (lorentzPoint (axisProjection l₁ l₂ y)) η.1
  set c := Real.cosh (dist y (axisProjection l₁ l₂ y))
  set f := formInner (lorentzPoint y) η.1
  set A := formInner (lorentzPoint y) l₂.1 * formInner η.1 l₁.1
  set B := formInner (lorentzPoint y) l₁.1 * formInner η.1 l₂.1
  have he : 0 < e := η.formInner_pos _
  have hc : 1 ≤ c := Real.one_le_cosh _
  have hAB : 0 < A + B := by
    obtain ⟨s, hs, -, hE⟩ := lorentzPoint_axisProjection hl y
    have : e = s * (A + B) := by
      simp only [e, A, B, hE, formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact pos_of_mul_pos_right (this ▸ he) hs.le
  have h' : (f - c * e) ^ 2 * (A + B) ^ 2 ≤ (c ^ 2 - 1) * e ^ 2 * (A + B) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (by nlinarith : 0 ≤ c ^ 2 - 1) (sq_nonneg e))
      (sq_nonneg (A - B))]
  have := le_of_mul_le_mul_right h' (by positivity)
  exact le_of_mul_le_mul_left (a := e) (by nlinarith [sq_nonneg f]) he

/-- Near the ends of the axis the projection is closer to the ideal point by that cosine. -/
theorem formInner_axisProjection_le_of_small (η : IdealSphere) {δ : ℝ} (hδ : 0 < δ)
    (hη : 4 * (formInner (lorentzPoint y) l₁.1 * formInner η.1 l₂.1) ≤
          δ ^ 2 * (formInner (lorentzPoint y) l₂.1 * formInner η.1 l₁.1) ∨
        4 * (formInner (lorentzPoint y) l₂.1 * formInner η.1 l₁.1) ≤
          δ ^ 2 * (formInner (lorentzPoint y) l₁.1 * formInner η.1 l₂.1)) :
    (1 - δ) * Real.cosh (dist y (axisProjection l₁ l₂ y)) *
        formInner (lorentzPoint (axisProjection l₁ l₂ y)) η.1 ≤
      formInner (lorentzPoint y) η.1 := by
  have h := sq_formInner_sub_le hl y η
  dsimp only at h
  set e := formInner (lorentzPoint (axisProjection l₁ l₂ y)) η.1
  set c := Real.cosh (dist y (axisProjection l₁ l₂ y))
  set f := formInner (lorentzPoint y) η.1
  set A := formInner (lorentzPoint y) l₂.1 * formInner η.1 l₁.1
  set B := formInner (lorentzPoint y) l₁.1 * formInner η.1 l₂.1
  have hA : 0 ≤ A := mul_nonneg (l₂.formInner_pos y).le
    (formInner_nonneg η.isConeForm l₁.isConeForm)
  have hB : 0 ≤ B := mul_nonneg (l₁.formInner_pos y).le
    (formInner_nonneg η.isConeForm l₂.isConeForm)
  have he : 0 < e := η.formInner_pos _
  have hc : 1 ≤ c := Real.one_le_cosh _
  have hAB : 0 < A + B := by
    obtain ⟨s, hs, -, hE⟩ := lorentzPoint_axisProjection hl y
    have : e = s * (A + B) := by
      simp only [e, A, B, hE, formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact pos_of_mul_pos_right (this ▸ he) hs.le
  have h4 : 4 * (A * B) ≤ δ ^ 2 * (A + B) ^ 2 := by
    rcases hη with hη | hη <;>
      nlinarith [mul_le_mul_of_nonneg_left hη (add_nonneg hA hB), mul_nonneg hA hB,
        mul_nonneg (sq_nonneg δ) (mul_nonneg hA hB), mul_nonneg (sq_nonneg δ) (sq_nonneg A),
        mul_nonneg (sq_nonneg δ) (sq_nonneg B), sq_nonneg A, sq_nonneg B]
  have h' : (f - c * e) ^ 2 * (A + B) ^ 2 ≤ (δ * c * e) ^ 2 * (A + B) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h4
      (mul_nonneg (by nlinarith : 0 ≤ c ^ 2 - 1) (sq_nonneg e)), sq_nonneg (δ * e * (A + B))]
  have habs := abs_le_of_sq_le_sq (le_of_mul_le_mul_right h' (by positivity))
    (by positivity)
  nlinarith [(abs_le.1 habs).1]

end Axis

/-- The ideal points away from both ends of an axis, relative to a ratio. -/
def axisMiddle (l₁ l₂ : IdealSphere) (δ r : ℝ) : Set IdealSphere :=
  {η | δ ^ 2 * formInner η.1 l₁.1 < 4 * (r * formInner η.1 l₂.1) ∧
    δ ^ 2 * (r * formInner η.1 l₂.1) < 4 * formInner η.1 l₁.1}

/-- The middle of an axis is measurable. -/
theorem measurableSet_axisMiddle (l₁ l₂ : IdealSphere) (δ r : ℝ) :
    MeasurableSet (axisMiddle l₁ l₂ δ r) := by
  have h : ∀ l : IdealSphere, Continuous fun η : IdealSphere => formInner η.1 l.1 := fun l =>
    (formBilin.flip l.1).toContinuousLinearMap.continuous.comp IdealSphere.continuous_val
  have h1 := h l₁
  have h2 := h l₂
  exact ((isOpen_lt (continuous_const.mul h1)
      (continuous_const.mul (continuous_const.mul h2))).inter
    (isOpen_lt (continuous_const.mul (continuous_const.mul h2))
      (continuous_const.mul h1))).measurableSet

/-- Powers of a loxodromic isometry bring an ideal point into the middle of its axis only within
a window of fixed length. -/
theorem sub_lt_of_zpow_smul_mem_axisMiddle {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    {l₁ l₂ : IdealSphere} {c : ℝ} (hc : 1 < c)
    (h₁ : formAction e l₁.1 = c • l₁.1) (h₂ : formAction e l₂.1 = c⁻¹ • l₂.1) {δ : ℝ}
    (hδ : 0 < δ) {r : ℝ} {n : ℕ} (hn : 16 / δ ^ 4 ≤ c ^ n) {η : IdealSphere}
    {j k : ℤ} (hj : e ^ j • η ∈ axisMiddle l₁ l₂ δ r) (hk : e ^ k • η ∈ axisMiddle l₁ l₂ δ r) :
    k - j < n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg n).trans hlt)
  have hmn : n ≤ m := by omega
  have hiter : ∀ (v : Fin 4 → ℝ) (a : ℝ), formAction e v = a • v →
      formAction (e ^ m) v = a ^ m • v := fun v a hv => by
    induction m with
    | zero => simp
    | succ p ih =>
      rw [pow_succ, map_mul, mul_apply_eq_comp, hv, map_smul]
      · rw [show formAction (e ^ p) v = a ^ p • v from ?_, smul_smul, pow_succ']
        clear hm hmn ih
        induction p with
        | zero => simp
        | succ p ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hv, map_smul, ih, smul_smul,
            pow_succ']
  set θ := e ^ j • η
  have hθ : e ^ k • η = e ^ m • θ := by
    rw [smul_smul, ← zpow_natCast, ← zpow_add]
    congr 2
    omega
  rw [hθ] at hk
  obtain ⟨hj1, -⟩ := hj
  obtain ⟨-, hk2⟩ := hk
  set lam := 2 / formTrace (formAction (e ^ m) θ.1)
  have hlam : 0 < lam := div_pos two_pos (IdealSphere.formTrace_formAction_pos _ θ)
  have hval : ∀ (l : IdealSphere) (a : ℝ), a ≠ 0 → formAction e l.1 = a • l.1 →
      formInner (e ^ m • θ).1 l.1 = lam * ((a ^ m)⁻¹ * formInner θ.1 l.1) := fun l a ha hla => by
    have := formInner_formAction (e ^ m) θ.1 l.1
    rw [hiter _ _ hla, ← one_smul ℝ (formAction (e ^ m) θ.1), formInner_smul_smul, one_mul] at this
    rw [IdealSphere.coe_smul, ← one_smul ℝ l.1, formInner_smul_smul, one_smul, mul_one, ← this,
      inv_mul_cancel_left₀ (pow_ne_zero m ha)]
  have hc0 : 0 < c := one_pos.trans hc
  rw [hval l₁ c hc0.ne' h₁, hval l₂ c⁻¹ (inv_ne_zero hc0.ne') h₂, inv_pow, inv_inv] at hk2
  set b₁ := formInner θ.1 l₁.1
  set b₂ := formInner θ.1 l₂.1
  have hb₁ : 0 ≤ b₁ := formInner_nonneg θ.isConeForm l₁.isConeForm
  have hb₂ : 0 < r * b₂ := by nlinarith [sq_nonneg δ]
  have hk' : δ ^ 2 * (r * b₂) * c ^ m * c ^ m < 4 * b₁ := by
    have := mul_lt_mul_of_pos_left hk2 (div_pos (pow_pos hc0 m) hlam)
    field_simp at this
    linarith
  have h16 : (16 : ℝ) ≤ δ ^ 4 * c ^ m := by
    rw [div_le_iff₀ (by positivity)] at hn
    have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc.le hmn)
      (show (0 : ℝ) ≤ δ ^ 4 by positivity)
    linarith
  have h1 : 1 ≤ c ^ m := one_le_pow₀ hc.le
  have h1' : δ ^ 4 * c ^ m * (r * b₂) * c ^ m < 16 * (r * b₂) := by nlinarith [sq_nonneg δ]
  nlinarith [mul_le_mul h16 h1 zero_le_one (by positivity)]

/-- An integral over the line of the square of the kernel of a point at height `t`. -/
theorem lintegral_sq_kernel_le (v₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ v, ENNReal.ofReal ((t / ((v - v₀) ^ 2 + t ^ 2)) ^ 2) ≤ ENNReal.ofReal (Real.pi / t) := by
  calc ∫⁻ v, ENNReal.ofReal ((t / ((v - v₀) ^ 2 + t ^ 2)) ^ 2)
      ≤ ∫⁻ v, ENNReal.ofReal (Real.pi / t) *
          ProbabilityTheory.cauchyPDF v₀ t.toNNReal v := by
        refine lintegral_mono fun v => ?_
        rw [ProbabilityTheory.cauchyPDF, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal _ ht.le]
        have hd : 0 < (v - v₀) ^ 2 + t ^ 2 := by positivity
        field_simp
        nlinarith [sq_nonneg (v - v₀)]
    _ = ENNReal.ofReal (Real.pi / t) := by
        rw [lintegral_const_mul _ (by fun_prop),
          ProbabilityTheory.lintegral_cauchyPDF_eq_one v₀ (Real.toNNReal_pos.2 ht).ne', mul_one]

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- A set that few translates of an ideal point meet gets little mass from the points high in the
cusp, uniformly in the base. -/
theorem IsBoundaryCoupling.targetMeasure_le_div_height (hP : IsBoundaryCoupling φ P)
    {G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    {γ : Γ} {w : ℂ} (hw : w ≠ 0)
    (hγ : ∀ x, (G (γ.1 x)).base = (G x).base + w ∧ (G (γ.1 x)).height = (G x).height)
    {Q : Set IdealSphere} (hQ : MeasurableSet Q) {n : ℕ}
    (hn : ∀ η (j k : ℤ), φ γ ^ j • η ∈ Q → φ γ ^ k • η ∈ Q → k - j < n) (x : UpperHalfSpace3) :
    targetMeasure P x Q ≤ ENNReal.ofReal (2 * n * ‖w‖ / (G x).height) := by
  classical
  set q := G x
  have ht := q.height_pos
  set ω : Circle := ⟨w / (‖w‖ : ℂ), by simp [Submonoid.unitSphere, hw]⟩
  set R := (rotation ω).symm
  have hR : ∀ z : ℂ, R (z + w) = R z + (‖w‖ : ℂ) := fun z => by
    have : rotation ω (‖w‖ : ℂ) = w := by
      rw [rotation_apply]
      exact div_mul_cancel₀ _ (by simpa using hw)
    rw [map_add, add_right_inj]
    exact (R.injective.eq_iff' (LinearIsometryEquiv.symm_apply_apply _ _)).2 this.symm
  have hRk : ∀ (z : ℂ) (k : ℤ), R (z + k * w) = R z + (k * ‖w‖ : ℝ) := fun z k => by
    have h := hR 0
    rw [zero_add, map_zero, zero_add] at h
    rw [map_add, ← zsmul_eq_mul, map_zsmul, h]
    simp
  let g : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((q.height / (((R z).im - (R q.base).im) ^ 2 + q.height ^ 2)) ^ 2)
  have hgm : Measurable g := by fun_prop
  have hgle : ∀ z, ENNReal.ofReal (planeKernel q z) ≤ g z := fun z => by
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (div_nonneg ht.le (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))) ?_ 2)
    refine div_le_div_of_nonneg_left ht.le (by positivity) (add_le_add ?_ le_rfl)
    rw [Complex.normSq_eq_norm_sq, ← R.norm_map, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      map_sub, Complex.sub_im]
    nlinarith [mul_self_nonneg (R z - R q.base).re]
  have hgk : ∀ (z : ℂ) (k : ℤ), g (z + k * w) = g z := fun z k => by
    simp only [g, hRk, Complex.add_im, Complex.ofReal_im, add_zero]
  let D : Set ℂ := {z | (R z).re ∈ Ico 0 ‖w‖}
  have hD : MeasurableSet D := measurableSet_Ico.preimage (by fun_prop)
  have hcover : ∀ z : ℂ, ∃ k : ℤ, z + k * w ∈ D := fun z => by
    have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨-⌊(R z).re / ‖w‖⌋, ?_⟩
    have h1 := Int.floor_le ((R z).re / ‖w‖)
    have h2 := Int.lt_floor_add_one ((R z).re / ‖w‖)
    rw [le_div_iff₀ hp] at h1
    rw [div_lt_iff₀ hp] at h2
    simp only [D, mem_ofPred_eq, hRk, Complex.add_re, Complex.ofReal_re, mem_Ico]
    push_cast
    constructor <;> nlinarith
  have hs : ∀ k : ℤ, Measurable fun a : ℂ × IdealSphere => (a.1 + k * w, φ γ ^ k • a.2) :=
    fun k => (measurable_fst.add_const _).prodMk
      ((continuous_const_smul _).measurable.comp measurable_snd)
  let F : ℤ → ℂ × IdealSphere → ℝ≥0∞ := fun k a =>
    g a.1 * D.indicator 1 a.1 * Q.indicator 1 (φ γ ^ k • a.2)
  have hFm : ∀ k, Measurable (F k) := fun k =>
    ((hgm.comp measurable_fst).mul
      (((measurable_one.indicator hD)).comp measurable_fst)).mul
      ((measurable_one.indicator hQ).comp
        ((continuous_const_smul _).measurable.comp measurable_snd))
  have hFk : ∀ k : ℤ, ∫⁻ a, g a.1 * D.indicator 1 (a.1 + ((-k : ℤ) : ℂ) * w) *
      Q.indicator 1 a.2 ∂cuspMeasure G P = ∫⁻ a, F k a ∂cuspMeasure G P := fun k => by
    conv_lhs => rw [← hP.map_zpow_cuspMeasure hγ k]
    rw [lintegral_map _ (hs k)]
    · refine lintegral_congr fun a => ?_
      simp [F, hgk, add_assoc]
    · exact ((hgm.comp measurable_fst).mul ((measurable_one.indicator hD).comp
        (measurable_fst.add_const _))).mul ((measurable_one.indicator hQ).comp measurable_snd)
  have hcount : ∀ η, ∑' k : ℤ, Q.indicator (1 : IdealSphere → ℝ≥0∞) (φ γ ^ k • η) ≤
      (2 * n : ℕ) := fun η => by
    by_cases hex : ∃ j : ℤ, φ γ ^ j • η ∈ Q
    · obtain ⟨j, hj⟩ := hex
      rw [tsum_eq_sum (s := Finset.Ico (j - n) (j + n)) fun k hk => indicator_of_notMem ?_ _]
      · refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans ?_
        · exact indicator_le_self' (fun _ _ => zero_le) _
        · rw [nsmul_one, Int.card_Ico]
          exact le_of_eq (by congr 1; omega)
      · intro hkQ
        have := hn η j k hj hkQ
        have := hn η k j hkQ hj
        simp only [Finset.mem_Ico] at hk
        omega
    · push Not at hex
      simp [indicator_of_notMem (hex _)]
  calc targetMeasure P x Q
      = ∫⁻ η, Q.indicator 1 η ∂targetMeasure P x := (lintegral_indicator_one hQ).symm
    _ = ∫⁻ a, ENNReal.ofReal (planeKernel q a.1) * Q.indicator 1 a.2 ∂cuspMeasure G P :=
        hP.lintegral_targetMeasure_eq G x (measurable_one.indicator hQ)
    _ ≤ ∫⁻ a, ∑' k : ℤ, g a.1 * D.indicator 1 (a.1 + ((-k : ℤ) : ℂ) * w) *
          Q.indicator 1 a.2 ∂cuspMeasure G P := by
        refine lintegral_mono fun a => ?_
        obtain ⟨k, hk⟩ := hcover a.1
        refine le_trans ?_ (ENNReal.le_tsum (-k))
        rw [neg_neg, indicator_of_mem hk, Pi.one_apply, mul_one]
        exact mul_le_mul_left (hgle _) _
    _ = ∫⁻ a, ∑' k, F k a ∂cuspMeasure G P := by
        rw [lintegral_tsum fun k => ?_, lintegral_tsum fun k => (hFm k).aemeasurable]
        · exact tsum_congr hFk
        · exact (((hgm.comp measurable_fst).mul ((measurable_one.indicator hD).comp
            (measurable_fst.add_const _))).mul
            ((measurable_one.indicator hQ).comp measurable_snd)).aemeasurable
    _ ≤ ∫⁻ a, ((2 * n : ℕ) : ℝ≥0∞) * (g a.1 * D.indicator 1 a.1) ∂cuspMeasure G P := by
        refine lintegral_mono fun a => ?_
        simp only [F, ENNReal.tsum_mul_left]
        rw [mul_comm (((2 * n : ℕ)) : ℝ≥0∞)]
        exact mul_le_mul_right (hcount a.2) _
    _ = (2 * n : ℕ) * ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z, g z * D.indicator 1 z) := by
        have hm : Measurable fun z : ℂ => g z * D.indicator (1 : ℂ → ℝ≥0∞) z :=
          hgm.mul (measurable_one.indicator hD)
        rw [lintegral_const_mul _ (f := fun a : ℂ × IdealSphere =>
            g a.1 * D.indicator (1 : ℂ → ℝ≥0∞) a.1) (hm.comp measurable_fst),
          ← lintegral_map hm measurable_fst, hP.map_fst_cuspMeasure, lintegral_smul_measure,
          smul_eq_mul]
    _ ≤ (2 * n : ℕ) * ((ENNReal.ofReal Real.pi)⁻¹ *
          (ENNReal.ofReal ‖w‖ * ENNReal.ofReal (Real.pi / q.height))) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        let K : ℝ → ℝ≥0∞ := fun v =>
          ENNReal.ofReal ((q.height / ((v - (R q.base).im) ^ 2 + q.height ^ 2)) ^ 2)
        have hK : Measurable K := by fun_prop
        have hI : Measurable ((Ico 0 ‖w‖).indicator (1 : ℝ → ℝ≥0∞)) :=
          measurable_one.indicator measurableSet_Ico
        have hmp := Complex.volume_preserving_equiv_real_prod.comp R.measurePreserving
        calc ∫⁻ z, g z * D.indicator 1 z
            = ∫⁻ z, (Ico 0 ‖w‖).indicator 1 (Complex.measurableEquivRealProd (R z)).1 *
                K (Complex.measurableEquivRealProd (R z)).2 := by
              refine lintegral_congr fun z => ?_
              rw [mul_comm]
              rfl
          _ = ∫⁻ p : ℝ × ℝ, (Ico 0 ‖w‖).indicator 1 p.1 * K p.2 :=
              hmp.lintegral_comp ((hI.comp measurable_fst).mul (hK.comp measurable_snd))
          _ ≤ _ := by
              rw [Measure.volume_eq_prod, lintegral_prod_mul hI.aemeasurable hK.aemeasurable,
                lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]
              exact mul_le_mul_right (lintegral_sq_kernel_le _ ht) _
    _ = ENNReal.ofReal (2 * n * ‖w‖ / q.height) := by
        rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp

/-- High in a cusp whose parabolic element has loxodromic image the barycentre is close to the
axis, uniformly in the base. -/
theorem IsBoundaryCoupling.exists_height_dist_axisProjection_lt (hP : IsBoundaryCoupling φ P)
    {F : UpperHalfSpace3 → UpperHalfSpace3} (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x))
    (g : SL(2, ℂ)) (γ : Γ)
    {w : ℂ}
    (hγ : ∀ x : UpperHalfSpace3, (g⁻¹ • γ.1 x).base = (g⁻¹ • x).base + w ∧
      (g⁻¹ • γ.1 x).height = (g⁻¹ • x).height)
    {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) {c : ℝ} (hc : 1 < c)
    (h₁ : formAction (φ γ) l₁.1 = c • l₁.1) (h₂ : formAction (φ γ) l₂.1 = c⁻¹ • l₂.1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ x : UpperHalfSpace3, T < (g⁻¹ • x).height → dist (F x)
        (axisProjection l₁ l₂ (F x)) < ε := by
  set G : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := IsometryEquiv.constSMul g⁻¹
  have hw : w ≠ 0 := by
    rintro rfl
    have hfix : γ = 1 := by
      refine Subtype.ext (IsometryEquiv.ext fun x => ?_)
      obtain ⟨hb, hh⟩ := hγ x
      rw [add_zero] at hb
      exact (smul_left_cancel_iff g⁻¹).1 (UpperHalfSpace3.ext hb hh)
    rw [hfix, map_one, map_one] at h₁
    have := congrArg formTrace h₁
    rw [one_apply_eq_self, _root_.map_smul, l₁.2.2, smul_eq_mul] at this
    linarith
  have hε1 : 1 < Real.cosh ε := Real.one_lt_cosh.2 hε.ne'
  set δ := (1 - (Real.cosh ε ^ 2)⁻¹) / 2 with hδdef
  have hinv : (Real.cosh ε ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hε1 two_ne_zero)
  have hinv0 : 0 < (Real.cosh ε ^ 2)⁻¹ := by positivity
  have hδ : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  set κ := 1 - ((1 - δ) * Real.cosh ε ^ 2)⁻¹ with hκdef
  have hκ : 0 < κ := by
    refine sub_pos.2 (inv_lt_one_of_one_lt₀ ?_)
    have h2 : (Real.cosh ε ^ 2)⁻¹ * Real.cosh ε ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have h1 : 1 < Real.cosh ε ^ 2 := one_lt_pow₀ hε1 two_ne_zero
    calc (1 : ℝ) < (Real.cosh ε ^ 2 + (Real.cosh ε ^ 2)⁻¹ * Real.cosh ε ^ 2) / 2 := by
            rw [h2]; linarith
      _ = _ := by rw [hδdef]; ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (16 / δ ^ 4) hc
  refine ⟨2 * n * ‖w‖ * (4 / κ), fun x hx => lt_of_not_ge fun hge => ?_⟩
  set y := F x
  set e := fun η : IdealSphere => formInner (lorentzPoint (axisProjection l₁ l₂ y)) η.1
  set f := fun η : IdealSphere => formInner (lorentzPoint y) η.1
  set C := Real.cosh (dist y (axisProjection l₁ l₂ y))
  have hC1 : 1 ≤ C := Real.one_le_cosh _
  have hfp : ∀ η, 0 < f η := fun η => η.formInner_pos y
  set σ := targetMeasure P x
  have hint : Integrable (fun η : IdealSphere => (f η)⁻¹ • η.1) σ := (hF x).integrable
  have hpair : ∀ u : Fin 4 → ℝ, ∫ η, formInner u η.1 / f η ∂σ = formInner u (lorentzPoint y) ∧
      Integrable (fun η => formInner u η.1 / f η) σ := fun u => by
    refine ⟨(hF x).integral_formInner u, ?_⟩
    refine ((formCLM u).integrable_comp hint).congr (Eventually.of_forall fun η => ?_)
    simp only [formCLM_apply, formInner_smul_right, div_eq_inv_mul]
  have hmass : ∫ _, (1 : ℝ) ∂σ = 1 ∧ Integrable (fun _ => (1 : ℝ)) σ := by
    have h := hpair (lorentzPoint y)
    rw [show (fun η => formInner (lorentzPoint y) η.1 / f η) = fun _ => (1 : ℝ) from
      funext fun η => div_self (hfp η).ne', formInner_lorentzPoint, dist_self,
      Real.cosh_zero] at h
    exact h
  obtain ⟨hone, hone'⟩ := hmass
  have : IsFiniteMeasure σ := (integrable_const_iff.1 hone').resolve_left one_ne_zero
  set r := formInner (lorentzPoint y) l₁.1 / formInner (lorentzPoint y) l₂.1 with hrdef
  set Q := axisMiddle l₁ l₂ δ r
  have hQm := measurableSet_axisMiddle l₁ l₂ δ r
  have hQ : σ Q ≤ ENNReal.ofReal (2 * n * ‖w‖ / (g⁻¹ • x).height) :=
    hP.targetMeasure_le_div_height (G := G) hw hγ hQm
      (fun η j k hj hk => sub_lt_of_zpow_smul_mem_axisMiddle hc h₁ h₂ hδ hn.le hj hk) x
  have hQr : (σ Q).toReal ≤ κ / 4 := by
    refine (ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (by positivity) (g⁻¹ • x).height_pos.le) hQ).trans ?_
    rw [div_le_iff₀ (g⁻¹ • x).height_pos]
    have := (mul_lt_mul_of_pos_left hx (show 0 < κ / 4 by positivity)).le
    field_simp at this ⊢
    linarith
  have hbound : ∀ η, e η / f η ≤
      ((1 - δ) * C)⁻¹ + Q.indicator (fun _ => 2 * C) η := fun η => by
    have hk : 0 ≤ ((1 - δ) * C)⁻¹ := by have := sub_pos.2 hδ1; positivity
    rw [div_le_iff₀ (hfp η)]
    by_cases hη : η ∈ Q
    · rw [indicator_of_mem hη, add_mul]
      linarith [formInner_axisProjection_le hl y η, mul_nonneg hk (hfp η).le]
    · rw [indicator_of_notMem hη, add_zero, inv_mul_eq_div,
        le_div_iff₀ (mul_pos (sub_pos.2 hδ1) (by positivity)), mul_comm]
      refine formInner_axisProjection_le_of_small hl y η hδ ?_
      simp only [Q, axisMiddle, mem_ofPred_eq, not_and_or, not_lt, hrdef] at hη
      have ha₂ := l₂.formInner_pos y
      rcases hη with hη | hη
      · left
        have := mul_le_mul_of_nonneg_left hη ha₂.le
        field_simp at this ⊢
        linarith
      · right
        have := mul_le_mul_of_nonneg_left hη ha₂.le
        field_simp at this ⊢
        linarith
  have hle : C ≤ ((1 - δ) * C)⁻¹ + 2 * C * (σ Q).toReal := by
    have hh := hpair (lorentzPoint (axisProjection l₁ l₂ y))
    have h2 : Integrable (fun η => Q.indicator (fun _ => 2 * C) η) σ :=
      (integrable_const _).indicator hQm
    have := integral_mono hh.2 ((integrable_const _).add h2) hbound
    rw [hh.1, integral_add' (integrable_const _) h2, integral_indicator_const _ hQm,
      formInner_lorentzPoint, dist_comm, smul_eq_mul] at this
    have hone2 : ∫ _, ((1 - δ) * C)⁻¹ ∂σ = ((1 - δ) * C)⁻¹ := by
      simp only [integral_const, smul_eq_mul] at hone ⊢
      rw [mul_one] at hone
      rw [hone, one_mul]
    rw [hone2, Measure.real] at this
    linarith
  have hCε : Real.cosh ε ≤ C :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_pos hε, abs_of_nonneg dist_nonneg])
  have hsub : ((1 - δ) * C)⁻¹ ≤ (1 - κ) * C := by
    rw [show 1 - κ = ((1 - δ) * Real.cosh ε ^ 2)⁻¹ by rw [hκdef]; ring, inv_mul_eq_div,
      inv_eq_one_div, div_le_div_iff₀ (mul_pos (sub_pos.2 hδ1) (by positivity))
        (mul_pos (sub_pos.2 hδ1) (by positivity))]
    nlinarith [mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hCε)
      (sub_pos.2 hδ1).le]
  nlinarith [mul_le_mul_of_nonneg_left hQr (show (0 : ℝ) ≤ 2 * C by positivity)]

end Canon.UpperHalfSpace3

end
