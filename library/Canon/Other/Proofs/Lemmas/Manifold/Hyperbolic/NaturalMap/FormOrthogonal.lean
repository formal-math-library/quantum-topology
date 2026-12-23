import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Symmetry

/-!
# Forms orthogonal to a point

Two forms orthogonal to a timelike one satisfy the Cauchy–Schwarz inequality, and the product of a
form orthogonal to a point with a null form is bounded by that of the null form with the point, with
equality at finitely many ideal points only.

## Main results

* `Canon.UpperHalfSpace3.formInner_sq_le_mul_of_orthogonal`
* `Canon.UpperHalfSpace3.formInner_sq_le_of_orthogonal`
* `Canon.UpperHalfSpace3.finite_setOf_formInner_sq_eq`
-/

noncomputable section

namespace Canon.UpperHalfSpace3

/-- The product of two forms orthogonal to one of the interior is at most that of their norms. -/
theorem formInner_sq_le_mul_of_orthogonal {E u v : Fin 4 → ℝ} (hE : E ∈ timelike)
    (hu : formInner E u = 0) (hv : formInner E v = 0) :
    formInner u v ^ 2 ≤ formInner u u * formInner v v := by
  have hle : ∀ n, formInner E n = 0 → formInner n n ≤ 0 := fun n hn => by
    rcases eq_or_ne n 0 with rfl | h
    · simp [formInner]
    · exact (formInner_self_neg h hE hn).le
  have key : ∀ t : ℝ, 0 ≤ -formInner u u * (t * t) + -2 * formInner u v * t +
      -formInner v v := fun t => by
    have hn : formInner E (t • u + v) = t * formInner E u + formInner E v := by
      simp [formInner]; ring
    have he : formInner (t • u + v) (t • u + v) =
        formInner u u * (t * t) + 2 * formInner u v * t + formInner v v := by
      simp [formInner]; ring
    have := hle _ (by rw [hn, hu, hv, mul_zero, add_zero] : formInner E (t • u + v) = 0)
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

/-- A null form of non-zero trace has product zero with one point of the sphere at most. -/
theorem eq_smul_of_formInner_eq_zero {z : Fin 4 → ℝ} (hz : formInner z z = 0)
    (ht : formTrace z ≠ 0) {θ : IdealSphere} (h : formInner z θ.1 = 0) :
    θ.1 = (2 / formTrace z) • z := by
  set w := θ.1 - (2 / formTrace z) • z with hw
  have ht' : formTrace w = 0 := by
    rw [hw, map_sub, map_smul, θ.2.2, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]
  have hq : formInner w w = 0 := by
    have e : formInner w w = formInner θ.1 θ.1 - 2 * (2 / formTrace z) * formInner z θ.1 +
        (2 / formTrace z) ^ 2 * formInner z z := by
      simp only [hw, formInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, θ.2.1, h, hz]; ring
  refine sub_eq_zero.1 (?_ : w = 0)
  have e : w 1 = -w 0 := by
    have : w 0 + w 1 = 0 := ht'
    linarith
  simp only [formInner, e] at hq
  have z0 : w 0 = 0 := by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
  have z2 : w 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 3)]
  have z3 : w 3 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
  exact funext fun i => by fin_cases i <;> simp [z0, z2, z3, e]

/-- The two null forms over a direction orthogonal to a point. -/
theorem exists_nullForms (p : UpperHalfSpace3) {v : Fin 4 → ℝ}
    (h : formInner (lorentzPoint p) v = 0) (hv : v ≠ 0) :
    ∃ z z' : Fin 4 → ℝ, IsConeForm z ∧ IsConeForm z' ∧ formInner z z = 0 ∧ formInner z' z' = 0 ∧
      ∀ x, formInner z x * formInner z' x =
        formInner (lorentzPoint p) x ^ 2 - formInner v x ^ 2 / -formInner v v := by
  have hn := formInner_self_neg hv (lorentzPoint_timelike p) h
  set c := (√(-formInner v v))⁻¹ with hc
  have hc2 : c ^ 2 = 1 / -formInner v v := by
    rw [hc, inv_pow, Real.sq_sqrt (by linarith), one_div]
  have hp : formInner (lorentzPoint p) (lorentzPoint p) = 1 := by
    rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]
  have key : ∀ s : ℝ, s ^ 2 = c ^ 2 →
      formInner (lorentzPoint p + s • v) (lorentzPoint p + s • v) = 0 ∧
        IsConeForm (lorentzPoint p + s • v) := fun s hs => by
    have h0 : formInner (lorentzPoint p + s • v) (lorentzPoint p + s • v) = 0 := by
      have e : formInner (lorentzPoint p + s • v) (lorentzPoint p + s • v) =
          formInner (lorentzPoint p) (lorentzPoint p) + 2 * s * formInner (lorentzPoint p) v +
            s ^ 2 * formInner v v := by
        simp only [formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e, hp, h, hs, hc2]
      have := hn.ne
      field_simp
      ring
    have hpz : formInner (lorentzPoint p) (lorentzPoint p + s • v) = 1 := by
      have e : formInner (lorentzPoint p) (lorentzPoint p + s • v) =
          formInner (lorentzPoint p) (lorentzPoint p) + s * formInner (lorentzPoint p) v := by
        simp only [formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e, hp, h, mul_zero, add_zero]
    refine ⟨h0, ?_⟩
    set z := lorentzPoint p + s • v
    simp only [formInner] at h0
    have hz2 : z 2 ^ 2 + z 3 ^ 2 = z 0 * z 1 := by linarith
    have hz01 : 0 ≤ z 0 * z 1 := hz2 ▸ by positivity
    rcases lt_trichotomy (z 0 + z 1) 0 with ht | ht | ht
    · exfalso
      have hneg : IsConeForm (-z) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [Pi.neg_apply]; nlinarith
        · simp only [Pi.neg_apply]; nlinarith
        · simp only [Pi.neg_apply]; nlinarith
        · show 0 < -z 0 + -z 1; linarith
      have := formInner_pos (lorentzPoint_timelike p) hneg
      simp only [formInner, Pi.neg_apply] at this hpz
      linarith
    · exfalso
      have e : z 1 = -z 0 := by linarith
      rw [e] at hz2
      have z0 : z 0 = 0 := by nlinarith
      have z2 : z 2 = 0 := by nlinarith
      have z3 : z 3 = 0 := by nlinarith
      simp [formInner, e, z0, z2, z3] at hpz
    · exact ⟨by nlinarith, by nlinarith, hz2.le, ht⟩
  obtain ⟨h1, h1'⟩ := key c rfl
  obtain ⟨h2, h2'⟩ := key (-c) (by ring)
  refine ⟨_, _, h1', h2', h1, h2, fun x => ?_⟩
  have e : formInner (lorentzPoint p + c • v) x * formInner (lorentzPoint p + -c • v) x =
      formInner (lorentzPoint p) x ^ 2 - c ^ 2 * formInner v x ^ 2 := by
    simp only [formInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, hc2, one_div, div_eq_inv_mul]

/-- The product of a form orthogonal to a point with a null form is bounded by that of the
point. -/
theorem formInner_sq_le_of_orthogonal (p : UpperHalfSpace3) (θ : IdealSphere) {v : Fin 4 → ℝ}
    (h : formInner (lorentzPoint p) v = 0) :
    formInner v θ.1 ^ 2 ≤ -formInner v v * formInner (lorentzPoint p) θ.1 ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [formInner]
  obtain ⟨z, z', hz, hz', -, -, e⟩ := exists_nullForms p h hv
  have hn := neg_pos.2 (formInner_self_neg hv (lorentzPoint_timelike p) h)
  have := e θ.1 ▸ mul_nonneg (formInner_nonneg hz θ.isConeForm) (formInner_nonneg hz' θ.isConeForm)
  rw [sub_nonneg, div_le_iff₀ hn] at this
  linarith

/-- The bound is attained at finitely many ideal points only. -/
theorem finite_setOf_formInner_sq_eq (p : UpperHalfSpace3) {v : Fin 4 → ℝ}
    (h : formInner (lorentzPoint p) v = 0) (hv : v ≠ 0) :
    {θ : IdealSphere |
      formInner v θ.1 ^ 2 = -formInner v v * formInner (lorentzPoint p) θ.1 ^ 2}.Finite := by
  obtain ⟨z, z', hz, hz', h0, h0', e⟩ := exists_nullForms p h hv
  have hn := (neg_pos.2 (formInner_self_neg hv (lorentzPoint_timelike p) h)).ne'
  refine Set.Finite.of_finite_image (f := fun θ : IdealSphere => θ.1) ?_ Subtype.val_injective.injOn
  refine ((Set.finite_singleton ((2 / formTrace z') • z')).insert
    ((2 / formTrace z) • z)).subset ?_
  rintro _ ⟨θ, hθ, rfl⟩
  have := e θ.1
  rw [show formInner v θ.1 ^ 2 = _ from hθ, mul_div_cancel_left₀ _ hn, sub_self] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact .inl (eq_smul_of_formInner_eq_zero h0 hz.2.2.2.ne' h1)
  · exact .inr (eq_smul_of_formInner_eq_zero h0' hz'.2.2.2.ne' h1)

end Canon.UpperHalfSpace3

end
