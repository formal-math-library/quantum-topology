import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphere

/-!
# The action on the sphere at infinity

The isometries that fix `(0, 1)` act transitively on the sphere at infinity, and only the identity
fixes every point of it. A dilation keeps the two ideal ends of the vertical axis, with inverse
multipliers, and a matrix keeps the upper end exactly when it is upper triangular.

## Main results

* `Canon.UpperHalfSpace3.IdealSphere.exists_smul_eq`
* `Canon.UpperHalfSpace3.IdealSphere.eq_one_of_forall_smul_eq`
-/

noncomputable section

open Matrix Set
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3

/-- The isometry of a special linear matrix acts on forms by congruence. -/
theorem formAction_toIsometryEquiv (g : SL(2, ℂ)) (x : Fin 4 → ℝ) :
    formAction (toIsometryEquiv g) x = congrMatrix g *ᵥ x := by
  have h : (formAction (toIsometryEquiv g) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) =
      Matrix.toLin' (congrMatrix g) := formMap_ext fun p => by
    rw [ContinuousLinearMap.coe_coe, formAction_lorentzPoint, toIsometryEquiv_apply,
      lorentzPoint_smul, Matrix.toLin'_apply]
  exact (LinearMap.congr_fun h x).trans (Matrix.toLin'_apply _ _)

namespace IdealSphere

/-- The ideal point at the top of the vertical axis, `(2, 0, 0, 0)`. -/
def top : IdealSphere :=
  ⟨![2, 0, 0, 0], by simp [formInner], by simp [formTrace]⟩

/-- A rotation about `(0, 1)` carries the top of the vertical axis to any ideal point. -/
theorem exists_smul_top (θ : IdealSphere) :
    ∃ g : SL(2, ℂ), g • (default : UpperHalfSpace3) = default ∧
      toIsometryEquiv g • top = θ := by
  have h0 : 0 ≤ θ.1 0 := θ.isConeForm.1
  have ht : θ.1 0 + θ.1 1 = 2 := θ.2.2
  have hn : θ.1 2 ^ 2 + θ.1 3 ^ 2 = θ.1 0 * θ.1 1 := by
    have h := θ.2.1
    simp only [formInner] at h
    linarith
  -- the first column of the rotation: a unit vector `v` with `2 v vᴴ` the form of `θ`
  obtain ⟨α, β, hαβ, ha, hb, hc⟩ : ∃ α β : ℂ, α * conj α + β * conj β = 1 ∧
      2 * (α * conj α) = θ.1 0 ∧ 2 * (β * conj β) = θ.1 1 ∧
      2 * (α * conj β) = ⟨θ.1 2, θ.1 3⟩ := by
    rcases h0.eq_or_lt with h | h
    · refine ⟨0, 1, by simp, by simp [← h], ?_, ?_⟩
      · rw [map_one, mul_one, mul_one]
        exact_mod_cast (show (2 : ℝ) = θ.1 1 by linarith)
      · rw [← h, zero_mul] at hn
        have h2 : θ.1 2 = 0 := by nlinarith
        have h3 : θ.1 3 = 0 := by nlinarith
        simp [Complex.ext_iff, h2, h3]
    · have hs : (√(θ.1 0 / 2)) ^ 2 = θ.1 0 / 2 := Real.sq_sqrt (by positivity)
      set r := √(θ.1 0 / 2)
      have hr : r ≠ 0 := fun hr => by rw [hr] at hs; linarith
      refine ⟨r, ⟨θ.1 2, -θ.1 3⟩ / (2 * r), ?_, ?_, ?_, ?_⟩
      · rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, Complex.ofReal_eq_one,
          Complex.normSq_div]
        simp [Complex.normSq_apply]
        field_simp
        nlinarith
      · rw [Complex.mul_conj]
        simp [Complex.normSq_apply, Complex.ext_iff]
        nlinarith
      · rw [Complex.mul_conj, Complex.normSq_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_mul]
        norm_cast
        simp [Complex.normSq_apply]
        field_simp
        nlinarith
      · rw [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
        field_simp
        simp [Complex.ext_iff]
        constructor <;> field_simp
  let g : SL(2, ℂ) := ⟨!![α, -conj β; β, conj α], by
    rw [Matrix.det_fin_two_of]; linear_combination hαβ⟩
  have hg : formAction (toIsometryEquiv g) top.1 = θ.1 := by
    rw [formAction_toIsometryEquiv, congrMatrix_mulVec]
    have e : (g : Matrix (Fin 2) (Fin 2) ℂ) * coordForm top.1 * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        coordForm θ.1 := by
      have hd : 2 * (β * conj α) = (⟨θ.1 2, -θ.1 3⟩ : ℂ) := by
        have := congrArg conj hc
        simp only [map_mul, map_ofNat, Complex.conj_conj] at this
        rw [mul_comm β, this]
        rfl
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g, top, coordForm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          show (⟨0, 0⟩ : ℂ) = 0 from rfl] <;>
        first
          | linear_combination ha
          | linear_combination hb
          | linear_combination hc
          | linear_combination hd
    rw [e, formCoords_coordForm]
  refine ⟨g, smul_default_of_mul_conjTranspose ?_, Subtype.ext ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      first
        | linear_combination hαβ
        | ring
  · rw [coe_smul, hg, θ.2.2, div_self two_ne_zero, one_smul]

/-- The isometries fixing `(0, 1)` act transitively on the sphere at infinity. -/
theorem exists_smul_eq (θ η : IdealSphere) :
    ∃ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, e default = default ∧ e • θ = η := by
  obtain ⟨g, hg, hgθ⟩ := exists_smul_top θ
  obtain ⟨h, hh, hhη⟩ := exists_smul_top η
  refine ⟨toIsometryEquiv (h * g⁻¹), ?_, ?_⟩
  · rw [toIsometryEquiv_apply, mul_smul, inv_smul_eq_iff.2 hg.symm, hh]
  · rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff.2 hgθ.symm, hhη]

/-- Only the identity fixes every ideal point. -/
theorem eq_one_of_forall_smul_eq {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (h : ∀ θ : IdealSphere, e • θ = θ) : e = 1 := by
  let pt : ℝ → ℝ → ℝ → ℝ → Fin 4 → ℝ := fun a b c d => ![a, b, c, d]
  have key : ∀ x : Fin 4 → ℝ, formInner x x = 0 → formTrace x = 2 →
      ∃ c : ℝ, 0 < c ∧ formAction e x = c • x := fun x h₁ h₂ =>
    exists_formAction_eq_smul (h ⟨x, h₁, h₂⟩)
  obtain ⟨n, hn, eN⟩ := key (pt 2 0 0 0) (by simp [pt, formInner]) (by simp [pt, formTrace])
  obtain ⟨s, hs, eS⟩ := key (pt 0 2 0 0) (by simp [pt, formInner]) (by simp [pt, formTrace])
  obtain ⟨p, hp, eP⟩ := key (pt 1 1 1 0) (by simp [pt, formInner]) (by norm_num [pt, formTrace])
  obtain ⟨q, hq, eQ⟩ := key (pt 1 1 0 1) (by simp [pt, formInner]) (by norm_num [pt, formTrace])
  have pair {x y : Fin 4 → ℝ} {a b : ℝ} (hx : formAction e x = a • x)
      (hy : formAction e y = b • y) (hxy : formInner x y ≠ 0) : a * b = 1 := by
    have := formInner_formAction e x y
    rw [hx, hy, formInner_smul_smul] at this
    exact (mul_eq_right₀ hxy).1 this
  have hns := pair eN eS (by simp [pt, formInner])
  have hnp := pair eN eP (by simp [pt, formInner])
  have hsp := pair eS eP (by simp [pt, formInner])
  have hnq := pair eN eQ (by simp [pt, formInner])
  have hn1 : n = 1 := by
    have : n * n = 1 := by
      have hsp' : s = n := mul_right_cancel₀ hp.ne' (hsp.trans hnp.symm)
      rwa [hsp'] at hns
    nlinarith
  subst hn1
  rw [one_mul] at hns hnp hnq
  subst hns hnp hnq
  rw [one_smul] at eN eS eP eQ
  have hfix : ∀ x : Fin 4 → ℝ, formAction e x = x := fun x => by
    have hx : x = ((x 0 - x 2 - x 3) / 2) • pt 2 0 0 0 + ((x 1 - x 2 - x 3) / 2) • pt 0 2 0 0 +
        x 2 • pt 1 1 1 0 + x 3 • pt 1 1 0 1 := by
      funext k
      fin_cases k <;> simp [pt] <;> ring
    rw [hx, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, eN, eS, eP, eQ]
  refine IsometryEquiv.ext fun x => ?_
  have := formInner_lorentzPoint (e x) x
  rw [← formAction_lorentzPoint, hfix, formInner_lorentzPoint, dist_self, Real.cosh_zero] at this
  exact dist_eq_zero.1 (Real.cosh_strictMonoOn.injOn dist_nonneg (le_refl (0 : ℝ))
    (this.symm.trans Real.cosh_zero.symm))

end IdealSphere

/-- An isometry that intertwines two others carries multipliers of the one to the other. -/
theorem formAction_smul_of_semiconj {v e e' : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (h : v * e = e' * v) {θ : IdealSphere} {r : ℝ} (he : formAction e θ.1 = r • θ.1) :
    formAction e' (v • θ).1 = r • (v • θ).1 := by
  have hc : formAction v (formAction e θ.1) = formAction e' (formAction v θ.1) := by
    have := congrArg (fun g => formAction g θ.1) h
    simp only [map_mul] at this
    exact this
  rw [IdealSphere.coe_smul, map_smul, ← hc, he, map_smul, smul_comm]

/-- The ideal point over the origin. -/
def idealOrigin : IdealSphere :=
  ⟨![0, 2, 0, 0], by simp [formInner], by simp [formTrace]⟩

/-- The two ideal points of the vertical axis differ. -/
theorem top_ne_idealOrigin : IdealSphere.top ≠ idealOrigin := fun h => by
  simpa [IdealSphere.top, idealOrigin] using congrFun (congrArg Subtype.val h) 0

/-- A dilation keeps the ideal ends of the vertical axis, with inverse multipliers. -/
theorem formAction_dilationMatrix (a : ℂˣ) :
    formAction (toIsometryEquiv (dilationMatrix a)) IdealSphere.top.1 =
        Complex.normSq a • IdealSphere.top.1 ∧
      formAction (toIsometryEquiv (dilationMatrix a)) idealOrigin.1 =
        (Complex.normSq a)⁻¹ • idealOrigin.1 := by
  set r := Complex.normSq a with hr
  have hr0 : 0 < r := Complex.normSq_pos.2 a.ne_zero
  set A := formAction (toIsometryEquiv (dilationMatrix a))
  have key : ∀ t : ℝ, 0 < t → t • A IdealSphere.top.1 + t⁻¹ • A idealOrigin.1 =
      (r * t) • IdealSphere.top.1 + (r * t)⁻¹ • idealOrigin.1 := by
    intro t ht
    have hP : ∀ (s : ℝ) (hs : 0 < s), lorentzPoint ⟨0, s, hs⟩ =
        (2 : ℝ)⁻¹ • (s • IdealSphere.top.1 + s⁻¹ • idealOrigin.1) := fun s hs => by
      rw [lorentzPoint_eq]
      funext i
      fin_cases i <;> simp [IdealSphere.top, idealOrigin] <;> field_simp
    have hq : toIsometryEquiv (dilationMatrix a) ⟨0, t, ht⟩ = ⟨0, r * t, mul_pos hr0 ht⟩ := by
      rw [toIsometryEquiv_apply]
      ext1 <;> simp [dilationMatrix_smul_base, dilationMatrix_smul_height, hr]
    have := formAction_lorentzPoint (toIsometryEquiv (dilationMatrix a)) ⟨0, t, ht⟩
    rw [hq, hP, hP, map_smul, map_add, map_smul, map_smul] at this
    exact smul_right_injective _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) this
  have h1 := key 1 one_pos
  have h2 := key 2 two_pos
  constructor <;> funext i <;>
    have e1 := congrFun h1 i <;> have e2 := congrFun h2 i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_inv] at e1 e2 ⊢ <;> linarith

/-- Upper triangular matrices fix the ideal point at the top of the vertical axis. -/
theorem toIsometryEquiv_smul_top {A : SL(2, ℂ)} (hA : A 1 0 = 0) :
    toIsometryEquiv A • IdealSphere.top = IdealSphere.top := by
  have hd : A 0 0 ≠ 0 := fun h0 => by
    have h := A.det_coe
    rw [Matrix.det_fin_two, hA, h0] at h
    simp at h
  have hn : 0 < Complex.normSq (A 0 0) := Complex.normSq_pos.2 hd
  have hform : formAction (toIsometryEquiv A) IdealSphere.top.1 =
      Complex.normSq (A 0 0) • IdealSphere.top.1 := by
    rw [formAction_toIsometryEquiv, congrMatrix_mulVec]
    ext k
    fin_cases k <;>
      simp [IdealSphere.top, formCoords, coordForm, Matrix.mul_apply, Fin.sum_univ_two, hA,
        Complex.normSq_apply]
    ring
  exact IdealSphere.smul_eq_of_formAction_eq hn.ne' hform

/-- A matrix that fixes the top of the vertical axis is upper triangular. -/
theorem apply_one_zero_eq_zero_of_smul_top {A : SL(2, ℂ)}
    (h : toIsometryEquiv A • IdealSphere.top = IdealSphere.top) : A 1 0 = 0 := by
  obtain ⟨c, -, hc⟩ := IdealSphere.exists_formAction_eq_smul h
  rw [formAction_toIsometryEquiv, congrMatrix_mulVec] at hc
  have h1 := congrFun hc 1
  simp [IdealSphere.top, coordForm, formCoords, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two] at h1
  exact Complex.normSq_eq_zero.1 (by rw [Complex.normSq_apply]; linarith)

end Canon.UpperHalfSpace3

end
