import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.CuspLimit

/-!
# Barycentres high in a cusp with parabolic image

When the image of a parabolic element is parabolic, seen at its own fixed point as a translation of
the plane, the measures of the points high in the cusp give little mass to bounded sets of that
plane, uniformly in the centre. So the barycentres of those measures go up at the fixed point of
the image, uniformly in the base.

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.exists_height_lt_height_of_parabolic`
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal MatrixGroups

namespace Canon.UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- High in a cusp whose parabolic element has parabolic image the barycentre is high at the fixed
point of the image, uniformly in the base. -/
theorem IsBoundaryCoupling.exists_height_lt_height_of_parabolic (hP : IsBoundaryCoupling φ P)
    {F : UpperHalfSpace3 → UpperHalfSpace3} (hF : ∀ x, IsBarycentre (targetMeasure P x) (F x))
    (g g' : SL(2, ℂ)) (γ : Γ) {w w' : ℂ}
    (hγ : ∀ x : UpperHalfSpace3, (g⁻¹ • γ.1 x).base = (g⁻¹ • x).base + w ∧
      (g⁻¹ • γ.1 x).height = (g⁻¹ • x).height)
    (hw' : w' ≠ 0)
    (hγ' : ∀ x : UpperHalfSpace3, (g'⁻¹ • φ γ x).base = (g'⁻¹ • x).base + w' ∧
      (g'⁻¹ • φ γ x).height = (g'⁻¹ • x).height)
    (L : ℝ) :
    ∃ T, ∀ x : UpperHalfSpace3, T < (g⁻¹ • x).height → L < (g'⁻¹ • F x).height := by
  set G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 := IsometryEquiv.constSMul g⁻¹
  set G' : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 := IsometryEquiv.constSMul g'⁻¹
  have hw : w ≠ 0 := by
    rintro rfl
    have hfix : γ = 1 := by
      refine Subtype.ext (IsometryEquiv.ext fun x => ?_)
      obtain ⟨hb, hh⟩ := hγ x
      rw [add_zero] at hb
      exact (smul_left_cancel_iff g⁻¹).1 (UpperHalfSpace3.ext hb hh)
    have := (hγ' default).1
    rw [hfix, map_one] at this
    exact hw' (by simpa using this)
  set R := 3 * (|L| + 1)
  have hR : 0 < R := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / ‖w'‖)
  have hw'n : 0 < ‖w'‖ := norm_pos_iff.2 hw'
  refine ⟨8 * n * ‖w‖, fun x hx => lt_of_not_ge fun hge => ?_⟩
  set σ := targetMeasure P x
  have : IsProbabilityMeasure σ := hP.isProbabilityMeasure_targetMeasure x
  set y := F x
  set t := (G' y).height
  have ht : 0 < t := (G' y).height_pos
  have htL : t ≤ L := hge
  set Q : Set IdealSphere :=
    {η | formAction G' η.1 1 ≠ 0 ∧ ‖cuspBase G' η - (G' y).base‖ ≤ R}
  have hQ : MeasurableSet Q :=
    (((by fun_prop : Continuous fun η : IdealSphere => formAction G' η.1 1).measurable
      (measurableSet_singleton (0 : ℝ))).compl).inter
      (measurableSet_le ((measurable_cuspBase G').sub_const _).norm measurable_const)
  have hmeet : ∀ η (j k : ℤ), φ γ ^ j • η ∈ Q → φ γ ^ k • η ∈ Q → k - j < n := by
    intro η j k hj hk
    have hkj : φ γ ^ k • η = φ γ ^ (k - j) • φ γ ^ j • η := by
      rw [smul_smul, ← zpow_add, sub_add_cancel]
    have hb := (cuspBase_smul_of_translate (G := G') (e := φ γ ^ (k - j))
      (zpow_apply_of_translate hγ' (k - j)) (φ γ ^ j • η)).2 hj.1
    rw [← hkj] at hb
    have h : |((k - j : ℤ) : ℝ)| * ‖w'‖ ≤ 2 * R := by
      rw [← Complex.norm_intCast, ← norm_mul, two_mul]
      refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_sub_le _ _).trans (add_le_add hk.2 hj.2))
      rw [hb]; ring
    rw [← le_div_iff₀ hw'n] at h
    exact_mod_cast ((le_abs_self _).trans h).trans_lt hn
  have hmass : σ.real Q ≤ 1 / 4 := by
    have hh := (g⁻¹ • x).height_pos
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hP.targetMeasure_le_div_height (G := G) hw hγ hQ hmeet x)).trans ?_
    show 2 * n * ‖w‖ / (g⁻¹ • x).height ≤ 1 / 4
    rw [div_le_iff₀ hh]
    linarith
  set ξ := formAction G'⁻¹ ![1, 0, 0, 0]
  have hξ : ∀ v : Fin 4 → ℝ, formInner ξ v = formAction G' v 1 / 2 := fun v => by
    rw [← formInner_formAction G']
    have : formAction G' ξ = ![1, 0, 0, 0] := by
      simpa [ξ] using formAction_inv_apply G'⁻¹ ![1, 0, 0, 0]
    rw [this]
    simp [formInner]
  have hint : ∫ η, t * formAction G' η.1 1 / formInner (lorentzPoint y) η.1 ∂σ = 1 := by
    have h := (hF x).integral_formInner ξ
    simp only [hξ, formAction_lorentzPoint] at h
    have e : ∀ η : IdealSphere, t * formAction G' η.1 1 / formInner (lorentzPoint y) η.1 =
        2 * t * (formAction G' η.1 1 / 2 / formInner (lorentzPoint y) η.1) := fun η => by ring
    simp only [e, integral_const_mul]
    rw [show F x = y from rfl] at h
    rw [h]
    simp only [lorentzPoint_eq, t, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_one]
    field_simp
    exact div_self ht.ne'
  have hbound : ∀ η : IdealSphere, t * formAction G' η.1 1 / formInner (lorentzPoint y) η.1 ≤
      1 / 4 + Q.indicator (fun _ => 2) η := by
    intro η
    have hi : 0 ≤ Q.indicator (fun _ => (2 : ℝ)) η := indicator_nonneg (fun _ _ => zero_le_two) η
    rcases eq_or_ne (formAction G' η.1 1) 0 with h0 | h0
    · simp only [h0, mul_zero, zero_div]
      linarith
    rw [formInner_lorentzPoint_eq G' y h0]
    set N := Complex.normSq (cuspBase G' η - (G' y).base)
    have hN : 0 ≤ N := Complex.normSq_nonneg _
    have hd : 0 < N + t ^ 2 := by positivity
    have he : t * formAction G' η.1 1 / (formAction G' η.1 1 * (N + t ^ 2) / (2 * t)) =
        2 * t ^ 2 / (N + t ^ 2) := by field_simp
    rw [he, div_le_iff₀ hd]
    by_cases hη : η ∈ Q
    · rw [indicator_of_mem hη]
      nlinarith
    · rw [indicator_of_notMem hη, add_zero]
      have hlt : R < ‖cuspBase G' η - (G' y).base‖ := not_le.1 fun h => hη ⟨h0, h⟩
      have hN' : R ^ 2 ≤ N := by
        simp only [N, Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ hR.le hlt.le 2
      have hRt : 3 * t ≤ R := by simp only [R]; linarith [le_abs_self L]
      nlinarith [pow_le_pow_left₀ (by positivity) hRt 2]
  have hc : Continuous fun η : IdealSphere =>
      t * formAction G' η.1 1 / formInner (lorentzPoint y) η.1 := by
    fun_prop (disch := exact fun η => (η.formInner_pos y).ne')
  have h2 : Integrable (fun η => Q.indicator (fun _ => (2 : ℝ)) η) σ :=
    (integrable_const _).indicator hQ
  have h := integral_mono (IdealSphere.integrable_of_continuous hc)
    ((integrable_const (1 / 4 : ℝ)).fun_add h2) hbound
  rw [hint, integral_add (integrable_const _) h2, integral_indicator_const _ hQ, integral_const,
    probReal_univ, one_smul, smul_eq_mul] at h
  linarith

end Canon.UpperHalfSpace3

end
