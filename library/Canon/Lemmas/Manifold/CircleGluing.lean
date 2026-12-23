/-
Two surfaces glued along circles are glued along annuli.
-/
import Canon.Lemmas.Manifold.BallStretch
import Canon.Lemmas.Sutured.Slides.Realise.PlanarReparam

/-!
# Gluing along circles and along annuli

Let two maps of the plane into a surface have the same image of the unit circle and map its outside
to different sides.  After changes of coordinates in the plane they agree, up to the inversion
`z ↦ z⁻¹`, on the annulus `1 / 2 < ‖z‖ < 2`.

## Main results

* `Manifold.exists_annulus_of_circle`.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Manifold

/-- A diffeomorphism of the line with compact support that multiplies `[-1, 1]` by `a`. -/
theorem exists_lineScale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ φ : ℝ ≃ₘ[ℝ] ℝ, (∀ t, |t| ≤ 1 → φ t = a * t) ∧ (∀ t, 0 < φ t ↔ 0 < t) ∧
      ∀ t, 2 ≤ |t| → φ t = t := by
  obtain ⟨R, hc, hR, hout, -, -⟩ := exists_radialStretch (E := ℝ) ha ha1 one_lt_two
  have hR' (t : ℝ) (ht : |t| ≤ a) : R t = t / a := by
    rw [hR t ht, smul_eq_mul]
    ring
  refine ⟨R.symm, fun t ht => ?_, fun t => ?_, fun t ht => ?_⟩
  · refine (R.toEquiv.symm_apply_eq).2 ?_
    show t = R (a * t)
    rw [hR' _ (by rw [abs_mul, abs_of_pos ha]; exact mul_le_of_le_one_right ha.le ht)]
    field_simp
  · obtain ⟨c, hc0, hc1⟩ := hc (R.symm t)
    rw [R.apply_symm_apply, smul_eq_mul] at hc1
    rw [hc1, mul_pos_iff_of_pos_left hc0, ← hc1]
  · exact (R.toEquiv.symm_apply_eq).2 (hout t ht).symm

/-- A point that is not the origin in polar coordinates with a logarithmic radius. -/
theorem exists_eq_exp_mul {z : ℂ} (hz : z ≠ 0) :
    ∃ (u : Circle) (t : ℝ), z = Real.exp t * u ∧ ‖z‖ = Real.exp t := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ⟨⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by simp [hz])⟩, Real.log ‖z‖, ?_,
    (Real.exp_log hn).symm⟩
  rw [Real.exp_log hn]
  exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hn.ne')).symm

/-- A diffeomorphism of the plane that multiplies the logarithm of the distance from the origin by
`a` near the unit circle. -/
theorem exists_logScale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∃ ρ : ℂ ≃ₘ[ℝ] ℂ,
    (∀ (u : Circle) (t : ℝ), |t| ≤ 1 → ρ (Real.exp t * u) = Real.exp (a * t) * u) ∧
    (∀ z, ‖ρ z‖ < 1 ↔ ‖z‖ < 1) ∧ (∀ z, ‖ρ z‖ ≤ 1 ↔ ‖z‖ ≤ 1) ∧
    (∀ z, ‖z‖ ≤ 2 → ‖ρ z‖ < Real.exp a) ∧ ∀ z, 1 / 2 ≤ ‖z‖ → Real.exp (-a) < ‖ρ z‖ := by
  obtain ⟨φ, hφ, hφ0, hout⟩ := exists_lineScale ha ha1
  obtain ⟨ρ, hρ, hρ'⟩ := exists_diffeomorph_comp_eq (q := shellMap 0 Real.exp)
    (injective_shellMap Real.exp_injective Real.exp_pos)
    (isLocalDiffeomorph_shellMap Real.contDiff_exp Real.exp_pos fun t => by simp)
    ((isCompact_univ (X := Circle)).prod (isCompact_Icc (a := -2) (b := 2)))
    ((Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr φ) fun q hq => Prod.ext rfl (hout _ (by
      by_contra h
      exact hq ⟨mem_univ _, (abs_lt.1 (not_le.1 h)).1.le, (abs_lt.1 (not_le.1 h)).2.le⟩))
  have hρ (u : Circle) (t : ℝ) : ρ (Real.exp t * u) = Real.exp (φ t) * u := by
    have h := hρ (u, t)
    simpa [shellMap] using h
  have h0 : ρ 0 = 0 := hρ' 0 fun ⟨q, hq⟩ => by simp [shellMap] at hq
  have hlt (t : ℝ) : φ t < 0 ↔ t < 0 := by
    have h1 : φ t = 0 ↔ t = 0 := by
      have h2 : φ 0 = 0 := by simpa using hφ 0 (by simp)
      exact ⟨fun h => φ.injective (h.trans h2.symm), fun h => h ▸ h2⟩
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, hφ0, not_lt, Ne, h1]
  have hn (z : ℂ) : (‖z‖ = 0 ∧ ‖ρ z‖ = 0) ∨ ∃ t, ‖z‖ = Real.exp t ∧ ‖ρ z‖ = Real.exp (φ t) := by
    rcases eq_or_ne z 0 with rfl | h
    · exact .inl ⟨norm_zero, by rw [h0, norm_zero]⟩
    · obtain ⟨u, t, hu, ht⟩ := exists_eq_exp_mul h
      refine .inr ⟨t, ht, ?_⟩
      rw [hu, hρ, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hlog : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos two_pos (one_lt_two (α := ℝ)).ne']
  refine ⟨ρ, fun u t ht => by rw [hρ, hφ t ht], fun z => ?_, fun z => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  all_goals obtain ⟨h, h'⟩ | ⟨t, h, h'⟩ := hn z
  all_goals rw [h']
  · rw [h]
  · rw [h, Real.exp_lt_one_iff, Real.exp_lt_one_iff, hlt]
  · rw [h]
  · rw [h, Real.exp_le_one_iff, Real.exp_le_one_iff, ← not_lt, hφ0, not_lt]
  · exact Real.exp_pos a
  · rw [h, ← Real.le_log_iff_exp_le two_pos] at hz
    refine Real.exp_lt_exp.2 ?_
    rcases le_total 0 t with h0 | h0
    · rw [hφ t (abs_le.2 ⟨by linarith, by linarith⟩)]
      exact mul_lt_of_lt_one_right ha (hz.trans_lt hlog)
    · exact (not_lt.1 ((hφ0 t).not.2 h0.not_gt)).trans_lt ha
  · norm_num [h] at hz
  · rw [h, one_div, ← Real.log_le_iff_le_exp (by norm_num), Real.log_inv] at hz
    refine Real.exp_lt_exp.2 ?_
    rcases le_total t 0 with h0 | h0
    · rw [hφ t (abs_le.2 ⟨by linarith, by linarith⟩)]
      nlinarith
    · exact (neg_neg_of_pos ha).trans_le (not_lt.1 ((hlt t).not.2 h0.not_gt))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S] {F F₀ : ℂ → S} {r : ℝ}

/-- Two maps of an annulus that have the same image of the unit circle, with the outsides on
different sides, agree near this circle up to inversion, after a diffeomorphism of the plane with
support in the annulus and possibly complex conjugation. -/
theorem exists_circle_straighten (hr : 1 < r)
    (hF : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) J ∞ F {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r})
    (hFi : InjOn F {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r})
    (hF₀ : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) J ∞ F₀ {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r})
    (hF₀i : InjOn F₀ {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r}) (hcore : F '' sphere 0 1 = F₀ '' sphere 0 1)
    (hside : ∀ z w, 1 < ‖z‖ → ‖z‖ < r → 1 < ‖w‖ → ‖w‖ < r → F z ≠ F₀ w) :
    ∃ (T κ : ℂ ≃ₘ[ℝ] ℂ) (a : ℝ), 0 < a ∧ a ≤ 1 ∧ Real.exp a < r ∧ (∀ z, ‖κ z‖ = ‖z‖) ∧
      (∀ w, (‖T w‖ < r ↔ ‖w‖ < r) ∧ (r⁻¹ < ‖T w‖ ↔ r⁻¹ < ‖w‖) ∧ (‖T w‖ < 1 ↔ ‖w‖ < 1) ∧
        (‖T w‖ ≤ 1 ↔ ‖w‖ ≤ 1)) ∧
      ∀ w, Real.exp (-a) ≤ ‖w‖ → ‖w‖ ≤ Real.exp a → F (T w) = F₀ (κ w⁻¹) := by
  have hr0 : 0 < r := one_pos.trans hr
  obtain ⟨σ, hσ, hσd, hσ0, hσm, hσb⟩ := Sutured.Slides.exists_squashedRadius 0 (Real.log_pos hr)
  have hσd' (t : ℝ) : HasDerivAt σ (deriv σ t) t :=
    (hσ.differentiable (by simp) t).hasDerivAt
  have hrad (c : ℝ) (hc : c = 1 ∨ c = -1) :
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
          (shellMap 0 fun t => Real.exp (c * σ t)) ∧
        Injective (shellMap 0 fun t => Real.exp (c * σ t)) ∧
        (∀ q : Circle × ℝ, ‖shellMap 0 (fun t => Real.exp (c * σ t)) q‖ =
          Real.exp (c * σ q.2)) ∧
        ∀ q : Circle × ℝ, shellMap 0 (fun t => Real.exp (c * σ t)) q ∈
          {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r} := by
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    have hn (q : Circle × ℝ) : ‖shellMap 0 (fun t => Real.exp (c * σ t)) q‖ =
        Real.exp (c * σ q.2) := by
      simpa using norm_shellMap_sub (w := 0) (h := fun t => Real.exp (c * σ t)) (q := q)
        (Real.exp_pos _).le
    refine ⟨isLocalDiffeomorph_shellMap (Real.contDiff_exp.comp (contDiff_const.mul hσ))
      (fun t => Real.exp_pos _) fun t => ?_, injective_shellMap (fun t t' h =>
        hσm.injective (mul_left_cancel₀ hc0 (Real.exp_injective h))) fun t => Real.exp_pos _, hn,
      fun q => ?_⟩
    · rw [((hσd' t).const_mul c).exp.deriv]
      exact mul_ne_zero (Real.exp_pos _).ne' (mul_ne_zero hc0 (hσd t).ne')
    · show r⁻¹ < ‖_‖ ∧ ‖_‖ < r
      rw [hn, ← Real.exp_log hr0, ← Real.exp_neg, Real.exp_lt_exp, Real.exp_lt_exp]
      have := hσb q.2
      rcases hc with rfl | rfl <;> constructor <;> linarith
  obtain ⟨hZl, hZi, hZn, hZA⟩ := hrad 1 (.inl rfl)
  obtain ⟨hYl, hYi, hYn, hYA⟩ := hrad (-1) (.inr rfl)
  set Z : Circle × ℝ → ℂ := shellMap 0 fun t => Real.exp (1 * σ t) with hZ
  set Y : Circle × ℝ → ℂ := shellMap 0 fun t => Real.exp (-1 * σ t) with hY
  have hcirc {z : ℂ} : z ∈ sphere (0 : ℂ) 1 ↔ ‖z‖ = 1 := mem_sphere_zero_iff_norm
  have hZ0 (u : Circle) : Z (u, 0) = u := by simp [hZ, shellMap, hσ0]
  have hY0 (u : Circle) : Y (u, 0) = u := by simp [hY, shellMap, hσ0]
  obtain ⟨Γ, κ, s, ε, R, hκ, hs, hε, hΓR, hΓpos, hΓ⟩ := exists_band_straighten
    (fun q => (hZl q).comp J S (hF ⟨Z q, hZA q⟩)) (fun q q' h => hZi (hFi (hZA q) (hZA q') h))
    (fun q => (hYl q).comp J S (hF₀ ⟨Y q, hYA q⟩)) (fun q q' h => hYi (hF₀i (hYA q) (hYA q') h))
    fun u => by
      obtain ⟨w, hw, hwu⟩ := hcore.subset (mem_image_of_mem F (hcirc.2 (Circle.norm_coe u)))
      let v : Circle := ⟨w, hw⟩
      exact ⟨v, (congrArg F (hZ0 u)).trans (hwu.symm.trans (congrArg F₀ (hY0 v)).symm)⟩
  obtain ⟨T, hTZ, hTout⟩ := exists_diffeomorph_comp_eq hZi hZl
    ((isCompact_univ (X := Circle)).prod (isCompact_Icc (a := -R) (b := R))) Γ fun q hq =>
      hΓR q (by
        by_contra h
        exact hq ⟨mem_univ _, (abs_lt.1 (not_le.1 h)).1.le, (abs_lt.1 (not_le.1 h)).2.le⟩)
  have hσpos (t : ℝ) : 0 < σ t ↔ 0 < t := by simpa [hσ0] using hσm.lt_iff_lt (a := 0) (b := t)
  -- the outsides are on different sides
  obtain rfl : s = 1 := hs.resolve_right fun h => by
    have h1 := hΓ 1 (ε / 2) (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε)
    refine hside _ _ ?_ (hZA _).2 ?_ (hYA _).2 h1
    · rw [hZn, one_mul, Real.one_lt_exp_iff, hσpos, ← hΓpos]
      exact half_pos hε
    · rw [hYn, Real.one_lt_exp_iff, h]
      have h2 : σ (-1 * (ε / 2)) < σ 0 := hσm (by linarith)
      linarith
  have hΓ (u : Circle) (t : ℝ) (ht : |t| < ε) : F (Z (Γ (u, t))) = F₀ (Y (κ u, t)) := by
    simpa using hΓ u t ht
  -- the unit circle is carried to itself
  have hΓ0 (u : Circle) : F (Z (Γ (u, 0))) = F₀ (κ u) :=
    (hΓ u 0 (by simpa using hε)).trans (congrArg F₀ (hY0 _))
  have hσz (t : ℝ) : σ t = 0 ↔ t = 0 :=
    ⟨fun h => hσm.injective (h.trans hσ0.symm), fun h => h ▸ hσ0⟩
  have hsphere (q : Circle × ℝ) : Z q ∈ sphere 0 1 ↔ q.2 = 0 := by
    rw [hcirc, hZn, one_mul, Real.exp_eq_one_iff, hσz]
  have hcirc' : sphere (0 : ℂ) 1 ⊆ {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r} := fun z hz => by
    have h := hcirc.1 hz
    exact ⟨by rw [h]; exact inv_lt_one_of_one_lt₀ hr, by rwa [h]⟩
  have hκs : Surjective κ := by
    rcases hκ with rfl | rfl
    · exact surjective_id
    · exact inv_surjective
  have hΓz (q : Circle × ℝ) : (Γ q).2 = 0 ↔ q.2 = 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨v, hv, hvq⟩ := hcore.subset (mem_image_of_mem F ((hsphere _).2 h))
      obtain ⟨u, hu⟩ := hκs ⟨v, hv⟩
      have h1 : F (Z (Γ (u, 0))) = F (Z (Γ q)) := by
        rw [hΓ0, hu]
        exact hvq
      rw [← Γ.injective (hZi (hFi (hZA _) (hZA _) h1))]
    · obtain ⟨u, t⟩ := q
      obtain rfl : t = 0 := h
      obtain ⟨w, hw, hwu⟩ := hcore.symm.subset
        (mem_image_of_mem F₀ (hcirc.2 (Circle.norm_coe (κ u))))
      rw [← hΓ0] at hwu
      rw [← hsphere, ← hFi (hcirc' hw) (hZA _) hwu]
      exact hw
  -- the values on the annulus
  obtain ⟨c, hcn, hc⟩ : ∃ c : ℂ ≃ₘ[ℝ] ℂ, (∀ z, ‖c z‖ = ‖z‖) ∧
      ∀ (u : Circle) (t : ℝ), Y (κ u, t) = c (Z (u, t))⁻¹ := by
    rcases hκ with rfl | rfl
    · refine ⟨Complex.conjCLE.toDiffeomorph, fun z => Complex.norm_conj z, fun u t => ?_⟩
      show Y (u, t) = starRingEnd ℂ (Z (u, t))⁻¹
      rw [map_inv₀]
      simp [hY, hZ, shellMap, -Complex.ofReal_exp, Real.exp_neg, ← Circle.coe_inv_eq_conj, mul_comm]
    · refine ⟨Diffeomorph.refl _ _ _, fun z => rfl, fun u t => ?_⟩
      show Y (u⁻¹, t) = (Z (u, t))⁻¹
      simp [hY, hZ, shellMap, Real.exp_neg, mul_comm]
  have hpos : 0 < σ (ε / 2) := (hσpos _).2 (half_pos hε)
  have hneg : σ (-(ε / 2)) < 0 := hσ0 ▸ hσm (neg_neg_of_pos (half_pos hε))
  have ha : min 1 (min (σ (ε / 2)) (-σ (-(ε / 2)))) ≤ σ (ε / 2) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have ha' : min 1 (min (σ (ε / 2)) (-σ (-(ε / 2)))) ≤ -σ (-(ε / 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨T, c, min 1 (min (σ (ε / 2)) (-σ (-(ε / 2)))),
    lt_min one_pos (lt_min hpos (neg_pos.2 hneg)), min_le_left _ _, ?_, hcn, fun w => ?_,
    fun w hw hw' => ?_⟩
  · rw [← Real.lt_log_iff_exp_lt hr0]
    linarith [(hσb (ε / 2)).2]
  · by_cases h : w ∈ range Z
    · obtain ⟨q, rfl⟩ := h
      have hσneg (t : ℝ) : σ t < 0 ↔ t < 0 := by
        simpa [hσ0] using hσm.lt_iff_lt (a := t) (b := 0)
      rw [hTZ]
      refine ⟨iff_of_true (hZA _).2 (hZA _).2, iff_of_true (hZA _).1 (hZA _).1, ?_, ?_⟩
      · rw [hZn, hZn, one_mul, one_mul, Real.exp_lt_one_iff, Real.exp_lt_one_iff, hσneg, hσneg,
          lt_iff_le_and_ne, lt_iff_le_and_ne, ← not_lt, ← not_lt, ← hΓpos, Ne, Ne, hΓz]
      · rw [hZn, hZn, one_mul, one_mul, Real.exp_le_one_iff, Real.exp_le_one_iff, ← not_lt,
          ← not_lt, hσpos, hσpos, ← hΓpos]
    · rw [hTout w h]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  · obtain ⟨u, t, rfl, ht⟩ := exists_eq_exp_mul (z := w) (by
      rintro rfl
      rw [norm_zero] at hw
      exact (Real.exp_pos _).not_ge hw)
    rw [ht, Real.exp_le_exp] at hw hw'
    obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc (by linarith) (hσ.continuous.continuousOn)
      (show t ∈ Icc (σ (-(ε / 2))) (σ (ε / 2)) from ⟨by linarith, by linarith⟩)
    have h1 : (Real.exp (σ t') : ℂ) * u = Z (u, t') := by simp [hZ, shellMap]
    rw [h1, hTZ, hΓ u t' ((abs_le.2 ht').trans_lt (half_lt_self hε)), hc]

/-- **Gluing along circles is gluing along annuli.**  Let `F` and `F₀` be injective local
diffeomorphisms from an annulus about the unit circle, with the same image of this circle and with
disjoint images of the outside.  Then there are diffeomorphisms `G` and `G₀` of the plane, which
preserve the circle and its sides and keep the disc of radius `2` and the outside of the disc of
radius `1 / 2` near the disc and its outside, with `F (G z) = F₀ (G₀ z⁻¹)` for
`1 / 2 < ‖z‖ < 2`. -/
theorem exists_annulus_of_circle (hr : 1 < r)
    (hF : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) J ∞ F {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r})
    (hFi : InjOn F {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r})
    (hF₀ : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) J ∞ F₀ {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r})
    (hF₀i : InjOn F₀ {z | r⁻¹ < ‖z‖ ∧ ‖z‖ < r}) (hcore : F '' sphere 0 1 = F₀ '' sphere 0 1)
    (hside : ∀ z w, 1 < ‖z‖ → ‖z‖ < r → 1 < ‖w‖ → ‖w‖ < r → F z ≠ F₀ w) :
    ∃ G G₀ : ℂ ≃ₘ[ℝ] ℂ,
      (∀ z, (‖z‖ ≤ 2 → ‖G z‖ < r) ∧ (1 / 2 ≤ ‖z‖ → r⁻¹ < ‖G z‖) ∧ (‖G z‖ < 1 ↔ ‖z‖ < 1) ∧
        (‖G z‖ ≤ 1 ↔ ‖z‖ ≤ 1)) ∧
      (∀ z, (‖z‖ ≤ 2 → ‖G₀ z‖ < r) ∧ (1 / 2 ≤ ‖z‖ → r⁻¹ < ‖G₀ z‖) ∧ (‖G₀ z‖ < 1 ↔ ‖z‖ < 1) ∧
        (‖G₀ z‖ ≤ 1 ↔ ‖z‖ ≤ 1)) ∧
      ∀ z, 1 / 2 < ‖z‖ → ‖z‖ < 2 → F (G z) = F₀ (G₀ z⁻¹) := by
  obtain ⟨T, c, a, ha, ha1, har, hc, hT, hFT⟩ :=
    exists_circle_straighten hr hF hFi hF₀ hF₀i hcore hside
  obtain ⟨ρ, hρ, hρ1, hρ1', hρ2, hρ2'⟩ := exists_logScale ha ha1
  have har' : r⁻¹ < Real.exp (-a) := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos a) har
  refine ⟨ρ.trans T, ρ.trans c, fun z => ⟨fun hz => (hT _).1.2 ((hρ2 z hz).trans har),
    fun hz => (hT _).2.1.2 (har'.trans (hρ2' z hz)), (hT _).2.2.1.trans (hρ1 z),
    (hT _).2.2.2.trans (hρ1' z)⟩, fun z => ?_, fun z hz hz' => ?_⟩
  · show (_ → ‖c (ρ z)‖ < r) ∧ (_ → r⁻¹ < ‖c (ρ z)‖) ∧ (‖c (ρ z)‖ < 1 ↔ _) ∧ (‖c (ρ z)‖ ≤ 1 ↔ _)
    rw [hc]
    exact ⟨fun hz => (hρ2 z hz).trans har, fun hz => har'.trans (hρ2' z hz), hρ1 z, hρ1' z⟩
  · show F (T (ρ z)) = F₀ (c (ρ z⁻¹))
    obtain ⟨u, t, hu, ht⟩ := exists_eq_exp_mul (z := z) (by
      rintro rfl
      norm_num at hz)
    have hlog : Real.log 2 < 1 := by
      linarith [Real.log_lt_sub_one_of_pos two_pos (one_lt_two (α := ℝ)).ne']
    have ht' : |t| ≤ 1 := by
      rw [ht, one_div, ← Real.log_lt_iff_lt_exp (by norm_num), Real.log_inv] at hz
      rw [ht, ← Real.lt_log_iff_exp_lt two_pos] at hz'
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hinv : ρ z⁻¹ = (ρ z)⁻¹ := by
      have h := hρ u⁻¹ (-t) (by rwa [abs_neg])
      rw [hu, hρ u t ht', mul_inv, mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Real.exp_neg, ← Real.exp_neg, ← Circle.coe_inv, ← mul_neg]
      exact h
    rw [hinv]
    exact hFT _ (hρ2' z hz.le).le (hρ2 z hz'.le).le

end Manifold
