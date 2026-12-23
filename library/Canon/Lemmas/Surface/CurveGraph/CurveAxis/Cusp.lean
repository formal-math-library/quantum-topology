/-
A simple closed curve with a parabolic deck matrix bounds a punctured disc.
-/
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Thick
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Winding
import Canon.Lemmas.Surface.CurveGraph.ModularChains
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Jordan.HalfPlanePeriodic
import Canon.Surface.Peripheral

/-!
# Curves with parabolic deck matrix

After a change of the coordinate the deck matrix is a translation.  Measured in the width of the
cusp the lift becomes an injective loop around the origin of the punctured plane, so the
Schoenflies theorem straightens it to a horizontal line.  The half-plane above it is moved off
itself by the matrices of the group which do not fix the cusp, so it covers a closed punctured
disc of the surface.

* `Surface.IsModularUniformization.conj`: the coordinate changed by a matrix of `SL(2, ℤ)`.
* `Surface.IsCurveLift.isPeripheralLoop`: a parabolic deck matrix gives a peripheral loop.
-/

open scoped MatrixGroups UpperHalfPlane
open Set Topology Metric Function

namespace Surface

/-- A matrix fixing the cusp at infinity is a translation of the half-plane. -/
theorem coe_smul_of_lowerLeft_eq_zero {j : SL(2, ℤ)} (hj : j 1 0 = 0) (z : ℍ) :
    ((j • z : ℍ) : ℂ) = z + (j 0 1 * j 1 1 : ℤ) := by
  have hdet := det_entries j
  rw [hj, mul_zero, sub_zero] at hdet
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, hj]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨a, d⟩ | ⟨a, d⟩ <;>
  · simp [a, d]
    try ring

/-- A translation other than `1` and `-1` translates by a nonzero amount. -/
theorem upperRight_ne_zero {k : SL(2, ℤ)} (h10 : k 1 0 = 0) (hne : k ≠ 1 ∧ k ≠ -1) :
    k 0 1 ≠ 0 := fun h01 => by
  have hd := det_entries k
  rw [h10, mul_zero, sub_zero] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨a, d⟩ | ⟨a, d⟩
  · exact hne.1 (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp [a, d, h01, h10])
  · exact hne.2 (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
      fin_cases i <;> fin_cases j <;> simp [a, d, h01, h10])

/-- The denominator bounds the height. -/
theorem im_smul_le_div_sq {j : SL(2, ℤ)} {z : ℍ} (h : (j 1 0 : ℝ) * z.re + j 1 1 ≠ 0) :
    (j • z).im ≤ z.im / ((j 1 0 : ℝ) * z.re + j 1 1) ^ 2 := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  refine div_le_div_of_nonneg_left z.im_pos.le (lt_of_le_of_ne (sq_nonneg _)
    (pow_ne_zero 2 h).symm) ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, sub_zero, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re]
  nlinarith [sq_nonneg ((j 1 0 : ℝ) * z.im)]

variable {Γ : Subgroup SL(2, ℤ)} {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- The same surface in the coordinate changed by a matrix. -/
theorem IsModularUniformization.conj (hp : IsModularUniformization Γ p) (g : SL(2, ℤ)) :
    IsModularUniformization (Γ.map (MulAut.conj g).toMonoidHom) fun z => p (g⁻¹ • z) := by
  refine ⟨⟨?_, ⟨?_⟩, ?_⟩, ?_, fun x => ?_, fun z w => ?_⟩
  · exact Subgroup.mem_map.2 ⟨-1, hp.isSurfaceGroup.neg_one_mem, by simp⟩
  · change (Γ.map ((MulAut.conj g : SL(2, ℤ) ≃* SL(2, ℤ)) : SL(2, ℤ) →* SL(2, ℤ))).index ≠ 0
    rw [Subgroup.index_map_equiv]
    exact hp.isSurfaceGroup.finiteIndex.index_ne_zero
  · rintro _ ⟨j, hj, rfl⟩
    change 2 ≤ |(g * j * g⁻¹) 0 0 + (g * j * g⁻¹) 1 1|
    rw [trace_conj]
    exact hp.isSurfaceGroup.two_le_abs_trace j hj
  · exact hp.isCoveringMap.comp_homeomorph
      ⟨MulAction.toPerm g⁻¹, continuous_modular_smul g⁻¹, continuous_modular_smul g⁻¹⁻¹⟩
  · obtain ⟨z, rfl⟩ := hp.surjective x
    exact ⟨g • z, by simp⟩
  · rw [hp.eq_iff]
    constructor
    · rintro ⟨j, hj, e⟩
      refine ⟨g * j * g⁻¹, ⟨j, hj, by simp [MulAut.conj_apply]⟩, ?_⟩
      rw [mul_smul, mul_smul, e, smul_inv_smul]
    · rintro ⟨_, ⟨j, hj, rfl⟩, e⟩
      refine ⟨j, hj, ?_⟩
      rw [← e]
      simp [MulAut.conj_apply, mul_smul]

variable [T2Space S] {C : Set S} {G : ℝ → ℍ} {k : SL(2, ℤ)}

omit [T2Space S] in
/-- **The straightened lift.**  In a coordinate measured in the width `w` of the cusp, a
homeomorphism of the plane commuting with the unit translation and fixed near the real axis
carries the lift onto a horizontal line. -/
theorem IsCurveLift.exists_straightening (h : IsCurveLift Γ p C G k)
    (hp : IsModularUniformization Γ p) (h10 : k 1 0 = 0) (hne : k ≠ 1 ∧ k ≠ -1) :
    ∃ (w : ℤ) (Φ : ℂ ≃ₜ ℂ) (ρ ε : ℝ), 0 < w ∧ 0 < ε ∧ ε < ρ ∧
      (∀ n : ℤ, ∃ j ∈ Γ, ∀ z : ℍ, ((j • z : ℍ) : ℂ) = z + (n * w : ℤ)) ∧
      (∀ j ∈ Γ, j 1 0 = 0 → w ∣ j 0 1 * j 1 1) ∧
      (∀ (n : ℤ) v, Φ (v + n) = Φ v + n) ∧ (∀ v, v.im ≤ ε → Φ v = v) ∧
      ∀ v : ℂ, v.im = ρ ↔ ∃ t, Φ ((G t : ℂ) / w) = v := by
  set m : ℤ := k 0 1 * k 1 1
  have hdetk := det_entries k
  rw [h10, mul_zero, sub_zero] at hdetk
  have hm : m ≠ 0 :=
    mul_ne_zero (upperRight_ne_zero h10 hne) (right_ne_zero_of_mul (hdetk.trans_ne one_ne_zero))
  -- the translations of the group
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ j ∈ Γ, ∀ z : ℍ, ((j • z : ℍ) : ℂ) = z + n}
      zero_mem' := ⟨1, one_mem Γ, fun z => by simp⟩
      add_mem' := fun {a b} ⟨i, hi, hia⟩ ⟨j, hj, hjb⟩ => ⟨i * j, mul_mem hi hj, fun z => by
        rw [mul_smul, hia, hjb]
        push_cast
        ring⟩
      neg_mem' := fun {a} ⟨i, hi, hia⟩ => ⟨i⁻¹, inv_mem hi, fun z => by
        have e := hia (i⁻¹ • z)
        rw [smul_inv_smul] at e
        push_cast
        linear_combination -e⟩ }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hdvd : ∀ n ∈ H, |a| ∣ n := fun n hn => by
    rw [ha, AddSubgroup.mem_closure_singleton] at hn
    obtain ⟨i, rfl⟩ := hn
    exact (abs_dvd _ _).2 ⟨i, by rw [smul_eq_mul, mul_comm]⟩
  have hmH : m ∈ H := ⟨k, h.mem, coe_smul_of_lowerLeft_eq_zero h10⟩
  obtain ⟨l, hl⟩ := hdvd m hmH
  have hw : 0 < |a| := abs_pos.2 fun h0 => hm (by rw [hl, h0, abs_zero, zero_mul])
  have hwC : ((|a| : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hw.ne'
  have htr : ∀ n : ℤ, n * |a| ∈ H := fun n => by
    have haH : a ∈ H := ha ▸ AddSubgroup.mem_closure_of_mem rfl
    rcases abs_choice a with e | e <;> rw [e, ← smul_eq_mul]
    · exact H.zsmul_mem haH n
    · exact H.zsmul_mem (H.neg_mem haH) n
  set θ : ℝ → ℂ := fun t => (G t : ℂ) / (|a| : ℤ) with hθ
  have hθc : Continuous θ :=
    (UpperHalfPlane.continuous_coe.comp h.continuous).div_const _
  have hd : ∀ t, θ (t + 1) = θ t + l := fun t => by
    simp only [hθ, h.map_add_one, coe_smul_of_lowerLeft_eq_zero h10]
    rw [show k 0 1 * k 1 1 = |a| * l from hl]
    push_cast
    field_simp
  have hinj : ∀ t t' (n : ℤ), θ t' = θ t + n → ∃ i : ℤ, t' = t + i := fun t t' n e => by
    obtain ⟨j, hj, hjn⟩ := htr n
    refine h.eq_imp t t' ((hp.eq_iff _ _).2 ⟨j, hj, UpperHalfPlane.ext ?_⟩)
    rw [hjn]
    simp only [hθ] at e
    field_simp at e
    push_cast
    linear_combination -e
  have hl0 : l ≠ 0 := fun h0 => hm (by rw [hl, h0, mul_zero])
  have hl1 : l * l = 1 := by
    have h1 := natAbs_le_one_of_exp_loop hθc hd hinj
    rcases Int.natAbs_eq l with e | e <;>
      rw [show l.natAbs = 1 by omega] at e <;> simp [e]
  -- the loop around the origin
  obtain ⟨γ, -, hγi, hγr, -⟩ := exists_circleLoop_of_exp_loop hθc hd hinj
  set J : Set ℂ := range fun t => Complex.exp (2 * Real.pi * Complex.I * θ t)
  have hJ : Jordan.IsJordanCurve J := ⟨γ, γ.continuous, hγi, hγr⟩
  have hnorm : ∀ v : ℂ, ‖Complex.exp (2 * Real.pi * Complex.I * v)‖ =
      Real.exp (-(2 * Real.pi * v.im)) := fun v => by
    rw [Complex.norm_exp]
    congr 1
    simp
  have hlt : ∀ z ∈ J, ‖z‖ < 1 := by
    rintro _ ⟨t, rfl⟩
    rw [hnorm, Real.exp_lt_one_iff]
    have : 0 < (θ t).im := by
      simp only [hθ, Complex.div_intCast_im]
      exact div_pos (G t).im_pos (by exact_mod_cast hw)
    nlinarith [Real.pi_pos]
  obtain ⟨z₁, hz₁, hmax⟩ := hJ.isCompact.exists_isMaxOn hJ.nonempty continuous_norm.continuousOn
  set b : ℝ := (‖z₁‖ + 1) / 2 with hb
  have hb1 : b < 1 := by linarith [hlt z₁ hz₁]
  have hb0 : 0 < b := by positivity
  have hJb : J ⊆ ball 0 b := fun z hz => by
    have h1 : ‖z‖ ≤ ‖z₁‖ := hmax hz
    rw [mem_ball_zero_iff]
    linarith [hlt z₁ hz₁]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.isOpen_inside.mem_nhds
    (zero_mem_inside_of_exp_loop hθc hd hinj hl0))
  obtain ⟨K, hKc, hK0, hK1, hKin, hKout⟩ := exists_isotopy_sphere_of_isJordanCurve hJ hr hball hJb
  obtain ⟨L, -, -, hLE, hLper, hLfix⟩ := Jordan.exists_lift_exp_two_pi K hKc hK0
    fun t => hKin t 0 (by rw [norm_zero]; exact half_pos hr)
  set r₁ : ℝ := 17 * r / 18
  have hr₁ : 0 < r₁ := by positivity
  have hr₁b : r₁ < b := by
    obtain ⟨z, hz⟩ := hJ.nonempty
    by_contra hle
    have h1 : ‖K 1 z‖ = r₁ := mem_sphere_zero_iff_norm.1 (hK1 ▸ mem_image_of_mem (K 1) hz)
    have h2 := (K 1).injective (hKout 1 (K 1 z) (by linarith [h1]))
    rw [h2] at h1
    linarith [mem_ball_zero_iff.1 (hJb hz)]
  have hπ := Real.pi_pos
  set ρ : ℝ := -Real.log r₁ / (2 * Real.pi) with hρ
  set ε₀ : ℝ := -Real.log b / (2 * Real.pi) with hε₀
  have hε₀pos : 0 < ε₀ := div_pos (neg_pos.2 (Real.log_neg hb0 hb1)) (by positivity)
  have hε₀ρ : ε₀ < ρ :=
    div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hr₁ hr₁b)) (by positivity)
  have himρ : ∀ v : ℂ, v.im = ρ ↔ ‖Complex.exp (2 * Real.pi * Complex.I * v)‖ = r₁ := fun v => by
    rw [hnorm]
    constructor
    · intro e
      rw [e, hρ, show -(2 * Real.pi * (-Real.log r₁ / (2 * Real.pi))) = Real.log r₁ by field_simp,
        Real.exp_log hr₁]
    · intro e
      have := congrArg Real.log e
      rw [Real.log_exp] at this
      rw [hρ, eq_div_iff (by positivity)]
      linarith
  have hperZ : ∀ (n : ℤ) v, L 1 (v + n) = L 1 v + n := fun n v =>
    (Jordan.apply_add_intCast_of_apply_add_one (f := L 1) (T := univ) (fun _ => Iff.rfl)
      (fun v _ => hLper 1 v) n v (mem_univ v)).2
  refine ⟨|a|, L 1, ρ, ε₀, hw, hε₀pos, hε₀ρ, fun n => htr n,
    fun j hj hj0 => hdvd _ ⟨j, hj, coe_smul_of_lowerLeft_eq_zero hj0⟩, hperZ, fun v hv => ?_,
    fun v => ?_⟩
  · refine hLfix v (fun t => hKout t _ ?_) 1
    rw [hnorm, ← Real.exp_log hb0]
    refine Real.exp_le_exp.2 ?_
    rw [hε₀, le_div_iff₀ (by positivity)] at hv
    linarith
  · rw [himρ]
    constructor
    · intro e
      obtain ⟨_, ⟨t, rfl⟩, hz⟩ := hK1.symm.subset (mem_sphere_zero_iff_norm.2 e)
      rw [← hLE] at hz
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hz.symm
      refine ⟨t + (l * n : ℤ), ?_⟩
      have hθper : θ (t + (l * n : ℤ)) = θ t + n := by
        have hper : Periodic (fun s : ℝ => θ s - s * l) 1 := fun s => by
          simp only [hd]
          push_cast
          ring
        have e' := hper.int_mul (l * n) t
        simp only [mul_one] at e'
        have hl1' : (l : ℂ) * l = 1 := by exact_mod_cast hl1
        push_cast at e' ⊢
        linear_combination e' + (n : ℂ) * hl1'
      rw [show ((G (t + (l * n : ℤ)) : ℍ) : ℂ) / (|a| : ℤ) = θ t + n from hθper, hperZ]
      exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hn]; ring)
    · rintro ⟨t, rfl⟩
      rw [hLE]
      exact mem_sphere_zero_iff_norm.1 (hK1 ▸ mem_image_of_mem (K 1) ⟨t, rfl⟩)

omit [T2Space S] in
/-- A translate of the lift by a matrix moving the cusp stays below the straightened lift. -/
theorem IsCurveLift.im_straightened_smul_lt (h : IsCurveLift Γ p C G k)
    (hp : IsModularUniformization Γ p) (h10 : k 1 0 = 0) (hne : k ≠ 1 ∧ k ≠ -1) {w : ℤ}
    {Φ : ℂ ≃ₜ ℂ} {ρ ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (hερ : ε < ρ)
    (hfix : ∀ v, v.im ≤ ε → Φ v = v)
    (hline : ∀ v : ℂ, v.im = ρ ↔ ∃ t, Φ ((G t : ℂ) / w) = v) {j : SL(2, ℤ)} (hj : j ∈ Γ)
    (hj0 : j 1 0 ≠ 0) (s : ℝ) : (Φ (((j • G s : ℍ) : ℂ) / w)).im < ρ := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  set φ : ℝ → ℝ := fun s => (Φ (((j • G s : ℍ) : ℂ) / w)).im with hφ
  have hφc : Continuous φ := Complex.continuous_im.comp (Φ.continuous.comp
    ((UpperHalfPlane.continuous_coe.comp
      ((continuous_modular_smul j).comp h.continuous)).div_const _))
  have hne' : ∀ s, φ s ≠ ρ := fun s e' => by
    obtain ⟨t, ht⟩ := (hline _).1 e'
    have ht' : j • G s = G t := UpperHalfPlane.ext
      ((div_left_inj' (Int.cast_ne_zero.2 hw.ne')).1 (Φ.injective ht)).symm
    obtain ⟨n, -, hn⟩ := h.eq_zpow_of_smul_eq hp hj ht'
    have hc : Commute k j := by
      rcases hn with rfl | rfl
      · exact Commute.self_zpow k n
      · exact (Commute.self_zpow k n).neg_right
    obtain ⟨e1, -⟩ := entries_of_commute hc
    rw [h10, mul_zero, mul_eq_zero, or_iff_left hj0] at e1
    exact upperRight_ne_zero h10 hne e1
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, φ s₀ < ρ := by
    set m : ℤ := k 0 1 * k 1 1 with hm
    have hit : ∀ i : ℤ, ((G (0 + i) : ℍ) : ℂ) = (G 0 : ℂ) + (i * m : ℤ) := fun i => by
      have hper' : Periodic (fun t : ℝ => ((G t : ℍ) : ℂ) - t * m) 1 := fun t => by
        simp only [h.map_add_one, coe_smul_of_lowerLeft_eq_zero h10, ← hm]
        push_cast
        ring
      have e' := hper'.int_mul i 0
      simp only [mul_one] at e'
      push_cast at e' ⊢
      linear_combination e'
    have hm0 : m ≠ 0 := mul_ne_zero (upperRight_ne_zero h10 hne) fun h11 => by
      simpa [h10, h11] using det_entries k
    set q : ℤ := j 1 0 * m
    set D₀ : ℝ := (j 1 0 : ℝ) * (G 0).re + j 1 1 with hD₀
    set B : ℝ := (G 0).im / (ε * w) + 1 with hB
    obtain ⟨N, hN⟩ := exists_nat_gt (B - D₀)
    refine ⟨0 + ((q * N : ℤ) : ℝ), ?_⟩
    set z : ℍ := G (0 + ((q * N : ℤ) : ℝ)) with hz
    have hzre : z.re = (G 0).re + (q * N * m : ℤ) := by
      have := congrArg Complex.re (hit (q * N))
      simpa [hz] using this
    have hzim : z.im = (G 0).im := by
      have := congrArg Complex.im (hit (q * N))
      simpa [hz] using this
    have hq : (1 : ℝ) ≤ (q : ℝ) * q := by
      have : 0 < q * q := mul_self_pos.2 (mul_ne_zero hj0 hm0)
      exact_mod_cast (show 1 ≤ q * q by omega)
    have hB1 : 1 ≤ B := by
      have := div_nonneg (G 0).im_pos.le (mul_nonneg hε.le hwR.le)
      linarith
    have hden : B ≤ (j 1 0 : ℝ) * z.re + j 1 1 := by
      have e1 : (j 1 0 : ℝ) * z.re + j 1 1 = D₀ + (q : ℝ) * q * N := by
        simp only [hzre, hD₀, q]
        push_cast
        ring
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) N)]
    have hsmall : (((j • z : ℍ) : ℂ) / w).im ≤ ε := by
      rw [Complex.div_intCast_im, UpperHalfPlane.coe_im, div_le_iff₀ hwR]
      refine (im_smul_le_div_sq (by linarith)).trans ?_
      rw [hzim, div_le_iff₀ (by nlinarith)]
      have h1 : (G 0).im ≤ ε * w * B := by
        rw [hB, mul_add, mul_div_cancel₀ _ (mul_pos hε hwR).ne']
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (hden.trans (le_self_pow₀ (hB1.trans hden) two_ne_zero))
        (mul_pos hε hwR).le]
    show (Φ (((j • z : ℍ) : ℂ) / w)).im < ρ
    rw [hfix _ hsmall]
    linarith
  by_contra hge
  obtain ⟨s', hs'⟩ := intermediate_value_univ s₀ s hφc ⟨hs₀.le, not_lt.1 hge⟩
  exact hne' s' hs'

/-- A parabolic curve with deck matrix a translation bounds a punctured disc. -/
theorem IsCurveLift.isPeripheralLoop_of_lowerLeft_eq_zero (h : IsCurveLift Γ p C G k)
    (hp : IsModularUniformization Γ p) (h10 : k 1 0 = 0) (hne : k ≠ 1 ∧ k ≠ -1) :
    IsPeripheralLoop C := by
  obtain ⟨w, Φ, ρ, ε, hw, hε, hερ, htr, hdvd, hper, hfix, hline⟩ :=
    h.exists_straightening hp h10 hne
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hwC : (w : ℂ) ≠ 0 := Int.cast_ne_zero.2 hw.ne'
  have hperS : ∀ (n : ℤ) v, Φ.symm (v + n) = Φ.symm v + n := fun n v => by
    rw [Φ.symm_apply_eq, hper, Φ.apply_symm_apply]
  -- the half-plane above the line, over the punctured disc
  set e : ℂ → ℂ := fun v => Complex.exp (2 * Real.pi * Complex.I * (v - ρ * Complex.I)) with he
  set P : Set ℂ := closedBall (0 : ℂ) 1 \ {0} with hP
  set T : Set ℂ := e ⁻¹' P with hT
  have hen : ∀ v, ‖e v‖ = Real.exp (-(2 * Real.pi * (v.im - ρ))) := fun v => by
    rw [he, Complex.norm_exp]
    congr 1
    simp
  have hmem : ∀ v, v ∈ T ↔ ρ ≤ v.im := fun v => by
    rw [hT, mem_preimage, hP, mem_sdiff, mem_closedBall_zero_iff, mem_singleton_iff, hen,
      Real.exp_le_one_iff]
    simp only [he, Complex.exp_ne_zero, not_false_eq_true, and_true]
    constructor <;> intro <;> nlinarith [Real.pi_pos]
  have heq : ∀ v v', e v = e v' → ∃ n : ℤ, v = v' + n := fun v v' hv => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hv
    exact ⟨n, mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)⟩
  have hlow : ∀ v ∈ T, ε < (Φ.symm v).im := fun v hv => by
    by_contra hle
    have e' := hfix _ (not_lt.1 hle)
    rw [Φ.apply_symm_apply] at e'
    rw [← e'] at hle
    linarith [(hmem v).1 hv]
  have hpos : ∀ v : T, 0 < ((w : ℂ) * Φ.symm v).im := fun v => by
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    exact mul_pos hwR (hε.trans (hlow v v.2))
  set U : T → ℍ := fun v => UpperHalfPlane.mk _ (hpos v) with hU
  have hUc : Continuous U :=
    (continuous_const.mul (Φ.symm.continuous.comp continuous_subtype_val)).upperHalfPlaneMk hpos
  have hUval : ∀ v : T, (U v : ℂ) = w * Φ.symm v := fun v => rfl
  have hUcoord : ∀ v : T, Φ ((U v : ℂ) / w) = v := fun v => by
    rw [hUval, mul_div_cancel_left₀ _ hwC, Φ.apply_symm_apply]
  have hUline : ∀ (v : T) t, Φ ((G t : ℂ) / w) = v → U v = G t := fun v t e' => by
    refine UpperHalfPlane.ext ?_
    rw [hUval, ← e', Φ.symm_apply_apply, mul_div_cancel₀ _ hwC]
  have hbelow := fun j hj hj0 =>
    h.im_straightened_smul_lt hp h10 hne hw hε hερ hfix hline (j := j) hj hj0
  have : PreconnectedSpace T := Subtype.preconnectedSpace (by
    rw [show T = {v : ℂ | ρ ≤ v.im} from Set.ext hmem]
    exact (convex_halfSpace_im_ge (r := ρ)).isPreconnected)
  have hsep : ∀ v v' : T, ∀ j ∈ Γ, j • U v = U v' → j 1 0 = 0 := by
    intro v v' j hj e'
    by_contra hj0
    set ψ : T → ℝ := fun v => (Φ (((j • U v : ℍ) : ℂ) / w)).im with hψ
    have hψc : Continuous ψ := Complex.continuous_im.comp (Φ.continuous.comp
      ((UpperHalfPlane.continuous_coe.comp ((continuous_modular_smul j).comp hUc)).div_const _))
    have hj0' : (j⁻¹ : SL(2, ℤ)) 1 0 ≠ 0 := by
      simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using hj0
    set v₀ : T := ⟨Φ ((G 0 : ℂ) / w), (hmem _).2 ((hline _).2 ⟨0, rfl⟩).ge⟩ with hv₀
    have h0 : ψ v₀ < ρ := by
      simp only [hψ, hUline v₀ 0 rfl]
      exact hbelow j hj hj0 0
    have h1 : ρ ≤ ψ v := by
      simp only [hψ, e', hUcoord]
      exact (hmem _).1 v'.2
    obtain ⟨v₁, hv₁⟩ := intermediate_value_univ v₀ v hψc ⟨h0.le, h1⟩
    obtain ⟨t, ht⟩ := (hline _).1 hv₁
    have e'' : j • U v₁ = G t :=
      UpperHalfPlane.ext ((div_left_inj' hwC).1 (Φ.injective ht)).symm
    have := hbelow j⁻¹ (inv_mem hj) hj0' t
    rw [← e'', inv_smul_smul, hUcoord] at this
    linarith [(hmem _).1 v₁.2]
  -- the map of the disc
  set F : T → S := fun v => p (U v) with hF
  have hFc : Continuous F := hp.isCoveringMap.continuous.comp hUc
  set Q : T → P := P.restrictPreimage e with hQ
  have hQs : Surjective Q := fun ζ => by
    set v : ℂ := Complex.log ζ / (2 * Real.pi * Complex.I) + ρ * Complex.I
    have hv : e v = ζ := by
      simp only [he, v, add_sub_cancel_right, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero]
      exact Complex.exp_log (by simpa [hP] using ζ.2.2)
    exact ⟨⟨v, show e v ∈ P from hv ▸ ζ.2⟩, Subtype.ext hv⟩
  have hQo : IsOpenMap Q := (Complex.isOpenMap_exp.comp
    ((Homeomorph.addRight (-(ρ * Complex.I))).trans
      (Homeomorph.mulLeft₀ _ Complex.two_pi_I_ne_zero)).isOpenMap).restrictPreimage P
  have hQc : Continuous Q := (show Continuous e by fun_prop).restrictPreimage
  have hFQ : ∀ a b : T, Q a = Q b → F a = F b := fun a b hab => by
    obtain ⟨n, hn⟩ := heq _ _ (congrArg Subtype.val hab)
    obtain ⟨j, hj, hjn⟩ := htr n
    refine ((hp.eq_iff _ _).2 ⟨j, hj, UpperHalfPlane.ext ?_⟩).symm
    rw [hjn, hUval, hUval, hn, hperS]
    push_cast
    ring
  set f : P → S := fun ζ => F (surjInv hQs ζ) with hf
  have hfQ : ∀ v, f (Q v) = F v := fun v => hFQ _ _ (surjInv_eq hQs _)
  have hfc : Continuous f := by
    rw [(hQo.isQuotientMap hQc hQs).continuous_iff, show f ∘ Q = F from funext hfQ]
    exact hFc
  have hfi : Injective f := by
    intro a b hab
    obtain ⟨v, rfl⟩ := hQs a
    obtain ⟨v', rfl⟩ := hQs b
    rw [hfQ, hfQ] at hab
    obtain ⟨j, hj, e'⟩ := (hp.eq_iff _ _).1 hab
    have hj0 := hsep v v' j hj e'
    obtain ⟨n, hn⟩ := hdvd j hj hj0
    have e1 := congrArg UpperHalfPlane.coe e'
    rw [coe_smul_of_lowerLeft_eq_zero hj0, hn, hUval, hUval] at e1
    have e2 : Φ.symm v' = Φ.symm v + n := mul_left_cancel₀ hwC (by
      rw [← e1]
      push_cast
      ring)
    rw [← hperS] at e2
    refine Subtype.ext ?_
    show e v = e v'
    rw [Φ.symm.injective e2]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
    push_cast
    ring
  -- properness
  have hcpt : ∀ K : Set S, IsCompact K → IsCompact (f ⁻¹' K) := by
    intro K hK
    obtain ⟨Y, hY⟩ := hp.exists_im_le hK
    set R : Set ℂ := (fun x : ℝ × ℝ => (x.1 : ℂ) + x.2 * Complex.I) ''
      (Icc (0 : ℝ) 1 ×ˢ Icc ε (Y / w))
    have hR : IsCompact R := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    obtain ⟨M, hM⟩ := hR.exists_bound_of_continuousOn Φ.continuous.continuousOn
    have hbound : ∀ v : T, F v ∈ K → (v : ℂ).im ≤ M := fun v hv => by
      set x : ℂ := Φ.symm v + ((-⌊(Φ.symm v).re⌋ : ℤ) : ℂ) with hx
      have hxR : x ∈ R := by
        refine ⟨(x.re, x.im), ⟨?_, ?_⟩, Complex.re_add_im x⟩
        · simp only [hx, Complex.add_re, Complex.intCast_re]
          push_cast
          exact ⟨by linarith [Int.floor_le (Φ.symm (v : ℂ)).re],
            by linarith [Int.lt_floor_add_one (Φ.symm (v : ℂ)).re]⟩
        · simp only [hx, Complex.add_im, Complex.intCast_im, add_zero]
          refine ⟨(hlow v v.2).le, (le_div_iff₀ hwR).2 ?_⟩
          have := hY (U v) hv
          rw [← UpperHalfPlane.coe_im, hUval] at this
          simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
            add_zero] at this
          linarith
      have h1 := hM x hxR
      rw [hx, hper, Φ.apply_symm_apply] at h1
      have h2 := (Complex.abs_im_le_norm _).trans h1
      simp only [Complex.add_im, Complex.intCast_im, add_zero] at h2
      exact (le_abs_self _).trans h2
    have hA : IsCompact {ζ : P | Real.exp (-(2 * Real.pi * (M - ρ))) ≤ ‖(ζ : ℂ)‖} := by
      rw [Subtype.isCompact_iff]
      refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ (by
        rintro _ ⟨ζ, -, rfl⟩; exact ζ.2.1)
      have : Subtype.val '' {ζ : P | Real.exp (-(2 * Real.pi * (M - ρ))) ≤ ‖(ζ : ℂ)‖} =
          closedBall (0 : ℂ) 1 ∩ {z | Real.exp (-(2 * Real.pi * (M - ρ))) ≤ ‖z‖} := by
        ext z
        constructor
        · rintro ⟨ζ, hζ, rfl⟩
          exact ⟨ζ.2.1, hζ⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨z, h1, fun h0 => ?_⟩, h2, rfl⟩
          rw [mem_singleton_iff] at h0
          rw [mem_ofPred_eq, h0, norm_zero] at h2
          exact absurd h2 (not_le.2 (Real.exp_pos _))
      rw [this]
      exact isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)
    refine hA.of_isClosed_subset (hK.isClosed.preimage hfc) fun ζ hζ => ?_
    obtain ⟨v, rfl⟩ := hQs ζ
    have := hbound v (hfQ v ▸ hζ)
    show _ ≤ ‖e v‖
    rw [hen]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have : WeaklyLocallyCompactSpace S := ⟨fun x => by
    obtain ⟨z, rfl⟩ := hp.surjective x
    obtain ⟨N, hN, hNz⟩ := exists_compact_mem_nhds z
    exact ⟨p '' N, hN.image hp.isCoveringMap.continuous,
      hp.isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds hNz⟩⟩
  have hclosed : IsClosedMap f :=
    (isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun K hK => hcpt K hK⟩).isClosedMap
  refine ⟨f, IsClosedEmbedding.of_continuous_injective_isClosedMap hfc hfi hclosed, ?_⟩
  have hunit : ∀ v : T, ‖(Q v : ℂ)‖ = 1 ↔ (v : ℂ).im = ρ := fun v => by
    show ‖e v‖ = 1 ↔ _
    rw [hen, Real.exp_eq_one_iff]
    constructor <;> intro e'
    · nlinarith [Real.pi_pos]
    · rw [e', sub_self, mul_zero, neg_zero]
  rw [← h.range_eq]
  ext x
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    obtain ⟨v, rfl⟩ := hQs ζ
    obtain ⟨t, ht⟩ := (hline _).1 ((hunit v).1 hζ)
    exact ⟨t, by rw [hfQ]; exact congrArg p (hUline v t ht).symm⟩
  · rintro ⟨t, rfl⟩
    have him := (hline _).2 ⟨t, rfl⟩
    refine ⟨Q ⟨_, (hmem _).2 him.ge⟩, (hunit _).2 him, ?_⟩
    rw [hfQ]
    exact congrArg p (hUline _ t rfl)

/-- **A parabolic deck matrix gives a peripheral loop.** -/
theorem IsCurveLift.isPeripheralLoop (h : IsCurveLift Γ p C G k)
    (hp : IsModularUniformization Γ p) (hk : |k 0 0 + k 1 1| = 2) (hne : k ≠ 1 ∧ k ≠ -1) :
    IsPeripheralLoop C := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_abs_trace hk
  obtain ⟨σ, hσ⟩ := exists_smul_infty_eq c
  set k' : SL(2, ℤ) := σ⁻¹ * k * σ with hk'
  have h10 : k' 1 0 = 0 := by
    have h1 : k' • FareySet.Modular.infty = FareySet.Modular.infty := by
      rw [hk', mul_smul, mul_smul, hσ, hc, inv_smul_eq_iff, hσ]
    rw [FareySet.Development.smul_infty] at h1
    by_contra h0
    rw [FareySet.Modular.ofVec_of_ne_zero h0] at h1
    exact FareySet.Modular.ofRat_ne_infty _ h1
  have h' : IsCurveLift (Γ.map (MulAut.conj σ⁻¹).toMonoidHom) (fun z => p ((σ⁻¹)⁻¹ • z)) C
      (fun t => σ⁻¹ • G t) k' :=
    { mem := ⟨k, h.mem, by simp [hk']⟩
      continuous := (continuous_modular_smul _).comp h.continuous
      map_add_one := fun t => by
        rw [h.map_add_one, hk', mul_smul, mul_smul, smul_inv_smul]
      range_eq := by
        rw [← h.range_eq]
        exact congrArg range (funext fun t => by simp)
      eq_imp := fun t t' e' => h.eq_imp t t' (by simpa using e') }
  refine h'.isPeripheralLoop_of_lowerLeft_eq_zero (hp.conj _) h10 ⟨fun e' => hne.1 ?_,
    fun e' => hne.2 ?_⟩
  · rw [show k = σ * k' * σ⁻¹ by rw [hk']; group, e', mul_one, mul_inv_cancel]
  · rw [show k = σ * k' * σ⁻¹ by rw [hk']; group, e', mul_neg, mul_one, neg_mul, mul_inv_cancel]

end Surface
