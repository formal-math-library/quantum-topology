/-
Models of the ends of a uniformised punctured surface.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.PositiveLift
import Canon.Lemmas.Teichmuller.Penner.CuspCoordinateLink

/-!
# Existence of the end models

At a puncture the lift of a small disc of a positive coordinate is changed by one turn by a unit
shear in the coordinate of the cusp.  The direction of the shear is the sense of the
uniformisation, so it is the same at all punctures.  After a change of the sign of the transverse
field it is forwards, and then every puncture has an end model for every spin group.

## Main results

* `Skein.RogerYang.Classical.turning_eq_of_cuspLift`: the sense read at a cusp.
* `Skein.RogerYang.Classical.exists_cuspLift`: the lift of a disc at a puncture and its sense.
* `Skein.RogerYang.Classical.exists_isPositiveUniformization`: the sign of the field.
* `Skein.RogerYang.Classical.nonempty_endModel`: the end models.
-/

open scoped Manifold ContDiff MatrixGroups Topology
open UpperHalfPlane Set Filter Teichmuller Skein.FrameSign

noncomputable section

namespace Skein.RogerYang.Classical

/-- A multiplication by a nonzero complex number keeps the orientation of the plane. -/
theorem det_restrictScalars_mul_pos {a : ℂ} (ha : a ≠ 0) :
    0 < LinearMap.det
      ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).toLinearMap := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  rw [← Complex.normSq_apply]
  exact Complex.normSq_pos.2 ha

/-- The continuation of the logarithm from a unit disc chart to all of the plane. -/
theorem exists_discLog {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℂ → ℂ, Continuous θ ∧ (∀ w, θ (w + 2 * Real.pi * Complex.I) =
      θ w + 2 * Real.pi * Complex.I) ∧
      (∀ w : ℂ, w.re < Real.log (r / 2) →
        (r : ℂ) * OpenPartialHomeomorph.univUnitBall (Complex.exp (θ w)) = Complex.exp w) ∧
      Tendsto θ (comap Complex.re atBot) (comap Complex.re atBot) := by
  let m : ℂ → ℝ := fun w => min w.re (Real.log (r / 2))
  have hm : ∀ w, Real.exp (2 * m w) < r ^ 2 := fun w => by
    have h1 : Real.exp (m w) ≤ r / 2 := by
      rw [← Real.exp_log (show 0 < r / 2 by linarith)]
      exact Real.exp_le_exp.2 (min_le_right _ _)
    rw [two_mul, Real.exp_add]
    nlinarith [Real.exp_pos (m w)]
  let θ : ℂ → ℂ := fun w =>
    ((m w - Real.log (r ^ 2 - Real.exp (2 * m w)) / 2 : ℝ) : ℂ) + (w.im : ℂ) * Complex.I
  have hmc : Continuous m := Complex.continuous_re.min continuous_const
  refine ⟨θ, ?_, fun w => ?_, fun w hw => ?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp (hmc.sub (((continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul hmc))).log fun w => (sub_pos.2 (hm w)).ne').div_const 2))).add
      ((Complex.continuous_ofReal.comp Complex.continuous_im).mul continuous_const)
  · have e : m (w + 2 * Real.pi * Complex.I) = m w := by simp [m]
    simp only [θ, e]
    push_cast [Complex.add_im]
    simp
    ring
  · have e : m w = w.re := min_eq_left hw.le
    have h2 := hm w
    rw [e] at h2
    set q := r ^ 2 - Real.exp (2 * w.re) with hq
    have hq0 : 0 < q := sub_pos.2 h2
    have hθ : Complex.exp (θ w) = ((Real.sqrt q)⁻¹ : ℝ) * Complex.exp w := by
      have e1 : θ w = ((-Real.log (Real.sqrt q) : ℝ) : ℂ) + w := by
        rw [Real.log_sqrt hq0.le]
        simp only [θ, e, ← hq]
        conv_rhs => rw [← Complex.re_add_im w]
        push_cast
        ring
      rw [e1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg,
        Real.exp_log (Real.sqrt_pos.2 hq0)]
    have hn : ‖Complex.exp (θ w)‖ ^ 2 = Real.exp (2 * w.re) / q := by
      rw [hθ, norm_mul, Complex.norm_real, Complex.norm_exp, mul_pow, Real.norm_eq_abs, sq_abs,
        inv_pow, Real.sq_sqrt hq0.le, two_mul, Real.exp_add, sq, inv_mul_eq_div]
    rw [OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, hn,
      show 1 + Real.exp (2 * w.re) / q = r ^ 2 / q by
        rw [one_add_div hq0.ne', hq, sub_add_cancel],
      Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le, inv_div, hθ, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    convert one_mul (Complex.exp w) using 2
    have := Real.sqrt_pos.2 hq0
    norm_cast
    field_simp
  · refine tendsto_comap_iff.2 (tendsto_atBot.2 fun b => ?_)
    refine Filter.mem_of_superset (preimage_mem_comap (Iio_mem_atBot
      (min (Real.log (r / 2)) (b + Real.log (r ^ 2 * (3 / 4)) / 2)))) fun w hw => ?_
    obtain ⟨hw1, hw2⟩ := lt_min_iff.1 (show w.re < _ from hw)
    have e : m w = w.re := min_eq_left hw1.le
    have h3 : r ^ 2 * (3 / 4) ≤ r ^ 2 - Real.exp (2 * w.re) := by
      have h1 : Real.exp w.re ≤ r / 2 := by
        rw [← Real.exp_log (show 0 < r / 2 by linarith)]
        exact Real.exp_le_exp.2 hw1.le
      rw [two_mul, Real.exp_add]
      nlinarith [Real.exp_pos w.re]
    have h4 := Real.log_le_log (by positivity) h3
    show (θ w).re ≤ b
    simp [θ, e]
    linarith

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S} {Δ : Subgroup SL(2, ℝ)} {g n : ℕ}

/-- The exponential of `2 π i` times a Moebius transformation. -/
def expMoebius (M : SL(2, ℝ)) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((M 0 0 : ℝ) * z + (M 0 1 : ℝ)) / ((M 1 0 : ℝ) * z + (M 1 1 : ℝ))))

/-- It is holomorphic with nonzero derivative on the upper half-plane. -/
theorem exists_deriv_exp_moebius (M : SL(2, ℝ)) (u : ℍ) :
    ∃ a, HasDerivAt (expMoebius M) a (u : ℂ) ∧ a ≠ 0 ∧
      ∃ U ∈ 𝓝 (u : ℂ), ContinuousOn (expMoebius M) U := by
  have hdet := sl2_det M
  unfold expMoebius
  generalize M 0 0 = A at hdet ⊢
  generalize M 0 1 = B at hdet ⊢
  generalize M 1 0 = C at hdet ⊢
  generalize M 1 1 = D at hdet ⊢
  have hden : (C : ℂ) * (u : ℂ) + (D : ℂ) ≠ 0 := fun h => by
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp at him hre
    rcases him with h0 | h0
    · rw [h0] at hre hdet
      simp at hre
      rw [hre] at hdet
      norm_num at hdet
    · exact u.im_pos.ne' h0
  have hdet' : (A : ℂ) * D - (B : ℂ) * C = 1 := by exact_mod_cast hdet
  have h1 : HasDerivAt (fun z : ℂ => ((A : ℂ) * z + B) / ((C : ℂ) * z + D))
      (1 / ((C : ℂ) * u + D) ^ 2) (u : ℂ) := by
    have hn : HasDerivAt (fun z : ℂ => (A : ℂ) * z + B) (A : ℂ) (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).const_mul (A : ℂ)).add_const (B : ℂ)
    have hd : HasDerivAt (fun z : ℂ => (C : ℂ) * z + D) (C : ℂ) (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).const_mul (C : ℂ)).add_const (D : ℂ)
    refine (hn.div hd hden).congr_deriv ?_
    congr 1
    linear_combination hdet'
  refine ⟨_, (h1.const_mul _).cexp, mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero Complex.two_pi_I_ne_zero (one_div_ne_zero (pow_ne_zero _ hden))),
    {z | (C : ℂ) * z + (D : ℂ) ≠ 0},
    (isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hden, ?_⟩
  refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hz

omit [IsManifold (𝓡 2) ∞ Sbar] [TopologicalSpace S] in
/-- **The sense at a cusp.**  If one turn of the lift of a disc at a puncture is a shear by
`e = ± 1` in the coordinate `c`, into whose cusp the lift runs, then lifts of positive
coordinates have the sense `e`. -/
theorem turning_eq_of_cuspLift {v : Sbar} {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r)
    (hin : ∀ ζ : ℂ, ‖ζ‖ < r → chartAt (EuclideanSpace ℝ (Fin 2)) v v + κ ζ ∈
      (chartAt (EuclideanSpace ℝ (Fin 2)) v).target)
    (hpos : ∀ ζ : ℂ, ‖ζ‖ < r → 0 < chartTriple j N v κ ζ)
    (hchartinj : ∀ a b : ℂ, ‖a‖ < r → ‖b‖ < r → chartPoint v κ a = chartPoint v κ b → a = b)
    {Φ : ℂ → ℍ} (hΦ : Continuous Φ)
    (hproj : ∀ w : ℂ, w.re < Real.log r → ι (p (Φ w)) = chartPoint v κ (Complex.exp w))
    {γ c : SL(2, ℝ)} {e : ℝ} (hadd : ∀ w, Φ (w + 2 * Real.pi * Complex.I) = γ • Φ w)
    (he : e = 1 ∨ e = -1) (hγ : ∀ w : ℍ, γ • c • w = c • Teichmuller.trans e • w)
    (htend : Tendsto (fun w => c⁻¹ • Φ w) (comap Complex.re atBot) atImInfty) {d : ℂ}
    (hd : ∀ y κ' c' ρ L, IsLocalLift ι j N p y κ' c' ρ L → ∀ ζ, ‖ζ - c'‖ < ρ →
      Complex.HasTurning (fun w => (L w : ℂ)) ζ d) :
    d = (e : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  -- the sense, read in the coordinate `exp (2 π i z)` of the cusp
  let f : ℂ → ℂ := fun w => ((c⁻¹ • Φ (w) : ℍ) : ℂ)
  have hfc : Continuous f := UpperHalfPlane.continuous_coe.comp
    ((continuous_const_smul c⁻¹).comp (hΦ))
  have hf1 : ∀ w, f (w + 2 * Real.pi * Complex.I) = f w + e := fun w => by
    have h := hγ (c⁻¹ • Φ (w))
    rw [smul_inv_smul] at h
    simp only [f, hadd, h, inv_smul_smul, trans_smul_coe]
  have hfk : ∀ (k : ℤ) w, f (w + k * (2 * Real.pi * Complex.I)) = f w + k * e := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro w
      rw [show w + ((k + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        w + (k : ℤ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I by push_cast; ring,
        hf1, ih]
      push_cast
      ring
    | pred k ih =>
      intro w
      have h := hf1 (w + ((-k - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I))
      rw [show w + ((-k - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I =
        w + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, ih] at h
      push_cast at h ⊢
      linear_combination -h
  let q : ℂ → ℂ := fun w => Complex.exp (2 * Real.pi * Complex.I * f w)
  have hqe : ∀ a b : ℂ, Complex.exp a = Complex.exp b → q a = q b := fun a b h => by
    obtain ⟨k, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    show Complex.exp _ = Complex.exp _
    rw [hfk]
    rcases he with rfl | rfl
    · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
    · exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, by push_cast; ring⟩
  let Q : ℂ → ℂ := fun ζ => if ζ = 0 then 0 else q (Complex.log ζ)
  have hQc : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro ζ₁
    rcases eq_or_ne ζ₁ 0 with rfl | h1
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, show Q 0 = 0 from if_pos rfl]
      refine (tendsto_zero_iff_norm_tendsto_zero.2 ?_).congr' (eventually_mem_nhdsWithin.mono
        fun ζ hζ => (if_neg hζ).symm)
      have hl : Tendsto Complex.log (𝓝[≠] 0) (comap Complex.re atBot) := by
        refine tendsto_comap_iff.2 ?_
        simp only [Function.comp_def, Complex.log_re]
        exact Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
      have him : Tendsto (fun ζ => UpperHalfPlane.im (c⁻¹ • Φ (Complex.log ζ))) (𝓝[≠] 0) atTop :=
        (tendsto_comap (f := UpperHalfPlane.im)).comp (htend.comp hl)
      have : ∀ ζ, ‖q (Complex.log ζ)‖ = Real.exp (-(2 * Real.pi * (f (Complex.log ζ)).im)) :=
        fun ζ => by simp [q, Complex.norm_exp, Complex.mul_re]
      simp only [this]
      show Tendsto (fun ζ =>
        Real.exp (-(2 * Real.pi * UpperHalfPlane.im (c⁻¹ • Φ (Complex.log ζ))))) _ _
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (him.const_mul_atTop (by positivity))
    · have hev : Q =ᶠ[𝓝 ζ₁] fun ζ => q (Complex.log ζ₁ + Complex.log (ζ / ζ₁)) := by
        filter_upwards [isOpen_ne.mem_nhds h1] with ζ hζ
        refine (if_neg hζ).trans (hqe _ _ ?_)
        rw [Complex.exp_log hζ, Complex.exp_add, Complex.exp_log h1,
          Complex.exp_log (div_ne_zero hζ h1), mul_div_cancel₀ _ h1]
      refine ContinuousAt.congr ?_ hev.symm
      exact (Complex.continuous_exp.comp (continuous_const.mul hfc)).continuousAt.comp
        (continuousAt_const.add ((continuousAt_id.div_const ζ₁).clog (by simp [h1])))
  set R := r / 2 with hR
  have hR0 : 0 < R := by positivity
  have hlog : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ R → (Complex.log ζ).re < Real.log r := fun ζ h0 h => by
    rw [Complex.log_re]
    exact Real.log_lt_log (norm_pos_iff.2 h0) (by linarith)
  have hQinj : InjOn Q (Metric.closedBall 0 R) := fun a ha b hb h => by
    rw [mem_closedBall_zero_iff] at ha hb
    by_cases ha0 : a = 0
    · by_contra hb0
      rw [show Q a = 0 from if_pos ha0,
        show Q b = _ from if_neg fun h' => hb0 (ha0.trans h'.symm)] at h
      exact Complex.exp_ne_zero _ h.symm
    by_cases hb0 : b = 0
    · rw [show Q a = _ from if_neg ha0, show Q b = 0 from if_pos hb0] at h
      exact absurd h (Complex.exp_ne_zero _)
    rw [show Q a = _ from if_neg ha0, show Q b = _ from if_neg hb0] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hfk' : ∃ m : ℤ, f (Complex.log a) = f (Complex.log b + m * (2 * Real.pi * Complex.I)) := by
      have h2 : f (Complex.log a) = f (Complex.log b) + k :=
        mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hk]; ring)
      rcases he with rfl | rfl
      · exact ⟨k, by rw [hfk, h2]; push_cast; ring⟩
      · exact ⟨-k, by rw [hfk, h2]; push_cast; ring⟩
    obtain ⟨m, hm⟩ := hfk'
    have h3 : Φ ((Complex.log a)) = Φ ((Complex.log b + m * (2 * Real.pi * Complex.I))) :=
      MulAction.injective c⁻¹ (UpperHalfPlane.ext hm)
    have h4 := congrArg (fun u => ι (p u)) h3
    rw [hproj _ (hlog a ha0 ha), hproj _ (by simpa using hlog b hb0 hb), Complex.exp_log ha0,
      Complex.exp_add, Complex.exp_log hb0, Complex.exp_int_mul_two_pi_mul_I, mul_one] at h4
    exact hchartinj a b (by linarith) (by linarith) h4
  -- a local lift near the puncture
  obtain ⟨ζ₀, hζ₀, hζR⟩ : ∃ ζ₀ : ℂ, ζ₀ ≠ 0 ∧ ‖ζ₀‖ = R / 2 :=
    ⟨((R / 2 : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (by positivity), by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩
  let br : ℂ → ℂ := fun ζ => Complex.log ζ₀ + Complex.log (ζ / ζ₀)
  have hnear : ∀ ζ ∈ Metric.closedBall ζ₀ (R / 4), ζ ≠ 0 ∧ ‖ζ‖ ≤ R ∧
      ζ / ζ₀ ∈ Complex.slitPlane := fun ζ hζ => by
    rw [mem_closedBall_iff_norm] at hζ
    have h1 := norm_le_norm_add_norm_sub ζ₀ ζ
    have h2 : ‖ζ / ζ₀ - 1‖ < 1 := by
      rw [div_sub_one hζ₀, norm_div, hζR, div_lt_one (by positivity)]
      linarith
    refine ⟨fun h => ?_, ?_, Complex.mem_slitPlane_iff.2 (Or.inl ?_)⟩
    · rw [h, zero_sub, norm_neg, hζR] at hζ
      linarith
    · have := norm_le_norm_add_norm_sub' ζ ζ₀
      linarith
    · have h3 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2)).1
      rw [Complex.sub_re, Complex.one_re] at h3
      linarith
  have hbr : ∀ ζ ∈ Metric.closedBall ζ₀ (R / 4), Complex.exp (br ζ) = ζ := fun ζ hζ => by
    rw [Complex.exp_add, Complex.exp_log hζ₀,
      Complex.exp_log (div_ne_zero (hnear ζ hζ).1 hζ₀), mul_div_cancel₀ _ hζ₀]
  have hbrre : ∀ ζ ∈ Metric.closedBall ζ₀ (R / 4), (br ζ).re < Real.log r := fun ζ hζ => by
    have := congrArg norm (hbr ζ hζ)
    rw [Complex.norm_exp] at this
    rw [← Real.exp_lt_exp, this, Real.exp_log (by linarith)]
    linarith [(hnear ζ hζ).2.1]
  have hL : IsLocalLift ι j N p v κ ζ₀ (R / 4) (fun ζ => Φ ((br ζ))) :=
    ⟨by positivity, fun ζ hζ => hin ζ (by linarith [(hnear ζ hζ).2.1]),
      fun ζ hζ => hpos ζ (by linarith [(hnear ζ hζ).2.1]),
      (hΦ).comp_continuousOn (continuousOn_const.add
        ((continuousOn_id.div_const ζ₀).clog fun ζ hζ => (hnear ζ hζ).2.2)),
      fun ζ hζ => by rw [hproj _ (hbrre ζ hζ), hbr ζ hζ]⟩
  -- in the coordinate of the cusp the lift is `Q`
  have hζ₀mem : ζ₀ ∈ Metric.closedBall ζ₀ (R / 4) := Metric.mem_closedBall_self (by positivity)
  have hGL : ∀ u : ℍ, expMoebius c⁻¹ u =
      Complex.exp (2 * Real.pi * Complex.I * ((c⁻¹ • u : ℍ) : ℂ)) := fun u => by
    rw [expMoebius, sl2_smul_coe]
  obtain ⟨a, hGd, ha, U, hU, hGc⟩ := exists_deriv_exp_moebius c⁻¹ (Φ (br ζ₀))
  have hLturn := hd _ _ _ _ _ hL ζ₀ (by simp; positivity)
  have h5 := (hLturn.comp_left (G := expMoebius c⁻¹) (show 0 < R / 4 by positivity)
    (UpperHalfPlane.continuous_coe.comp_continuousOn hL.continuousOn)
    (fun x hx y hy hxy => hL.injOn hx hy (UpperHalfPlane.ext hxy))
    (A := (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)
    (hGd.hasFDerivAt.restrictScalars ℝ) (det_restrictScalars_mul_pos ha) hU hGc).congr (G := Q) (by
      filter_upwards [Metric.closedBall_mem_nhds ζ₀ (show 0 < R / 4 by positivity)] with ζ hζ
      rw [hGL, show Q ζ = _ from if_neg (hnear ζ hζ).1]
      exact hqe _ _ (by rw [hbr ζ hζ, Complex.exp_log (hnear ζ hζ).1]))
  have h6 : Complex.HasTurning Q ζ₀ ((e : ℂ) * (2 * Real.pi * Complex.I)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 2 by positivity)] with ρ hρ
    rw [Complex.logChange_circle_eq_of_ball hQc.continuousOn hQinj hρ.1 hR0
      (show ‖ζ₀ - 0‖ + ρ ≤ R by simp [hζR]; linarith [hρ.2])
      (show ‖(0 : ℂ) - 0‖ + R ≤ R by simp)]
    let l : unitInterval → ℂ := fun t =>
      2 * Real.pi * Complex.I * f (Real.log R + 2 * Real.pi * Complex.I * (t : ℝ))
    have hl : ∀ t, Complex.exp (l t) = Q (Complex.smallCircle 0 R t) - Q 0 := fun t => by
      have hne : Complex.smallCircle 0 R t ≠ 0 := by
        simp [Complex.smallCircle, hR0.ne']
      rw [show Q 0 = 0 from if_pos rfl, sub_zero, show Q _ = _ from if_neg hne]
      refine hqe _ _ ?_
      rw [Complex.exp_log hne, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR0]
      simp [Complex.smallCircle]
    rw [Complex.logChange_eq (ℓ := l) (by fun_prop) fun t => hl t]
    simp only [l, Icc.coe_one, Icc.coe_zero, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
      mul_zero, add_zero, hf1]
    ring
  exact h5.unique h6

/-- **The lift of a disc at a puncture.**  One turn is a shear by `e = ± 1` in a coordinate of the
cusp, and the sense of the uniformisation is `e`. -/
theorem exists_cuspLift (hS : Surface.IsPuncturedSurface ι g n) (hu : IsUniformization Δ p)
    (hpA : IsFiniteAreaUniformization p)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (v : Puncture ι) {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hκ : 0 < chartTriple j N v.1 κ 0) :
    ∃ (R : ℝ) (Φ : ℂ → ℍ) (γ c : SL(2, ℝ)) (e : ℝ), 0 < R ∧
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin 2)) v.1 v.1) R ⊆
        (chartAt (EuclideanSpace ℝ (Fin 2)) v.1).target ∧
      Continuous Φ ∧
      (∀ w : ℂ, w.re < Real.log R → ι (p (Φ w)) = chartPoint v.1 κ (Complex.exp w)) ∧
      γ ∈ Δ ∧ (∀ w, Φ (w + 2 * Real.pi * Complex.I) = γ • Φ w) ∧
      IsCuspCoordinate ι p v c ∧ (e = 1 ∨ e = -1) ∧
      (∀ w : ℍ, γ • c • w = c • Teichmuller.trans e • w) ∧
      Tendsto (fun w => c⁻¹ • Φ w) (comap Complex.re atBot) atImInfty ∧
      ∀ d, (∀ y κ' c' ρ L, IsLocalLift ι j N p y κ' c' ρ L → ∀ ζ, ‖ζ - c'‖ < ρ →
        Complex.HasTurning (fun w => (L w : ℂ)) ζ d) → d = (e : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  have := t2Space_of_isPuncturedSurface hS
  set ch := chartAt (EuclideanSpace ℝ (Fin 2)) v.1
  -- a disc of the coordinate with no other puncture
  have hA : ∀ᶠ ζ in 𝓝 (0 : ℂ), ch v.1 + κ ζ ∈ ch.target ∧ 0 < chartTriple j N v.1 κ ζ ∧
      chartPoint v.1 κ ζ ∈ ((range ι)ᶜ \ {v.1})ᶜ := by
    have h0 : (0 : ℂ) ∈ {w | ch v.1 + κ w ∈ ch.target} := by simp [ch]
    have ho := (isOpen_chartDomain v.1 κ).mem_nhds h0
    refine Filter.Eventually.and ho (Filter.Eventually.and ?_ ?_)
    · exact ((continuousOn_chartTriple hj hN v.1 κ).continuousAt ho).eventually (lt_mem_nhds hκ)
    · refine ((continuousOn_chartPoint v.1 κ).continuousAt ho).eventually
        ((hS.2.2.1.sdiff (t := {v.1})).isClosed.isOpen_compl.mem_nhds ?_)
      rw [chartPoint_zero]
      exact fun h => h.2 rfl
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hA
  have hin : ∀ ζ : ℂ, ‖ζ‖ < r → ch v.1 + κ ζ ∈ ch.target := fun ζ hζ =>
    (hball (y := ζ) (by simpa using hζ)).1
  have hpos : ∀ ζ : ℂ, ‖ζ‖ < r → 0 < chartTriple j N v.1 κ ζ := fun ζ hζ =>
    (hball (y := ζ) (by simpa using hζ)).2.1
  have hchartinj : ∀ a b : ℂ, ‖a‖ < r → ‖b‖ < r → chartPoint v.1 κ a = chartPoint v.1 κ b →
      a = b := fun a b ha hb e =>
    κ.injective (add_left_cancel (ch.symm.injOn (hin a ha) (hin b hb) e))
  have hrng : ∀ ζ : ℂ, ‖ζ‖ < r → ζ ≠ 0 → chartPoint v.1 κ ζ ∈ range ι := fun ζ hζ hne => by
    by_contra h
    exact (hball (y := ζ) (by simpa using hζ)).2.2
      ⟨h, fun e => hne (hchartinj ζ 0 hζ (by simpa using hr) (by rw [e, chartPoint_zero]))⟩
  -- the chart as an embedding of the plane and the lift
  have hsmall : ∀ w : ℂ, ‖(r : ℂ) * OpenPartialHomeomorph.univUnitBall w‖ < r := fun w => by
    have h1 : (OpenPartialHomeomorph.univUnitBall w : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w)
    rw [mem_ball_zero_iff] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr h1
  let E : ℂ → Sbar := fun w => chartPoint v.1 κ ((r : ℂ) * OpenPartialHomeomorph.univUnitBall w)
  have hE0 : E 0 = v.1 := by
    show chartPoint v.1 κ _ = _
    rw [OpenPartialHomeomorph.univUnitBall_apply, smul_zero, mul_zero, chartPoint_zero]
  have hEc : Continuous E := (continuousOn_chartPoint v.1 κ).comp_continuous
    (continuous_const.mul (continuousOn_univ.1 (by
      simpa only [OpenPartialHomeomorph.univUnitBall_source] using
        (OpenPartialHomeomorph.univUnitBall (E := ℂ)).continuousOn)))
    fun w => hin _ (hsmall w)
  have hEinj : Function.Injective E := fun a b e =>
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ a) (mem_univ b)
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (hchartinj _ _ (hsmall a) (hsmall b) e))
  have hEo : IsOpenMap E := by
    intro A hA
    have h1 : IsOpen (OpenPartialHomeomorph.univUnitBall '' A) :=
      (OpenPartialHomeomorph.univUnitBall (E := ℂ)).isOpen_image_of_subset_source hA (subset_univ A)
    have h2 : IsOpen ((fun z : ℂ => ch v.1 + κ ((r : ℂ) * z)) ''
        (OpenPartialHomeomorph.univUnitBall '' A)) :=
      ((Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans
        (κ.toHomeomorph.trans (Homeomorph.addLeft (ch v.1)))).isOpenMap _ h1
    have h3 := ch.symm.isOpen_image_of_subset_source h2 (by
      rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
      exact hin _ (hsmall w))
    simpa [image_image, E, chartPoint] using h3
  have hmem : ∀ z : ℂ, E (Complex.exp z) ∈ range ι := fun z => hrng _ (hsmall _) fun h => by
    refine Complex.exp_ne_zero z (hEinj ?_)
    rw [hE0]
    show chartPoint v.1 κ _ = _
    rw [h, chartPoint_zero]
  obtain ⟨s₀, hs₀⟩ := hmem 0
  obtain ⟨u₀, hu₀⟩ := hu.2.1.surjective s₀
  obtain ⟨γ, Ψ, hlift, -⟩ := hu.exists_isEndLift_of_chart hS.2.1 v.2
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hEc hEinj hEo) hE0 hmem
    (z₀ := 0) (u₀ := u₀) (by rw [hu₀, hs₀])
  obtain ⟨D, hDm, hDs, hDf⟩ := hpA.exists_measurableSet
  obtain ⟨c, hc, ⟨e, he, hγ⟩, htend⟩ := hlift.exists_isCuspChart_turn_tendsto hDm hDs hDf
  obtain ⟨θ, hθc, hθ2, hθ, hθb⟩ := exists_discLog hr
  have hproj : ∀ w : ℂ, w.re < Real.log (r / 2) →
      ι (p (Ψ (θ w))) = chartPoint v.1 κ (Complex.exp w) := fun w hw => by
    rw [hlift.proj_apply]
    show chartPoint v.1 κ _ = _
    rw [hθ w hw]
  refine ⟨r / 2, Ψ ∘ θ, γ, c, e, by linarith, fun u hu' => ?_, hlift.continuous_lift.comp hθc,
    hproj, hlift.mem, fun w => by simp only [Function.comp_apply, hθ2, hlift.apply_add],
    hc.isCuspCoordinate hu, he, hγ, htend.comp hθb, fun d hd => ?_⟩
  · rw [mem_ball_iff_norm] at hu'
    have h := hin (κ.symm (u - ch v.1)) (by rw [κ.symm.norm_map]; linarith)
    rwa [κ.apply_symm_apply, add_sub_cancel] at h
  refine turning_eq_of_cuspLift (half_pos hr) (fun ζ hζ => hin ζ (by linarith))
    (fun ζ hζ => hpos ζ (by linarith))
    (fun a b ha hb => hchartinj a b (by linarith) (by linarith)) (hlift.continuous_lift.comp hθc)
    hproj (fun w => by simp only [Function.comp_apply, hθ2, hlift.apply_add]) he hγ
    (htend.comp hθb) hd

/-- **The sign of the field.**  With a puncture, the uniformisation is positive for `N` or
`-N`. -/
theorem exists_isPositiveUniformization (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n)
    (hpA : IsFiniteAreaUniformization p)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) :
    ∃ N' : Sbar → EuclideanSpace ℝ (Fin 3), Continuous N' ∧
      (∀ x, N' x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x)) ∧
      IsPositiveUniformization ι j N' p := by
  obtain ⟨Δ, hu⟩ := hpA.1
  obtain ⟨v, hv⟩ : ((range ι)ᶜ).Nonempty := by
    rw [← ncard_pos hS.2.2.1, hS.2.2.2]
    omega
  obtain ⟨d, hd⟩ := exists_turning_eq hS.2.1 hj hN hinj htr hu.2.2.1
  obtain ⟨κ, hκ⟩ := exists_chartTriple_pos hj hinj htr v
  obtain ⟨-, -, -, -, e, -, -, -, -, -, -, -, he, -, -, hde⟩ :=
    exists_cuspLift hS hu hpA hj hN ⟨v, hv⟩ hκ
  rcases he with rfl | rfl
  · refine ⟨N, hN, htr, fun y κ c ρ L hL => ?_⟩
    have h := hd y κ c ρ L hL c (by simpa using hL.radius_pos)
    rwa [hde d hd, Complex.ofReal_one, one_mul] at h
  · refine ⟨fun x => -N x, hN.neg, fun x ⟨w, hw⟩ => htr x ⟨-w, ?_⟩,
      isPositiveUniformization_neg hd (by rw [hde d hd]; push_cast; ring)⟩
    exact (map_neg _ w).trans ((congrArg Neg.neg hw).trans (neg_neg _))

/-- **End models exist.** -/
theorem nonempty_endModel {Γ : Subgroup SL(2, ℝ)} (hS : Surface.IsPuncturedSurface ι g n)
    (hΓ : IsSpinGroup ι j N p Γ) (hpA : IsFiniteAreaUniformization p)
    (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j) (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hpos : IsPositiveUniformization ι j N p) (v : Puncture ι) (h : ℝ) :
    Nonempty (EndModel ι j N p Γ v h) := by
  have hu := hΓ.isUniformization
  obtain ⟨κ, hκ⟩ := exists_chartTriple_pos hj hinj htr v.1
  obtain ⟨R, Φ, γ, c, e, hR, hball, hΦ, hproj, hγΓ, hadd, hc, he, hγ, htend, hde⟩ :=
    exists_cuspLift hS hu hpA hj hN v hκ
  obtain ⟨d, hd⟩ := exists_turning_eq hS.2.1 hj hN hinj htr hu.2.2.1
  obtain ⟨ρ, L, hL, -⟩ := exists_isLocalLift hS.2.1 hj hN hu.2.2.1 UpperHalfPlane.I
    (exists_chartTriple_pos hj hinj htr _).choose_spec
  have hd1 : d = 2 * Real.pi * Complex.I :=
    (hd _ _ _ _ _ hL 0 (by simpa using hL.radius_pos)).unique (hpos _ _ _ _ _ hL)
  have he1 : e = 1 := by
    have h1 : (e : ℂ) = 1 := mul_right_cancel₀ Complex.two_pi_I_ne_zero
      (by rw [one_mul, ← hde d hd, hd1])
    exact_mod_cast h1
  subst he1
  have hturn : γ = c * -Teichmuller.trans 1 * c⁻¹ :=
    hΓ.eq_of_smul_eq hγΓ (hΓ.neg_shear_mem v c hc) (z := c • UpperHalfPlane.I) (by
      rw [hγ, mul_smul, mul_smul, inv_smul_smul, neg_smul_eq])
  refine ⟨⟨κ, R, Φ, γ, cuspVec c h, hR, hball, hΦ, hproj, hγΓ, hadd, ?_, c, hc, rfl, hturn,
    htend⟩⟩
  rw [← chartTriple_zero hj]
  exact hκ

end Skein.RogerYang.Classical
