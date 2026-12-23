/-
Lifts to spinors which are the projection of the north spinor on a given closed set.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Lifts with given values at the bottom

A vector of the open cone `-v.1 < ‖v.2‖`, which holds every vector with non-negative first
coordinate but the zero vector, has the projection of `(1, 0)` as a spinor.  When a family of
vectors stays in the cone on a closed set, a lift at the time `1` which differs there from this
spinor by an exponential gives a lift at the time `0` equal to it there.

## Main results

* `Sutured.exists_log_project`: two projections differ by an exponential over the cone.
* `Sutured.exists_lift_eq_project`: lifts along homotopies with the values on the closed set.
-/

open Set Function PoleDegree EulerVect ComplexConjugate FloerAnalysis.SpinClass

noncomputable section

namespace Sutured

/-- The length is at least the first coordinate. -/
theorem abs_fst_le_len (v : ℝ × ℂ) : |v.1| ≤ len v :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- The length is at least the norm of the second coordinate. -/
theorem norm_snd_le_len (v : ℝ × ℂ) : ‖v.2‖ ≤ len v := by
  rw [← abs_norm v.2]
  exact Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg v.1))

/-- A vector of the cone is off the negative pole. -/
theorem len_add_pos {v : ℝ × ℂ} (hv : -v.1 < ‖v.2‖) : 0 < len v + v.1 := by
  linarith [norm_snd_le_len v]

/-- A nonzero vector with non-negative first coordinate is in the cone. -/
theorem neg_fst_lt_norm_snd {v : ℝ × ℂ} (h : 0 ≤ v.1) (hv : v ≠ 0) : -v.1 < ‖v.2‖ := by
  rcases h.lt_or_eq with h | h
  · linarith [norm_nonneg v.2]
  · rw [← h, neg_zero, norm_pos_iff]
    exact fun e => hv (Prod.ext h.symm e)

/-- In the cone the second coordinate is less than three times the distance from the negative
pole. -/
theorem norm_snd_lt_mul_len_add {v : ℝ × ℂ} (hv : -v.1 < ‖v.2‖) :
    ‖v.2‖ < 3 * (len v + v.1) := by
  rcases le_or_gt 0 v.1 with h | h
  · linarith [norm_snd_le_len v, len_add_pos hv]
  · nlinarith [len_sq v, norm_snd_le_len v, norm_nonneg v.2]

/-- The projection of the north spinor to a vector of the cone is not zero. -/
theorem project_north_ne_zero {v : ℝ × ℂ} (hv : -v.1 < ‖v.2‖) : project v (1, 0) ≠ 0 := fun e => by
  have h := congrArg Prod.fst e
  simp only [project, mul_one, mul_zero, add_zero, Prod.fst_zero, Complex.ofReal_eq_zero] at h
  exact (len_add_pos hv).ne' h

/-- The projection of a fixed pair is continuous in the vector. -/
theorem continuous_project (σ : ℂ × ℂ) : Continuous fun v : ℝ × ℂ => project v σ := by
  have := continuous_len
  unfold project
  fun_prop

/-- **Two projections over the cone.**  For a vector `w` near the north the projection of its
spinor is an exponential multiple of the projection of `(1, 0)` over the cone. -/
theorem exists_log_project {w : ℝ × ℂ} (hw : 3 * ‖w.2‖ < w.1) :
    ∃ L : ℝ × ℂ → ℂ, ContinuousOn L {v | -v.1 < ‖v.2‖} ∧ ∀ v : ℝ × ℂ, -v.1 < ‖v.2‖ →
      project v (project w (1, 0)) =
        (Complex.exp (L v) * (project v (1, 0)).1, Complex.exp (L v) * (project v (1, 0)).2) := by
  set a : ℂ := ((len w + w.1 : ℝ) : ℂ) with ha
  have hw' : 0 < w.1 := lt_of_le_of_lt (by positivity) hw
  have hwa : 0 < len w + w.1 :=
    add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (abs_fst_le_len w)) hw'
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.2 hwa.ne'
  set z : ℝ × ℂ → ℂ := fun v => conj v.2 / ((len v + v.1 : ℝ) : ℂ) * (w.2 / a)
  have hq : ∀ v : ℝ × ℂ, -v.1 < ‖v.2‖ → ‖conj v.2 / ((len v + v.1 : ℝ) : ℂ)‖ < 3 := fun v hv => by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (len_add_pos hv), div_lt_iff₀ (len_add_pos hv)]
    exact norm_snd_lt_mul_len_add hv
  have hw1 : ‖w.2 / a‖ < 1 / 3 := by
    rw [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwa, div_lt_iff₀ hwa]
    linarith [abs_fst_le_len w, le_abs_self w.1]
  have hz : ∀ v : ℝ × ℂ, -v.1 < ‖v.2‖ → 1 + z v ∈ Complex.slitPlane := fun v hv => by
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖z v‖ < 1 := by
      rw [show z v = _ from rfl, norm_mul]
      nlinarith [hq v hv, hw1, norm_nonneg (w.2 / a), norm_nonneg (conj v.2 / ((len v + v.1 : ℝ) : ℂ))]
    have h2 := (Complex.abs_re_le_norm (z v)).trans_lt h1
    rw [abs_lt] at h2
    simpa using (show 0 < 1 + (z v).re by linarith)
  refine ⟨fun v => Complex.log a + Complex.log (1 + z v), ?_, fun v hv => ?_⟩
  · refine continuousOn_const.add ((continuousOn_const.add ?_).clog hz)
    exact (((Complex.continuous_conj.comp continuous_snd).continuousOn).div
      ((Complex.continuous_ofReal.comp (continuous_len.add continuous_fst)).continuousOn)
      fun v hv => Complex.ofReal_ne_zero.2 (len_add_pos hv).ne').mul continuousOn_const
  · have hd : ((len v + v.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_add_pos hv).ne'
    have hs := mul_conj_snd v
    rw [Complex.exp_add, Complex.exp_log ha0, Complex.exp_log (Complex.slitPlane_ne_zero (hz v hv))]
    have h1 : (project w (1, 0)).1 = a := by simp [project, a]
    have h2 : (project w (1, 0)).2 = w.2 := by simp [project]
    generalize hσ : project w (1, 0) = σ at h1 h2
    simp only [project, h1, h2, z, mul_one, mul_zero, add_zero]
    refine Prod.ext ?_ ?_ <;> field_simp
    linear_combination -w.2 * hs

variable {X : Type*} [PseudoMetricSpace X] {K B : Set X}

/-- **Lifting with given values on a closed set.** -/
theorem exists_lift_eq_project (hK : IsCompact K) (hB : IsClosed B) (hBK : B ⊆ K)
    {f : ℝ × X → ℝ × ℂ} (hf : ContinuousOn f (Icc 0 1 ×ˢ K))
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, f p ≠ 0)
    (hpos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ B, -(f p).1 < ‖(f p).2‖) {s₁ : X → ℂ × ℂ} (hs : ContinuousOn s₁ K)
    (hsx : ∀ x ∈ K, IsSpinor (f (1, x)) (s₁ x) ∧ s₁ x ≠ 0) {l : X → ℂ} (hl : ContinuousOn l B)
    (hsl : ∀ x ∈ B, s₁ x = (Complex.exp (l x) * (project (f (1, x)) (1, 0)).1,
      Complex.exp (l x) * (project (f (1, x)) (1, 0)).2)) :
    ∃ s : X → ℂ × ℂ, ContinuousOn s K ∧ (∀ x ∈ K, IsSpinor (f (0, x)) (s x) ∧ s x ≠ 0) ∧
      ∀ x ∈ B, s x = project (f (0, x)) (1, 0) := by
  set K' : Set (ℝ × X) := Icc 0 1 ×ˢ K
  have hmax : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K', (max p.1 τ, p.2) ∈ K' := fun τ hτ p hp =>
    ⟨⟨le_max_of_le_right hτ.1, max_le hp.1.2 hτ.2⟩, hp.2⟩
  -- lifts at all times at once
  obtain ⟨S, hS, hSp, hrel⟩ := exists_lift_rel (isCompact_Icc.prod hK)
    (f := fun p : ℝ × (ℝ × X) => f (max p.2.1 p.1, p.2.2))
    (hf.comp (by fun_prop) fun p hp => hmax p.1 hp.1 p.2 hp.2)
    (fun p hp => h0 _ (hmax p.1 hp.1 p.2 hp.2))
    (s₁ := fun p : ℝ × X => s₁ p.2) (hs.comp continuous_snd.continuousOn fun p hp => hp.2)
    fun p hp => by simpa [max_eq_right hp.1.2] using hsx p.2 hp.2
  have hend : ∀ x ∈ K, S (1, x) = s₁ x := fun x hx =>
    hrel (1, x) ⟨right_mem_Icc.2 zero_le_one, hx⟩ fun t ht => by simp [max_eq_left ht.2]
  have hsub : Icc (0 : ℝ) 1 ×ˢ B ⊆ K' := prod_mono Subset.rfl hBK
  have hcan : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ B,
      IsSpinor (f p) (S p) ∧ S p ≠ 0 := fun p hp => by
    simpa [max_eq_left hp.1.1] using hSp p (hsub hp)
  set μ : ℝ × X → ℂ := fun p => spinorFactor (project (f p) (1, 0)) (S p)
  have hμc : ContinuousOn μ (Icc (0 : ℝ) 1 ×ˢ B) :=
    continuousOn_spinorFactor ((continuous_project _).comp_continuousOn (hf.mono hsub))
      (hS.mono hsub) fun p hp => project_north_ne_zero (hpos p hp)
  have hμ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ B,
      S p = (μ p * (project (f p) (1, 0)).1, μ p * (project (f p) (1, 0)).2) := fun p hp =>
    eq_spinorFactor (h0 p (hsub hp)) (isSpinor_project _ _) (project_north_ne_zero (hpos p hp))
      (hcan p hp).1
  have hμ0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ B, μ p ≠ 0 := fun p hp e => (hcan p hp).2 <| by
    rw [hμ p hp, e, zero_mul, zero_mul]
    rfl
  have hsym : ∀ p ∈ B ×ˢ Icc (0 : ℝ) 1, ((1 - p.2 : ℝ), p.1) ∈ Icc (0 : ℝ) 1 ×ˢ B := fun p hp =>
    ⟨⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩, hp.1⟩
  obtain ⟨ψ, hψ, hψe⟩ := ContinuousLog.exists_log_of_homotopy (hK.of_isClosed_subset hB hBK)
    (fun p : X × ℝ => μ (1 - p.2, p.1)) (hμc.comp (by fun_prop) hsym)
    fun p hp => hμ0 _ (hsym p hp)
  have hμ1 : ∀ x ∈ B, μ (1, x) = Complex.exp (l x) := fun x hx => by
    simp only [μ]
    rw [hend x (hBK hx), hsl x hx,
      spinorFactor_mul (project_north_ne_zero (hpos _ ⟨right_mem_Icc.2 zero_le_one, hx⟩))]
  obtain ⟨Λ, hΛ⟩ := ContinuousMap.exists_restrict_eq hB
    ⟨B.domRestrict fun x => l x + ψ x, continuousOn_iff_continuous_domRestrict.1 (hl.add hψ)⟩
  have hΛ' : ∀ x ∈ B, Λ x = l x + ψ x := fun x hx => congrArg (fun F => F ⟨x, hx⟩) hΛ
  have hS0 : ContinuousOn (fun x => S (0, x)) K :=
    hS.comp (by fun_prop) fun x hx => ⟨left_mem_Icc.2 zero_le_one, hx⟩
  have he : ContinuousOn (fun x => Complex.exp (-Λ x)) K :=
    (Complex.continuous_exp.comp Λ.continuous.neg).continuousOn
  refine ⟨fun x => (Complex.exp (-Λ x) * (S (0, x)).1, Complex.exp (-Λ x) * (S (0, x)).2),
    (he.mul hS0.fst).prodMk (he.mul hS0.snd), fun x hx => ?_, fun x hx => ?_⟩
  · have h := hSp (0, x) ⟨left_mem_Icc.2 zero_le_one, hx⟩
    simp only [max_self] at h
    refine ⟨h.1.mul _, fun e => h.2 ?_⟩
    exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left (Complex.exp_ne_zero _))
      ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left (Complex.exp_ne_zero _))
  · have h1 : μ (0, x) = Complex.exp (Λ x) := by
      have h2 := hψe x hx
      simp only [sub_self, sub_zero] at h2
      rw [h2, hμ1 x hx, hΛ' x hx, Complex.exp_add]
    dsimp only
    rw [hμ (0, x) ⟨left_mem_Icc.2 zero_le_one, hx⟩, h1, ← mul_assoc, ← mul_assoc,
      ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, one_mul]

end Sutured
