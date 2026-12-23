/-
Functions with bounded elliptic equations are near finitely many.
-/
import Canon.Lemmas.Analysis.DiracSystem.Compact
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.SeibergWitten.DiscSurface.SmallDiscs

/-!
# Functions with bounded elliptic equations are near finitely many

An elliptic operator of order one on a part of the plane is given. The functions for which they and
the operator are bounded in square mean on a compact set are near finitely many test functions, in
square mean on a smaller compact set.

## Main result

* `SeibergWitten.DiscSurface.exists_finite_near`
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {U : Set ℂ} {A B C : ℂ → ℂ →L[ℝ] ℂ}

/-- The values at two directions bound a linear map on the plane. -/
private theorem norm_sq_le (L : ℂ →L[ℝ] ℂ) : ‖L‖ ^ 2 ≤ 2 * (‖L 1‖ ^ 2 + ‖L I‖ ^ 2) := by
  have h2 : ‖L‖ ≤ ‖L 1‖ + ‖L I‖ := by
    refine L.opNorm_le_bound (by positivity) fun v => ?_
    have h3 : L v = v.re • L 1 + v.im • L I := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp [re_add_im]
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, mul_comm ‖L 1‖,
      mul_comm ‖L I‖]
    gcongr
    exacts [abs_re_le_norm v, abs_im_le_norm v]
  nlinarith [norm_nonneg L, sq_nonneg (‖L 1‖ - ‖L I‖)]

/-- The equation bounds the derivatives of functions on small discs. -/
private theorem exists_ball_integral_fderiv_le (hU : IsOpen U) (hA : ContinuousOn A U)
    (hB : ContinuousOn B U) (hC : ContinuousOn C U) (he : IsPlaneElliptic A B U) {z : ℂ}
    (hz : z ∈ U) : ∃ ρ > 0, ∃ c : ℝ, ∀ w, IsPlaneTest (ball z ρ) w →
      ∫ x, ‖fderiv ℝ w x‖ ^ 2 ≤ c * ∫ x, ‖planeOperator A B C w x‖ ^ 2 := by
  obtain ⟨K, -, ρ, hρ, -, h⟩ := exists_integral_norm_sq_fderiv_le hU hA hB hC hz (he z hz)
  refine ⟨ρ, hρ, 2 * K, fun w hw => ?_⟩
  have hd := hw.contDiff.continuous_fderiv (by simp)
  have h1 (x) (hx : x ∉ tsupport w) : fderiv ℝ w x = 0 := fderiv_of_notMem_tsupport ℝ hx
  have h2 (v : ℂ) : Integrable fun x => ‖fderiv ℝ w x v‖ ^ 2 :=
    ((hd.clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
      (.intro hw.hasCompactSupport fun x hx => by simp [h1 x hx])
  have h3 : Integrable fun x => ‖fderiv ℝ w x‖ ^ 2 :=
    (hd.norm.pow 2).integrable_of_hasCompactSupport
      (.intro hw.hasCompactSupport fun x hx => by simp [h1 x hx])
  calc ∫ x, ‖fderiv ℝ w x‖ ^ 2
    _ ≤ ∫ x, 2 * (‖fderiv ℝ w x 1‖ ^ 2 + ‖fderiv ℝ w x I‖ ^ 2) :=
      integral_mono h3 (((h2 1).add (h2 I)).const_mul 2) fun x => norm_sq_le _
    _ ≤ 2 * K * ∫ x, ‖planeOperator A B C w x‖ ^ 2 := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h w hw) zero_le_two

/-- The operator at the product with a cut-off. -/
private theorem planeOperator_smul {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (x : ℂ) : planeOperator A B C (fun x => χ x • g x) x =
      χ x • planeOperator A B C g x +
        (fderiv ℝ χ x 1 • A x (g x) + fderiv ℝ χ x I • B x (g x)) := by
  have h : fderiv ℝ (fun x => χ x • g x) x = χ x • fderiv ℝ g x + (fderiv ℝ χ x).smulRight (g x) :=
    fderiv_fun_smul (hχ.differentiable (by simp) x) (hg.differentiable (by simp) x)
  simp only [planeOperator, h, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add,
    map_smul, smul_add]
  abel

/-- The operator has continuous values. -/
private theorem continuousOn_planeOperator (hA : ContinuousOn A U) (hB : ContinuousOn B U)
    (hC : ContinuousOn C U) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContinuousOn (planeOperator A B C g) U := by
  have h := (hg.continuous_fderiv (by simp)).continuousOn (s := U)
  exact ((hA.clm_apply (h.clm_apply continuousOn_const)).add
    (hB.clm_apply (h.clm_apply continuousOn_const))).add (hC.clm_apply hg.continuous.continuousOn)

/-- Cut-offs keep bounds of a function and its equation. -/
private theorem exists_integral_smul_le (hA : ContinuousOn A U) (hB : ContinuousOn B U)
    (hC : ContinuousOn C U) {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχQ : tsupport χ ⊆ Q) (hχ1 : ∀ x, |χ x| ≤ 1) :
    ∃ c : ℝ, ∀ g : ℂ → ℂ, ContDiff ℝ ∞ g → ∫ x in Q, ‖g x‖ ^ 2 ≤ 1 →
      ∫ x in Q, ‖planeOperator A B C g x‖ ^ 2 ≤ 1 → ∫ x, ‖χ x • g x‖ ^ 2 ≤ 1 ∧
        ∫ x, ‖planeOperator A B C (fun x => χ x • g x) x‖ ^ 2 ≤ c := by
  have hχ' := hχ.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn
    (f := fun x => ‖fderiv ℝ χ x 1‖ * ‖A x‖ + ‖fderiv ℝ χ x I‖ * ‖B x‖)
    (((hχ'.clm_apply continuous_const).norm.continuousOn.mul (hA.mono hQU).norm).add
      ((hχ'.clm_apply continuous_const).norm.continuousOn.mul (hB.mono hQU).norm))
  refine ⟨2 + 2 * M ^ 2, fun g hg h1 h2 => ⟨?_, ?_⟩⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun h => hx (hχQ h)]]
    refine (setIntegral_mono_on ?_ ?_ hQ.measurableSet fun x _ => ?_).trans h1
    · exact ((hχ.continuous.smul hg.continuous).norm.pow 2).continuousOn.integrableOn_compact hQ
    · exact (hg.continuous.norm.pow 2).continuousOn.integrableOn_compact hQ
    · rw [norm_smul, mul_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) (hχ1 x))
  · have hD := continuousOn_planeOperator (hA.mono hQU) (hB.mono hQU) (hC.mono hQU) hg
    have hD' := continuousOn_planeOperator (hA.mono hQU) (hB.mono hQU) (hC.mono hQU)
      (hχ.smul hg)
    have h3 : IntegrableOn (fun x => ‖planeOperator A B C g x‖ ^ 2) Q :=
      (hD.norm.pow 2).integrableOn_compact hQ
    have h4 : IntegrableOn (fun x => ‖g x‖ ^ 2) Q :=
      (hg.continuous.norm.pow 2).continuousOn.integrableOn_compact hQ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) fun x hx => by
      have h5 : x ∉ tsupport χ := fun h => hx (hχQ h)
      rw [planeOperator_smul hχ hg, image_eq_zero_of_notMem_tsupport h5,
        fderiv_of_notMem_tsupport ℝ h5]
      simp]
    calc ∫ x in Q, ‖planeOperator A B C (fun x => χ x • g x) x‖ ^ 2
      _ ≤ ∫ x in Q, (2 * ‖planeOperator A B C g x‖ ^ 2 + 2 * M ^ 2 * ‖g x‖ ^ 2) := by
        refine setIntegral_mono_on ((hD'.norm.pow 2).integrableOn_compact hQ)
          ((h3.const_mul 2).add (h4.const_mul _)) hQ.measurableSet fun x hx => ?_
        rw [planeOperator_smul hχ hg]
        have h5 : ‖χ x • planeOperator A B C g x‖ ≤ ‖planeOperator A B C g x‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)
        have h6 : ‖fderiv ℝ χ x 1 • A x (g x) + fderiv ℝ χ x I • B x (g x)‖ ≤ M * ‖g x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul]
          have h7 := (le_abs_self _).trans (hM x hx)
          have h8 := (A x).le_opNorm (g x)
          have h9 := (B x).le_opNorm (g x)
          calc ‖fderiv ℝ χ x 1‖ * ‖A x (g x)‖ + ‖fderiv ℝ χ x I‖ * ‖B x (g x)‖
            _ ≤ ‖fderiv ℝ χ x 1‖ * (‖A x‖ * ‖g x‖) + ‖fderiv ℝ χ x I‖ * (‖B x‖ * ‖g x‖) := by
              gcongr
            _ = (‖fderiv ℝ χ x 1‖ * ‖A x‖ + ‖fderiv ℝ χ x I‖ * ‖B x‖) * ‖g x‖ := by ring
            _ ≤ M * ‖g x‖ := by gcongr
        have h7 := norm_add_le (χ x • planeOperator A B C g x)
          (fderiv ℝ χ x 1 • A x (g x) + fderiv ℝ χ x I • B x (g x))
        nlinarith [norm_nonneg (χ x • planeOperator A B C g x +
          (fderiv ℝ χ x 1 • A x (g x) + fderiv ℝ χ x I • B x (g x))),
          sq_nonneg (‖planeOperator A B C g x‖ - M * ‖g x‖), h7.trans (add_le_add h5 h6)]
      _ = 2 * (∫ x in Q, ‖planeOperator A B C g x‖ ^ 2) + 2 * M ^ 2 * ∫ x in Q, ‖g x‖ ^ 2 := by
        rw [integral_add (h3.const_mul 2) (h4.const_mul _), integral_const_mul, integral_const_mul]
      _ ≤ 2 + 2 * M ^ 2 := by nlinarith [sq_nonneg M]

/-- **Functions with bounded elliptic equations are near finitely many** test functions. -/
theorem exists_finite_near (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hC : ContDiffOn ℝ ∞ C U) (he : IsPlaneElliptic A B U) {Q Q' : Set ℂ} (hQ : IsCompact Q)
    (hQ' : IsCompact Q') (hQQ' : Q ⊆ interior Q') (hQU : Q' ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (ℂ → ℂ), S.Finite ∧ (∀ f ∈ S, IsPlaneTest (interior Q') f) ∧ ∀ g, ContDiff ℝ ∞ g →
      ∫ z in Q', ‖g z‖ ^ 2 ≤ 1 → ∫ z in Q', ‖planeOperator A B C g z‖ ^ 2 ≤ 1 →
        ∃ f ∈ S, ∫ z in Q, ‖g z - f z‖ ^ 2 ≤ ε := by
  classical
  -- small balls
  have h1 : ∀ z ∈ Q, ∃ ρ > 0, ∃ c : ℝ, ball z ρ ⊆ interior Q' ∧
      ∀ w, IsPlaneTest (ball z ρ) w →
        ∫ x, ‖fderiv ℝ w x‖ ^ 2 ≤ c * ∫ x, ‖planeOperator A B C w x‖ ^ 2 := by
    intro z hz
    obtain ⟨ρ, hρ, c, h⟩ := exists_ball_integral_fderiv_le hU hA.continuousOn hB.continuousOn
      hC.continuousOn he (hQU (interior_subset (hQQ' hz)))
    obtain ⟨ρ', hρ', h'⟩ := Metric.isOpen_iff.1 isOpen_interior z (hQQ' hz)
    refine ⟨min ρ ρ', lt_min hρ hρ', c, (ball_subset_ball (min_le_right _ _)).trans h',
      fun w hw => h w ⟨hw.1, hw.2, hw.3.trans (ball_subset_ball (min_le_left _ _))⟩⟩
  choose! ρ hρ c hρQ hc using h1
  obtain ⟨t, htQ, ht⟩ := hQ.elim_nhds_subcover (fun z => ball z (ρ z / 2))
    fun z hz => ball_mem_nhds z (half_pos (hρ z hz))
  -- cut-offs
  have h2 : ∀ z ∈ Q, ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ball z (ρ z) ∧
      (∀ x, |χ x| ≤ 1) ∧ ∀ x ∈ ball z (ρ z / 2), χ x = 1 := by
    intro z hz
    obtain ⟨χ, hχ, hχc, hχs, hχ01, W, -, hW, hχ1⟩ := DiracSystem.exists_cutoff
      (isCompact_closedBall z (ρ z / 2)) isOpen_ball
      (closedBall_subset_ball (half_lt_self (hρ z hz)))
    exact ⟨χ, hχ, hχc, hχs, fun x => abs_le.2 ⟨by linarith [(hχ01 x).1], (hχ01 x).2⟩,
      fun x hx => hχ1 x (hW (ball_subset_closedBall hx))⟩
  choose! χ hχ hχc hχs hχ1 hχx using h2
  have hQ'' (z) (hz : z ∈ Q) : tsupport (χ z) ⊆ Q' :=
    (hχs z hz).trans ((hρQ z hz).trans interior_subset)
  choose! c' hc' using fun z hz => exists_integral_smul_le hA.continuousOn hB.continuousOn
    hC.continuousOn hQ' hQU (hχ z hz) (hQ'' z hz) (hχ1 z hz)
  -- otherwise there is a sequence of functions which are not near each other
  by_contra! h
  obtain ⟨g, hg, hgg⟩ := exists_seq_of_forall_finset_exists
    (fun g : ℂ → ℂ => ContDiff ℝ ∞ g ∧ ∫ z in Q', ‖g z‖ ^ 2 ≤ 1 ∧
      ∫ z in Q', ‖planeOperator A B C g z‖ ^ 2 ≤ 1) (fun f g => ε < ∫ z in Q, ‖g z - f z‖ ^ 2)
    fun s hs => by
      obtain ⟨ψ, hψ, hψc, hψs, -, W, -, hW, hψ1⟩ :=
        DiracSystem.exists_cutoff hQ isOpen_interior hQQ'
      obtain ⟨g, hg, h1, h2, h3⟩ := h ((fun (f : ℂ → ℂ) z => ψ z • f z) '' s)
        (s.finite_toSet.image _) (by
          rintro _ ⟨f, hf, rfl⟩
          exact ⟨hψ.smul (hs f hf).1, hψc.smul_right,
            (closure_mono (Function.support_smul_subset_left _ _)).trans hψs⟩)
      refine ⟨g, ⟨hg, h1, h2⟩, fun f hf => (h3 _ ⟨f, hf, rfl⟩).trans_eq
        (setIntegral_congr_fun hQ.measurableSet fun z hz => ?_)⟩
      simp only [hψ1 z (hW hz), one_smul]
  -- two of them are near each other in all small balls
  have h3 : ∀ z ∈ t, ∃ (N : ℕ) (k : ℕ → Fin N), ∀ n m, k n = k m →
      ∫ x, ‖χ z x • g n x - χ z x • g m x‖ ^ 2 < ε / (t.card + 1) := by
    intro z hz
    have hzQ := htQ z hz
    refine DiracSystem.exists_finite_colouring (u := fun n x => χ z x • g n x)
      (B := max 1 (|c z| * c' z)) (hχc z hzQ).isCompact
      (fun n => ((hχ z hzQ).smul (hg n).1).of_le (by simp))
      (fun n x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      (fun n => ((hc' z hzQ _ (hg n).1 (hg n).2.1 (hg n).2.2).1).trans (le_max_left _ _))
      (fun n => ?_) (by positivity)
    refine ((hc z hzQ (fun x => χ z x • g n x) ⟨(hχ z hzQ).smul (hg n).1, (hχc z hzQ).smul_right,
      (closure_mono (Function.support_smul_subset_left _ _)).trans (hχs z hzQ)⟩).trans ?_).trans
        (le_max_right _ _)
    gcongr
    exacts [le_abs_self _, (hc' z hzQ _ (hg n).1 (hg n).2.1 (hg n).2.2).2]
  choose N k hk using h3
  obtain ⟨n, m, hnm, hkk⟩ : ∃ n m, n < m ∧ ∀ z hz, k z hz n = k z hz m := by
    obtain ⟨n, m, hnm, hkk⟩ := Finite.exists_ne_map_eq_of_infinite
      fun (n : ℕ) (z : t) => k z z.2 n
    obtain h1 | h1 := hnm.lt_or_gt
    exacts [⟨n, m, h1, fun z hz => congrFun hkk ⟨z, hz⟩⟩,
      ⟨m, n, h1, fun z hz => (congrFun hkk ⟨z, hz⟩).symm⟩]
  have hgc (n) : Continuous (g n) := (hg n).1.continuous
  have hi (z) (hz : z ∈ t) : Integrable fun x => ‖χ z x • g m x - χ z x • g n x‖ ^ 2 := by
    have h1 := (hχ z (htQ z hz)).continuous
    exact (((h1.smul (hgc m)).sub (h1.smul (hgc n))).norm.pow 2).integrable_of_hasCompactSupport
      (.intro (hχc z (htQ z hz)) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  refine (hgg n m hnm).not_ge ?_
  calc ∫ x in Q, ‖g m x - g n x‖ ^ 2
    _ ≤ ∫ x in Q, ∑ z ∈ t, ‖χ z x • g m x - χ z x • g n x‖ ^ 2 := by
      refine setIntegral_mono_on
        ((((hgc m).sub (hgc n)).norm.pow 2).continuousOn.integrableOn_compact hQ)
        (integrable_finsetSum _ hi).integrableOn hQ.measurableSet fun x hx => ?_
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
      refine le_trans (by simp [hχx z (htQ z hz) x hxz]) (Finset.single_le_sum
        (f := fun z => ‖χ z x • g m x - χ z x • g n x‖ ^ 2) (fun z _ => by positivity) hz)
    _ ≤ ∫ x, ∑ z ∈ t, ‖χ z x • g m x - χ z x • g n x‖ ^ 2 :=
      setIntegral_le_integral (integrable_finsetSum _ hi) (.of_forall fun x => by positivity)
    _ = ∑ z ∈ t, ∫ x, ‖χ z x • g m x - χ z x • g n x‖ ^ 2 := integral_finsetSum _ hi
    _ ≤ ∑ z ∈ t, ε / (t.card + 1) :=
      Finset.sum_le_sum fun z hz => (hk z hz m n (hkk z hz).symm).le
    _ ≤ ε := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

end SeibergWitten.DiscSurface
