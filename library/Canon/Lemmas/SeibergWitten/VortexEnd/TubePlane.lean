/-
The planes along the sheets of a curve, in the flat coordinates of a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowTubeField
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeCoordinates

/-!
# The planes along the sheets in a tube

We describe the planes along the sheets of a holomorphic curve near a periodic orbit in the flat
coordinates of a tube, and bound their first and second derivatives.

## Main results

* `SeibergWitten.VortexEnd.endVector_eq_of_tubePlane`: the vectors of the planes.
* `SeibergWitten.VortexEnd.IsSheets.exists_norm_fderiv_plane_le`: the derivatives of the planes.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

section Calculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The second derivative of a composition. -/
private theorem norm_fderiv_fderiv_comp_le {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) :
    ‖fderiv ℝ (fderiv ℝ fun y => g (f y)) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 +
        ‖fderiv ℝ g (f x)‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  have h1 : fderiv ℝ (fun y => g (f y)) =ᶠ[𝓝 x] fun y => fderiv ℝ g (f y) ∘L fderiv ℝ f y := by
    filter_upwards [hf.continuousAt.eventually (hg.eventually (by simp)), hf.eventually (by simp)]
      with y hy hy' using fderiv_comp y (hy.differentiableAt (by simp))
        (hy'.differentiableAt (by simp))
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
  have h3 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [h1.fderiv_eq]
  refine (congrArg norm (h2.clm_comp h3).fderiv).trans_le ?_
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  have h4 := (fderiv ℝ (fderiv ℝ g) (f x)).le_opNorm₂ (fderiv ℝ f x v) (fderiv ℝ f x w)
  have h5 := (fderiv ℝ g (f x)).le_opNorm (fderiv ℝ (fderiv ℝ f) x v w)
  have h6 := (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ v w
  have h7 := mul_le_mul ((fderiv ℝ f x).le_opNorm v) ((fderiv ℝ f x).le_opNorm w) (norm_nonneg _)
    (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [add_comm, add_mul, add_mul]
  refine add_le_add (h4.trans ?_) (h5.trans ?_)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring)

end Calculus

/-- The derivatives of a function with a phase. -/
private theorem norm_fderiv_phase_mul_le {ν ς : ℝ} (hς : |ς| = 1) {f : ℂ × ℂ → ℂ} {c : ℂ × ℂ}
    (hf : ContDiffAt ℝ 2 f c) :
    let q : ℂ × ℂ → ℂ := fun c => exp ((ν * (ς * c.1.im) : ℝ) * I) * f c
    ContDiffAt ℝ 2 q c ∧ ‖fderiv ℝ q c‖ ≤ ‖fderiv ℝ f c‖ + |ν| * ‖f c‖ ∧
      ‖fderiv ℝ (fderiv ℝ q) c‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) c‖ + 2 * |ν| * ‖fderiv ℝ f c‖ + |ν| ^ 2 * ‖f c‖ := by
  intro q
  set L : ℂ × ℂ →L[ℝ] ℝ := (ν * ς) • (imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hL (x : ℂ × ℂ) : L x = ν * (ς * x.1.im) := by simp [L, mul_assoc]
  have hL1 (x : ℂ × ℂ) : |L x| ≤ |ν| * ‖x‖ := by
    rw [hL, abs_mul, abs_mul, hς, one_mul]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (norm_fst_le x)) (abs_nonneg ν)
  have h1 {f : ℂ × ℂ → ℂ} {c : ℂ × ℂ} (hf : DifferentiableAt ℝ f c) (x : ℂ × ℂ) :
      fderiv ℝ (fun c => exp (L c * I) * f c) c x =
        exp (L c * I) * (fderiv ℝ f c x + L x * I * f c) := by
    have h2 := ((ofRealCLM.hasFDerivAt.comp c L.hasFDerivAt).mul_const I).cexp.fun_mul
      hf.hasFDerivAt
    refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L x) h2.fderiv).trans ?_
    simp
    ring
  have hq : q = fun c => exp (L c * I) * f c := funext fun c => by rw [hL]
  have hE (x : ℝ) : ‖exp (x * I)‖ = 1 := norm_exp_ofReal_mul_I x
  have hf1 := hf.differentiableAt (by simp)
  have hf2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 (x : ℂ × ℂ) (z : ℂ) : ‖L x * I * z‖ ≤ |ν| * ‖z‖ * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real]
    exact (mul_le_mul_of_nonneg_right (hL1 x) (norm_nonneg z)).trans_eq (by ring)
  have h3 : ContDiffAt ℝ 2 (fun c => exp (L c * I) * f c) c :=
    ((ofRealCLM.contDiff.comp L.contDiff).mul contDiff_const).cexp.contDiffAt.mul hf
  have h4 := (h3.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hq]
  refine ⟨h3,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_,
    ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_⟩
  · rw [h1 hf1, norm_mul, hE, one_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) (h2 _ _))
  · have h5 := (hf2.hasFDerivAt.clm_apply (hasFDerivAt_const y c)).fun_add
      (hf1.hasFDerivAt.const_mul (L y * I))
    have h6 : (fun c => fderiv ℝ (fun c => exp (L c * I) * f c) c y) =ᶠ[𝓝 c]
        fun c => exp (L c * I) * (fderiv ℝ f c y + L y * I * f c) :=
      (hf.eventually (by simp)).mono fun c hc => h1 (hc.differentiableAt (by simp)) y
    have h7 : fderiv ℝ (fun c => fderiv ℝ (fun c => exp (L c * I) * f c) c y) c x =
        fderiv ℝ (fderiv ℝ fun c => exp (L c * I) * f c) c x y := by
      rw [(h4.hasFDerivAt.clm_apply (hasFDerivAt_const y c)).fderiv]
      simp
    have h8 := h2 x (fderiv ℝ f c y + L y * I * f c)
    have h9 := (h2 y (fderiv ℝ f c x)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((fderiv ℝ f c).le_opNorm x) (abs_nonneg ν)) (norm_nonneg y))
    have h10 := (norm_add_le (fderiv ℝ f c y) (L y * I * f c)).trans
      (add_le_add ((fderiv ℝ f c).le_opNorm y) (h2 y (f c)))
    have h11 := h8.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h10 (abs_nonneg ν)) (norm_nonneg x))
    have h12 := (fderiv ℝ (fderiv ℝ f) c).le_opNorm₂ x y
    rw [← h7, h6.fderiv_eq, h1 h5.differentiableAt, h5.fderiv, norm_mul, hE, one_mul]
    simp only [add_apply, zero_apply, ContinuousLinearMap.comp_apply, map_zero, zero_add,
      ContinuousLinearMap.flip_apply, smul_apply, smul_eq_mul]
    refine (norm_add₃_le).trans ?_
    linarith

/-- The planes are unit quaternions. -/
theorem slopePlane_dotProduct_self (w : ℂ) : slopePlane w ⬝ᵥ slopePlane w = 1 := by
  have h1 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  rw [slopePlane, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  simp [dotProduct, Fin.sum_univ_three]
  field_simp
  rw [h2]
  ring

/-- The vectors of a complex line. -/
theorem eq_mul_of_slopePlane {w : ℂ} {h : ℍ[ℝ]}
    (hh : imQ ![1, 0, 0] * h = -(h * imQ (slopePlane w))) :
    (⟨h.imJ, h.imK⟩ : ℂ) = w * ⟨h.re, h.imI⟩ := by
  have h1 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have h5 := congrArg QuaternionAlgebra.imJ hh
  have h6 := congrArg QuaternionAlgebra.imK hh
  simp [slopePlane, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h5 h6
  field_simp at h5 h6
  rw [h2] at h5 h6
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

/-- The planes depend smoothly on their slopes. -/
theorem contDiff_slopePlane : ContDiff ℝ ∞ slopePlane := by
  have h1 : ContDiff ℝ ∞ fun w : ℂ => (1 + ‖w‖ ^ 2)⁻¹ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun w => by positivity
  refine h1.smul (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact (contDiff_norm_sq ℝ).sub contDiff_const
  · exact contDiff_const.mul imCLM.contDiff
  · exact (contDiff_const.mul reCLM.contDiff).neg

variable {ν ς s ρ τ φ S₀ : ℝ} {p : ℝ × ℂ} {m : ℕ} {a : Fin m → ℂ → ℂ}

/-- The planes along the sheets in the flat coordinates. -/
theorem tubePlane_eq (hς : ς = 1 ∨ ς = -1) : tubePlane ρ (fun i b => a i (ς * b)) ν s p =
    slopePlane (exp ((ν * (ς * (endPoint ν ς s p).1.im) : ℝ) * I) *
      (ς * sheetSlope ρ a (endPoint ν ς s p).1 (endPoint ν ς s p).2)) := by
  have h1 : ς * (endPoint ν ς s p).1.im = p.1 := by rcases hς with rfl | rfl <;> simp [endPoint]
  rw [tubePlane, sheetSlope_comp_mul, h1, endPoint, ofReal_mul]

/-- The vectors along the sheets in the flat coordinates. -/
theorem endVector_eq_of_tubePlane {h : ℍ[ℝ]} (hh : imQ ![1, 0, 0] * h =
      -(h * imQ (tubePlane ρ (fun i b => a i (ς * b)) ν s p))) :
    endVector ν ς p.1 h = (ς * (⟨h.re, h.imI⟩ : ℂ), ς * (⟨h.re, h.imI⟩ : ℂ) *
      sheetSlope ρ a (endPoint ν ς s p).1 (endPoint ν ς s p).2) := by
  rw [tubePlane, sheetSlope_comp_mul] at hh
  refine Prod.ext rfl ?_
  rw [endVector, eq_mul_of_slopePlane hh, endPoint, ← mul_assoc, ← mul_assoc, ← exp_add,
    neg_add_cancel, exp_zero, one_mul]
  ring

/-- **The planes along the sheets** change slowly. -/
theorem IsSheets.exists_norm_fderiv_plane_le (ha : IsSheets τ φ S₀ a) (hτ : 0 < τ) (ν : ℝ)
    (hς : |ς| = 1) : ∃ K S : ℝ, 0 ≤ K ∧ S₀ ≤ S ∧ ∀ (ρ : ℝ) (c : ℂ × ℂ), 1 ≤ ρ → S < c.1.re →
      let N : ℂ × ℂ → Fin 3 → ℝ := fun c =>
        slopePlane (exp ((ν * (ς * c.1.im) : ℝ) * I) * (ς * sheetSlope ρ a c.1 c.2))
      ContDiffAt ℝ 2 N c ∧ ‖fderiv ℝ N c‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ N) c‖ ≤ K * ρ := by
  obtain ⟨C, S, hS, h1⟩ := ha.exists_norm_sheetSlope_le hτ
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contDiff_slopePlane.continuous_fderiv (by simp)).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ((contDiff_slopePlane.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).continuousOn
  refine ⟨|B₁| * (|C| + |ν|) + (|B₂| * (|C| + |ν|) ^ 2 + |B₁| * (|C| + 2 * |ν| * |C| + |ν| ^ 2)), S,
    by positivity, hS, fun ρ c hρ hc => ?_⟩
  intro N
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨b1, -, b2, b3, -, -⟩ := h1 ρ c _ hρ hc rfl
  have h2 : ContDiffAt ℝ 2 (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2) c :=
    (contDiffOn_infty.1 (ha.contDiffOn_sheetSlope hρ0) 2).contDiffAt
      ((isOpen_end S₀).mem_nhds (hS.trans_lt hc))
  set σ : ℂ × ℂ → ℂ := fun q => sheetSlope ρ a q.1 q.2
  obtain ⟨d0, d1, d2⟩ : ‖ς * σ c‖ = ‖σ c‖ ∧ ‖fderiv ℝ (fun c => ς * σ c) c‖ = ‖fderiv ℝ σ c‖ ∧
      ‖fderiv ℝ (fderiv ℝ fun c => ς * σ c) c‖ = ‖iteratedFDeriv ℝ 2 σ c‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rcases eq_or_eq_neg_of_abs_eq hς with rfl | rfl
    · simp
    · have h3 : (fderiv ℝ fun c => ((-1 : ℝ) : ℂ) * σ c) = fun c => -fderiv ℝ σ c :=
        funext fun c => by simp
      rw [h3, fderiv_fun_neg]
      exact ⟨by simp, by simp, ContinuousLinearMap.opNorm_neg _⟩
  obtain ⟨q0, q1, q2⟩ :=
    norm_fderiv_phase_mul_le (ν := ν) hς (contDiffAt_const (c := (ς : ℂ)).mul h2)
  set q : ℂ × ℂ → ℂ := fun c => exp ((ν * (ς * c.1.im) : ℝ) * I) * (ς * σ c) with hq
  simp only [d0, d1, d2] at q1 q2
  have q3 : q c ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hq, norm_mul, norm_exp_ofReal_mul_I, one_mul, d0]
    exact b1
  have h3 : ContDiffAt ℝ 2 slopePlane (q c) := (contDiff_infty.1 contDiff_slopePlane 2).contDiffAt
  have e1 := (hB₁ _ q3).trans (le_abs_self B₁)
  have e2 := (hB₂ _ q3).trans (le_abs_self B₂)
  have e3 : ‖fderiv ℝ q c‖ ≤ |C| + |ν| :=
    q1.trans (add_le_add (b2.trans (le_abs_self C)) (mul_le_of_le_one_right (abs_nonneg ν) b1))
  have e4 : ‖fderiv ℝ (fderiv ℝ q) c‖ ≤ (|C| + 2 * |ν| * |C| + |ν| ^ 2) * ρ := by
    have f1 := mul_le_mul_of_nonneg_left (b2.trans (le_abs_self C)) (abs_nonneg ν)
    have f2 := mul_le_mul_of_nonneg_left b1 (sq_nonneg |ν|)
    have f3 := mul_le_mul_of_nonneg_right (le_abs_self C) hρ0.le
    have f4 := mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ 2 * |ν| * |C| + |ν| ^ 2)
    linarith
  refine ⟨h3.comp c q0, ?_, ?_⟩
  · have e5 := fderiv_comp c (h3.differentiableAt (by simp)) (q0.differentiableAt (by simp))
    refine (congrArg norm e5).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    refine (mul_le_mul e1 e3 (norm_nonneg _) (abs_nonneg _)).trans (le_add_of_nonneg_right ?_)
    positivity
  · have e5 := mul_le_mul e2 (pow_le_pow_left₀ (norm_nonneg _) e3 2) (by positivity) (abs_nonneg _)
    have e6 := mul_le_mul e1 e4 (by positivity) (abs_nonneg _)
    have e7 := mul_le_mul_of_nonneg_left hρ (by positivity : 0 ≤ |B₂| * (|C| + |ν|) ^ 2)
    have e8 : 0 ≤ |B₁| * (|C| + |ν|) * ρ := by positivity
    refine (norm_fderiv_fderiv_comp_le h3 q0).trans ?_
    linarith

end SeibergWitten.VortexEnd
