/-
The curvature of solutions for a large perturbation tends weakly to that of the vacua.
-/
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.ExactPerturbations
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.LargeField.APriori
import Canon.Lemmas.SeibergWitten.LargeField.GaugeDistance
import Canon.Lemmas.SeibergWitten.LargeField.NearVacuum
import Canon.Lemmas.SeibergWitten.LargeField.VacuumForm

/-!
# Weak limits of the curvature

Where the part `α` of a solution is not small, the solution is near a unit section `s`, and the
curvature differs from that of the vacuum of `s` by the exterior derivative of a form that pairs to
zero with the solution itself. So the difference is small when it is integrated against a smooth
form.

## Main results

* `SeibergWitten.LargeField.integral_inner_dirac`: the Dirac operator is symmetric.
* `SeibergWitten.LargeField.exists_abs_integral_curvature_le`: the weak limit.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Quaternion Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {a : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- The Dirac operator on a Clifford multiple of a spinor. -/
theorem norm_dirac_mul_le {w s : Y → ℍ[ℝ]} (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (y : Y) :
    ‖dirac he u y (a y) (w y * (s y * imQ (direction he u y)))
      (fun i => frameDeriv e i (fun y => w y * (s y * imQ (direction he u y))) y)‖ ≤
      ∑ k, (‖unitDeriv he (some k) w y‖ * ‖s y‖ +
        ‖w y‖ * ‖covariantPath he u (fun _ => a) (some k) (fun _ => s) 0 y‖) := by
  have hs' : IsSmoothFunctionFamily fun (_ : ℝ) => s := isSmoothFunctionFamily_const hs
  have hsN : IsSmoothFunctionFamily fun (_ : ℝ) y => s y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hs'
      (isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have h1 := dirac_eq_sum_covariantPath (he := he) (u := u)
    (a, fun y => w y * (s y * imQ (direction he u y))) y
  dsimp only at h1
  rw [h1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_imQ (by simp), one_mul, covariantPath_mul_left _ hw hsN,
    covariantPath_mul_direction hdir hn _ hs']
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  simp only [norm_mul, norm_imQ (hn y), mul_one]

include hdir hn in
/-- The derivatives of a spinor of length one in the direction of `α`. -/
theorem norm_covariantPath_smul_le {f : Y → ℝ} {α : Y → ℍ[ℝ]} {y : Y}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α)
    (h : ∀ᶠ z in 𝓝 y, f z * ‖α z‖ = 1) (k : Fin 3) :
    ‖covariantPath he u (fun _ => a) (some k) (fun _ z => f z • α z) 0 y‖ ≤
      2 * |f y| * gradientNorm he u (fun _ => a) (fun _ => α) 0 y := by
  have h0 : α y ≠ 0 := fun h0 => by simpa [h0] using h.self_of_nhds
  have h1 : frameDeriv e k (fun z => f z * ‖α z‖) y = 0 := by
    rw [frameDeriv_eq_of_eventuallyEq h, FrameHodge.frameDeriv_constant]
  rw [frameDeriv_fun_mul e k (hf.mdifferentiableAt (by simp))
    (mdifferentiableAt_norm (hα.mdifferentiableAt (by simp)) h0)] at h1
  have h2 : ‖frameDeriv e k f y • α y‖ = |f y| * |frameDeriv e k (fun z => ‖α z‖) y| := by
    rw [norm_smul, Real.norm_eq_abs, ← abs_norm (α y), ← abs_mul, ← abs_mul, ← abs_neg]
    congr 1
    linarith
  rw [covariantPath_smul _ (isSmoothFunctionFamily_const hf) (isSmoothFunctionFamily_const hα)]
  refine (norm_add_le _ _).trans ?_
  change ‖frameDeriv e k f y • α y‖ + _ ≤ _
  rw [h2, norm_smul, Real.norm_eq_abs, mul_assoc, two_mul, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (abs_frameDeriv_norm_le hdir hn hα h0 a k)
    (norm_covariantPath_le _ _ _)) (abs_nonneg _)

/-- The bounds of a solution where `α` is nearly of length one. -/
theorem IsBoundedSolution.norm_smul_sub_le {κ L r f : ℝ} {x : MonopoleFloer.Field Y} {y : Y}
    (hx : IsBoundedSolution he u v b L r x) (hr : 0 < r) (hL : 0 < L) (hκ : 0 < κ)
    (h : 1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ κ / r)
    (hf : f * ‖alphaPath he u v (fun _ => x) 0 y‖ = 1) :
    gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y ≤ κ + L ∧
      ‖f • alphaPath he u v (fun _ => x) 0 y - x.2 y‖ ≤ 2 * (κ + L) / r := by
  have h1 := hx.norm_alpha_sq_le y
  have h2 := hx.norm_beta_sq_le y
  have h3 := hx.gradientNorm_alpha_sq_le y
  have h4 : κ / r + L / r = (κ + L) / r := (add_div _ _ _).symm
  have hκr : 0 < κ / r := div_pos hκ hr
  have hLr : 0 < L / r := div_pos hL hr
  have h5 := alphaPath_add_betaPath (he := he) (u := u) (v := v) (z := fun _ => x) 0 y
  set α := alphaPath he u v (fun _ => x) 0 y
  set β := betaPath he u v (fun _ => x) 0 y
  have h6 : L * (1 - ‖α‖ ^ 2 + L / r) ≤ (κ + L) * ((κ + L) / r) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  refine ⟨(le_abs_self _).trans (abs_le_of_sq_le_sq (h3.trans ?_) (by positivity)), ?_⟩
  · have h7 := mul_le_mul_of_nonneg_left h6 hr.le
    rw [mul_left_comm r (κ + L), mul_div_cancel₀ _ hr.ne'] at h7
    linarith
  have h7 : ‖(f - 1) • α‖ ≤ (κ + L) / r := by
    have h8 : |1 - ‖α‖| * 1 ≤ |1 - ‖α‖| * (1 + ‖α‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg α]) (abs_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, ← abs_norm α, ← abs_mul, sub_mul, hf, one_mul]
    rw [mul_one, ← abs_of_nonneg (a := 1 + ‖α‖) (by positivity), ← abs_mul] at h8
    refine h8.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith
  have h8 : ‖β‖ ≤ (κ + L) / r := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    have h9 := h2.trans h6
    rw [← le_div_iff₀' hr] at h9
    exact h9.trans_eq (by ring)
  rw [← h5, show f • α - (α + β) = (f - 1) • α - β by module]
  exact (norm_sub_le _ _).trans ((add_le_add h7 h8).trans_eq (by ring))

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hdir hn in
/-- **The Dirac operator is symmetric.** -/
theorem integral_inner_dirac (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) {ψ φ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) :
    ∫ y, ⟪dirac he u y (a y) (ψ y) (fun i => frameDeriv e i ψ y), φ y⟫ ∂frameVolume e =
      ∫ y, ⟪ψ y, dirac he u y (a y) (φ y) (fun i => frameDeriv e i φ y)⟫ ∂frameVolume e := by
  set w : (y : Y) → TangentSpace (𝓡 3) y := fun y => ∑ i, direction he u y i • e i y
  have h1 : direction he w = direction he u := funext fun y =>
    direction_sum_smul he (by simpa [dotProduct, sq] using hn y)
  have hw0 (y : Y) : w y ≠ 0 := fun h => by
    have h2 := hn y
    rw [← h1] at h2
    simp [direction, h] at h2
  have hw : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) Y)) :=
    contMDiffOn_univ.1 (he.contMDiffOn_of_coeff fun i => contMDiffOn_univ.2
      ((contMDiff_pi_space.1 hdir i).congr fun y => he.coeff_sum_smul (mem_univ y) _ i))
  have h2 := integral_inner_diracOperator (he := he) hw hw0 ha hψ hφ
  simp only [diracOperator, inner_neg_left, inner_neg_right, integral_neg, neg_inj, dirac,
    spinorDeriv, h1] at h2
  exact h2

include hdir hn in
/-- The curvature of a solution `x` of the Dirac equation less that of the vacuum of a unit section
`s` is the exterior derivative of a form which pairs with `s - x` only. -/
theorem integral_curvature_eq
    (hdiv : ∀ y, ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0)
    {W : Y → Fin 3 → ℝ} (hW : ∀ U : Set Y, IsOpen U → ∀ x, IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y) {N : Set Y} (hN : IsOpen N) {φ : Y → Fin 3 → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ) (hφN : ∀ y ∉ N, φ y = 0)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hD : ∀ y, dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) = 0) {s : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (h1 : ∀ y ∈ N, ‖s y‖ = 1)
    (h2 : ∀ y ∈ N, imQ (v y) * s y = s y * imQ (direction he u y)) {ψ : Y → ℍ[ℝ]}
    (hψ : ∀ y, ψ y = imQ (fun k => frameCurl he (fun i y => φ y i) k y) *
      (s y * imQ (direction he u y))) :
    ∫ y, φ y ⬝ᵥ (W y - starCurvature he u x.1 y) ∂frameVolume e =
      2 * ∫ y, ⟪s y - x.2 y, dirac he u y (x.1 y) (ψ y) fun i => frameDeriv e i ψ y⟫
        ∂frameVolume e := by
  have hψs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ := (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (imQCLM.contMDiff.comp (FrameHodge.contMDiff_frameCurl_pi he hφ)) (contMDiff_bilin
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hs (imQCLM.contMDiff.comp hdir))).congr hψ
  have hc := contMDiff_diracForm (he := he) (x := (x.1, s)) hdir ⟨hx.1, hs⟩
  have h3 (y) : φ y ⬝ᵥ (W y - starCurvature he u x.1 y) =
      ∑ k, φ y k * frameCurl he (fun i y => diracForm he u (x.1, s) y i) k y := by
    by_cases hy : y ∈ N
    · refine Finset.sum_congr rfl fun k _ => ?_
      have h4 := Cylinder.frameCurl_add_smul (he := he) hx.1 hc 1 k y
      simp only [one_smul, one_mul] at h4
      rw [← hW N hN _ (isVacuum_add (x := (x.1, s)) hdir hn hdiv hN hx.1.contMDiffOn
        hs.contMDiffOn h1 h2) y hy, Pi.sub_apply, starCurvature_eq_frameCurl_sub,
        starCurvature_eq_frameCurl_sub, sub_sub_sub_cancel_right]
      exact congrArg _ (sub_eq_of_eq_add' h4)
    · simp [hφN y hy]
  have h4 (y) : ∑ k, diracForm he u (x.1, s) y k * frameCurl he (fun i y => φ y i) k y =
      2 * ⟪dirac he u y (x.1 y) (s y) (fun i => frameDeriv e i s y), ψ y⟫ := by
    have h5 (c : Fin 3 → ℝ) : imQ c = ∑ k, c k • imQ (Pi.single k 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [hψ, h5]
    simp only [Finset.sum_mul, inner_sum, smul_mul_assoc, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc (imQ (Pi.single k 1)), diracForm]
    ring
  have hi {p : Y → ℍ[ℝ]} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p) : Integrable (fun y => ⟪p y,
      dirac he u y (x.1 y) (ψ y) fun i => frameDeriv e i ψ y⟫) (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    exact (hp.continuous.inner (continuous_iff_continuousAt.2 fun y => (contMDiffAt_dirac hdir
      (.of_forall fun z => hx.1 z) (.of_forall fun z => hψs z)).continuousAt)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h5 := integral_inner_dirac hdir hn hx.1 hx.2 hψs
  simp only [hD, inner_zero_left, integral_zero] at h5
  simp only [h3, FrameHodge.integral_sum_mul_frameCurl_comm he hφ hc, h4, integral_const_mul,
    inner_sub_left, integral_inner_dirac hdir hn hx.1 hs hψs]
  rw [integral_sub (hi hs) (hi hx.2), ← h5, sub_zero]

variable (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The curvature tends weakly to that of the vacua** off the zeros of `α`. -/
theorem exists_abs_integral_curvature_le
    (hdiv : ∀ y, ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0)
    {W : Y → Fin 3 → ℝ} (hW : ∀ U : Set Y, IsOpen U → ∀ x, IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    {U K : Set Y} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {φ : Y → Fin 3 → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ) (hφK : ∀ y ∉ K, φ y = 0) :
    ∃ C : ℝ, ∀ r, C ≤ r → ∀ x, IsPath he u v b r (fun _ => x) →
      (∀ y ∈ U, 1 / 2 ≤ ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) →
        |∫ y, φ y ⬝ᵥ (W y - starCurvature he u x.1 y) ∂frameVolume e| ≤ C / √r := by
  obtain ⟨κ, hκ, h⟩ := exists_forall_one_sub_le (he := he) hdir hn hv hv1 hb
  obtain ⟨r₀, h₁⟩ := h U K hU hK hKU
  obtain ⟨L₀, hL₀, h₂⟩ := exists_isBoundedSolution (he := he) hdir hn hv hv1 hb
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKU)
  set η : Y → Fin 3 → ℝ := fun y k => frameCurl he (fun i y => φ y i) k y
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (η y) :=
    imQCLM.contMDiff.comp (FrameHodge.contMDiff_frameCurl_pi he hφ)
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hη.continuous.continuousOn
  choose B hB using fun k : Fin 3 => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_unitDeriv (he := he) (some k) hη).continuous.continuousOn
  have := isLocallyFiniteMeasure_frameVolume he
  set L := κ + L₀
  set D := ∑ k, (B k + A * (4 * L))
  set M := 2 * (2 * L * D * (frameVolume e).real univ)
  refine ⟨max (max r₀ L₀) (max 1 M), fun r hr x hx hxU => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := by linarith
  have hxb := h₂ r ((le_max_right _ _).trans ((le_max_left _ _).trans hr)) x hx
  obtain ⟨hxs, -, hxD⟩ := isPath_const_iff.1 hx
  set α : Y → ℍ[ℝ] := alphaPath he u v (fun _ => x) 0
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α := (isSmoothFunctionFamily_alphaPath (he := he) (u := u)
    hdir hv (z := fun _ => x) hx.1).contMDiff 0
  have hα0 (y) (hy : y ∈ U) : α y ≠ 0 := fun h0 => by
    have := hxU y hy
    rw [h0] at this
    norm_num at this
  -- the unit section
  set f : Y → ℝ := fun y => χ y * ‖α y‖⁻¹
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := fun y => by
    by_cases hy : y ∈ U
    · have h3 : ContDiffAt ℝ ∞ (fun p : ℍ[ℝ] => ‖p‖⁻¹) (α y) :=
        (contDiffAt_norm ℝ (hα0 y hy)).inv (norm_ne_zero_iff.2 (hα0 y hy))
      exact χ.contMDiff.contMDiffAt.mul (h3.contMDiffAt.comp y hα.contMDiffAt)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hy)] with z hz
      simp [f, hz]
  set s : Y → ℍ[ℝ] := fun y => f y • α y
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s := contMDiff_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hα
  set N := interior {y | χ y = 1} ∩ U
  have hN : IsOpen N := isOpen_interior.inter hU
  have hKN : K ⊆ N := subset_inter (subset_interior_iff_mem_nhdsSet.2 hχ1) hKU
  have hf1 (y) (hy : y ∈ N) : f y * ‖α y‖ = 1 := by
    have h3 : χ y = 1 := interior_subset (s := {y | χ y = 1}) hy.1
    rw [show f y = χ y * ‖α y‖⁻¹ from rfl, h3, one_mul, inv_mul_cancel₀
      (norm_ne_zero_iff.2 (hα0 y hy.2))]
  have hs1 (y) (hy : y ∈ N) : ‖s y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, ← abs_norm (α y), ← abs_mul, hf1 y hy, abs_one]
  have h4 := integral_curvature_eq hdir hn hdiv hW hN hφ (fun y hy => hφK y fun h => hy (hKN h))
    hxs hxD hs hs1 (fun y _ => by
      change imQ (v y) * (f y • α y) = f y • α y * imQ (direction he u y)
      rw [mul_smul_comm, smul_mul_assoc]
      exact congrArg _ (imQ_mul_alphaPart (hv1 y) (hn y))) fun _ => rfl
  set ψ : Y → ℍ[ℝ] := fun y => imQ (η y) * (s y * imQ (direction he u y))
  have h5 (y) : ‖⟪s y - x.2 y, dirac he u y (x.1 y) (ψ y) fun i => frameDeriv e i ψ y⟫‖ ≤
      2 * L / r * D := by
    have h6 := norm_dirac_mul_le (he := he) (a := x.1) hdir hn hη hs y
    by_cases hy : y ∈ K
    · obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hxs.2.continuous.continuousOn
      have h7 : 1 - ‖α y‖ ^ 2 ≤ κ / r := h₁ r ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
        _ B' hx (fun _ y => hB' y (mem_univ y)) (fun _ => hxU) 0 y hy
      obtain ⟨h8, h9⟩ := hxb.norm_smul_sub_le hr0 hL₀ hκ h7 (hf1 y (hKN hy))
      change gradientNorm he u (fun _ => x.1) (fun _ => α) 0 y ≤ L at h8
      have h10 : |f y| ≤ 2 := by
        refine abs_le_of_sq_le_sq ?_ zero_le_two
        have := mul_le_mul_of_nonneg_left (hxU y (hKU hy)) (sq_nonneg (f y))
        rw [← mul_pow, hf1 y (hKN hy)] at this
        linarith
      refine (norm_inner_le_norm _ _).trans (mul_le_mul h9 (h6.trans
        (Finset.sum_le_sum fun k _ => ?_)) (norm_nonneg _) (by positivity))
      rw [hs1 y (hKN hy), mul_one]
      refine add_le_add (hB k y (mem_univ y)) (mul_le_mul (hA y (mem_univ y))
        ((norm_covariantPath_smul_le hdir hn hf hα ?_ k).trans ?_) (norm_nonneg _)
          ((norm_nonneg _).trans (hA y (mem_univ y))))
      · filter_upwards [hN.mem_nhds (hKN hy)] with z hz using hf1 z hz
      · have := mul_le_mul h10 h8 (gradientNorm_nonneg _ _) zero_le_two
        linarith
    · have h7 : (fun z => imQ (η z)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz
        have h8 : η z = 0 := funext fun k => by
          change frameCurl he (fun i y => φ y i) k z = 0
          rw [frameCurl_congr he (μ' := fun _ _ => 0) (fun l => by
            filter_upwards [hK.isOpen_compl.mem_nhds hz] with z' hz'
            rw [hφK z' hz', Pi.zero_apply]) k]
          simp [frameCurl, FrameHodge.frameDeriv_constant]
        rw [h8]
        exact map_zero imQCLM
      have h8 : 0 ≤ D := Finset.sum_nonneg fun k _ => add_nonneg
        ((norm_nonneg _).trans (hB k y (mem_univ y)))
          (mul_nonneg ((norm_nonneg _).trans (hA y (mem_univ y))) (by positivity))
      have h9 := h6.trans_eq (Finset.sum_eq_zero fun k _ => by
        simp [unitDeriv, frameDeriv_eq_of_eventuallyEq h7, h7.eq_of_nhds,
          FrameHodge.frameDeriv_constant])
      rw [show dirac he u y (x.1 y) (ψ y) (fun i => frameDeriv e i ψ y) = 0 from
        norm_le_zero_iff.1 h9, inner_zero_right, norm_zero]
      positivity
  have h6 := norm_integral_le_of_norm_le_const (μ := frameVolume e) (.of_forall h5)
  rw [Real.norm_eq_abs] at h6
  rw [h4, abs_mul, abs_two]
  have h7 : √r ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, by nlinarith⟩
  calc 2 * |_| ≤ M / r := (mul_le_mul_of_nonneg_left h6 zero_le_two).trans_eq (by
        simp only [M]
        ring)
    _ ≤ max (max r₀ L₀) (max 1 M) / r := div_le_div_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hr0.le
    _ ≤ _ := div_le_div_of_nonneg_left (zero_le_one.trans
        ((le_max_left _ _).trans (le_max_right _ _))) (Real.sqrt_pos.2 hr0) h7

end SeibergWitten.LargeField
