/-
Germs of local diffeomorphisms along a segment with given germs at two of its points.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Surface.PlaneIsotopy
import Canon.LinearAlgebra.Orientation.Congr
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Germs along a segment

Let `T : P × Q → M` be a tube around the sheet `P × 0`, and let two germs of local diffeomorphisms
be given at two points of the sheet, agreeing with `T` on it and preserving the orientation that
`T` preserves.  One local diffeomorphism near the sheet has both germs and agrees with `T` on the
sheet.  In the coordinates of `T` the germs fix the sheet; their differentials in the fibre have
positive determinant, so they are joined by invertible maps, and near the two points the
differences are added with bump functions.

## Main results

* `TopologicalFour.exists_contDiff_germs_fixing_sheet`: the extension in coordinates.
* `TopologicalFour.exists_germ_along_sheet`: the extension in the manifold.
-/

open Set Function Filter Manifold Module Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
/-- The part of the differential along the sheet of a map that fixes it. -/
theorem fderiv_apply_of_fix {R : P × Q → P × Q} {a : P} (hR : DifferentiableAt ℝ R (a, 0))
    (hfix : ∀ᶠ b in 𝓝 a, R (b, 0) = (b, 0)) (u : P) :
    fderiv ℝ R (a, 0) (u, 0) = (u, 0) := by
  have h1 : HasFDerivAt (fun b : P => R (b, 0))
      ((fderiv ℝ R (a, 0)).comp (ContinuousLinearMap.inl ℝ P Q)) a :=
    hR.hasFDerivAt.comp a (f := fun b : P => (b, (0 : Q))) (hasFDerivAt_prodMk_left a (0 : Q))
  have h2 : HasFDerivAt (fun b : P => ((b, 0) : P × Q)) (ContinuousLinearMap.inl ℝ P Q) a :=
    hasFDerivAt_prodMk_left a (0 : Q)
  exact congr($(h1.unique (h2.congr_of_eventuallyEq hfix)) u)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
/-- The fibre part of the differential of a map fixing the sheet. -/
def fibreDeriv (R : P × Q → P × Q) (a : P) : Q →L[ℝ] Q :=
  (ContinuousLinearMap.snd ℝ P Q).comp ((fderiv ℝ R (a, 0)).comp (ContinuousLinearMap.inr ℝ P Q))

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
/-- A shear of `P × Q` along the first factor has determinant one. -/
theorem det_shearFst (S : Q →ₗ[ℝ] P) :
    LinearMap.det ((LinearMap.fst ℝ P Q + S ∘ₗ LinearMap.snd ℝ P Q).prod (LinearMap.snd ℝ P Q)) =
      1 := by
  set N : (Q →ₗ[ℝ] P) → (P × Q →ₗ[ℝ] P × Q) := fun μ =>
    (LinearMap.fst ℝ P Q + μ ∘ₗ LinearMap.snd ℝ P Q).prod (LinearMap.snd ℝ P Q)
  have hN : ∀ μ ν, N μ ∘ₗ N ν = N (μ + ν) := fun μ ν =>
    LinearMap.ext fun w => Prod.ext (by simp [N]; abel) rfl
  let e : (P × Q) ≃ₗ[ℝ] P × Q :=
    LinearEquiv.prodCongr (LinearEquiv.smulOfUnit (Units.mk0 2 two_ne_zero)) (LinearEquiv.refl ℝ Q)
  have hconj : N (S + S) = e.toLinearMap ∘ₗ N S ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    refine Prod.ext ?_ rfl
    show (2 : ℝ) • v.1 + (S + S) v.2 = (2 : ℝ) • (v.1 + S v.2)
    rw [LinearMap.add_apply, two_smul, two_smul]
    abel
  have hne : LinearMap.det (N S) ≠ 0 := by
    intro h0
    have h := congrArg LinearMap.det (hN (-S) S)
    rw [LinearMap.det_comp, h0, mul_zero, neg_add_cancel,
      show N 0 = LinearMap.id from LinearMap.ext fun w => Prod.ext (by simp [N]) rfl,
      LinearMap.det_id] at h
    exact zero_ne_one h
  have h := congrArg LinearMap.det (hN S S)
  rw [LinearMap.det_comp, hconj, LinearMap.det_conj] at h
  exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)

/-- Where a map fixes the sheet, its Jacobian is that of its fibre part. -/
theorem det_fibreDeriv {R : P × Q → P × Q} {a : P} (hR : DifferentiableAt ℝ R (a, 0))
    (hfix : ∀ᶠ b in 𝓝 a, R (b, 0) = (b, 0)) :
    LinearMap.det (fibreDeriv R a : Q →ₗ[ℝ] Q) =
      LinearMap.det (fderiv ℝ R (a, 0) : P × Q →ₗ[ℝ] P × Q) := by
  set L := (fderiv ℝ R (a, 0) : P × Q →ₗ[ℝ] P × Q)
  let S : Q →ₗ[ℝ] P := LinearMap.fst ℝ P Q ∘ₗ L ∘ₗ LinearMap.inr ℝ P Q
  have hLN : L = (LinearMap.id : P →ₗ[ℝ] P).prodMap (fibreDeriv R a : Q →ₗ[ℝ] Q) ∘ₗ
      (LinearMap.fst ℝ P Q + S ∘ₗ LinearMap.snd ℝ P Q).prod (LinearMap.snd ℝ P Q) :=
    LinearMap.ext fun w => by
      have hw : w = (w.1, 0) + (0, w.2) := by simp
      have h1 : L (w.1, 0) = (w.1, 0) := fderiv_apply_of_fix hR hfix w.1
      conv_lhs => rw [hw, map_add, h1]
      ext <;> simp [S, L, fibreDeriv]
  rw [hLN, LinearMap.det_comp, det_shearFst, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    mul_one]

variable [HasContDiffBump (P × Q)]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
/-- **The correction at one point.**  For a map `R` fixing the sheet near `(a₀, 0)` there is a
smooth map supported in a given neighbourhood, zero on the sheet, which near the point is the
difference of `R` and the product of the identity with the fibre part of its differential there,
and whose fibre differential along the sheet is small. -/
theorem exists_sheetCorrection {R : P × Q → P × Q} {a₀ : P} {U : Set (P × Q)}
    (hU : U ∈ 𝓝 (a₀, (0 : Q))) (hR : ∀ᶠ z in 𝓝 (a₀, (0 : Q)), ContDiffAt ℝ ∞ R z)
    (hfix : ∀ᶠ b in 𝓝 a₀, R (b, 0) = (b, 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : P × Q → P × Q, ContDiff ℝ ∞ T ∧ (∀ a, T (a, 0) = 0) ∧ (∀ z ∉ U, T z = 0) ∧
      (T =ᶠ[𝓝 (a₀, 0)] fun z => R z - (z.1, fibreDeriv R a₀ z.2)) ∧
      (∀ a, (a, (0 : Q)) ∉ U → fderiv ℝ T (a, 0) = 0) ∧
      ∀ a q, ‖(fderiv ℝ T (a, 0) (0, q)).2‖ ≤ ε * ‖q‖ := by
  set D : P × Q → P × Q := fun z => R z - (z.1, fibreDeriv R a₀ z.2) with hD
  have hlin : ContDiff ℝ ∞ fun z : P × Q => ((z.1, fibreDeriv R a₀ z.2) : P × Q) :=
    contDiff_fst.prodMk ((fibreDeriv R a₀).contDiff.comp contDiff_snd)
  have hDat : ∀ᶠ z in 𝓝 (a₀, (0 : Q)), ContDiffAt ℝ ∞ D z :=
    hR.mono fun z hz => hz.sub hlin.contDiffAt
  set K : P × Q → Q →L[ℝ] Q := fun z =>
    (ContinuousLinearMap.snd ℝ P Q).comp ((fderiv ℝ D z).comp (ContinuousLinearMap.inr ℝ P Q))
  have hK0 : K (a₀, 0) = 0 := by
    refine ContinuousLinearMap.ext fun q => ?_
    simp only [K, hD]
    have hl : HasFDerivAt (fun z : P × Q => ((z.1, fibreDeriv R a₀ z.2) : P × Q))
        ((ContinuousLinearMap.fst ℝ P Q).prod
          ((fibreDeriv R a₀).comp (ContinuousLinearMap.snd ℝ P Q))) (a₀, 0) :=
      hasFDerivAt_fst.prodMk ((fibreDeriv R a₀).hasFDerivAt.comp (a₀, (0 : Q)) hasFDerivAt_snd)
    rw [fderiv_fun_sub (hR.self_of_nhds.differentiableAt (by simp)) hl.differentiableAt, hl.fderiv]
    simp [fibreDeriv]
  have hsmall : ∀ᶠ z in 𝓝 (a₀, (0 : Q)), ‖K z‖ < ε := by
    have hc : ContinuousAt K (a₀, 0) := continuousAt_const.clm_comp
      ((hDat.self_of_nhds.continuousAt_fderiv (by simp)).clm_comp continuousAt_const)
    exact hc.norm.preimage_mem_nhds (Iio_mem_nhds (by rwa [hK0, norm_zero]))
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hDat hsmall) hU)
  obtain ⟨ρ', hρ', hρ'W⟩ := Metric.mem_nhds_iff.1 hfix
  set r := min ρ ρ' / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hρ hρ')
  have hrρ : r < ρ := (half_lt_self (lt_min hρ hρ')).trans_le (min_le_left _ _)
  have hrρ' : r < ρ' := (half_lt_self (lt_min hρ hρ')).trans_le (min_le_right _ _)
  let φ : ContDiffBump ((a₀, (0 : Q)) : P × Q) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  set T : P × Q → P × Q := fun z => φ z • D z with hT
  have hout : ∀ z, z ∉ ball (a₀, (0 : Q)) ρ → T =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show z ∉ closedBall (a₀, (0 : Q)) r from fun h => hz (closedBall_subset_ball hrρ h))]
      with y hy
    simp [hT, φ.zero_of_le_dist (le_of_lt (not_le.1 hy))]
  have hTs : ContDiff ℝ ∞ T := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ ball (a₀, (0 : Q)) ρ
    · exact φ.contDiff.contDiffAt.smul (hρW hz).1.1
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z hz)
  have hD0 : ∀ a, dist a a₀ < ρ' → D (a, 0) = 0 := fun a ha => by
    have h : R (a, 0) = (a, 0) := hρ'W ha
    simp [hD, h]
  have hT0 : ∀ a, T (a, 0) = 0 := fun a => by
    by_cases ha : dist a a₀ < ρ'
    · simp [hT, hD0 a ha]
    · have h : φ (a, (0 : Q)) = 0 := φ.zero_of_le_dist (by
        show r ≤ dist (a, (0 : Q)) (a₀, 0)
        rw [Prod.dist_eq]
        exact le_max_of_le_left (by linarith [not_lt.1 ha]))
      simp [hT, h]
  refine ⟨T, hTs, hT0, fun z hz => (hout z fun h => hz (hρW h).2).self_of_nhds, ?_, fun a ha => ?_,
    fun a q => ?_⟩
  · filter_upwards [φ.eventuallyEq_one] with z hz
    simp [hT, hD, show φ z = 1 from hz]
  · rw [(hout _ fun h => ha (hρW h).2).fderiv_eq, fderiv_const_apply]
  · by_cases ha : (a, (0 : Q)) ∈ ball (a₀, (0 : Q)) ρ
    swap
    · rw [(hout _ ha).fderiv_eq, fderiv_const_apply]
      simpa using mul_nonneg hε.le (norm_nonneg q)
    have hd : DifferentiableAt ℝ D (a, 0) := (show ContDiffAt ℝ ∞ D (a, (0 : Q)) from (hρW ha).1.1).differentiableAt
      (by simp)
    have h := (φ.contDiff (n := 1)).differentiable (by simp) (a, (0 : Q)) |>.hasFDerivAt.smul
      hd.hasFDerivAt
    rw [show fderiv ℝ T (a, 0) = _ from h.fderiv]
    by_cases hfa : dist a a₀ < ρ'
    · have e : ((φ (a, (0 : Q)) • fderiv ℝ D (a, 0) +
          (fderiv ℝ φ (a, 0)).smulRight (D (a, 0))) ((0 : P), q)).2 =
            φ (a, (0 : Q)) • K (a, 0) q := by
        simp [hD0 a hfa, K]
      rw [e, norm_smul, Real.norm_of_nonneg φ.nonneg]
      calc φ (a, (0 : Q)) * ‖K (a, 0) q‖ ≤ 1 * (‖K (a, 0)‖ * ‖q‖) := by
            gcongr
            exacts [φ.le_one, (K (a, 0)).le_opNorm q]
        _ ≤ ε * ‖q‖ := by
            rw [one_mul]
            gcongr
            exact (show ‖K (a, 0)‖ < ε from (hρW ha).1.2).le
    · have hφ0 : (φ : P × Q → ℝ) =ᶠ[𝓝 (a, 0)] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
          (show (a, (0 : Q)) ∉ closedBall (a₀, (0 : Q)) r from fun h => hfa (by
            have h' : dist (a, (0 : Q)) (a₀, 0) ≤ r := h
            rw [Prod.dist_eq] at h'
            linarith [le_max_left (dist a a₀) (dist (0 : Q) 0)]))] with y hy
        exact φ.zero_of_le_dist (le_of_lt (not_le.1 hy))
      simp [hφ0.self_of_nhds, hφ0.fderiv_eq, mul_nonneg hε.le (norm_nonneg q)]

/-- **Germs fixing the sheet, in coordinates.**  Two germs at points of the sheet which fix it
and have positive Jacobians are those of one smooth map which fixes the sheet and has bijective
differential along it. -/
theorem exists_contDiff_germs_fixing_sheet (ξ : P →L[ℝ] ℝ) {a₀ a₁ : P} (h₀ : ξ a₀ = -1)
    (h₁ : ξ a₁ = 1) {R₀ R₁ : P × Q → P × Q}
    (hR₀ : ∀ᶠ z in 𝓝 (a₀, (0 : Q)), ContDiffAt ℝ ∞ R₀ z)
    (hfix₀ : ∀ᶠ b in 𝓝 a₀, R₀ (b, 0) = (b, 0))
    (hdet₀ : 0 < LinearMap.det (fderiv ℝ R₀ (a₀, 0) : P × Q →ₗ[ℝ] P × Q))
    (hR₁ : ∀ᶠ z in 𝓝 (a₁, (0 : Q)), ContDiffAt ℝ ∞ R₁ z)
    (hfix₁ : ∀ᶠ b in 𝓝 a₁, R₁ (b, 0) = (b, 0))
    (hdet₁ : 0 < LinearMap.det (fderiv ℝ R₁ (a₁, 0) : P × Q →ₗ[ℝ] P × Q)) :
    ∃ R : P × Q → P × Q, ContDiff ℝ ∞ R ∧ (∀ a, R (a, 0) = (a, 0)) ∧
      (∀ a, Bijective (fderiv ℝ R (a, 0))) ∧
      R =ᶠ[𝓝 (a₀, 0)] R₀ ∧ R =ᶠ[𝓝 (a₁, 0)] R₁ := by
  set L₀ := fibreDeriv R₀ a₀
  set L₁ := fibreDeriv R₁ a₁
  have hL₀ : 0 < LinearMap.det (L₀ : Q →ₗ[ℝ] Q) :=
    (det_fibreDeriv (hR₀.self_of_nhds.differentiableAt (by simp)) hfix₀) ▸ hdet₀
  have hL₁ : 0 < LinearMap.det (L₁ : Q →ₗ[ℝ] Q) :=
    (det_fibreDeriv (hR₁.self_of_nhds.differentiableAt (by simp)) hfix₁) ▸ hdet₁
  obtain ⟨A₀, hA₀, hA₀s, hA₀0, hA₀1⟩ := Surface.Plane.exists_linear_family L₀ hL₀
  obtain ⟨A₁, hA₁, hA₁s, hA₁0, hA₁1⟩ := Surface.Plane.exists_linear_family L₁ hL₁
  let σ₀ : ℝ → ℝ := fun s => Real.smoothTransition (4 * s + 2)
  let σ₁ : ℝ → ℝ := fun s => Real.smoothTransition (-4 * s + 2)
  have hσ₀ : ContDiff ℝ ∞ σ₀ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hσ₁ : ContDiff ℝ ∞ σ₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  let A : ℝ → Q →L[ℝ] Q := fun s => (A₀ (σ₀ s)).comp (A₁ (σ₁ s))
  have hAinj : ∀ s, Injective (A s) := fun s =>
    (LinearMap.equivOfDetNeZero (A₀ (σ₀ s) : Q →ₗ[ℝ] Q) (hA₀ _).ne').injective.comp
      (LinearMap.equivOfDetNeZero (A₁ (σ₁ s) : Q →ₗ[ℝ] Q) (hA₁ _).ne').injective
  have hAlo : ∀ s ≤ -(1 : ℝ) / 2, A s = L₀ := fun s hs => by
    simp only [A, σ₀, σ₁, Real.smoothTransition.zero_of_nonpos (show 4 * s + 2 ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -4 * s + 2 by linarith), hA₀0, hA₁1,
      ContinuousLinearMap.comp_id]
  have hAhi : ∀ s, (1 : ℝ) / 2 ≤ s → A s = L₁ := fun s hs => by
    simp only [A, σ₀, σ₁, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s + 2 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -4 * s + 2 ≤ 0 by linarith), hA₀1, hA₁0,
      ContinuousLinearMap.id_comp]
  obtain ⟨K₀, hK₀, hb₀⟩ := (L₀ : Q →ₗ[ℝ] Q).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (LinearMap.equivOfDetNeZero _ hL₀.ne').injective)
  obtain ⟨K₁, hK₁, hb₁⟩ := (L₁ : Q →ₗ[ℝ] Q).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (LinearMap.equivOfDetNeZero _ hL₁.ne').injective)
  have hU₀ : {z : P × Q | ξ z.1 < -(1 : ℝ) / 2} ∈ 𝓝 (a₀, (0 : Q)) :=
    (isOpen_lt (ξ.continuous.comp continuous_fst) continuous_const).mem_nhds
      (show ξ a₀ < _ by rw [h₀]; norm_num)
  have hU₁ : {z : P × Q | (1 : ℝ) / 2 < ξ z.1} ∈ 𝓝 (a₁, (0 : Q)) :=
    (isOpen_lt continuous_const (ξ.continuous.comp continuous_fst)).mem_nhds
      (show _ < ξ a₁ by rw [h₁]; norm_num)
  have hK₀' : (0 : ℝ) < K₀ := NNReal.coe_pos.2 hK₀
  have hK₁' : (0 : ℝ) < K₁ := NNReal.coe_pos.2 hK₁
  obtain ⟨T₀, hT₀, hT₀0, hT₀z, hT₀eq, hT₀out, hT₀b⟩ :=
    exists_sheetCorrection hU₀ hR₀ hfix₀ (show (0 : ℝ) < 1 / (2 * K₀) by positivity)
  obtain ⟨T₁, hT₁, hT₁0, hT₁z, hT₁eq, hT₁out, hT₁b⟩ :=
    exists_sheetCorrection hU₁ hR₁ hfix₁ (show (0 : ℝ) < 1 / (2 * K₁) by positivity)
  let B : P × Q → P × Q := fun z => (z.1, A (ξ z.1) z.2)
  have hB : ContDiff ℝ ∞ B := contDiff_fst.prodMk
    (hA₀s.comp ((hσ₀.comp (ξ.contDiff.comp contDiff_fst)).prodMk
      (hA₁s.comp ((hσ₁.comp (ξ.contDiff.comp contDiff_fst)).prodMk contDiff_snd))))
  refine ⟨fun z => B z + T₀ z + T₁ z, (hB.add hT₀).add hT₁,
    fun a => by simp [B, hT₀0, hT₁0], fun a => ?_, ?_, ?_⟩
  · -- the differential along the sheet
    set R := fun z => B z + T₀ z + T₁ z
    have hRs : ContDiff ℝ ∞ R := (hB.add hT₀).add hT₁
    have hRd : DifferentiableAt ℝ R (a, 0) := hRs.differentiable (by simp) _
    have hpar : ∀ u, fderiv ℝ R (a, 0) (u, 0) = (u, 0) := fderiv_apply_of_fix hRd
      (Eventually.of_forall fun b => by simp [R, B, hT₀0, hT₁0])
    have hfib : ∀ q, (fderiv ℝ R (a, 0) (0, q)).2 = A (ξ a) q +
        (fderiv ℝ T₀ (a, 0) (0, q)).2 + (fderiv ℝ T₁ (a, 0) (0, q)).2 := fun q => by
      have hBd : (fderiv ℝ B (a, 0) (0, q)).2 = A (ξ a) q := by
        have h1 : HasFDerivAt (fun w : Q => B (a, w))
            ((fderiv ℝ B (a, 0)).comp (ContinuousLinearMap.inr ℝ P Q)) 0 :=
          (hB.differentiable (by simp) (a, 0)).hasFDerivAt.comp (0 : Q)
            (f := fun w : Q => (a, w)) (hasFDerivAt_prodMk_right a (0 : Q))
        have h2 : HasFDerivAt (fun w : Q => B (a, w))
            ((0 : Q →L[ℝ] P).prod (A (ξ a))) 0 :=
          (hasFDerivAt_const a (0 : Q)).prodMk (A (ξ a)).hasFDerivAt
        exact congr(($(h1.unique h2) q).2)
      simp only [R]
      rw [fderiv_fun_add ((hB.add hT₀).differentiable (by simp) _)
        (hT₁.differentiable (by simp) _), fderiv_fun_add (hB.differentiable (by simp) _)
        (hT₀.differentiable (by simp) _)]
      simp [hBd]
    suffices hi : Injective (fderiv ℝ R (a, 0)) from
      ⟨hi, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ R (a, 0) : P × Q →ₗ[ℝ] P × Q))).1 hi⟩
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw' : w = (w.1, 0) + (0, w.2) := by simp
    rw [hw', map_add, hpar] at hw
    have h2 : (fderiv ℝ R (a, 0) (0, w.2)).2 = 0 := by simpa using congrArg Prod.snd hw
    suffices hq : w.2 = 0 by
      rw [hq, Prod.mk_zero_zero, map_zero, add_zero] at hw
      have h1 := congrArg Prod.fst hw
      exact Prod.ext h1 hq
    rw [hfib] at h2
    have key : ∀ {L : Q →L[ℝ] Q} {K : NNReal}, 0 < (K : ℝ) → AntilipschitzWith K L →
        ∀ {v : Q}, ‖v‖ ≤ 1 / (2 * K) * ‖w.2‖ → L w.2 + v = 0 → w.2 = 0 := fun {L K} hK hL {v} hv h =>
      by
      have h3 : ‖w.2‖ ≤ K * ‖L w.2‖ := by simpa [dist_eq_norm] using hL.le_mul_dist w.2 0
      rw [eq_neg_of_add_eq_zero_left h, norm_neg] at h3
      have h4 : (K : ℝ) * ‖v‖ ≤ ‖w.2‖ / 2 := by
        calc (K : ℝ) * ‖v‖ ≤ K * (1 / (2 * K) * ‖w.2‖) := by gcongr
          _ = ‖w.2‖ / 2 := by field_simp
      exact norm_eq_zero.1 (by linarith [norm_nonneg w.2])
    by_cases ha₀ : ξ a < -(1 : ℝ) / 2
    · rw [hAlo _ ha₀.le, hT₁out a (fun h => by have h' : (1 : ℝ) / 2 < ξ a := h; linarith)] at h2
      exact key hK₀' hb₀ (hT₀b a w.2) (by simpa using h2)
    · rw [hT₀out a ha₀] at h2
      by_cases ha₁ : (1 : ℝ) / 2 < ξ a
      · rw [hAhi _ ha₁.le] at h2
        exact key hK₁' hb₁ (hT₁b a w.2) (by simpa using h2)
      · rw [hT₁out a ha₁] at h2
        exact hAinj _ (by simpa using h2)
  · filter_upwards [hT₀eq, hU₀] with z hz₀ hzU
    have hz₁ : T₁ z = 0 := hT₁z z fun h => absurd (show (1 : ℝ) / 2 < ξ z.1 from h) (not_lt.2 (by
      linarith [show ξ z.1 < -(1 : ℝ) / 2 from hzU]))
    simp [B, hz₀, hz₁, hAlo _ (le_of_lt hzU), L₀]
  · filter_upwards [hT₁eq, hU₁] with z hz₁ hzU
    have hz₀ : T₀ z = 0 := hT₀z z fun h => absurd (show ξ z.1 < -(1 : ℝ) / 2 from h) (not_lt.2 (by
      linarith [show (1 : ℝ) / 2 < ξ z.1 from hzU]))
    simp [B, hz₁, hz₀, hAhi _ (le_of_lt hzU), L₁]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ EM]
  [HasContDiffBump (P × Q)] in
/-- In the coordinates of a tube, a germ preserving the orientation that the tube preserves has
positive Jacobian. -/
theorem det_pos_of_preservesAt [FiniteDimensional ℝ (P × Q)] {o : Manifold.Orientation IM M}
    {oE : _root_.Orientation ℝ (P × Q) (Fin (finrank ℝ (P × Q)))} {T ψ : P × Q → M}
    {R : P × Q → P × Q} {p : P × Q} (hRp : R p = p) (hψ : ψ =ᶠ[𝓝 p] T ∘ R)
    (hTd : MDifferentiableAt 𝓘(ℝ, P × Q) IM T p) (hRd : DifferentiableAt ℝ R p)
    (hT : (Orientation.ofModel 𝓘(ℝ, P × Q) oE).PreservesAt o T p)
    (hψo : (Orientation.ofModel 𝓘(ℝ, P × Q) oE).PreservesAt o ψ p) :
    0 < LinearMap.det (fderiv ℝ R p : P × Q →ₗ[ℝ] P × Q) := by
  have hmd : mfderiv 𝓘(ℝ, P × Q) IM ψ p =
      (mfderiv 𝓘(ℝ, P × Q) IM T p).comp (fderiv ℝ R p) := by
    rw [hψ.mfderiv_eq, mfderiv_comp p (by rwa [hRp]) hRd.mdifferentiableAt, mfderiv_eq_fderiv, hRp]
    rfl
  obtain ⟨A, hA, hAo⟩ := hT
  obtain ⟨C, hC, hCo⟩ := hψo
  let a : (P × Q) ≃ₗ[ℝ] EM := A
  let c : (P × Q) ≃ₗ[ℝ] EM := C
  let B : (P × Q) ≃ₗ[ℝ] P × Q := c.trans a.symm
  have hB : (B : P × Q →ₗ[ℝ] P × Q) = (fderiv ℝ R p : P × Q →ₗ[ℝ] P × Q) :=
    LinearMap.ext fun v => a.injective ((a.apply_symm_apply (c v)).trans
      ((hC v).trans ((congrArg (fun L : P × Q →L[ℝ] EM => L v) hmd).trans (hA _).symm)))
  rw [← hB]
  refine (Orientation.PreservesAt.reindex_map_eq_self_iff B B.finrank_eq oE).1 ?_
  have hTψ : T p = ψ p := by rw [hψ.self_of_nhds, Function.comp_apply, hRp]
  have e1 := Orientation.PreservesAt.reindex_map_trans B a B.finrank_eq a.finrank_eq
    (B.trans a).finrank_eq oE
  have hBa : B.trans a = c := LinearEquiv.ext fun v => a.apply_symm_apply (c v)
  rw [hBa] at e1
  have e2 : _root_.Orientation.reindex ℝ EM (finCongr c.finrank_eq)
      (_root_.Orientation.map _ c oE) = _root_.Orientation.reindex ℝ EM (finCongr a.finrank_eq)
      (_root_.Orientation.map _ a oE) := hCo.trans ((by rw [hTψ] : _ = _).trans hAo.symm)
  exact (_root_.Orientation.congr a).injective (e1.symm.trans e2)

omit [FiniteDimensional ℝ EM] in
/-- **A germ along the sheet.**  Let `T` be a local diffeomorphism on the open set `W₀` which
preserves the orientation `oE`, and let two germs of local diffeomorphisms at points of the sheet
agree with `T` on it and preserve `oE`.  Then a local diffeomorphism on an open set, containing
the part of the sheet in `W₀`, agrees with `T` on the sheet and has both germs. -/
theorem exists_germ_along_sheet [FiniteDimensional ℝ (P × Q)] (o : Manifold.Orientation IM M)
    (oE : _root_.Orientation ℝ (P × Q) (Fin (finrank ℝ (P × Q)))) (ξ : P →L[ℝ] ℝ) {a₀ a₁ : P}
    (h₀ : ξ a₀ = -1) (h₁ : ξ a₁ = 1) {T ψ₀ ψ₁ : P × Q → M} {W₀ : Set (P × Q)} (hW₀ : IsOpen W₀)
    (hT : ∀ z ∈ W₀, IsLocalDiffeomorphAt 𝓘(ℝ, P × Q) IM ∞ T z)
    (hTo : ∀ z ∈ W₀, (Orientation.ofModel 𝓘(ℝ, P × Q) oE).PreservesAt o T z)
    (hp₀ : (a₀, (0 : Q)) ∈ W₀) (hp₁ : (a₁, (0 : Q)) ∈ W₀)
    (hψ₀ : IsLocalDiffeomorphAt 𝓘(ℝ, P × Q) IM ∞ ψ₀ (a₀, 0))
    (hψ₀o : (Orientation.ofModel 𝓘(ℝ, P × Q) oE).PreservesAt o ψ₀ (a₀, 0))
    (hψ₀T : ∀ᶠ a in 𝓝 a₀, ψ₀ (a, 0) = T (a, 0))
    (hψ₁ : IsLocalDiffeomorphAt 𝓘(ℝ, P × Q) IM ∞ ψ₁ (a₁, 0))
    (hψ₁o : (Orientation.ofModel 𝓘(ℝ, P × Q) oE).PreservesAt o ψ₁ (a₁, 0))
    (hψ₁T : ∀ᶠ a in 𝓝 a₁, ψ₁ (a, 0) = T (a, 0)) :
    ∃ (Ψ : P × Q → M) (W : Set (P × Q)), IsOpen W ∧
      (∀ a, (a, (0 : Q)) ∈ W₀ → (a, (0 : Q)) ∈ W) ∧
      (∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, P × Q) IM ∞ Ψ z) ∧ (∀ a, Ψ (a, 0) = T (a, 0)) ∧
      Ψ =ᶠ[𝓝 (a₀, 0)] ψ₀ ∧ Ψ =ᶠ[𝓝 (a₁, 0)] ψ₁ := by
  have key : ∀ (a : P) (ψ : P × Q → M), (a, (0 : Q)) ∈ W₀ →
      IsLocalDiffeomorphAt 𝓘(ℝ, P × Q) IM ∞ ψ (a, 0) →
      (Orientation.ofModel 𝓘(ℝ, P × Q) oE).PreservesAt o ψ (a, 0) →
      (∀ᶠ b in 𝓝 a, ψ (b, 0) = T (b, 0)) →
      ∃ R : P × Q → P × Q, (∀ᶠ z in 𝓝 (a, (0 : Q)), ContDiffAt ℝ ∞ R z) ∧
        (∀ᶠ b in 𝓝 a, R (b, 0) = (b, 0)) ∧
        0 < LinearMap.det (fderiv ℝ R (a, 0) : P × Q →ₗ[ℝ] P × Q) ∧
        ψ =ᶠ[𝓝 (a, 0)] T ∘ R := by
    intro a ψ ha hψ hψo hψT
    have hl := hT _ ha
    have hfa : ψ (a, 0) = T (a, 0) := hψT.self_of_nhds
    let R : P × Q → P × Q := hl.localInverse ∘ ψ
    have hmem : ∀ᶠ z in 𝓝 (a, (0 : Q)), ψ z ∈ hl.localInverse.source :=
      hψ.contMDiffAt.continuousAt.preimage_mem_nhds
        (hl.localInverse.open_source.mem_nhds (hfa ▸ hl.localInverse_mem_source))
    have hsm : ∀ᶠ z in 𝓝 (a, (0 : Q)), ContDiffAt ℝ ∞ R z := by
      obtain ⟨Φ, hzΦ, hΦ⟩ := hψ
      filter_upwards [hmem, Φ.open_source.mem_nhds hzΦ] with z hz hzs
      exact contMDiffAt_iff_contDiffAt.1 ((hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse.open_source.mem_nhds hz)).comp z
          ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hzs)).congr_of_eventuallyEq
            (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hzs))))
    have hfix : ∀ᶠ b in 𝓝 a, R (b, 0) = (b, 0) := by
      have hc : Tendsto (fun b : P => (b, (0 : Q))) (𝓝 a) (𝓝 (a, 0)) :=
        (continuous_id.prodMk continuous_const).tendsto a
      filter_upwards [hψT, hc.eventually (hl.localInverse.open_target.mem_nhds
        hl.localInverse_mem_target)] with b hb hbt
      show hl.localInverse (ψ (b, 0)) = (b, 0)
      rw [hb, hl.localInverse_left_inv hbt]
    have heq : ψ =ᶠ[𝓝 (a, 0)] T ∘ R :=
      hmem.mono fun z hz => (hl.localInverse_right_inv hz).symm
    exact ⟨R, hsm, hfix, det_pos_of_preservesAt hfix.self_of_nhds heq (hl.mdifferentiableAt (by simp))
      (hsm.self_of_nhds.differentiableAt (by simp)) (hTo _ ha) hψo, heq⟩
  obtain ⟨R₀, hR₀, hfix₀, hdet₀, heq₀⟩ := key a₀ ψ₀ hp₀ hψ₀ hψ₀o hψ₀T
  obtain ⟨R₁, hR₁, hfix₁, hdet₁, heq₁⟩ := key a₁ ψ₁ hp₁ hψ₁ hψ₁o hψ₁T
  obtain ⟨R, hR, hR0, hRb, he₀, he₁⟩ :=
    exists_contDiff_germs_fixing_sheet ξ h₀ h₁ hR₀ hfix₀ hdet₀ hR₁ hfix₁ hdet₁
  let W₁ : Set (P × Q) := {z | IsLocalDiffeomorphAt 𝓘(ℝ, P × Q) 𝓘(ℝ, P × Q) ∞ R z}
  have hW₁ : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨Φ, hyΦ, hΦ⟩ := hy
    exact mem_of_superset (Φ.open_source.mem_nhds hyΦ) fun z hz => ⟨Φ, hz, hΦ⟩
  refine ⟨T ∘ R, W₁ ∩ R ⁻¹' W₀, hW₁.inter (hW₀.preimage hR.continuous), fun a ha => ⟨?_, ?_⟩,
    fun z hz => IsLocalDiffeomorphAt.comp IM M hz.1 (hT _ hz.2), fun a => by rw [Function.comp_apply, hR0], ?_, ?_⟩
  · exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (mem_of_superset univ_mem fun z _ => hR.contMDiff.contMDiffAt)
      (by rw [mfderiv_eq_fderiv]; exact hRb a)
  · rw [mem_preimage, hR0]; exact ha
  · exact (he₀.fun_comp T).trans heq₀.symm
  · exact (he₁.fun_comp T).trans heq₁.symm

end TopologicalFour
