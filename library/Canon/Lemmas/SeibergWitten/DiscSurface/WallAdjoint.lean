/-
The adjoints of operators with walls.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Canon.Lemmas.SeibergWitten.DiscSurface.Walls

/-!
# Adjoints of operators with walls

The adjoint of an operator with walls behind two edges is an operator with the same walls, for
multiples of the functions.

## Main result

* `SeibergWitten.DiscSurface.IsWallOperator.exists_adjoint`
-/

open Complex DiracSystem Set Topology
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.DiscSurface

/-- The adjoint of a multiplication. -/
private theorem adjoint_apply_of_mul {L : ℂ →L[ℝ] ℂ} {c : ℂ} (h : ∀ b, L b = c * b) (a : ℂ) :
    L.adjoint a = conj c * a := by
  refine ext_inner_right ℝ fun b => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, h]
  simp only [Complex.inner, map_mul, conj_conj]
  ring_nf

variable {K κ ℓ r τ : ℝ} {p q : ℂ} {U : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ}

/-- The coefficients of the adjoint operator. -/
private theorem IsWalled.adjoint {S : ℂ → ℂ →L[ℝ] ℂ} (h : IsWalled K κ ℓ r p q U B m c S)
    (hU : IsOpen U) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r) {N : ℂ → ℂ}
    (hN : ContDiffOn ℝ ∞ N U) (hNK : ∀ z ∈ U, ‖fderiv ℝ N z I‖ ≤ K)
    (hNτ : ∀ z ∈ U, z.re ∈ Icc 0 ℓ → fderiv ℝ N z I = 0) : IsWalled (2 * K) κ ℓ r p q U B m c
      fun z => (S z).adjoint - conj (fderiv ℝ N z I) • ContinuousLinearMap.id ℝ ℂ := by
  have hKr : K / r ≤ 2 * K / r := by gcongr; linarith
  have hs {p : ℂ} {m c : ℝ} {z : ℂ} (hz : z ∈ U) (h1 : ∀ a, ‖S z a - wallTerm p m c a‖ ≤ K * ‖a‖)
      (a : ℂ) : ‖((S z).adjoint - conj (fderiv ℝ N z I) • ContinuousLinearMap.id ℝ ℂ) a -
        wallTerm p m c a‖ ≤ 2 * K * ‖a‖ := by
    have h2 : ‖S z - wallTerm p m c‖ ≤ K := ContinuousLinearMap.opNorm_le_bound _ hK h1
    have h3 : (wallTerm p m c).adjoint = wallTerm p m c := by
      refine ContinuousLinearMap.ext fun a => ext_inner_right ℝ fun b => ?_
      rw [ContinuousLinearMap.adjoint_inner_left, inner_wallTerm]
    have h4 : ‖(S z - wallTerm p m c).adjoint a‖ ≤ K * ‖a‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ (by rwa [LinearIsometryEquiv.norm_map]) a
    have h5 : ‖conj (fderiv ℝ N z I) * a‖ ≤ K * ‖a‖ := by
      rw [norm_mul, RCLike.norm_conj]
      gcongr
      exact hNK z hz
    rw [map_sub, h3, sub_apply] at h4
    refine (congrArg norm ?_).trans_le ((norm_sub_le _ _).trans (add_le_add h4 h5)) |>.trans_eq
      (by ring)
    simp
    ring
  exact {
    norm_left := h.norm_left
    norm_right := h.norm_right
    measurableSet := h.measurableSet
    volume_le := h.volume_le.trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith))
    contDiffOn_mass := h.contDiffOn_mass
    contDiffOn_shear := h.contDiffOn_shear
    continuousOn := by
      refine ContinuousOn.sub ?_ (ContinuousOn.fun_smul ?_ continuousOn_const)
      · exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn h.continuousOn
      · exact continuous_conj.comp_continuousOn
          ((hN.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
    page := fun z hz hz' => by
      obtain ⟨h1, h2, h3⟩ := h.page z hz hz'
      have h4 : (0 : ℂ) • ContinuousLinearMap.id ℝ ℂ = 0 :=
        ContinuousLinearMap.ext fun a => zero_smul ℂ a
      refine ⟨h1, h2, ?_⟩
      rwa [hNτ z hz hz', map_zero, h4, sub_zero, LinearIsometryEquiv.norm_map]
    layer := fun z hz hz' => by
      obtain ⟨h1, h2, h3, h4⟩ := h.layer z hz hz'
      refine ⟨by linarith, h2.trans hKr, h3.trans (by gcongr), h4.trans ?_⟩
      rw [mul_div_assoc, mul_div_assoc]
      gcongr
    mass := h.mass
    left := fun z hz hz' a => by
      simpa only [wallTerm_apply] using hs hz
        (fun a => by rw [wallTerm_apply]; exact h.left z hz hz' a) a
    right := fun z hz hz' a => by
      have h1 := hs (p := q) (m := -m z) (c := c z) hz
        (fun a => by rw [wallTerm_apply]; simpa using h.right z hz hz' a) a
      rw [wallTerm_apply] at h1
      simpa using h1 }

/-- **The adjoint of an operator with walls** has the same walls, for multiples of the functions. -/
theorem IsWallOperator.exists_adjoint {A A' Q : ℂ → ℂ →L[ℝ] ℂ}
    (h : IsWallOperator K κ ℓ r τ p q U B m c A A' Q) (hU : IsOpen U) (hK : 0 ≤ K) (hκ : 0 ≤ κ)
    (hr : 0 < r) : ∃ (M : ℂ → ℂ) (A₂ A₂' Q₂ : ℂ → ℂ →L[ℝ] ℂ), ContDiffOn ℝ ∞ M U ∧
      (∀ z ∈ U, 7 / 8 ≤ ‖M z‖) ∧ IsWallOperator (2 * K) κ ℓ r (-τ) p q U B m c A₂ A₂' Q₂ ∧
      (∀ z ∈ U, z.re ∈ Icc 0 ℓ → M z = 1 ∧ Q₂ z = (Q z).adjoint) ∧ ∀ w, IsPlaneTest U w →
        planeAdjoint A A' Q w = planeOperator A₂ A₂' Q₂ fun z => M z * w z := by
  obtain ⟨hτ, M, N, S, hM, hN, hS, h, hF⟩ := h
  have hMc : ContDiffOn ℝ ∞ (fun z => conj (M z)) U := conjCLE.contDiff.comp_contDiffOn hM
  have h0 {z : ℂ} (hz : z ∈ U) (hz' : z.re ∈ Icc 0 ℓ) : fderiv ℝ N z I = 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, z + t • I ∈ U := by
      refine ContinuousAt.eventually_mem (by fun_prop) ?_
      simpa using hU.mem_nhds hz
    have h3 := ((hN.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    refine (h3.hasLineDerivAt I).unique ((hasDerivAt_const 0 (τ : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [h1] with t ht
    exact ((hF _ ht).2.2.2.1 (by simpa using hz')).2
  have hN' {z : ℂ} (hz : z ∈ U) :
      HasFDerivAt (fun x => conj (N x)) ((conjCLE : ℂ →L[ℝ] ℂ) ∘L fderiv ℝ N z) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z
      ((hN.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun z => conj (M z), fun _ => I • ContinuousLinearMap.id ℝ ℂ,
    fun z => -conj (N z) • ContinuousLinearMap.id ℝ ℂ,
    fun z => (S z).adjoint - conj (fderiv ℝ N z I) • ContinuousLinearMap.id ℝ ℂ, hMc,
    fun z hz => ?_, ⟨by rwa [abs_neg], fun _ => 1, fun z => -conj (N z), _, contDiffOn_const,
      (conjCLE.contDiff.comp_contDiffOn hN).neg, ?_,
      h.adjoint hU hK hκ hr hN (fun z hz => (hF z hz).2.2.1) fun z hz => h0 hz,
      fun z hz => ⟨by simp, ?_, ?_, fun hz' => ⟨rfl, ?_⟩, fun b => by simp⟩⟩,
    fun z hz hz' => ?_, fun w hw => funext fun z => ?_⟩
  · have h4 := norm_sub_norm_le (1 : ℂ) (M z)
    rw [norm_one, norm_sub_rev] at h4
    rw [RCLike.norm_conj]
    linarith [(hF z hz).1]
  · exact (contDiff_adjoint.comp_contDiffOn hS).sub ((conjCLE.contDiff.comp_contDiffOn
      ((hN.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)).smul contDiffOn_const)
  · have h1 := (hF z hz).2.1
    rwa [← RCLike.norm_conj, map_sub, conj_ofReal, ← norm_neg, neg_sub', ← ofReal_neg] at h1
  · rw [(hN' hz).fun_neg.fderiv, neg_apply, norm_neg, ContinuousLinearMap.comp_apply]
    refine (RCLike.norm_conj _).trans_le ((hF z hz).2.2.1.trans ?_)
    linarith
  · beta_reduce
    rw [((hF z hz).2.2.2.1 hz').2, conj_ofReal, ofReal_neg]
  · have h1 := ((hF z hz).2.2.2.1 hz').1
    have h2 : Q z = S z := ContinuousLinearMap.ext fun b => by
      rw [((hF z hz).2.2.2.2 b).2.2, h1, one_mul]
    have h3 : (0 : ℂ) • ContinuousLinearMap.id ℝ ℂ = 0 :=
      ContinuousLinearMap.ext fun a => zero_smul ℂ a
    simp only [h0 hz hz', map_zero, h3, sub_zero, h2, h1, map_one, and_self]
  · by_cases hz : z ∈ tsupport w
    · have hzU := hw.tsupport_subset hz
      have h5 : (fun x => (A x).adjoint (w x)) =ᶠ[𝓝 z] fun x => -I * (conj (M x) * w x) := by
        filter_upwards [hU.mem_nhds hzU] with x hx
        rw [adjoint_apply_of_mul (c := M x * I) fun b => by
          rw [((hF x hx).2.2.2.2 b).1, mul_assoc], map_mul, conj_I]
        ring
      have h6 : (fun x => (A' x).adjoint (w x)) =ᶠ[𝓝 z]
          fun x => conj (N x) * (conj (M x) * w x) := by
        filter_upwards [hU.mem_nhds hzU] with x hx
        rw [adjoint_apply_of_mul (c := M x * N x) fun b => by
          rw [((hF x hx).2.2.2.2 b).2.1, mul_assoc], map_mul]
        ring
      have h7 : (Q z).adjoint (w z) = (S z).adjoint (conj (M z) * w z) := by
        refine ext_inner_right ℝ fun b => ?_
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          ((hF z hzU).2.2.2.2 b).2.2]
        simp only [Complex.inner, map_mul, conj_conj]
        ring_nf
      have h8 : DifferentiableAt ℝ (fun x => conj (M x) * w x) z :=
        ((hMc.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).mul
          (hw.contDiff.differentiable (by simp) z)
      rw [planeAdjoint, h5.fderiv_eq, h6.fderiv_eq, h7, fderiv_const_mul h8,
        fderiv_fun_mul (hN' hzU).differentiableAt h8, (hN' hzU).fderiv, planeOperator]
      simp
      ring
    · have h5 := notMem_tsupport_iff_eventuallyEq.1 hz
      have h6 {G : ℂ → ℂ} (h : ∀ x, w x = 0 → G x = 0) (v : ℂ) : fderiv ℝ G z v = 0 := by
        rw [(show G =ᶠ[𝓝 z] 0 from h5.mono h).fderiv_eq, fderiv_zero, Pi.zero_apply, zero_apply]
      have hw0 : w z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [planeAdjoint, planeOperator,
        h6 (G := fun x => (A x).adjoint (w x)) fun x hx => by simp [hx],
        h6 (G := fun x => (A' x).adjoint (w x)) fun x hx => by simp [hx],
        h6 (G := fun x => conj (M x) * w x) fun x hx => by simp [hx],
        h6 (G := fun x => conj (M x) * w x) fun x hx => by simp [hx]]
      simp [hw0]

end SeibergWitten.DiscSurface
