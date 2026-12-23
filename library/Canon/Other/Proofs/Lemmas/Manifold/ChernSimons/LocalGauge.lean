import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Existence
import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation
import Canon.Other.Proofs.Lemmas.Manifold.PureGauge
import Canon.Other.Proofs.Manifold.Torsion.FlatConnection

/-!
# Connections which are locally pure gauge

A one-form with a special unitary gauge about each point is a flat connection, and in coordinates
its Chern–Simons density is minus the trace of `a₀ [a₁, a₂]`.

## Main results

* `Canon.IsLocalGauge.pullback_eventuallyEq`: in coordinates it is `hᴴ dh`;
* `Canon.isSUConnection_of_isLocalGauge`, `Canon.isFlatConnection_of_isLocalGauge`;
* `Canon.chernSimonsDensity_pureGauge_eq_trace`.
-/

noncomputable section

open Filter Set Matrix
open scoped Manifold Topology ContDiff

namespace Canon

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Forms `gᴴ dg` of maps to matrices of determinant one have trace zero. -/
theorem trace_pureGauge_eq_zero {g : V → Matrix (Fin n) (Fin n) ℂ} {y : V}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y) (hu : (g y)ᴴ * g y = 1)
    (hd : ∀ᶠ z in 𝓝 y, (g z).det = 1) (v : V) : (pureGauge g y v).trace = 0 := by
  let K : V → Fin n → Fin n → ℂ := fun z i j ↦ ((g y)ᴴ * g z) i j
  have hk : ∀ i j, DifferentiableAt ℝ (fun z ↦ ((g y)ᴴ * g z) i j) y := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hg k j).const_mul _
  have hK : DifferentiableAt ℝ K y :=
    differentiableAt_pi.2 fun i ↦ differentiableAt_pi.2 fun j ↦ hk i j
  have hKy : K y = fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    funext i j
    simp only [K, hu]
  have hD : DifferentiableAt ℝ (fun Y : Fin n → Fin n → ℂ ↦ Matrix.det (Matrix.of Y)) (K y) := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop
  have h0 : fderiv ℝ ((fun Y : Fin n → Fin n → ℂ ↦ Matrix.det (Matrix.of Y)) ∘ K) y v = 0 := by
    have e : (fun Y : Fin n → Fin n → ℂ ↦ Matrix.det (Matrix.of Y)) ∘ K =ᶠ[𝓝 y] fun _ ↦ 1 :=
      hd.mono fun z hz ↦ by
        show ((g y)ᴴ * g z).det = 1
        rw [det_mul, det_conjTranspose, hz, hd.self_of_nhds, star_one, one_mul]
    simp [e.fderiv_eq]
  rw [fderiv_comp y hD hK, hKy, ContinuousLinearMap.comp_apply, fderiv_det_one] at h0
  refine Eq.trans (congrArg Matrix.trace (Matrix.ext fun i j ↦ ?_)) h0
  have e : fderiv ℝ (fun z ↦ ∑ k, (g y)ᴴ i k * g z k j) y v = fderiv ℝ K y v i j := by
    have h := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℂ) i)).hasFDerivAt.comp y
        hK.hasFDerivAt)
    exact congrArg (fun L ↦ L v) h.fderiv
  rw [fderiv_fun_sum fun k _ ↦ (hg k j).const_mul _] at e
  simp only [_root_.sum_apply, fderiv_const_mul (hg _ j), _root_.smul_apply, smul_eq_mul] at e
  rw [Matrix.of_apply, ← e, pureGauge, Matrix.mul_apply]
  rfl

/-- The density of a pure gauge on three-space is minus the trace of `a₀ [a₁, a₂]`. -/
theorem chernSimonsDensity_pureGauge_eq_trace {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {t : Fin 3 → ℝ} (hg : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ g z i j) t)
    (hu : ∀ᶠ z in 𝓝 t, (g z)ᴴ * g z = 1) :
    chernSimonsDensity (pureGauge g) t = -((pureGauge g t (coordinateVector 0) *
      (pureGauge g t (coordinateVector 1) * pureGauge g t (coordinateVector 2) -
        pureGauge g t (coordinateVector 2) * pureGauge g t (coordinateVector 1))).trace).re := by
  rw [chernSimonsDensity_pureGauge hg hu]
  set a := fun i ↦ pureGauge g t (coordinateVector i)
  rw [ChernSimonsForm.alternation_apply fun i j k ↦ (a i * a j * a k).trace.re]
  simp only [mul_sub, ← mul_assoc, Matrix.trace_sub, Complex.sub_re]
  rw [Matrix.trace_mul_cycle (a 1) (a 2) (a 0), Matrix.trace_mul_cycle (a 0) (a 1) (a 2),
    Matrix.trace_mul_cycle (a 1) (a 0) (a 2), Matrix.trace_mul_cycle (a 2) (a 1) (a 0),
    Matrix.trace_mul_cycle (a 0) (a 2) (a 1)]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {A : MatrixOneForm I M n} {U : Set M} {h : M → Matrix (Fin n) (Fin n) ℂ}

namespace IsLocalGauge

/-- The gauge in coordinates. -/
theorem contDiffAt_comp (hA : IsLocalGauge A U h) {g : V → M} {t : V} (ht : g t ∈ U)
    (hg : ContMDiffAt 𝓘(ℝ, V) I ∞ g t) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun z ↦ h (g z) i j) t :=
  (((hA.2.2.1 i j).contMDiffAt (hA.1.mem_nhds ht)).comp t hg).contDiffAt

/-- In coordinates a form with a unitary gauge is `hᴴ dh`. -/
theorem pullback_eventuallyEq (hA : IsLocalGauge A U h) (hu : ∀ x ∈ U, (h x)ᴴ * h x = 1)
    {g : V → M} {t : V} (ht : g t ∈ U) (hg : ∀ᶠ z in 𝓝 t, MDifferentiableAt 𝓘(ℝ, V) I g z) :
    A.pullback g =ᶠ[𝓝 t] pureGauge (h ∘ g) := by
  filter_upwards [hg, hg.self_of_nhds.continuousAt.preimage_mem_nhds (hA.1.mem_nhds ht)]
    with z hz hzU
  funext v
  have hh : ∀ i j, fderiv ℝ (fun y ↦ h (g y) i j) z v =
      (h (g z) * A (g z) (mfderiv 𝓘(ℝ, V) I g z v)) i j := fun i j ↦ by
    have hd : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun x ↦ h x i j) (g z) :=
      ((hA.2.2.1 i j).contMDiffAt (hA.1.mem_nhds hzU)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp z hd hz
    rw [mfderiv_eq_fderiv] at hc
    rw [← hA.2.2.2 (g z) hzU]
    exact (congrArg (fun L ↦ L v) hc :)
  have e : matrixDeriv (h ∘ g) z v = h (g z) * A (g z) (mfderiv 𝓘(ℝ, V) I g z v) :=
    Matrix.ext hh
  rw [pureGauge, e, ← mul_assoc, show (h ∘ g) z = h (g z) from rfl, hu _ hzU, one_mul]
  rfl

end IsLocalGauge

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] in
/-- Near each point of a chart the form is a pure gauge. -/
theorem exists_pureGauge_chart
    (hA : ∀ x, ∃ U h, IsLocalGauge A U h ∧ x ∈ U ∧ ∀ y ∈ U, h y ∈ specialUnitaryGroup (Fin n) ℂ)
    (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) :
    ∃ k : E → Matrix (Fin n) (Fin n) ℂ, (∀ i j, ContDiffAt ℝ ∞ (fun z ↦ k z i j) y) ∧
      (∀ᶠ z in 𝓝 y, k z ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      A.pullback (extChartAt I x).symm =ᶠ[𝓝 y] pureGauge k := by
  obtain ⟨U, h, hU, hxU, hm⟩ := hA ((extChartAt I x).symm y)
  have hn := (isOpen_extChartAt_target_of_boundaryless x).mem_nhds hy
  have hsm : ∀ z ∈ (extChartAt I x).target,
      ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x).symm z := fun z hz ↦
    (contMDiffOn_extChartAt_symm x).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds hz)
  refine ⟨h ∘ (extChartAt I x).symm, fun i j ↦ hU.contDiffAt_comp hxU (hsm y hy) i j, ?_,
    hU.pullback_eventuallyEq (fun z hz ↦ mem_unitaryGroup_iff'.1
      (mem_specialUnitaryGroup_iff.1 (hm z hz)).1) hxU
      (eventually_of_mem hn fun z hz ↦ (hsm z hz).mdifferentiableAt (by simp))⟩
  exact eventually_of_mem ((hsm y hy).continuousAt.preimage_mem_nhds (hU.1.mem_nhds hxU))
    fun z hz ↦ hm _ hz

/-- A form with a special unitary gauge about each point is a connection. -/
theorem isSUConnection_of_isLocalGauge
    (hA : ∀ x, ∃ U h, IsLocalGauge A U h ∧ x ∈ U ∧ ∀ y ∈ U, h y ∈ specialUnitaryGroup (Fin n) ℂ) :
    IsSUConnection A := by
  have hval : ∀ x v, (A x v)ᴴ = -A x v ∧ (A x v).trace = 0 := fun x v ↦ by
    let w : E := v
    set y := extChartAt I x x
    have hx : (extChartAt I x).symm y = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
    have hy : y ∈ (extChartAt I x).target :=
      (extChartAt I x).map_source (mem_extChartAt_source x)
    obtain ⟨k, hk, hkm, he⟩ := exists_pureGauge_chart hA x hy
    have hu : ∀ᶠ z in 𝓝 y, (k z)ᴴ * k z = 1 :=
      hkm.mono fun z hz ↦ mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hz).1
    have hk1 : ∀ i j, DifferentiableAt ℝ (fun z ↦ k z i j) y :=
      fun i j ↦ (hk i j).differentiableAt (by simp)
    have hv : A x v = pureGauge k y w := by
      rw [← congrFun he.self_of_nhds w, MatrixOneForm.pullback]
      have hd : (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y : E →L[ℝ] E) w = w := by
        rw [mfderiv_extChartAt_symm hy, hx]
        exact tangentCoordChange_self (I := I) (v := w) (mem_extChartAt_source x)
      rw [hx]
      exact congrArg (A x) hd.symm
    rw [hv]
    exact ⟨pureGauge_conjTranspose hk1 hu w, trace_pureGauge_eq_zero hk1 hu.self_of_nhds
      (hkm.mono fun z hz ↦ (mem_specialUnitaryGroup_iff.1 hz).2) w⟩
  refine ⟨fun x v ↦ (hval x v).1, fun x v ↦ (hval x v).2, fun x v i j y hy ↦ ?_⟩
  obtain ⟨k, hk, -, he⟩ := exists_pureGauge_chart hA x hy
  refine ContDiffAt.contDiffWithinAt
    (ContDiffAt.congr_of_eventuallyEq (f := fun z ↦ pureGauge k z v i j) ?_
      (he.mono fun z hz ↦ congrFun₂ (congrFun hz v) i j))
  simp only [pureGauge, Matrix.mul_apply, matrixDeriv, Matrix.of_apply, conjTranspose_apply]
  exact ContDiffAt.sum fun c _ ↦
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp y (hk c i)).mul
      (((hk c j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

/-- A form with a special unitary gauge about each point is flat. -/
theorem isFlatConnection_of_isLocalGauge
    (hA : ∀ x, ∃ U h, IsLocalGauge A U h ∧ x ∈ U ∧ ∀ y ∈ U, h y ∈ specialUnitaryGroup (Fin n) ℂ) :
    IsFlatConnection A := by
  refine ⟨(isSUConnection_of_isLocalGauge hA).contDiffOn, fun x y hy u v ↦ ?_⟩
  obtain ⟨k, hk, hkm, he⟩ := exists_pureGauge_chart hA x hy
  have hd : ∀ u v, directionalDerivative (A.pullback (extChartAt I x).symm) y u v =
      directionalDerivative (pureGauge k) y u v := fun u v ↦ by
    ext i j
    have e : (fun z ↦ A.pullback (extChartAt I x).symm z v i j) =ᶠ[𝓝 y]
        fun z ↦ pureGauge k z v i j := he.mono fun z hz ↦ congrFun₂ (congrFun hz v) i j
    simp only [directionalDerivative, Matrix.of_apply, e.fderiv_eq]
  rw [curvature, hd, hd, he.self_of_nhds, ← curvature]
  exact curvature_pureGauge (fun i j ↦ (hk i j).of_le (WithTop.coe_le_coe.mpr le_top))
    (hkm.mono fun z hz ↦ mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hz).1) u v

end Canon

end
