/-
The curvature of the vacua of a unit field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.SeibergWitten.LargeField.Divergence
import Canon.Lemmas.SeibergWitten.LargeField.Phase
import Canon.Lemmas.SeibergWitten.LargeField.VacuumForm

/-!
# The curvature of the vacua

Let `v` be a unit field without divergence. Two vacua differ by a gauge transformation, so their
connections have the same curvature.

## Main results

* `SeibergWitten.LargeField.IsVacuum.starCurvature_eq`: vacua have the same curvature.
* `SeibergWitten.LargeField.exists_isVacuum`: vacua exist near every point.
* `SeibergWitten.LargeField.exists_vacuumCurvature`: it is a smooth field on the manifold.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology Matrix
open Set Quaternion Manifold MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- A phase near a point is one of a gauge transformation. -/
theorem exists_mem_gaugeGroup_eventuallyEq [CompactSpace Y] [T2Space Y] {g : Y → ℂ} {y : Y}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ᶠ z in 𝓝 y, ‖g z‖ = 1) :
    ∃ γ ∈ gaugeGroup Y, γ =ᶠ[𝓝 y] g := by
  have h0 : g y ≠ 0 := norm_pos_iff.1 (h1.self_of_nhds ▸ one_pos)
  have h2 : ∀ᶠ z in 𝓝 y, g z / g y ∈ Complex.slitPlane := by
    refine (hg.continuous.div_const (g y)).continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds ?_)
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  obtain ⟨θ, hθ, h3⟩ := exists_contMDiff_eventuallyEq (I := 𝓡 3) (x := y)
    (f := fun z => (Complex.log (g z / g y)).im) (by
      filter_upwards [h2] with z hz
      have h4 : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log (w / g y)).im) (g z) :=
        Complex.imCLM.contDiff.contDiffAt.comp _ (((Complex.contDiffAt_log hz).restrict_scalars
          ℝ).comp (f := fun w : ℂ => w / g y) _ (contDiff_id.div_const _).contDiffAt)
      exact h4.contMDiffAt.comp z hg.contMDiffAt)
  refine ⟨fun z => g y * Complex.exp (θ z * Complex.I), ⟨?_, fun z => ?_⟩, ?_⟩
  · exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.mul
      contDiff_const).cexp).contMDiff.comp hθ
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, h1.self_of_nhds]
  · filter_upwards [h1, h3] with z h4 h5
    have h6 : ‖g z / g y‖ = 1 := by rw [norm_div, h4, h1.self_of_nhds, div_one]
    have h7 := Complex.norm_mul_exp_arg_mul_I (g z / g y)
    rw [h6, Complex.ofReal_one, one_mul] at h7
    rw [h5, Complex.log_im, h7, mul_div_cancel₀ _ h0]

/-- The curvature at a point depends only on the connection near the point. -/
theorem starCurvature_eq_of_eventuallyEq {a a' : Y → Fin 3 → ℝ} {y : Y} (h : a =ᶠ[𝓝 y] a') :
    starCurvature he u a y = starCurvature he u a' y := by
  funext k
  have h1 (i j : Fin 3) : frameDeriv e i (fun y => a y j) y = frameDeriv e i (fun y => a' y j) y :=
    frameDeriv_eq_of_eventuallyEq (h.mono fun z hz => congrFun hz j) i
  simp only [starCurvature, h1, h.self_of_nhds]

include hdir hn in
/-- **The curvature is gauge invariant.** -/
theorem starCurvature_gaugeField {γ : Y → ℂ} (hγ : γ ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) :
    starCurvature he u (gaugeField he u γ x).1 = starCurvature he u x.1 := by
  have hu (y : Y) : u y ≠ 0 := fun h => by simpa [direction, h] using hn y
  have h1 := congrArg Prod.fst (gradient_gaugeField_of_equivariant hu hdir hγ (q := fun _ => 0)
    (x := (x.1, 0)) ⟨hx.1, contMDiff_const⟩ (Prod.ext rfl (funext fun y => (zero_mul _).symm)))
  funext y k
  have h2 := congrFun (congrFun h1 y) k
  simpa [gradient, gaugeField, quadratic, spinorSMul, spinorInner, turnField] using h2

/-- Spinors of type `α` exist. -/
theorem exists_alphaPart_ne_zero (v n : Fin 3 → ℝ) : ∃ q : ℍ[ℝ], alphaPart v n q ≠ 0 := by
  by_contra! h
  have h1 (q : ℍ[ℝ]) : q = imQ v * q * imQ n := by
    have h2 := h q
    rwa [alphaPart, smul_eq_zero_iff_right (by norm_num), sub_eq_zero] at h2
  have e0 := congrArg QuaternionAlgebra.re (h1 1)
  have e1 := congrArg QuaternionAlgebra.imI (h1 (imQ ![1, 0, 0]))
  have e2 := congrArg QuaternionAlgebra.imJ (h1 (imQ ![0, 1, 0]))
  have e3 := congrArg QuaternionAlgebra.imK (h1 (imQ ![0, 0, 1]))
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at e0 e1 e2 e3
  linarith

theorem IsVacuum.mono {S S' : Set Y} {x : MonopoleFloer.Field Y} (hx : IsVacuum he u v S x)
    (h : S ⊆ S') : IsVacuum he u v S' x where
  contMDiffOn_form := hx.contMDiffOn_form.mono (compl_subset_compl.2 h)
  contMDiffOn_spinor := hx.contMDiffOn_spinor.mono (compl_subset_compl.2 h)
  norm_eq_one y hy := hx.norm_eq_one y fun hy' => hy (h hy')
  imQ_mul y hy := hx.imQ_mul y fun hy' => hy (h hy')
  dirac_eq_zero y hy := hx.dirac_eq_zero y fun hy' => hy (h hy')

variable [CompactSpace Y] [T2Space Y]

include hdir hn in
/-- **Vacua have the same curvature.** -/
theorem IsVacuum.starCurvature_eq {U : Set Y} (hU : IsOpen U) {x x' : MonopoleFloer.Field Y}
    (hx : IsVacuum he u v Uᶜ x) (hx' : IsVacuum he u v Uᶜ x') {y : Y} (hy : y ∈ U) :
    starCurvature he u x.1 y = starCurvature he u x'.1 y := by
  have hu (y : Y) : u y ≠ 0 := fun h => by simpa [direction, h] using hn y
  have hc {x : MonopoleFloer.Field Y} (hx : IsVacuum he u v Uᶜ x) : ∃ z : MonopoleFloer.Field Y,
      IsSmoothField z ∧ z.1 =ᶠ[𝓝 y] x.1 ∧ ∀ᶠ p in 𝓝 y, ‖z.2 p‖ = 1 ∧
        imQ (v p) * z.2 p = z.2 p * imQ (direction he u p) ∧
        dirac he u p (z.1 p) (z.2 p) (fun i => frameDeriv e i z.2 p) = 0 := by
    have h1 := hx.contMDiffOn_form
    have h2 := hx.contMDiffOn_spinor
    rw [compl_compl] at h1 h2
    obtain ⟨z, hz, h3, h4⟩ := exists_isSmoothField_eventuallyEq hU h1 h2 hy
    refine ⟨z, hz, h3, ?_⟩
    filter_upwards [hU.mem_nhds hy, h3, h4.eventuallyEq_nhds] with p hp h5 h6
    have hp := notMem_compl_iff.2 hp
    rw [h5, h6.eq_of_nhds]
    simp only [frameDeriv_eq_of_eventuallyEq h6]
    exact ⟨hx.norm_eq_one p hp, hx.imQ_mul p hp, hx.dirac_eq_zero p hp⟩
  obtain ⟨z, hz, h1, h2⟩ := hc hx
  obtain ⟨z', hz', h1', h2'⟩ := hc hx'
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  obtain ⟨γ, hγ, h3⟩ := exists_mem_gaugeGroup_eventuallyEq (y := y)
    (g := fun p => spinorQuotient (direction he u p) (z.2 p) (z'.2 p)) (by
      have h4 := Complex.ofRealCLM.contMDiff.comp (contMDiff_bilin (innerSL ℝ) hz.2 hz'.2)
      have h5 := (Complex.I • Complex.ofRealCLM).contMDiff.comp (contMDiff_bilin (innerSL ℝ)
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hz.2 hN) hz'.2)
      refine (h4.sub h5).congr fun p => ?_
      apply Complex.ext <;> simp [spinorQuotient] <;> rfl) (by
    filter_upwards [h2, h2'] with p h4 h5
    rw [norm_spinorQuotient (hn p) h4.2.1 h5.2.1 h4.1, h5.1])
  have h4 : (gaugeField he u γ z).2 =ᶠ[𝓝 y] z'.2 := by
    filter_upwards [h2, h2', h3] with p h4 h5 h6
    change spinorSMul (direction he u p) (γ p) (z.2 p) = _
    rw [h6, spinorSMul_spinorQuotient (hn p) h4.2.1 h5.2.1 h4.1]
  have h5 : (gaugeField he u γ z).1 =ᶠ[𝓝 y] z'.1 := by
    filter_upwards [h2, h2', h4.eventuallyEq_nhds] with p h5 h6 h7
    have h8 := congrFun (congrArg Prod.snd (gradient_gaugeField_of_equivariant hu hdir hγ
      (q := fun _ => 0) hz (Prod.ext rfl (funext fun y => (zero_mul _).symm)))) p
    simp only [gradient, diracOperator, turnField, h5.2.2, h7.eq_of_nhds,
      frameDeriv_eq_of_eventuallyEq h7] at h8
    rw [Prod.snd_zero, Pi.zero_apply, neg_zero, add_zero, add_zero, neg_eq_iff_eq_neg] at h8
    set c := (gaugeField he u γ z).1 p - z'.1 p
    have h9 := dirac_add_form (he := he) (u := u) (y := p) (z'.1 p) c (z'.2 p)
      fun i => frameDeriv e i z'.2 p
    have h10 : z'.1 p + c = (gaugeField he u γ z).1 p := add_sub_cancel _ _
    have h11 : z'.2 p * imQ (direction he u p) ≠ 0 := norm_pos_iff.1 (by
      rw [norm_mul, h6.1, norm_imQ (hn p), one_mul]
      exact one_pos)
    rw [h10, h8, h6.2.2, mul_assoc] at h9
    have h12 : imQ c = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right h11
      simpa [spinorSMul] using h9
    have h13 := (coe_add_imQ_inj (c := 0) (d := 0) (w := c) (x := 0)
      (congrArg _ (h12.trans (map_zero imQCLM).symm))).2
    exact sub_eq_zero.1 h13
  rw [← starCurvature_eq_of_eventuallyEq h1, ← starCurvature_eq_of_eventuallyEq h1',
    ← starCurvature_eq_of_eventuallyEq h5, starCurvature_gaugeField hdir hn hγ hz]

include hdir hn in
/-- Vacua exist near every point. -/
theorem exists_isVacuum (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hdiv : ∀ y, ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0)
    (y : Y) : ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ x, IsVacuum he u v Uᶜ x := by
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v y) (direction he u y)
  set α : Y → ℍ[ℝ] := fun y => alphaPart (v y) (direction he u y) q
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α :=
    (isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv (z := fun _ => (0, fun _ => q))
      ⟨contMDiff_const, contMDiff_const⟩).contMDiff 0
  have hU : IsOpen {y | α y ≠ 0} := hα.continuous.isOpen_preimage _ isOpen_compl_singleton
  refine ⟨_, hU, hq, _, isVacuum_add (x := (0, fun y => ‖α y‖⁻¹ • α y)) hdir hn hdiv hU
    contMDiffOn_const (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℍ[ℝ] => ‖p‖⁻¹ • p) (α y) :=
      ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
    exact (h1.contMDiffAt.comp y hα.contMDiffAt).contMDiffWithinAt
  · exact norm_smul_inv_norm hy
  · change imQ (v y) * (‖α y‖⁻¹ • α y) = ‖α y‖⁻¹ • α y * imQ (direction he u y)
    rw [mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 y) (hn y)]

include hdir hn in
/-- **The curvature of the vacua** does not depend on the vacuum. -/
theorem exists_vacuumCurvature (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hdiv : ∀ y, ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0) :
    ∃ W : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W ∧ ∀ U : Set Y, IsOpen U → ∀ x,
      IsVacuum he u v Uᶜ x → ∀ y ∈ U, starCurvature he u x.1 y = W y := by
  choose U hU hy x hx using exists_isVacuum hdir hn hv hv1 hdiv
  have key (V : Set Y) (hV : IsOpen V) (z) (hz : IsVacuum he u v Vᶜ z) (y y') (hy : y ∈ V)
      (hy' : y ∈ U y') : starCurvature he u z.1 y = starCurvature he u (x y').1 y :=
    IsVacuum.starCurvature_eq hdir hn (hV.inter (hU y')) (hz.mono (compl_subset_compl.2
      inter_subset_left)) ((hx y').mono (compl_subset_compl.2 inter_subset_right)) ⟨hy, hy'⟩
  refine ⟨fun y => starCurvature he u (x y).1 y, fun y => ?_, fun V hV z hz y hyV =>
    key V hV z hz y y hyV (hy y)⟩
  have h1 := (hx y).contMDiffOn_form
  have h2 := (hx y).contMDiffOn_spinor
  rw [compl_compl] at h1 h2
  obtain ⟨z, hz, h3, -⟩ := exists_isSmoothField_eventuallyEq (hU y) h1 h2 (hy y)
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (starCurvature he u z.1) :=
    contMDiff_pi_space.2 fun k => (isSmoothFunctionFamily_starCurvature (he := he) hdir
      (isSmoothFunctionFamily_const (P := ℝ) hz.1) k).contMDiff 0
  refine h4.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(hU y).mem_nhds (hy y), h3.eventuallyEq_nhds] with p hp h5
  rw [← key _ (hU y) _ (hx y) p p hp (hy p), starCurvature_eq_of_eventuallyEq h5]

end SeibergWitten.LargeField
