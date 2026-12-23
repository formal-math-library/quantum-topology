/-
Local potentials of closed forms twisted by a flat connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatGluing
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.Manifold.DifferentialForm.ChartBallPrimitive
import Canon.Lemmas.Manifold.FrameStokes

/-!
# Local potentials

Near every point a flat connection `A` has a gauge transformation `q` with `dq = q A`, and a
form `b` with `*d_A b = 0` becomes the closed form `q b q⁻¹`, which is exact on a chart ball.

* `FarTopology.InstantonClosed.Poincare.exists_potential_chartBall`: closed forms with values in
  the quaternions are exact on chart balls.
* `FarTopology.InstantonClosed.Poincare.exists_localPotential`: the local potentials of a
  connection and a twisted closed form.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix Matrix.Norms.L2Operator
open Set Filter Metric InstantonFloer.Closed
open Matrix (specialUnitaryGroup)
open Quaternion (toMatrix ofMatrixCLM)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed.Poincare

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A real form with vanishing rotation is exact on a chart ball. -/
theorem exists_real_potential_chartBall {x₀ : M} {c : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}
    (hρ : ball c ρ ⊆ (extChartAt (𝓡 3) x₀).target) {μ : Fin 3 → M → ℝ}
    (hμ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (μ a))
    (hcl : ∀ x ∈ (extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball c ρ,
      ∀ a, Manifold.frameCurl e.isFrame μ a x = 0) :
    ∃ f : M → ℝ, ∀ x ∈ (extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball c ρ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f x ∧ ∀ a, Manifold.frameDeriv e.toFun a f x = μ a x := by
  obtain ⟨θ, hθ, hθd⟩ := Gauge.exists_real_primitive_on_chartBall hρ
    (σ := Manifold.ofFrame e.isFrame μ)
    (fun x _ => (Manifold.isSmoothForm_ofFrame e.isFrame hμ).contDiffWithinAt x) fun x hx =>
      eq_zero_of_forall_frame_pair (e := e) _ fun a =>
        (Manifold.extDeriv_ofFrame_apply e.isFrame hμ _ _ x).trans (hcl x hx a)
  let f : M → ℝ := fun x => θ x ![]
  have hθf : θ = fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 3) x) (Fin 0) (f x) := by
    funext x
    ext v
    exact congrArg (θ x) (funext fun i => i.elim0)
  refine ⟨f, fun x hx => ?_⟩
  have hf : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f x := by
    have h := hθ x hx
    rw [hθf, Manifold.formInChart_constOfIsEmpty] at h
    have h1 : ContDiffWithinAt ℝ ∞ (f ∘ (extChartAt (𝓡 3) x).symm) (range (𝓡 3))
        (extChartAt (𝓡 3) x x) := by
      simpa [Function.comp_def] using ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ
        (EuclideanSpace ℝ (Fin 3)) ℝ (Fin 0)).symm.contDiff (n := ∞)).comp_contDiffWithinAt h
    have h2 := (h1.contDiffAt (by simp)).contMDiffAt.comp x contMDiffAt_extChartAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x] with y hy
    exact congrArg f ((extChartAt (𝓡 3) x).left_inv hy).symm
  refine ⟨hf, fun a => ?_⟩
  rw [← Manifold.ofFrame_apply_frame e.isFrame μ a x, ← hθd x hx, hθf,
    Manifold.extDeriv_constOfIsEmpty_apply f x (hf.mdifferentiableAt (by simp))]
  rfl

/-- A form with values in the quaternions with vanishing rotation is exact on a chart ball. -/
theorem exists_potential_chartBall {x₀ : M} {c : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}
    (hρ : ball c ρ ⊆ (extChartAt (𝓡 3) x₀).target) {β : Form M}
    (hβ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β a))
    (hcl : ∀ x ∈ (extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball c ρ,
      ∀ a, starCovCurl e 0 β a x = 0) :
    ∃ S : M → ℍ[ℝ], ∀ x ∈ (extChartAt (𝓡 3) x₀).source ∩ extChartAt (𝓡 3) x₀ ⁻¹' ball c ρ,
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ S x ∧ ∀ a, e.deriv a S x = β a x := by
  set T := (Module.finBasis ℝ ℍ[ℝ]).equivFun.toContinuousLinearEquiv
  set L : Fin (Module.finrank ℝ ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp (T : ℍ[ℝ] →L[ℝ] Fin (Module.finrank ℝ ℍ[ℝ]) → ℝ)
  have hd : ∀ i a b x, Manifold.frameDeriv e.toFun a (fun y => L i (β b y)) x =
      L i (e.deriv a (β b) x) := fun i a b x =>
    deriv_clm_comp e (L i) ((hβ b x).mdifferentiableAt (by simp)) a
  choose f hf using fun i => exists_real_potential_chartBall (e := e) hρ
    (μ := fun a y => L i (β a y)) (fun a => (L i).contDiff.comp_contMDiff (hβ a)) fun x hx a => by
      have h := congrArg (L i) (hcl x hx a)
      simp only [starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero,
        sub_zero, map_sub, map_sum, map_smul, map_zero, smul_eq_mul] at h
      simpa only [Manifold.frameCurl, hd] using h
  refine ⟨fun y => T.symm fun i => f i y, fun x hx => ?_⟩
  have hS : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => T.symm fun i => f i y) x :=
    (T.symm : (Fin (Module.finrank ℝ ℍ[ℝ]) → ℝ) →L[ℝ] ℍ[ℝ]).contMDiff.contMDiffAt.comp x
      (contMDiffAt_pi_space.2 fun i => (hf i x hx).1)
  refine ⟨hS, fun a => T.injective (funext fun i => ?_)⟩
  have h := deriv_clm_comp e (L i) (hS.mdifferentiableAt (by simp)) a
  have hfun : (fun y => L i (T.symm fun j => f j y)) = f i := funext fun y => by simp [L]
  rw [hfun, (hf i x hx).2 a] at h
  exact h.symm

/-- The imaginary part of the quaternions as a continuous linear map. -/
theorem exists_clm_im : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q : ℍ[ℝ],
    L q = (2⁻¹ : ℝ) • (q - star q) := by
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  exact ⟨(2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] - L), fun q => by simp [hL]⟩

variable [T2Space M] {A b : Form M}

/-- **Local potentials.**  Near every point a flat connection `A` and a form `b` with
`*d_A b = 0` have a gauge transformation `q` with `dq = q A` and an imaginary `S` with
`dS = q b q⁻¹`. -/
theorem exists_localPotential (hA : IsConnection A) (hflat : starCurvature e A = 0)
    (hb : IsConnection b) (hcl : starCovCurl e A b = 0) (x₀ : M) :
    ∃ (U : Set M) (q S : M → ℍ[ℝ]), IsOpen U ∧ x₀ ∈ U ∧ q ∈ gaugeGroup M ∧
      (∀ y ∈ U, (S y).re = 0 ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ S y) ∧
      ∀ y ∈ U, ∀ a, e.deriv a q y = q y * A a y ∧
        e.deriv a S y = q y * b a y * star (q y) := by
  obtain ⟨U, h, hU, -, hx₀, hh⟩ := Gauge.exists_isPrimitiveOn (gaugeConnection e hA)
    (isFlat_gaugeConnection hA hflat) x₀
  set p : M → ℍ[ℝ] := fun y => ofMatrixCLM (h y : Matrix (Fin 2) (Fin 2) ℂ) with hp
  have hps : ∀ y ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p y := fun y hy =>
    ofMatrixCLM.contDiff.contMDiff.contMDiffAt.comp y (hh.contMDiffAt y hy)
  have hpd : ∀ y ∈ U, ∀ a, e.deriv a p y = p y * A a y := fun y hy a => by
    apply Quaternion.toMatrix_injective
    refine ((deriv_clm_comp e Quaternion.toMatrixCLM ((hps y hy).mdifferentiableAt (by simp))
      a).symm.trans ?_).trans (map_mul toMatrix (p y) (A a y)).symm
    have hfun : (fun z => Quaternion.toMatrixCLM (p z)) =
        fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun z => Quaternion.toMatrix_ofMatrixCLM (h z).2
    rw [hfun, hp, Quaternion.toMatrix_ofMatrixCLM (h y).2, ← gaugeConnection_apply_frame hA]
    exact hh.deriv_eq y hy _
  obtain ⟨q, hq, hqp⟩ := Casson.exists_gaugeGroup_eventuallyEq hU
    (fun y hy => (hps y hy).contMDiffWithinAt)
    (fun y _ => Quaternion.norm_ofMatrixCLM (h y).2) hx₀
  obtain ⟨W, hWs, hW, hxW⟩ := mem_nhds_iff.1 (inter_mem hqp (hU.mem_nhds hx₀))
  have hqd : ∀ y ∈ W, ∀ a, e.deriv a q y = q y * A a y := fun y hy a => by
    have hev : q =ᶠ[𝓝 y] p := Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz => (hWs hz).1
    rw [Casson.deriv_congr_germ e a hev, hev.eq_of_nhds]
    exact hpd y (hWs hy).2 a
  -- the closed form
  set β : Form M := fun a y => q y * b a y * star (q y) with hβdef
  have hmul : ∀ {f g : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => f y * g y :=
    fun hf hg => contDiff_mul.comp_contMDiff (hf.prodMk_space hg)
  have hβ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β a) := fun a =>
    hmul (hmul hq.1 (hb a).1) (star_mem_gaugeGroup hq).1
  have hβd : ∀ y ∈ W, ∀ c d, e.deriv c (β d) y =
      q y * (e.deriv c (b d) y + ⁅A c y, b d y⁆) * star (q y) := fun y hy c d => by
    have hd₁ := mdifferentiableAt_of_mem_gaugeGroup hq y
    have hd₂ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (b d) y :=
      ((hb d).1 y).mdifferentiableAt (by simp)
    have hd₁₂ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => q z * b d z) y :=
      (hmul hq.1 (hb d).1 y).mdifferentiableAt (by simp)
    have hd₃ := mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hq) y
    rw [hβdef, e.deriv_fun_mul c hd₁₂ hd₃, e.deriv_fun_mul c hd₁ hd₂,
      deriv_star_of_mem_gaugeGroup e hq, hqd y hy, Ring.lie_def]
    have hs : star (q y) * q y = 1 := star_mul_of_mem_gaugeGroup hq y
    simp only [← mul_assoc (star (q y)) (q y), hs, one_mul]
    noncomm_ring
  have hcurl : ∀ y ∈ W, ∀ a, starCovCurl e 0 β a y = 0 := fun y hy a => by
    have h0 := congrArg (q y * · * star (q y)) (congrFun (congrFun hcl a) y)
    simp only [starCovCurl, Pi.zero_apply, Ring.lie_def, mul_zero, zero_mul, sub_self,
      add_zero, sub_zero, hβd y hy] at h0 ⊢
    rw [← h0]
    simp only [hβdef, mul_add, mul_sub, add_mul, sub_mul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel
  -- its potential on a chart ball
  set φ := extChartAt (𝓡 3) x₀ with hφ
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (show φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝 (φ x₀) from inter_mem
      ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
      ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact hW.mem_nhds hxW)))
  have hsub : φ.source ∩ φ ⁻¹' ball (φ x₀) ρ ⊆ W := fun y hy => by
    have := (hball hy.2).2
    rwa [mem_preimage, φ.left_inv hy.1] at this
  obtain ⟨S₁, hS₁⟩ := exists_potential_chartBall (e := e) (fun z hz => (hball hz).1) hβ
    fun y hy => hcurl y (hsub hy)
  obtain ⟨L, hL⟩ := exists_clm_im
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x₀) ρ, q, fun y => L (S₁ y),
    isOpen_extChartAt_preimage' x₀ isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self hρ⟩, hq, fun y hy => ⟨?_, ?_⟩, fun y hy a =>
      ⟨hqd y (hsub hy) a, ?_⟩⟩
  · simp [hL]
  · exact L.contDiff.contMDiff.contMDiffAt.comp y (hS₁ y hy).1
  · refine (deriv_clm_comp e L ((hS₁ y hy).1.mdifferentiableAt (by simp)) a).trans ?_
    have hre : (β a y).re = 0 := by
      have h1 := re_star_mul_mul (p := star (q y))
        (by rw [star_star]; exact mul_star_of_mem_gaugeGroup hq y) (b a y)
      rw [star_star] at h1
      exact h1.trans ((hb a).2 y)
    rw [(hS₁ y hy).2 a, hL, Quaternion.star_eq_neg.2 hre, sub_neg_eq_add, ← two_smul ℝ,
      inv_smul_smul₀ (two_ne_zero' ℝ)]

end FarTopology.InstantonClosed.Poincare
