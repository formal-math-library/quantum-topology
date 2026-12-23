/-
The exact perturbations with compact support see every element of the kernel of the linearised
operator at a monopole on a manifold with an end.
-/
import Canon.Lemmas.Manifold.CircleLattice.Cover
import Canon.Lemmas.Manifold.FrameHodge.Lattice
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Vanishing
import Canon.Lemmas.SeibergWitten.Generic.Obstruction
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The obstruction on a manifold with an end

Let `f = (ψ, a)` be a smooth monopole on a connected framed three-manifold with an exhaustion of
bounded derivatives, `ψ` bounded away from zero far out, and `v = (χ, β, g)` a square integrable
smooth triple in the kernel of the linearised operator with `∫ β · curl c = 0` for all one-forms
`c` with compact support.  Then `g = 0`, `β` is closed, so `χ` is a real multiple of `ψ n` where
`ψ` is not zero; by local primitives and unique continuation the multiple extends to a smooth
function `k` with `(χ, β)` its gauge direction; gauge fixing makes this direction orthogonal to
those of compactly supported functions, so it vanishes and `v = 0`.

## Main results

* `Manifold.exists_isOpen_frameDeriv_eq`: local primitives of closed forms.
* `SeibergWitten.Cylinder.exists_gaugeDirectionField_eq_of_frameCurl_eq_zero`: closed kernel
  elements are gauge directions.
* `SeibergWitten.Cylinder.frameCurl_eq_zero_of_orthogonal_exact_on_open`: orthogonality to the
  exact forms supported in an open set makes the curl vanish there.
* `SeibergWitten.Cylinder.eq_zero_of_linearizedValue_eq_zero_of_orthogonal_exact`: the obstruction
  vanishes.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold Metric
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **A closed one-form has a primitive near every point**, in the components of a frame. -/
theorem exists_isOpen_frameDeriv_eq (he : IsLocalFrameOn I E ∞ e univ) {b : M → Fin 3 → ℝ}
    (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hcl : ∀ k x, frameCurl he (fun i y => b y i) k x = 0) (p : M) :
    ∃ (U : Set M) (r : M → ℝ), IsOpen U ∧ IsPreconnected U ∧ p ∈ U ∧
      ContMDiffOn I 𝓘(ℝ) ∞ r U ∧ ∀ y ∈ U, ∀ l, frameDeriv e l r y = b y l := by
  have hbl : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => b y l := fun l => contMDiff_pi_space.1 hb l
  set φ := extChartAt I p
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target_of_boundaryless p) (φ p)
    (mem_extChartAt_target p)
  obtain ⟨r, hr, hrd⟩ := CircleLattice.exists_primitive_chartBall hball
    (isSmoothForm_ofFrame he hbl) (FrameHodge.extDeriv_ofFrame_eq_zero he hbl hcl)
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) ρ, r, isOpen_extChartAt_preimage' p isOpen_ball, ?_,
    ⟨mem_extChartAt_source p, mem_ball_self hρ⟩, fun y hy => (hr y hy).contMDiffWithinAt,
    fun y hy l => ?_⟩
  · rw [← φ.symm_image_eq_source_inter_preimage hball]
    exact (convex_ball (φ p) ρ).isPreconnected.image _
      ((continuousOn_extChartAt_symm p).mono hball)
  · exact (hrd y hy (e l y)).trans (ofFrame_apply_frame he _ l y)

end Manifold

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
  (hf0 : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
include hu in
/-- Multiplication by the direction keeps the norm. -/
theorem norm_mul_imQ_direction (x : M) (ψ : ℍ[ℝ]) : ‖ψ * imQ (direction he u x)‖ = ‖ψ‖ := by
  have h := congrArg (fun q : ℍ[ℝ] => ‖q‖)
    (imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu.2 x)))
  simp only [norm_mul, norm_neg, norm_one] at h
  rw [norm_mul,
    show ‖imQ (direction he u x)‖ = 1 by nlinarith [norm_nonneg (imQ (direction he u x))],
    mul_one]

include hu hf hf0 in
/-- The spinor of the gauge direction of a constant is harmonic. -/
theorem dirac_mul_direction_eq_zero (x : M) :
    dirac he u x (f x).2 ((f x).1 * imQ (direction he u x))
      (fun i => frameDeriv e i (fun y => (f y).1 * imQ (direction he u y)) x) = 0 := by
  set m : M → ℍ[ℝ] := fun y => (f y).1 * imQ (direction he u y)
  have hm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ m := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)
    (imQCLM.contMDiff.comp (contMDiff_direction he u hu.1 hu.2))
  set inl : ℍ[ℝ] →L[ℝ] C₇ := ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have hfun : gaugeDirectionField he u f (fun _ => 1) = fun y => inl (m y) := funext fun y => by
    refine Prod.ext ?_ ?_
    · simp [gaugeDirectionField, inl, m]
    · funext l
      simp [gaugeDirectionField, inl, frameDeriv_fun_const]
  have h := tripleToPair_linearizationSymbol_gaugeDirectionField_of_monopole he hu hf (hf0 x)
    (k := fun _ => 1) contMDiff_const
  rw [hfun,
    show (fun i => frameDeriv e i (fun y => inl (m y)) x) = fun i => inl (frameDeriv e i m x)
    from funext fun i => frameDeriv_clm_apply e i inl (hm.mdifferentiableAt (by simp))] at h
  simp only [inl, ContinuousLinearMap.inl_apply, pairJetToTriple_apply] at h
  simpa [linearizationSymbol, linearizationSpinor, clifford, spinorSMul,
    show imQ (0 : Fin 3 → ℝ) = 0 from map_zero imQCLM] using congrArg Prod.fst h

include hu hf hf0 in
/-- The Dirac operator on a multiple of that spinor. -/
theorem dirac_smul_mul_direction {c : M → ℝ} {x : M} (hc : MDifferentiableAt I 𝓘(ℝ) c x) :
    dirac he u x (f x).2 (c x • ((f x).1 * imQ (direction he u x)))
        (fun i => frameDeriv e i (fun y => c y • ((f y).1 * imQ (direction he u y))) x) =
      imQ (fun i => frameDeriv e i c x) * ((f x).1 * imQ (direction he u x)) := by
  set m : M → ℍ[ℝ] := fun y => (f y).1 * imQ (direction he u y)
  have hm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ m := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)
    (imQCLM.contMDiff.comp (contMDiff_direction he u hu.1 hu.2))
  have hd : (fun i => frameDeriv e i (fun y => c y • m y) x) =
      (fun i => frameDeriv e i c x • m x) + c x • fun i => frameDeriv e i m x := funext fun i => by
    rw [frameDeriv_fun_smul e i hc (hm.mdifferentiableAt (by simp))]
    simp [add_comm]
  show dirac he u x (f x).2 (c x • m x) _ = _
  rw [hd, ← zero_add (c x • m x), dirac_add, dirac_smul,
    show dirac he u x (f x).2 (m x) (fun i => frameDeriv e i m x) = 0 from
      dirac_mul_direction_eq_zero he hu hf hf0 x, smul_zero, add_zero]
  rw [← clifford, ← sum_clifford_single_smul]
  simp [dirac, spinorDeriv, clifford_smul, m]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The linearised equations on a smooth pair: the Dirac equation, and the curl of the one-form. -/
theorem dirac_and_frameCurl_of_linearizationSymbol_eq_zero {v : M → C₇}
    (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v) {x : M}
    (h0 : tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v x, fun i => frameDeriv e i v x))) = 0) :
    dirac he u x (f x).2 (v x).1 (fun i => frameDeriv e i (fun y => (v y).1) x) =
        (1 / 2 : ℝ) • (imQ (v x).2 * ((f x).1 * imQ (direction he u x))) ∧
      ∀ l, frameCurl he (fun i y => (v y).2 i) l x =
        (quadraticPolar (direction he u x) (f x).1 (v x).1 (Pi.single l 1)).im := by
  have h1 : (fun i => frameDeriv e i (fun y => (v y).1) x) = fun i => (frameDeriv e i v x).1 :=
    funext fun i => frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (hv.mdifferentiableAt (by simp))
  have h2 : ∀ i j, (frameDeriv e i v x).2 j = frameDeriv e i (fun y => (v y).2 j) x := fun i j =>
    (frameDeriv_clm_apply e i ((ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))) (hv.mdifferentiableAt (by simp))).symm
  refine ⟨?_, fun l => ?_⟩
  · have h := congrArg Prod.fst h0
    simp only [tripleToPair_apply, pairJetToTriple_apply, linearizationSymbol,
      linearizationSpinor, zero_smul, Prod.fst_zero, spinorSMul_I, smul_neg] at h
    rw [h1, ← sub_eq_zero]
    simpa [sub_eq_add_neg, clifford, mul_assoc] using h
  · have h := congrFun (congrArg Prod.snd h0) l
    simp only [tripleToPair_apply, pairJetToTriple_apply, linearizationSymbol, linearizationForm,
      h2, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero] at h
    simp only [frameCurl]
    linarith

include hu hf hf0 in
/-- The spinor of a monopole which is not zero everywhere is not zero on a dense set. -/
theorem dense_mul_direction_ne_zero [PreconnectedSpace M] (hE : finrank ℝ E = 3) {x₀ : M}
    (hx₀ : (f x₀).1 ≠ 0) : Dense {x | (f x).1 * imQ (direction he u x) ≠ 0} := by
  intro p
  rw [mem_closure_iff_frequently]
  intro hp
  refine hx₀ (eq_zero_of_dirac_eq_zero hE he hu (continuous_snd.comp hf.continuous)
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf) (fun x => ?_)
    (hp.mono fun x hx => ?_) x₀)
  · rw [show (fun i => frameDeriv e i ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) ∘ f) x) =
        fun i => (frameDeriv e i f x).1 from funext fun i => frameDeriv_clm_apply e i
          (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) (hf.mdifferentiableAt (by simp))]
    exact congrArg Prod.fst (hf0 x)
  · have h0 : ‖(f x).1 * imQ (direction he u x)‖ = 0 := norm_eq_zero.2 (not_not.1 hx)
    rw [norm_mul_imQ_direction he hu] at h0
    exact norm_eq_zero.1 h0

include hu hf hf0 in
/-- Where the spinor is not zero a pair in the kernel of the equations with one-form closed nearby
is, near the point, the gauge direction of the multiple `⟪χ, m⟫ / ⟪m, m⟫`. -/
theorem gaugeDirection_of_frameCurl_eq_zero {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v)
    (hv0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v x, fun i => frameDeriv e i v x))) = 0) {x : M}
    (hx : (f x).1 * imQ (direction he u x) ≠ 0)
    (hcl : ∀ᶠ y in 𝓝 x, ∀ k, frameCurl he (fun i z => (v z).2 i) k y = 0) :
    let m : M → ℍ[ℝ] := fun y => (f y).1 * imQ (direction he u y)
    let c : M → ℝ := fun y => ⟪(v y).1, m y⟫ / ⟪m y, m y⟫
    ContMDiffAt I 𝓘(ℝ) ∞ c x ∧ (v x).1 = c x • m x ∧
      ∀ i, frameDeriv e i c x = (1 / 2 : ℝ) * (v x).2 i := by
  intro m c
  have hm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ m := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)
    (imQCLM.contMDiff.comp (contMDiff_direction he u hu.1 hu.2))
  have hχ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (v y).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  have hO : IsOpen {x | m x ≠ 0} := isOpen_ne_fun hm.continuous continuous_const
  have heq := fun y => dirac_and_frameCurl_of_linearizationSymbol_eq_zero he hv (hv0 y)
  have hcs : ContMDiffAt I 𝓘(ℝ) ∞ c x :=
    ((contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hχ hm) x).div₀
      ((contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hm hm) x)
      fun h0 => hx (inner_self_eq_zero.1 h0)
  have hloc : (fun y => (v y).1) =ᶠ[𝓝 x] fun y => c y • m y :=
    (hcl.and (hO.eventually_mem hx)).mono fun y hy =>
      eq_smul_of_quadraticPolar_eq_zero (direction he u y) _ _
        (fun l => ((heq y).2 l).symm.trans (hy.1 l)) hy.2
  refine ⟨hcs, hloc.self_of_nhds, ?_⟩
  have h := (heq x).1
  rw [show (v x).1 = c x • m x from hloc.self_of_nhds,
    show (fun i => frameDeriv e i (fun y => (v y).1) x) =
      fun i => frameDeriv e i (fun y => c y • m y) x from funext fun i =>
        congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x)) hloc.mfderiv_eq,
    dirac_smul_mul_direction he hu hf hf0 (hcs.mdifferentiableAt (by simp)), ← smul_mul_assoc] at h
  have h' : imQ (fun i => frameDeriv e i c x) = imQ ((1 / 2 : ℝ) • (v x).2) :=
    (mul_right_cancel₀ hx h).trans (map_smul imQCLM _ _).symm
  intro i
  fin_cases i
  · simpa [imQ] using congrArg QuaternionAlgebra.imI h'
  · simpa [imQ] using congrArg QuaternionAlgebra.imJ h'
  · simpa [imQ] using congrArg QuaternionAlgebra.imK h'

include hu hf hf0 in
/-- **A pair in the kernel of the equations with closed one-form is a gauge direction**, on a
connected manifold, compact or not, and with no condition on the periods. -/
theorem exists_gaugeDirectionField_eq_of_frameCurl_eq_zero [PreconnectedSpace M]
    (hE : finrank ℝ E = 3) {x₀ : M} (hx₀ : (f x₀).1 ≠ 0) {v : M → C₇}
    (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v)
    (hv0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v x, fun i => frameDeriv e i v x))) = 0)
    (hcl : ∀ k x, frameCurl he (fun i y => (v y).2 i) k x = 0) :
    ∃ k : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ k ∧ ∀ x, v x = gaugeDirectionField he u f k x := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  set m : M → ℍ[ℝ] := fun x => (f x).1 * imQ (direction he u x)
  have hm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ m := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)
    (imQCLM.contMDiff.comp hdir)
  set χ : M → ℍ[ℝ] := fun x => (v x).1
  have hχ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ χ :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  set β : M → Fin 3 → ℝ := fun x => (v x).2
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv
  -- the two equations
  have heq : ∀ x, dirac he u x (f x).2 (χ x) (fun i => frameDeriv e i χ x) =
        (1 / 2 : ℝ) • (imQ (β x) * m x) ∧
      ∀ l, (quadraticPolar (direction he u x) (f x).1 (χ x) (Pi.single l 1)).im = 0 := fun x =>
    (dirac_and_frameCurl_of_linearizationSymbol_eq_zero he hv (hv0 x)).imp_right
      fun h l => (h l).symm.trans (hcl l x)
  have hdense : Dense {x | m x ≠ 0} := dense_mul_direction_ne_zero he hu hf hf0 hE hx₀
  -- where it is not, the multiple
  set c : M → ℝ := fun x => ⟪χ x, m x⟫ / ⟪m x, m x⟫
  have hO : IsOpen {x | m x ≠ 0} := isOpen_ne_fun hm.continuous continuous_const
  have hG := fun x hx => gaugeDirection_of_frameCurl_eq_zero he hu hf hf0 hv hv0 (x := x) hx
    (Eventually.of_forall fun y k => hcl k y)
  have hcs : ∀ x, m x ≠ 0 → MDifferentiableAt I 𝓘(ℝ) c x := fun x hx =>
    (hG x hx).1.mdifferentiableAt (by simp)
  have hχc : ∀ x, m x ≠ 0 → χ x = c x • m x := fun x hx => (hG x hx).2.1
  have hdc : ∀ x, m x ≠ 0 → ∀ i, frameDeriv e i c x = (1 / 2 : ℝ) * β x i := fun x hx =>
    (hG x hx).2.2
  set k : M → ℝ := extendFrom {x | m x ≠ 0} c
  -- locally it is a smooth primitive
  have hloc : ∀ p, ∃ (U : Set M) (s : M → ℝ), IsOpen U ∧ p ∈ U ∧ ContMDiffOn I 𝓘(ℝ) ∞ s U ∧
      (∀ y ∈ U, ∀ l, frameDeriv e l s y = (1 / 2 : ℝ) * β y l) ∧
      (∀ y ∈ U, χ y = s y • m y) ∧ EqOn k s U := fun p => by
    obtain ⟨U, r, hU, hUc, hpU, hr, hrd⟩ := exists_isOpen_frameDeriv_eq he hβ hcl p
    obtain ⟨q, hqU, hq⟩ := hdense.inter_open_nonempty U hU ⟨p, hpU⟩
    set s : M → ℝ := fun y => (1 / 2 : ℝ) * r y + (c q - (1 / 2 : ℝ) * r q)
    have hs : ContMDiffOn I 𝓘(ℝ) ∞ s U :=
      ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp_contMDiffOn hr)).add
        contMDiffOn_const
    have hrm : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) r y := fun y hy =>
      (hr.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hsm : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) s y := fun y hy =>
      (hs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hsd : ∀ y ∈ U, ∀ l, frameDeriv e l s y = (1 / 2 : ℝ) * β y l := fun y hy l => by
      have h1 : frameDeriv e l (fun z => (1 / 2 : ℝ) * r z) y = (1 / 2 : ℝ) * frameDeriv e l r y :=
        frameDeriv_clm_apply e l ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (hrm y hy)
      show frameDeriv e l (fun z => (1 / 2 : ℝ) * r z + (c q - (1 / 2 : ℝ) * r q)) y = _
      rw [frameDeriv_fun_add (f := fun z => (1 / 2 : ℝ) * r z)
        (g := fun _ => c q - (1 / 2 : ℝ) * r q) e l
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).hasMFDerivAt.mdifferentiableAt.comp y
          (hrm y hy))
        mdifferentiableAt_const, frameDeriv_fun_const, add_zero]
      exact h1.trans (by rw [hrd y hy])
    set z : M → ℍ[ℝ] := fun y => χ y - s y • m y
    have hz : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ z U := hχ.contMDiffOn.sub (hs.smul hm.contMDiffOn)
    have hLz : ∀ y ∈ U, dirac he u y (f y).2 (z y) (fun i => frameDeriv e i z y) = 0 :=
      fun y hy => by
      set w : M → ℍ[ℝ] := fun y => s y • m y
      have hwd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w y :=
        ((hs.smul hm.contMDiffOn).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
      have hd : (fun i => frameDeriv e i z y) =
          (fun i => frameDeriv e i χ y) + (-1 : ℝ) • fun i => frameDeriv e i w y :=
        funext fun i => by
        have h := frameDeriv_fun_add
          (g := fun y => (-ContinuousLinearMap.id ℝ ℍ[ℝ]) (w y)) e i
          (hχ.mdifferentiableAt (x := y) (by simp))
          ((-ContinuousLinearMap.id ℝ ℍ[ℝ]).hasMFDerivAt.mdifferentiableAt.comp y hwd)
        rw [frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℍ[ℝ]) hwd] at h
        simpa [z, w, sub_eq_add_neg] using h
      rw [hd, show z y = χ y + (-1 : ℝ) • w y by simp [z, w, sub_eq_add_neg], dirac_add, dirac_smul,
        (heq y).1, dirac_smul_mul_direction he hu hf hf0 (hsm y hy),
        show (fun i => frameDeriv e i s y) = (1 / 2 : ℝ) • β y from funext (hsd y hy),
        show imQ ((1 / 2 : ℝ) • β y) = (1 / 2 : ℝ) • imQ (β y) from map_smul imQCLM _ _,
        smul_mul_assoc]
      simp [m]
    have hz0 : ∀ᶠ y in 𝓝 q, z y = 0 := by
      have hW : IsOpen (U ∩ {x | m x ≠ 0}) := hU.inter hO
      set d : M → ℝ := fun y => c y + (-ContinuousLinearMap.id ℝ ℝ) (s y)
      have hdd : ∀ᶠ y in 𝓝 q, MDifferentiableAt I 𝓘(ℝ) d y ∧ ∀ i, frameDeriv e i d y = 0 := by
        filter_upwards [hW.eventually_mem ⟨hqU, hq⟩] with y hy
        have hn := (-ContinuousLinearMap.id ℝ ℝ).hasMFDerivAt.mdifferentiableAt.comp y
          (hsm y hy.1)
        refine ⟨(hcs y hy.2).add hn, fun i => ?_⟩
        rw [frameDeriv_fun_add (g := fun y => (-ContinuousLinearMap.id ℝ ℝ) (s y)) e i
          (hcs y hy.2) hn, frameDeriv_clm_apply e i _ (hsm y hy.1), hsd y hy.1, hdc y hy.2]
        simp
      have hconst := eventually_eq_of_frameDeriv_eq_zero he (hdd.mono fun y hy => hy.1)
        (hdd.mono fun y hy => hy.2)
      filter_upwards [hconst, hO.eventually_mem hq] with y hy hmy
      have hcy : c y = s y := by
        simp [d, s] at hy
        simp only [s]
        linarith
      simp [z, hχc y hmy, hcy]
    have hzU : ∀ y ∈ U, χ y = s y • m y := fun y hy => sub_eq_zero.1
      (eqOn_zero_of_dirac_eq_zero hE he hu (continuous_snd.comp hf.continuous) hU hUc hz hLz hqU
        hz0 hy)
    refine ⟨U, s, hU, hpU, hs, hsd, hzU, fun y hy => extendFrom_eq (hdense y) ?_⟩
    refine ((hsm y hy).continuousAt.continuousWithinAt).tendsto.congr' ?_
    filter_upwards [inter_mem_nhdsWithin {x | m x ≠ 0} (hU.mem_nhds hy)] with z hz
    exact smul_left_injective ℝ hz.1 ((hzU z hz.2).symm.trans (hχc z hz.1))
  refine ⟨k, fun p => ?_, fun p => ?_⟩ <;> obtain ⟨U, s, hU, hpU, hs, hsd, hsχ, hks⟩ := hloc p
  · exact (hs.contMDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq
      (hks.eventuallyEq_of_mem (hU.mem_nhds hpU))
  · refine Prod.ext ((hsχ p hpU).trans (by simp [gaugeDirectionField, m, hks hpU]))
      (funext fun l => ?_)
    have hd : frameDeriv e l k p = frameDeriv e l s p :=
      congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L (e l p))
        (hks.eventuallyEq_of_mem (hU.mem_nhds hpU)).mfderiv_eq
    simp [gaugeDirectionField, hd, hsd p hpU, β]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]
  {τ : M → ℝ} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hτc : ∀ T, IsCompact {x | τ x ≤ T}) {B : ℝ}
  (hB : ∀ x i, |frameDeriv e i τ x| ≤ B)

include hu hf hf0 in
/-- The linearised equations on a smooth pair are orthogonal to the compactly supported gauge
directions at a monopole. -/
theorem integral_configurationPairing_gaugeDirection_of_hasCompactSupport {p : M → C₇}
    (hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφs : HasCompactSupport φ) :
    ∫ x, configurationPairing (tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (p x, fun i => frameDeriv e i p x))))
        (gaugeDirectionField he u f φ x) ∂frameVolume e = 0 := by
  have hG := contMDiff_gaugeDirectionField he hu hf hφ
  have hGs : HasCompactSupport fun y => pairToTriple (gaugeDirectionField he u f φ y) := by
    refine hφs.mono' fun y hy => ?_
    by_contra hn
    refine hy ?_
    simp only [gaugeDirectionField, image_eq_zero_of_notMem_tsupport hn,
      frameDeriv_eq_zero_of_notMem_tsupport e _ hn, zero_smul, pairToTriple_apply]
    exact Prod.ext rfl (Prod.ext (funext fun _ => mul_zero _) rfl)
  have h := integral_inner_linearizedValue_of_hasCompactSupport he hu hf
    (pairToTriple.contMDiff.comp hp) (pairToTriple.contMDiff.comp hG) hGs
  have hin : ∀ (a : V₈) (c : C₇), ⟪tripleEquiv a, tripleEquiv (pairToTriple c)⟫ =
      configurationPairing (tripleToPair a) c := fun a c => by
    rw [← inner_tripleEquiv_pairToTriple]
    simp [inner_tripleEquiv 0]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h.trans
    (integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)))
  · exact ((hin _ _).trans (congrArg (fun a => configurationPairing (tripleToPair a) _)
      (linearizedValue_pairToTriple he f hp x))).symm
  · refine (real_inner_comm _ _).trans ((hin _ _).trans ?_)
    rw [show linearizedValue he u f (⇑pairToTriple ∘ gaugeDirectionField he u f φ) x = _ from
      linearizedValue_pairToTriple he f hG x,
      tripleToPair_linearizationSymbol_gaugeDirectionField_of_monopole he hu hf (hf0 x) hφ]
    simp [configurationPairing]

include hu hf hf0 hτ hτc hB in
/-- A square integrable kernel element at a monopole has function zero. -/
theorem function_eq_zero_of_linearizedValue_eq_zero [PreconnectedSpace M] {x₀ : M}
    (hx₀ : (f x₀).1 ≠ 0) {v : M → V₈} (hv : ContMDiff I 𝓘(ℝ, V₈) ∞ v)
    (hv2 : MemLp v 2 (frameVolume e)) (hT : ∀ x, linearizedValue he u f v x = 0) :
    ∀ x, (v x).2.2 = 0 := by
  set p : M → C₇ := fun x => tripleToPair (v x)
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p := tripleToPair.contMDiff.comp hv
  set sl : V₈ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
  set g : M → ℝ := fun x => (v x).2.2
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := sl.contMDiff.comp hv
  have hvsplit : v = fun x => pairToTriple (p x) + ((0, 0, g x) : V₈) := funext fun x => by
    simp [p, g]
  have heq : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (p x, fun i => frameDeriv e i p x))) =
        -gaugeDirectionField he u f g x := fun x => by
    have hx := congrArg tripleToPair (hT x)
    rw [linearizedValue, hvsplit, linearizationSymbol_pair_add_function he x (f x)
      (hp.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)), map_add, map_zero] at hx
    exact eq_neg_of_add_eq_zero_left hx
  have hGg := gaugeDirectionField_eq_zero_of_orthogonal he hu hτ hτc hB hf hg (sl.comp_memLp' hv2)
    fun φ hφ hφs => by
      have h := integral_configurationPairing_gaugeDirection_of_hasCompactSupport he hu hf hf0 hp
        hφ hφs
      simp only [heq, ← inner_tripleEquiv_pairToTriple, map_neg, inner_neg_left, integral_neg,
        neg_eq_zero] at h ⊢
      exact h
  have hdg : ∀ i x, frameDeriv e i g x = 0 := fun i x => by
    simpa [gaugeDirectionField] using congrFun (congrArg Prod.snd (hGg x)) i
  have h1 : g x₀ • ((f x₀).1 * imQ (direction he u x₀)) = 0 := congrArg Prod.fst (hGg x₀)
  have hne : (f x₀).1 * imQ (direction he u x₀) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul_imQ_direction he hu]
    exact norm_ne_zero_iff.2 hx₀
  intro x
  show g x = 0
  rw [eq_of_frameDeriv_eq_zero he (hg.mdifferentiable (by simp)) hdg x x₀]
  exact (smul_eq_zero.1 h1).resolve_right hne

/-- A one-form orthogonal to the exact two-forms of forms with compact support in an open set is
closed there. -/
theorem frameCurl_eq_zero_of_orthogonal_exact_on_open {β : M → Fin 3 → ℝ}
    (hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β) {U : Set M} (hU : IsOpen U)
    (horth : ∀ c : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c → HasCompactSupport c →
      tsupport c ⊆ U →
      ∫ x, ∑ k, β x k * frameCurl he (fun i y => c y i) k x ∂frameVolume e = 0) :
    ∀ k, ∀ x ∈ U, frameCurl he (fun i y => β y i) k x = 0 := by
  intro k x hx
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨χ, hχU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hU.mem_nhds hx)
  set K : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => β y i) k x
  have hK : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ K := FrameHodge.contMDiff_frameCurl_pi he hβ
  have hcs : HasCompactSupport fun y => χ y • K y := χ.hasCompactSupport.smul_right
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => χ y • K y := χ.contMDiff.smul hK
  have h := (integral_sum_mul_frameCurl_of_hasCompactSupport he hβ hc hcs).symm.trans
    (horth _ hc hcs ((tsupport_smul_subset_left (fun y => χ y) K).trans hχU.2))
  have hS : Continuous fun y => χ y * ∑ l, K y l * K y l :=
    χ.contMDiff.continuous.mul (continuous_finsetSum _ fun l _ =>
      ((continuous_apply l).comp hK.continuous).mul ((continuous_apply l).comp hK.continuous))
  have hnn : ∀ y, 0 ≤ χ y * ∑ l, K y l * K y l := fun y =>
    mul_nonneg χ.nonneg (Finset.sum_nonneg fun l _ => mul_self_nonneg _)
  have h0 : ∫ y, χ y * ∑ l, K y l * K y l ∂frameVolume e = 0 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h
    simp [K, Finset.mul_sum, mul_assoc]
  have hz := congrFun ((hS.ae_eq_iff_eq (frameVolume e) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg hnn
      (hS.integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right)).1 h0)) x
  replace hz : χ x * ∑ l, K x l * K x l = 0 := hz
  rw [χ.eq_one, one_mul] at hz
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg _).1 hz k
    (Finset.mem_univ k))

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hu hτc in
/-- A multiple of the spinor of a square integrable gauge direction is square integrable. -/
theorem memLp_two_of_gaugeDirectionField {δ T : ℝ} (hδ : 0 < δ)
    (hend : ∀ x, T ≤ τ x → δ ≤ ‖(f x).1‖) {k : M → ℝ} (hk : ContMDiff I 𝓘(ℝ) ∞ k) {p : M → C₇}
    (hp2 : MemLp p 2 (frameVolume e)) (hpk : ∀ x, p x = gaugeDirectionField he u f k x) :
    MemLp k 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := (hτc T).exists_bound_of_continuousOn hk.continuous.continuousOn
  have hK : IsCompact {x | τ x ≤ T} := hτc T
  have h1 : MemLp ({x | τ x ≤ T}.indicator fun _ => max C 0) 2 (frameVolume e) :=
    memLp_indicator_const 2 hK.isClosed.measurableSet _ (Or.inr hK.measure_lt_top.ne)
  have h2 : MemLp (fun x => δ⁻¹ * ‖p x‖) 2 (frameVolume e) := hp2.norm.const_mul δ⁻¹
  refine (h1.add h2).mono hk.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Pi.add_apply]
  refine le_trans ?_ (le_abs_self _)
  by_cases hx : τ x ≤ T
  · rw [indicator_of_mem (show x ∈ {x | τ x ≤ T} from hx)]
    exact le_add_of_le_of_nonneg ((hC x hx).trans (le_max_left _ _)) (by positivity)
  · rw [indicator_of_notMem (show x ∉ {x | τ x ≤ T} from hx), zero_add, le_inv_mul_iff₀ hδ]
    calc δ * ‖k x‖ ≤ ‖k x‖ * ‖(f x).1‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hend x (not_le.1 hx).le) (norm_nonneg _)
      _ = ‖(p x).1‖ := by
          rw [hpk x]
          simp only [gaugeDirectionField, norm_smul, norm_mul_imQ_direction he hu]
      _ ≤ ‖p x‖ := norm_fst_le _

include hu hf hf0 hτ hτc hB in
/-- **The obstruction vanishes.**  A square integrable smooth kernel element of the linearised
operator at a monopole with spinor bounded away from zero on the end, orthogonal to the exact
perturbations with compact support, vanishes. -/
theorem eq_zero_of_linearizedValue_eq_zero_of_orthogonal_exact [PreconnectedSpace M]
    (hE : finrank ℝ E = 3) {x₀ : M} (hx₀ : (f x₀).1 ≠ 0) {δ T : ℝ} (hδ : 0 < δ)
    (hend : ∀ x, T ≤ τ x → δ ≤ ‖(f x).1‖) {v : M → V₈} (hv : ContMDiff I 𝓘(ℝ, V₈) ∞ v)
    (hv2 : MemLp v 2 (frameVolume e)) (hT : ∀ x, linearizedValue he u f v x = 0)
    (horth : ∀ c : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c → HasCompactSupport c →
      ∫ x, ∑ k, (v x).2.1 k * frameCurl he (fun i y => c y i) k x ∂frameVolume e = 0) :
    v = 0 := by
  set p : M → C₇ := fun x => tripleToPair (v x)
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p := tripleToPair.contMDiff.comp hv
  set sl : V₈ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))
  set g : M → ℝ := fun x => (v x).2.2
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := sl.contMDiff.comp hv
  have hvsplit : v = fun x => pairToTriple (p x) + ((0, 0, g x) : V₈) := funext fun x => by
    simp [p, g]
  have hg0 : ∀ x, g x = 0 :=
    function_eq_zero_of_linearizedValue_eq_zero he hu hf hf0 hτ hτc hB hx₀ hv hv2 hT
  have hvp : v = fun x => pairToTriple (p x) := by
    rw [hvsplit]
    funext x
    simp [hg0 x]
  have hTp : ∀ x, linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (p x, fun i => frameDeriv e i p x)) = 0 := fun x => by
    rw [← linearizedValue_pairToTriple he f hp x, ← hvp]
    exact hT x
  obtain ⟨k, hk, hpk⟩ := exists_gaugeDirectionField_eq_of_frameCurl_eq_zero he hu hf hf0 hE hx₀ hp
    (fun x => by rw [hTp x, map_zero]) fun k x => frameCurl_eq_zero_of_orthogonal_exact_on_open he
      ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hp) isOpen_univ
      (fun c hc hcs _ => horth c hc hcs) k x (mem_univ x)
  have hk2 := memLp_two_of_gaugeDirectionField he hu hτc hδ hend hk (tripleToPair.comp_memLp' hv2)
    hpk
  have hGk := gaugeDirectionField_eq_zero_of_orthogonal he hu hτ hτc hB hf hk hk2
    fun φ hφ hφs => by
      set L : ℝ →L[ℝ] V₈ := (ContinuousLinearMap.inr ℝ ℍ[ℝ] _).comp
        (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)
      have h := integral_inner_linearizedValue_of_hasCompactSupport he hu hf hv
        (L.contMDiff.comp hφ) (hφs.comp_left (map_zero L))
      simp only [hT, map_zero, inner_zero_left, integral_zero] at h
      rw [h]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [linearizedValue,
        show (fun i => frameDeriv e i (L ∘ φ) x) = fun i => L (frameDeriv e i φ x) from
          funext fun i => frameDeriv_clm_apply e i L (hφ.mdifferentiableAt (by simp))]
      rw [show linearizationSymbol he u x (f x).1 (f x).2
        ((L ∘ φ) x, fun i => L (frameDeriv e i φ x)) = _ from
          linearizationSymbol_function_jet he x (f x) (φ x) fun i => frameDeriv e i φ x,
        congrFun hvp x, inner_tripleEquiv 0, ← hpk x]
      simp [configurationPairing, gaugeDirectionField, spinorInner, dotProduct]
  funext x
  rw [hvp]
  show pairToTriple (p x) = 0
  rw [hpk x, hGk x, map_zero]

end SeibergWitten.Cylinder
