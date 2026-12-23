/-
Solutions of the perturbed Seiberg-Witten equations near approximate solutions.
-/
import Canon.Lemmas.Manifold.FrameHodge.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.SeibergWitten.VortexLine.GradientAdd
import Canon.Lemmas.SeibergWitten.VortexLine.QuadraticEquation
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Solutions near approximate solutions

On a closed three-manifold let the perturbation of the Seiberg-Witten equations be a field without
divergence. Near a pair at which the extended Hessian has an inverse and the gradient is small there
is a solution. How small the gradient has to be depends on the pair and on the bound of the inverse
only by a power.

## Main results

* `SeibergWitten.VortexLine.exists_gradient_add_eq_zero`: the solution.
* `SeibergWitten.VortexLine.exists_jetNorm_gradient_le`: the jet norms of the gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open FarTopology.InstantonClosed

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

/-- The quadratic part of the equations, as a bilinear map of the values. -/
def quadraticTerm (q : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  (LinearMap.mk₂ ℝ (fun V W : SpinorPair => WithLp.toLp 2
    ((-(1 / 2) : ℝ) • (V.snd * q * star W.snd), V.fst * W.snd * q))
    (fun V V' W => by
      simp only [WithLp.add_snd, WithLp.add_fst, add_mul, smul_add, ← WithLp.toLp_add,
        Prod.mk_add_mk])
    (fun c V W => by
      simp only [WithLp.smul_snd, WithLp.smul_fst, smul_mul_assoc, smul_comm c, ← WithLp.toLp_smul,
        Prod.smul_mk])
    (fun V W W' => by
      simp only [WithLp.add_snd, mul_add, add_mul, star_add, smul_add, ← WithLp.toLp_add,
        Prod.mk_add_mk])
    (fun c V W => by
      simp only [WithLp.smul_snd, Quaternion.star_smul, mul_smul_comm, smul_mul_assoc, smul_comm c,
        ← WithLp.toLp_smul, Prod.smul_mk])).toContinuousBilinearMap

/-- The value of the quadratic part. -/
theorem quadraticTerm_apply (q : ℍ[ℝ]) (V W : SpinorPair) : quadraticTerm q V W = WithLp.toLp 2
    ((-(1 / 2) : ℝ) • (V.snd * q * star W.snd), V.fst * W.snd * q) := rfl

/-- The quadratic part is smooth. -/
theorem contMDiff_quadraticTerm (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair) ∞
      fun y => quadraticTerm (imQ (direction he u y)) := by
  refine contMDiff_clm_of_apply fun V => contMDiff_clm_of_apply fun W => ?_
  let A : ℍ[ℝ] →L[ℝ] SpinorPair := LinearMap.toContinuousLinearMap
    { toFun := fun q => quadraticTerm q V W
      map_add' := fun q q' => by
        simp only [quadraticTerm_apply, mul_add, add_mul, smul_add, ← WithLp.toLp_add,
          Prod.mk_add_mk]
      map_smul' := fun c q => by
        simp only [quadraticTerm_apply, mul_smul_comm, smul_mul_assoc, smul_comm c,
          ← WithLp.toLp_smul, Prod.smul_mk, RingHom.id_apply] }
  exact A.contMDiff.comp (imQCLM.contMDiff.comp hn)

/-- The perturbed gradient is smooth. -/
theorem isSmoothField_gradient_perturbation
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (r : ℝ)
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) :
    IsSmoothField (gradient he u (perturbation v b r) w) := by
  have h := isSmoothField_gradient he hn hw
  rw [gradient_eq_add]
  exact ⟨h.1.add (contMDiff_pi_space.2 fun k => (contMDiff_const.mul
    (contMDiff_pi_space.1 hv k)).sub (contMDiff_pi_space.1 hb k)), h.2.add contMDiff_const⟩

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

section Bounds

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

include hu hu0

omit [T2Space Y] in
/-- The term of order zero of the extended Hessian grows linearly in the pair. -/
theorem exists_jetNorm_sliceTerm_le (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w, IsSmoothField w →
    jetNorm e j (sliceTerm u w he) ≤ C * (1 + jetNorm e j (extendedSection (0, w))) := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  set A : SpinorPair →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) := (ContinuousLinearMap.fst ℝ _ _).prod
    (ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _) ∘L valueTriple with hA
  set P : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →L[ℝ]
      SpinorPair →L[ℝ] SpinorPair :=
    tripleValue.postcomp SpinorPair ∘L valueTriple.precomp (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) with hP
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair) ∞
      fun y => P ∘L linearizationCross (direction he u y) ∘L A :=
    contMDiff_const.clm_comp
      ((contMDiff_linearizationCross_direction he ⟨hu, hu0⟩).clm_comp contMDiff_const)
  obtain ⟨C, hC, h⟩ := exists_jetNorm_clm_le he j hZ
  refine ⟨jetNorm e j (sliceTerm u 0 he) + C, add_nonneg (jetNorm_nonneg _ _) hC, fun w hw => ?_⟩
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (extendedSection (0, w)) :=
    contMDiff_extendedSection ⟨contMDiff_const, hw⟩
  have h1 : sliceTerm u w he = sliceTerm u 0 he +
      fun y => (P ∘L linearizationCross (direction he u y) ∘L A) (extendedSection (0, w) y) := by
    funext y
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 (x : MonopoleFloer.Field Y) : sliceTerm u x he y v = tripleValue
      (linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y) (valueTriple v, 0)) := rfl
    have h3 : A (extendedSection (0, w) y) = ((2 : ℝ) • w.2 y, w.1 y) := by
      refine Prod.ext rfl (funext fun k => ?_)
      simp [hA, valueTriple_apply, extendedSection_apply]
      fin_cases k <;> simp [imQ_imI, imQ_imJ, imQ_imK]
    rw [h2, linearizationSymbol_eq_add_cross, map_add, Pi.add_apply, _root_.add_apply, h2]
    refine congrArg₂ _ ?_ ?_
    · simp
    · simp [hP, h3]
  rw [h1]
  refine (jetNorm_add_le he j (contMDiff_sliceTerm hu hu0 h0) (hZ.clm_apply hV)).trans ?_
  have h2 := h _ hV
  nlinarith [jetNorm_nonneg (e := e) j (sliceTerm u 0 he),
    jetNorm_nonneg (e := e) j (extendedSection (0, w))]

omit [T2Space Y] hu hu0 in
variable (he) in
include he in
/-- The jet norms of the variation of a section. -/
theorem exists_jetNorm_variation_le (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Y → SpinorPair,
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      jetNorm e j (extendedSection (0, (extendedSection.symm V).2)) ≤ C * jetNorm e j V := by
  obtain ⟨A, hA⟩ := exists_jetNorm_extendedSection_le he j
  obtain ⟨B, hB⟩ := exists_fieldNorm_symm_le he j
  refine ⟨|A| * |B|, by positivity, fun V hV => (hA _ (isSmoothExtended_symm hV).2).trans ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ((hB V hV).trans
      (mul_le_mul_of_nonneg_right (le_abs_self B) (jetNorm_nonneg _ _))) (abs_nonneg A))

/-- The unperturbed extended Hessian is onto if it is injective. -/
theorem surjective_sliceOperator {w : MonopoleFloer.Field Y} (hw : IsSmoothField w)
    (h : ∀ V : FrameFields he SpinorPair, sliceOperator hn isSmoothMap_zero hw V = 0 → V = 0) :
    Function.Surjective (sliceOperator (he := he) hn isSmoothMap_zero hw) := fun V => by
  have hσ := isCliffordSystem_sliceSymbol
  have hs := solvableOperator_of_diracType hσ.skew hσ.clifford (contMDiff_sliceTerm hu hu0 hw)
    (coe_sliceOperator_zero hn hw) (isSymmetric_sliceOperator hn isSmoothMap_zero hw
      (isGradientOf_chernSimonsDirac he u hu hu0))
  obtain ⟨W, hW, -⟩ := hs.exists_apply_sub_eq 0 (f := V) fun z hz => by
    rw [h z (by simpa using hz), inner_zero_right]
  exact ⟨W, by simpa using hW⟩

/-- The perturbed gradient is orthogonal to gauge orbits. -/
theorem fieldInner_gradient_perturbation (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv0 : ∀ y, FrameHodge.codifferential he (fun k x => v x k) y = 0)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) (r : ℝ)
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    fieldInner e (gradient he u (perturbation v b r) w) (orbitDirection he u w f) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hp : IsSmoothField (perturbation v b r w) :=
    ⟨contMDiff_pi_space.2 fun k => (contMDiff_const.mul (contMDiff_pi_space.1 hv k)).sub
      (contMDiff_pi_space.1 hb k), contMDiff_const⟩
  have hc (y y' : MonopoleFloer.Field Y) : fieldInner e y y' = fieldInner e y' y := by
    simp only [fieldInner, real_inner_comm, mul_comm]
  rw [gradient_eq_add, fieldInner_add_left he (isSmoothField_gradient he hn hw) hp
    (isSmoothField_orbitDirection hf hn hw), fieldInner_gradient_zero_orbitDirection hf hu hu0 hw,
    zero_add, hc, fieldInner_orbitDirection hn hw hp hf]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  have h : orbitAdjoint he u w (perturbation v b r w) y = -(1 / 2) *
      (r * FrameHodge.codifferential he (fun k x => v x k) y -
        FrameHodge.codifferential he (fun k x => b x k) y) := by
    have hd (i : Fin 3) : frameDeriv e i (fun y => r * v y i - b y i) y =
        r * frameDeriv e i (fun y => v y i) y - frameDeriv e i (fun y => b y i) y :=
      congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e i y))
        ((((contMDiff_pi_space.1 hv i).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul r).sub
          ((contMDiff_pi_space.1 hb i).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    simp only [orbitAdjoint, perturbation, hd, FrameHodge.codifferential, Fin.sum_univ_three,
      Pi.zero_apply, inner_zero_right]
    ring
  simp [h, hv0, hb0]

/-- **Solutions near approximate solutions** at which the extended Hessian has an inverse. How small
the gradient has to be depends on the pair and the inverse only by a power. -/
theorem exists_gradient_add_eq_zero [PreconnectedSpace Y]
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv0 : ∀ y, FrameHodge.codifferential he (fun k x => v x k) y = 0)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ (K r : ℝ) (w : MonopoleFloer.Field Y) (hw : IsSmoothField w),
      1 ≤ K → jetNorm e 6 (extendedSection (0, w)) ≤ K →
      (∀ V : FrameFields he SpinorPair, ‖V‖ ≤ K * ‖sliceOperator hn isSmoothMap_zero hw V‖) →
      C * K ^ m * jetNorm e 3 (extendedSection (0, gradient he u (perturbation v b r) w)) ≤ 1 →
      ∃ h, IsSmoothField h ∧ jetNorm e 3 (extendedSection (0, h)) ≤
        C * K ^ m * jetNorm e 3 (extendedSection (0, gradient he u (perturbation v b r) w)) ∧
        gradient he u (perturbation v b r) (w + h) = 0 := by
  obtain ⟨A, hA, h₁⟩ := exists_jetNorm_sliceTerm_le (he := he) hu hu0 6
  obtain ⟨B, m, hB, h₂⟩ := exists_add_eq_zero (he := he) isCliffordSystem_sliceSymbol
    (contMDiff_quadraticTerm hn)
  obtain ⟨D, hD, h₃⟩ := exists_jetNorm_variation_le he 3
  refine ⟨(D + 1) * B * (2 * A + 1) ^ m, m, by positivity, fun K r w hw hK hwK hL hf => ?_⟩
  set f := jetNorm e 3 (extendedSection (0, gradient he u (perturbation v b r) w)) with hf'
  have hf0 : 0 ≤ f := jetNorm_nonneg _ _
  have hg := isSmoothField_gradient_perturbation hn hv hb r hw
  have hBf : B * ((2 * A + 1) * K) ^ m * f ≤ (D + 1) * B * (2 * A + 1) ^ m * K ^ m * f := by
    rw [mul_pow]
    have : 0 ≤ D * (B * ((2 * A + 1) ^ m * K ^ m) * f) := by positivity
    linarith
  obtain ⟨V, hV, hV'⟩ := h₂ ((2 * A + 1) * K) (sliceTerm u w he)
    (sliceOperator hn isSmoothMap_zero hw)
    (.mk he _ (contMDiff_extendedSection (w := (0, gradient he u (perturbation v b r) w))
      ⟨contMDiff_const, hg⟩)) (by nlinarith) (contMDiff_sliceTerm hu hu0 hw)
    ((h₁ w hw).trans (by nlinarith)) (coe_sliceOperator_zero hn hw)
    (surjective_sliceOperator hu hu0 hn hw fun V h => by simpa [h] using hL V)
    (fun V => (hL V).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)))
    (hBf.trans hf)
  set h := (extendedSection.symm V).2
  set ξ := (extendedSection.symm V).1
  have hVs := isSmoothExtended_symm V.contMDiff
  have hwh : IsSmoothField (w + h) := ⟨hw.1.add hVs.2.1, hw.2.add hVs.2.2⟩
  have h₄ : gradient he u (perturbation v b r) (w + h) + orbitDirection he u (w + h) ξ = 0 := by
    have h₅ : extendedSection (orbitAdjoint he u w h, gradient he u (perturbation v b r) (w + h) +
        orbitDirection he u (w + h) ξ) = 0 := funext fun y => by
      rw [extendedSection_gradient_add hn hw V r y, ← quadraticTerm_apply, add_assoc, add_comm]
      exact hV' y
    exact congrArg Prod.snd ((map_eq_zero_iff _ extendedSection.injective).1 h₅)
  have hS := isSmoothField_orbitDirection hVs.1 hn hwh
  have h₅ := fieldInner_add_left he (isSmoothField_gradient_perturbation hn hv hb r hwh) hS hS
  rw [h₄, fieldInner_gradient_perturbation hu hu0 hv hv0 hb hb0 r hwh hVs.1, zero_add] at h₅
  have h₆ := eq_zero_of_fieldInner_self he hS (h₅.symm.trans (by simp [fieldInner]))
  refine ⟨h, hVs.2, (h₃ V V.contMDiff).trans ?_, by rwa [h₆, add_zero] at h₄⟩
  refine (mul_le_mul_of_nonneg_left hV hD).trans ?_
  rw [FrameFields.coe_mk, mul_pow]
  have : 0 ≤ B * ((2 * A + 1) ^ m * K ^ m) * f := by positivity
  linarith

/-- The jet norms of the gradient are bounded by those of the pair. -/
theorem exists_jetNorm_gradient_le [ConnectedSpace Y]
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {k : ℕ}
    (hk : 2 ≤ k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (w : MonopoleFloer.Field Y), IsSmoothField w →
      jetNorm e k (extendedSection (0, gradient he u (perturbation v b r) w)) ≤
        C * (1 + |r| + jetNorm e (k + 1) (extendedSection (0, w)) ^ 2) := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨A, hA, h₁⟩ := exists_jetNorm_variation_le he k
  obtain ⟨B, hB, h₂⟩ := exists_jetNorm_firstOrder_le he k (Z := fun i _ => sliceSymbol i)
    (fun _ => contMDiff_const) (contMDiff_sliceTerm (he := he) hu hu0 h0)
  obtain ⟨D, hD, h₃⟩ := exists_jetNorm_smoothBilin_le he (contMDiff_quadraticTerm hn) hk
  have hs₀ := contMDiff_extendedSection (w := (0, gradient he u (perturbation v b 0) 0))
    ⟨contMDiff_const, isSmoothField_gradient_perturbation hn hv hb 0 h0⟩
  have hs₁ := contMDiff_extendedSection (w := (0, (v, 0))) ⟨contMDiff_const, hv, contMDiff_const⟩
  set F := jetNorm e k (extendedSection (0, gradient he u (perturbation v b 0) 0))
  set G := jetNorm e k (extendedSection (0, (v, 0)))
  have hF : 0 ≤ F := jetNorm_nonneg _ _
  have hG : 0 ≤ G := jetNorm_nonneg _ _
  refine ⟨A * (F + G + B + D), by positivity, fun r w hw => ?_⟩
  have hV := contMDiff_extendedSection (w := (0, w)) ⟨contMDiff_const, hw⟩
  have h₄ : extendedSection (orbitAdjoint he u 0 w, gradient he u (perturbation v b r) w) =
      extendedSection (0, gradient he u (perturbation v b 0) 0) + r • extendedSection (0, (v, 0)) +
        systemApply sliceSymbol (sliceTerm u 0 he) e (extendedSection (0, w)) +
          fun y => quadraticTerm (imQ (direction he u y)) (extendedSection (0, w) y)
            (extendedSection (0, w) y) := by
    funext y
    have h₅ := extendedSection_gradient_add (v := v) (b := b) hn h0 (.mk he _ hV) r y
    rw [coe_sliceOperator_zero hn h0, FrameFields.coe_mk, LinearEquiv.symm_apply_apply, zero_add,
      orbitDirection_zero, add_zero] at h₅
    have h₆ : gradient he u (perturbation v b r) 0 =
        gradient he u (perturbation v b 0) 0 + r • (v, 0) := by
      rw [gradient_eq_add, gradient_eq_add he u (perturbation v b 0), add_assoc]
      refine congrArg _ (Prod.ext (funext fun y => funext fun k => ?_) ?_)
      · simp [perturbation]
        ring
      · simp [perturbation]
    have h₇ : extendedSection (0, gradient he u (perturbation v b r) 0) =
        extendedSection (0, gradient he u (perturbation v b 0) 0) +
          r • extendedSection (0, (v, 0)) := by
      rw [← map_smul, ← map_add, h₆]
      simp
    rw [h₅, h₇]
    rfl
  have hs₂ := contMDiff_systemApply he (σ := sliceSymbol) (contMDiff_sliceTerm (he := he) hu hu0 h0)
    hV
  have hs₃ := ((contMDiff_quadraticTerm hn).clm_apply hV).clm_apply hV
  have hs₁' : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (r • extendedSection (0, (v, 0))) :=
    (r • ContinuousLinearMap.id ℝ SpinorPair).contMDiff.comp hs₁
  have h₅ := h₁ _ (((hs₀.add hs₁').add hs₂).add hs₃)
  rw [← h₄, LinearEquiv.symm_apply_apply] at h₅
  refine h₅.trans ?_
  rw [h₄, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA
  have h₆ := jetNorm_add_le he k ((hs₀.add hs₁').add hs₂) hs₃
  have h₇ := jetNorm_add_le he k (hs₀.add hs₁') hs₂
  have h₈ := jetNorm_add_le he k hs₀ hs₁'
  have h₉ := jetNorm_const_smul r k hs₁ he
  set X := jetNorm e (k + 1) (extendedSection (0, w))
  have hX : jetNorm e k (extendedSection (0, w)) ≤ X := jetNorm_mono k.le_succ _
  have hX' : 0 ≤ jetNorm e k (extendedSection (0, w)) := jetNorm_nonneg _ _
  have h₁₀ := (h₃ _ hV _ hV).trans (mul_le_mul_of_nonneg_left (mul_le_mul hX hX hX'
    (hX'.trans hX)) hD)
  have h₁₁ : jetNorm e k (systemApply sliceSymbol (sliceTerm u 0 he) e (extendedSection (0, w))) ≤
      B * X := h₂ _ hV
  have hr := abs_nonneg r
  have hX₁ : X ≤ 1 + X ^ 2 := by nlinarith [sq_nonneg (X - 1)]
  have e₁ : F ≤ F * (1 + |r| + X ^ 2) := le_mul_of_one_le_right hF (by nlinarith)
  have e₂ : |r| * G ≤ G * (1 + |r| + X ^ 2) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hG
  have e₃ : B * X ≤ B * (1 + |r| + X ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hB
  have e₄ : D * (X * X) ≤ D * (1 + |r| + X ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hD
  linarith

end Bounds

end SeibergWitten.VortexLine
