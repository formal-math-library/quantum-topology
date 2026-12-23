import Canon.Lemmas.Analysis.UnitaryGroup.PhaseTranslation
import Canon.Lemmas.StateIntegral.OperatorPentagon
import Canon.QuantumTeichmuller.KashaevFlip
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Shears and flip groups

Algebraic relations between the shears and the unitary groups of the arguments of Kashaev's flip
operators, and the core property of the Schwartz functions.

## Main results

* `Kashaev.shear_mem_unitary`, `Kashaev.shear_pentagon`
* `Kashaev.flipGroup_weyl`: the groups of two adjacent flips form a Weyl pair.
* `Kashaev.closure_flipArgument`: the Schwartz functions are a core of the flip argument.
-/

open MeasureTheory Complex Schrodinger
open scoped Real SchwartzMap LinearPMap

noncomputable section

namespace Kashaev

variable {I : Type*} [Fintype I] [DecidableEq I] {i j k : I}

/-- The shear adds the coordinate `x_j` to the coordinate `x_i`. -/
theorem shearMap_apply (i j : I) (x : I → ℝ) : shearMap i j x = x + Pi.single i (x j) := by
  rw [shearMap, Matrix.toLin'_apply, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec, one_mul]
  rfl

/-- A shear acts by composition, almost everywhere. -/
theorem coeFn_shear (hij : i ≠ j) (f : L2 I) :
    (shear hij f : (I → ℝ) → ℂ) =ᵐ[volume] fun x => f (shearMap i j x) :=
  Lp.coeFn_compMeasurePreserving f _

/-- The shear as a measurable equivalence. -/
def shearEquiv (hij : i ≠ j) : (I → ℝ) ≃ᵐ (I → ℝ) where
  toFun := shearMap i j
  invFun x := (x - Pi.single i (x j) : I → ℝ)
  left_inv x := by
    ext l
    simp [shearMap_apply, hij.symm]
  right_inv x := by
    ext l
    simp [shearMap_apply, hij.symm]
  measurable_toFun := (shearMap i j).continuous_of_finiteDimensional.measurable
  measurable_invFun := by
    exact (continuous_id.sub ((continuous_single (A := fun _ : I => ℝ) i).comp
      (show Continuous fun x : I → ℝ => x j from continuous_apply j))).measurable

/-- Shears are unitary. -/
theorem shear_mem_unitary (hij : i ≠ j) : shear hij ∈ unitary (L2 I →L[ℂ] L2 I) := by
  have he : MeasurePreserving (shearEquiv hij) (volume : Measure (I → ℝ)) volume :=
    measurePreserving_shearMap hij
  set e := Lp.compMeasurableEquiv (shearEquiv hij) he
  have h : shear hij = ((Unitary.linearIsometryEquiv.symm e : unitary _) : L2 I →L[ℂ] L2 I) := rfl
  rw [h]
  exact SetLike.coe_mem _

/-- The pentagon relation of shears. -/
theorem shear_pentagon (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    shear hij * shear hik * shear hjk = shear hjk * shear hij := by
  ext f : 1
  refine Lp.ext ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have q := fun {a b : I} (h : a ≠ b) => (measurePreserving_shearMap h).quasiMeasurePreserving
  filter_upwards [coeFn_shear hij (shear hik (shear hjk f)),
    (q hij).ae_eq_comp (coeFn_shear hik (shear hjk f)),
    ((q hik).comp (q hij)).ae_eq_comp (coeFn_shear hjk f),
    coeFn_shear hjk (shear hij f), (q hjk).ae_eq_comp (coeFn_shear hij f)] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2 h3 h5
  rw [h1, h2, h3, h4, h5]
  congr 1
  ext l
  simp only [shearMap_apply, Pi.add_apply, Pi.single_eq_of_ne hik.symm, Pi.single_eq_same,
    add_zero]
  rcases eq_or_ne l i with rfl | hi
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij]
    ring
  · simp [Pi.single_eq_of_ne hi]

/-- The flip group, almost everywhere. -/
theorem coeFn_flipGroup (i j : I) (t : ℝ) (f : L2 I) :
    (flipGroup i j t f : (I → ℝ) → ℂ) =ᵐ[volume] fun x =>
      exp ((t * (x i - x j) + t ^ 2 * (if i = j then 0 else -(1 / (4 * π))) : ℝ) * Complex.I) *
        f (x + Pi.single j (t / (2 * π))) := by
  rw [flipGroup, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_phase
      ⟨fun x => t * (x i - x j) + t ^ 2 * (if i = j then 0 else -(1 / (4 * π))), by fun_prop⟩
    (translation (Pi.single j (t / (2 * π))) f),
    coeFn_translation (Pi.single j (t / (2 * π))) f] with x h1 h2
  rw [h1, h2]
  rfl

/-- Momentum and position in distinct coordinates commute. -/
theorem commute_momentumGroup_positionGroup (hij : i ≠ j) (s t : ℝ) :
    Commute (momentumGroup i s) (positionGroup j t) := by
  ext f : 1
  refine Lp.ext ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, momentumGroup,
    positionGroup]
  have q := (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single i (s / (2 * π)))).quasiMeasurePreserving
  filter_upwards [coeFn_translation (Pi.single i (s / (2 * π)))
      (phase ⟨fun x => t * x j, by fun_prop⟩ f),
    q.ae_eq_comp (coeFn_phase ⟨fun x => t * x j, by fun_prop⟩ f),
    coeFn_phase ⟨fun x => t * x j, by fun_prop⟩ (translation (Pi.single i (s / (2 * π))) f),
    coeFn_translation (Pi.single i (s / (2 * π))) f] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, h4]
  simp [Pi.single_eq_of_ne hij.symm]

/-- The groups of adjacent flips form a Weyl pair. -/
theorem flipGroup_weyl (hik : i ≠ k) (hjk : j ≠ k) (s t : ℝ) (f : L2 I) :
    flipGroup i j s (flipGroup j k t f) =
      exp (Complex.I * s * t / (2 * π)) • flipGroup j k t (flipGroup i j s f) := by
  refine Lp.ext ?_
  have q := fun (l : I) (a : ℝ) => (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single l (a / (2 * π)))).quasiMeasurePreserving
  filter_upwards [coeFn_flipGroup i j s (flipGroup j k t f),
    (q j s).ae_eq_comp (coeFn_flipGroup j k t f),
    Lp.coeFn_smul (exp (Complex.I * s * t / (2 * π))) (flipGroup j k t (flipGroup i j s f)),
    coeFn_flipGroup j k t (flipGroup i j s f),
    (q k t).ae_eq_comp (coeFn_flipGroup i j s f)] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2 h5
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← exp_add, ← exp_add, ← exp_add, add_right_comm x]
  congr 2
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hik,
    Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm, add_zero]
  push_cast
  ring

/-- A flip group commutes with the composite of the other two shears of a pentagon. -/
theorem shear_shear_flipGroup (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : ℝ) (f : L2 I) :
    (shear hik * shear hjk) (flipGroup i j t f) = flipGroup i j t ((shear hik * shear hjk) f) := by
  refine Lp.ext ?_
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have q := fun {a b : I} (h : a ≠ b) => (measurePreserving_shearMap h).quasiMeasurePreserving
  have qt := (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single j (t / (2 * π)))).quasiMeasurePreserving
  filter_upwards [coeFn_shear hik (shear hjk (flipGroup i j t f)),
    (q hik).ae_eq_comp (coeFn_shear hjk (flipGroup i j t f)),
    ((q hjk).comp (q hik)).ae_eq_comp (coeFn_flipGroup i j t f),
    coeFn_flipGroup i j t (shear hik (shear hjk f)),
    qt.ae_eq_comp (coeFn_shear hik (shear hjk f)),
    ((q hik).comp qt).ae_eq_comp (coeFn_shear hjk f)] with x h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply] at h2 h3 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  congr 1
  · congr 2
    simp [shearMap_apply, hij, hik.symm, hij.symm]
  · congr 1
    simp only [shearMap_apply, Pi.add_apply, Pi.single_eq_of_ne hik.symm,
      Pi.single_eq_of_ne hjk.symm, add_zero]
    abel

/-- The shear carries the group of the sum of two adjacent flips to the flip group of the outer
pair. -/
theorem shear_weylSum (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : ℝ) (f : L2 I) :
    shear hjk (StateIntegral.weylSum (flipGroup i j) (flipGroup j k) t f) =
      flipGroup i k t (shear hjk f) := by
  refine Lp.ext ?_
  simp only [StateIntegral.weylSum, smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  have q := (measurePreserving_shearMap hjk).quasiMeasurePreserving
  have qt := (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single k (t / (2 * π)))).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_smul (exp (Complex.I * t ^ 2 / (4 * π)))
      (shear hjk (flipGroup j k t (flipGroup i j t f))),
    coeFn_shear hjk (flipGroup j k t (flipGroup i j t f)),
    q.ae_eq_comp (coeFn_flipGroup j k t (flipGroup i j t f)),
    (qt.comp q).ae_eq_comp (coeFn_flipGroup i j t f),
    coeFn_flipGroup i k t (shear hjk f), qt.ae_eq_comp (coeFn_shear hjk f)] with x h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply] at h3 h4 h6
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4, h5, h6, ← mul_assoc, ← mul_assoc, ← exp_add,
    ← exp_add]
  congr 1
  · congr 1
    simp only [shearMap_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      if_neg hij, if_neg hik, if_neg hjk,
      Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm, add_zero]
    push_cast
    ring
  · congr 1
    ext l
    simp only [shearMap_apply, Pi.add_apply, Pi.single_eq_same]
    rcases eq_or_ne l j with rfl | hl
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hjk]
      ring
    · simp [Pi.single_eq_of_ne hl]

/-- A shear commutes with the flip group of the following pair. -/
theorem shear_flipGroup (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (t : ℝ) (f : L2 I) :
    shear hij (flipGroup j k t f) = flipGroup j k t (shear hij f) := by
  refine Lp.ext ?_
  have q := (measurePreserving_shearMap hij).quasiMeasurePreserving
  have qt := (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single k (t / (2 * π)))).quasiMeasurePreserving
  filter_upwards [coeFn_shear hij (flipGroup j k t f),
    q.ae_eq_comp (coeFn_flipGroup j k t f), coeFn_flipGroup j k t (shear hij f),
    qt.ae_eq_comp (coeFn_shear hij f)] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h4
  rw [h1, h2, h3, h4]
  congr 1
  · congr 2
    simp [shearMap_apply, hij.symm, hik.symm]
  · congr 1
    simp only [shearMap_apply, Pi.add_apply, Pi.single_eq_of_ne hjk, add_zero]
    abel

/-- **The Schwartz functions are a core** of the flip argument. -/
theorem closure_flipArgument (hij : i ≠ j) :
    (flipArgument i j).IsClosable ∧
      (flipArgument i j).closure = UnitaryGroup.generator (flipGroup i j) := by
  set φ : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) j with hφ
  set v : I → ℝ := Pi.single j (1 / (2 * π)) with hv
  have hc : φ v = 2 * -(1 / (4 * π)) := by
    rw [hφ, hv, sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_of_ne hij, Pi.single_eq_same]
    ring
  have hA : ∀ f x, Complex.I * flipArgumentSchwartz i j f x =
      Complex.I * φ x * f x + fderiv ℝ f x v := fun f x => by
    have hg : Function.HasTemperateGrowth fun x : I → ℝ => ((x i - x j : ℝ) : ℂ) := by
      convert (Complex.ofRealCLM.comp φ).hasTemperateGrowth using 2 with x
      simp [hφ]
    have hv' : v = (1 / (2 * π)) • Pi.single j (1 : ℝ) := by
      rw [hv, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [flipArgumentSchwartz, LinearMap.coe_mk, AddHom.coe_mk, add_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      hv', map_smul, Complex.real_smul, hφ, sub_apply, ContinuousLinearMap.proj_apply]
    push_cast
    field_simp
  have hG : flipGroup i j = fun t : ℝ =>
      phase ⟨fun x => t * φ x + t ^ 2 * (-(1 / (4 * π))), by fun_prop⟩ * translation (t • v) := by
    funext t
    simp only [flipGroup, if_neg hij, hv, ← Pi.single_smul, smul_eq_mul, mul_one_div]
    rfl
  rw [hG]
  exact closure_eq_generator_phase_translation hc (flipArgumentSchwartz i j) hA rfl

/-- The pentagon relation of the flips. -/
theorem flip_pentagon {b : ℝ} (hb : 0 < b) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    flip b hij * flip b hik * flip b hjk = flip b hjk * flip b hij := by
  have hphi : faddeevPhiLine b = StateIntegral.phiReal hb := by
    ext x
    simp [faddeevPhiLine, hb.ne', StateIntegral.phiReal_apply]
  have hU := unitaryGroup_flipGroup hij
  have hV := unitaryGroup_flipGroup hjk
  have hS := unitaryGroup_flipGroup hik
  have hweyl := flipGroup_weyl hik hjk
  have hW := StateIntegral.weylSum_unitaryGroup hU hV hweyl
  simp only [flip, UnitaryGroup.functionalCalculus_eq_calculus]
  set ψ := star (faddeevPhiLine b) with hψ
  have hdilog : hV.calculus ψ * hU.calculus ψ =
      hU.calculus ψ * hW.calculus ψ * hV.calculus ψ := by
    have h := congrArg star (StateIntegral.operator_pentagon hb hU hV hweyl)
    simp only [star_mul, ← map_star, ← hphi] at h
    rw [hψ, h, mul_assoc]
  have hA : (shear hik * shear hjk) * hU.calculus ψ =
      hU.calculus ψ * (shear hik * shear hjk) :=
    ContinuousLinearMap.ext fun f =>
      hU.intertwine_calculus hU _ (shear_shear_flipGroup hij hik hjk) ψ f
  have hB : shear hjk * hW.calculus ψ = hS.calculus ψ * shear hjk :=
    ContinuousLinearMap.ext fun f =>
      hW.intertwine_calculus hS _ (shear_weylSum hij hik hjk) ψ f
  have hC : shear hij * hV.calculus ψ = hV.calculus ψ * shear hij :=
    ContinuousLinearMap.ext fun f =>
      hV.intertwine_calculus hV _ (shear_flipGroup hij hik hjk) ψ f
  show shear hij * hU.calculus ψ * (shear hik * hS.calculus ψ) * (shear hjk * hV.calculus ψ) =
    shear hjk * hV.calculus ψ * (shear hij * hU.calculus ψ)
  calc _ = shear hij * (hU.calculus ψ * (shear hik * shear hjk)) *
        (hW.calculus ψ * hV.calculus ψ) := by
        simp only [mul_assoc]
        rw [← mul_assoc (hS.calculus ψ), ← hB]
        simp only [mul_assoc]
    _ = shear hij * shear hik * shear hjk * (hU.calculus ψ * hW.calculus ψ * hV.calculus ψ) := by
        rw [← hA]
        simp only [mul_assoc]
    _ = shear hjk * shear hij * (hV.calculus ψ * hU.calculus ψ) := by
        rw [shear_pentagon hij hik hjk, hdilog]
    _ = _ := by
        simp only [mul_assoc]
        rw [← mul_assoc (shear hij) (hV.calculus ψ), hC, mul_assoc]

end Kashaev
