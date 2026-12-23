/-
The gradient of the functional of Chern, Simons and Dirac near a pair.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Setting
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable

/-!
# The gradient near a pair

The gradient of the functional of Chern, Simons and Dirac, with the infinitesimal action of the
gauge group, is a polynomial of degree two. Near a pair it is the gradient there, plus the extended
Hessian, plus a quadratic form in the variation.

## Main result

* `SeibergWitten.VortexLine.extendedSection_gradient_add`: the expansion.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ}

/-- The vector of a spinor as a quaternion. -/
theorem imQ_spinorVector (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    imQ (spinorVector n φ) = φ * imQ n * star φ := by
  ext <;> simp [spinorVector, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  all_goals ring

/-- The expansion of the gradient of the unperturbed functional. -/
theorem gradient_add (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w h : MonopoleFloer.Field Y} (hw : IsSmoothField w) (hh : IsSmoothField h) :
    gradient he u (fun _ => 0) (w + h) = gradient he u (fun _ => 0) w +
      fieldDerivative (gradient he u fun _ => 0) ![h] w +
        (fun y k => -spinorVector (direction he u y) (h.2 y) k,
          fun y => (1 / 2 : ℝ) • (imQ (h.1 y) * h.2 y * imQ (direction he u y))) := by
  have h1 (y : Y) := seibergWittenAt_add he u 0 y (doubledJet e w y) (doubledJet e h y)
  have hs : IsSmoothField (w + h) := ⟨hw.1.add hh.1, hw.2.add hh.2⟩
  have h2 (y : Y) : doubledJet e (w + h) y = doubledJet e w y + doubledJet e h y := by
    simpa using doubledJet_add_smul (e := e) hw hh 1 y
  have h3 (y : Y) := fieldDerivative_gradient_jet hn hw hh y
  simp only [← h2, seibergWittenAt_doubledJet he u hw, seibergWittenAt_doubledJet he u hs] at h1
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · refine funext fun k => ?_
    have h4 := congrFun (congrArg Prod.snd (h1 y)) k
    have h5 := congrFun (congrArg Prod.snd (h3 y)) k
    have h6 := two_mul_quadratic_im (direction he u y) ((2 : ℝ) • h.2 y) k
    rw [spinorVector_smul, ← quadraticPolar_diag] at h6
    simp only [Prod.snd_add, Prod.snd_neg, Prod.smul_snd, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, tripleToPair_apply, linearizationCross_apply, linearizationCrossFun,
      pairToTriple_apply] at h4 h5
    simp only [doubledJet] at h4 h5
    simp only [Prod.fst_add, Pi.add_apply]
    linarith
  · have h4 := congrArg Prod.fst (h1 y)
    have h5 := congrArg Prod.fst (h3 y)
    simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, tripleToPair_apply,
      linearizationCross_apply, linearizationCrossFun, pairToTriple_apply] at h4 h5
    simp only [Prod.snd_add, Pi.add_apply]
    simp only [doubledJet, zero_smul, sub_zero, clifford, spinorSMul_I, mul_smul_comm,
      smul_mul_assoc] at h4 h5
    linear_combination (norm := module) (-(1 / 2 : ℝ)) • h4 - (1 / 2 : ℝ) • h5

/-- **The gradient near a pair** with the infinitesimal action of the gauge group. -/
theorem extendedSection_gradient_add (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) (V : FrameFields he SpinorPair) (r : ℝ)
    (y : Y) : extendedSection (orbitAdjoint he u w (extendedSection.symm V).2,
        gradient he u (perturbation v b r) (w + (extendedSection.symm V).2) +
          orbitDirection he u (w + (extendedSection.symm V).2) (extendedSection.symm V).1) y =
      extendedSection (0, gradient he u (perturbation v b r) w) y +
        sliceOperator hn isSmoothMap_zero hw V y +
        WithLp.toLp 2 ((-(1 / 2) : ℝ) • ((V y).snd * imQ (direction he u y) * star (V y).snd),
          (V y).fst * (V y).snd * imQ (direction he u y)) := by
  set W := extendedSection.symm ⇑V with hW
  have hV : IsSmoothExtended W := isSmoothExtended_symm V.contMDiff
  have h1 : gradient he u (perturbation v b r) (w + W.2) + orbitDirection he u (w + W.2) W.1 =
      gradient he u (perturbation v b r) w +
        (fieldDerivative (gradient he u fun _ => 0) ![W.2] w + orbitDirection he u w W.1) +
        (fun y k => -spinorVector (direction he u y) (W.2.2 y) k,
          fun y => ((1 / 2 : ℝ) • imQ (W.2.1 y) - (W.1 y : ℍ[ℝ])) * W.2.2 y *
            imQ (direction he u y)) := by
    rw [gradient_eq_add, gradient_add hn hw hV.2, gradient_eq_add he u (perturbation v b r) w]
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · simp [perturbation, orbitDirection]
      ring
    · simp [perturbation, orbitDirection, spinorSMul_I, sub_mul, add_mul,
        Quaternion.coe_mul_eq_smul]
      module
  have h2 : (orbitAdjoint he u w W.2, gradient he u (perturbation v b r) (w + W.2) +
        orbitDirection he u (w + W.2) W.1) =
      ((0, gradient he u (perturbation v b r) w) : Extended Y) + pairHessian he u (fun _ => 0) w W +
        (0, (fun y k => -spinorVector (direction he u y) (W.2.2 y) k,
          fun y => ((1 / 2 : ℝ) • imQ (W.2.1 y) - (W.1 y : ℍ[ℝ])) * W.2.2 y *
            imQ (direction he u y))) := by
    rw [h1]
    refine Prod.ext ?_ rfl
    simp [pairHessian]
  have h3 : V y = extendedSection W y := by rw [hW, LinearEquiv.apply_symm_apply]
  rw [h2, map_add, map_add, Pi.add_apply, Pi.add_apply, coe_sliceOperator, h3]
  congr 1
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ rfl)
  change (1 / 2 : ℝ) • imQ (-spinorVector (direction he u y) (W.2.2 y)) - ((0 : ℝ) : ℍ[ℝ]) =
    (-(1 / 2) : ℝ) • (W.2.2 y * imQ (direction he u y) * star (W.2.2 y))
  rw [← imQ_spinorVector, ← neg_one_smul ℝ (spinorVector _ _), imQ_smul, Quaternion.coe_zero]
  module

end SeibergWitten.VortexLine
