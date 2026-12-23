/-
Primitives of closed one-forms pulled back to convex sets.
-/
import Canon.Lemmas.Manifold.Propagator.Retraction
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExtendAcross
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Closed one-forms pulled back to convex sets

A closed one-form pulled back to a convex open set by a smooth map has a primitive there.  If the
map is invariant under a translation, the increment of the primitive under the translation does
not depend on the point, so loops which lift to paths with this displacement have the same period.

## Main definitions and results

* `Manifold.loopIntegral γ ν`: the integral of a one-form along a closed curve of period `2π`.
* `Manifold.loopIntegral_eq_sub`: where the form has a primitive along the curve.
* `Manifold.exists_primitive_of_convex`: the primitive.
* `Manifold.primitive_add_sub_eq`: its increment under a translation.
* `Manifold.loopIntegral_eq_of_convex`: the periods.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The integral of a one-form over one period of a closed curve of period `2π`. -/
def loopIntegral (γ : ℝ → M) (ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..2 * Real.pi, ν (γ s) ![mfderiv 𝓘(ℝ) I γ s (1 : ℝ)]

/-- The integral is the increment of a primitive of the pull-back to a space through which the
curve factors. -/
theorem loopIntegral_eq_sub {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P}
    (hO : IsOpen O) {F : P → M} {h : P → ℝ} (hh : ContDiffOn ℝ 1 h O)
    {ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hd : ∀ p ∈ O, ∀ v : P, fderiv ℝ h p v = ν (F p) ![mfderiv 𝓘(ℝ, P) I F p v])
    (hF : ∀ p ∈ O, MDifferentiableAt 𝓘(ℝ, P) I F p) {a : ℝ → P} (ha : ContDiff ℝ 1 a)
    (haO : ∀ s, a s ∈ O) :
    loopIntegral (fun s => F (a s)) ν = h (a (2 * Real.pi)) - h (a 0) := by
  have hderiv : ∀ s, HasDerivAt (h ∘ a) (fderiv ℝ h (a s) (deriv a s)) s := fun s =>
    (((hh.differentiableOn one_ne_zero).differentiableAt
      (hO.mem_nhds (haO s))).hasFDerivAt).comp_hasDerivAt s
      (ha.differentiable one_ne_zero s).hasDerivAt
  have hc : Continuous fun s => fderiv ℝ h (a s) (deriv a s) :=
    ((hh.continuousOn_fderiv_of_isOpen hO le_rfl).comp_continuous ha.continuous haO).clm_apply
      (ha.continuous_deriv le_rfl)
  refine (intervalIntegral.integral_congr fun s _ => ?_).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hc.intervalIntegrable _ _))
  have hm : mfderiv 𝓘(ℝ) I (fun s => F (a s)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, P) I F (a s) (deriv a s) := by
    have hd' : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, P) a s :=
      (ha.differentiable one_ne_zero s).mdifferentiableAt
    rw [show (fun s => F (a s)) = F ∘ a from rfl, mfderiv_comp s (hF _ (haO s)) hd']
    show mfderiv 𝓘(ℝ, P) I F (a s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, P) a s (1 : ℝ)) = _
    rw [mfderiv_eq_fderiv]
    exact congrArg (mfderiv 𝓘(ℝ, P) I F (a s)) (fderiv_apply_one_eq_deriv (f := a))
  exact ((hd _ (haO s) _).trans (by rw [hm]; rfl)).symm

variable [IsManifold I ∞ M] {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {D : Set P} {U : Set M} {F : P → M}
  {ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A closed one-form pulled back to a convex open set has a primitive there.** -/
theorem exists_primitive_of_convex (hD : IsOpen D) (hDc : Convex ℝ D) {c : P} (hc : c ∈ D)
    (hF : ∀ p ∈ D, ContMDiffAt 𝓘(ℝ, P) I ∞ F p) (hFU : MapsTo F D U)
    (hν : IsSmoothFormOn I U ν) (hd : ∀ x ∈ U, extDeriv I ν x = 0) :
    ∃ h : P → ℝ, ContDiffOn ℝ ∞ h D ∧
      ∀ p ∈ D, ∀ v : P, fderiv ℝ h p v = ν (F p) ![mfderiv 𝓘(ℝ, P) I F p v] := by
  obtain ⟨ζ, hζ, hζd⟩ : ∃ ζ, IsSmoothFormOn 𝓘(ℝ, P) D ζ ∧ ∀ p ∈ D,
      extDeriv 𝓘(ℝ, P) ζ p = pullback 𝓘(ℝ, P) I F ν p := by
    let G : P × ℝ → P := fun p => c + Real.smoothTransition p.2 • (p.1 - c)
    refine exists_extDeriv_eq_of_const hD (G := G) (fun x hx t => ⟨?_, ?_⟩)
      (fun x _ => by simp [G]) (a := c) (fun x _ => by simp [G])
      (hν.pullback hD hF hFU) fun p hp => ?_
    · exact hDc.add_smul_sub_mem hc hx
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    · have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          (fun p : P × ℝ => Real.smoothTransition p.2) (x, t) :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt.comp _
          contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ)) 𝓘(ℝ, P) ∞
          (fun p : P × ℝ => p.1 - c) (x, t) := contMDiffAt_fst.sub contMDiffAt_const
      exact contMDiffAt_const.add (ContMDiffAt.smul h1 h2)
    · rw [hν.extDeriv_pullback hD hF hFU hp]
      ext v
      rw [pullback_apply, hd _ (hFU hp)]
      rfl
  refine ⟨fun p => ζ p ![], fun p hp =>
    (contMDiffAt_iff_contDiffAt.1 (hζ.contMDiffAt_apply hD hp)).contDiffWithinAt, fun p hp v => ?_⟩
  have h1 := extDeriv_constOfIsEmpty_apply (I := 𝓘(ℝ, P)) (fun p => ζ p ![]) p
    ((hζ.contMDiffAt_apply hD hp).mdifferentiableAt (by simp)) v
  rw [← eq_constOfIsEmpty_apply ζ, hζd p hp, mfderiv_eq_fderiv] at h1
  refine h1.symm.trans ?_
  rw [pullback_apply]
  congr 1
  funext j
  fin_cases j
  rfl

omit [IsManifold I ∞ M] [FiniteDimensional ℝ P] in
/-- **The increment of the primitive under a translation fixing the map is constant.** -/
theorem primitive_add_sub_eq (hD : IsOpen D) (hDc : Convex ℝ D)
    (hF : ∀ p ∈ D, ContMDiffAt 𝓘(ℝ, P) I ∞ F p) {h : P → ℝ} (hh : ContDiffOn ℝ ∞ h D)
    (hhd : ∀ p ∈ D, ∀ v : P, fderiv ℝ h p v = ν (F p) ![mfderiv 𝓘(ℝ, P) I F p v])
    {v : P} (hDv : ∀ p ∈ D, p + v ∈ D) (hFv : ∀ p ∈ D, F (p + v) = F p) {p q : P} (hp : p ∈ D)
    (hq : q ∈ D) : h (p + v) - h p = h (q + v) - h q := by
  have hhs : ∀ x ∈ D, DifferentiableAt ℝ h x := fun x hx =>
    (hh.differentiableOn (by simp)).differentiableAt (hD.mem_nhds hx)
  have hdiff : ∀ x ∈ D, HasFDerivAt (fun x => h (x + v) - h x) (0 : P →L[ℝ] ℝ) x := by
    intro x hx
    have h1 : HasFDerivAt (fun x => h (x + v)) (fderiv ℝ h (x + v)) x := by
      have := (hhs _ (hDv x hx)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const v)
      simpa [Function.comp_def] using this
    refine (h1.sub (hhs x hx).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w => ?_
    show fderiv ℝ h (x + v) w - fderiv ℝ h x w = 0
    rw [sub_eq_zero, hhd _ (hDv x hx), hhd x hx]
    have hcomp : mfderiv 𝓘(ℝ, P) I F x w = mfderiv 𝓘(ℝ, P) I F (x + v) w := by
      have hev : F =ᶠ[𝓝 x] F ∘ fun y => y + v :=
        eventually_of_mem (hD.mem_nhds hx) fun y hy => (hFv y hy).symm
      have hdv : HasFDerivAt (fun y : P => y + v) (ContinuousLinearMap.id ℝ P) x :=
        (hasFDerivAt_id x).add_const v
      have hFm : MDifferentiableAt 𝓘(ℝ, P) I F ((fun y => y + v) x) :=
        (hF _ (hDv x hx)).mdifferentiableAt (by simp)
      rw [hev.mfderiv_eq, mfderiv_comp x hFm hdv.hasMFDerivAt.mdifferentiableAt,
        hdv.hasMFDerivAt.mfderiv]
      rfl
    rw [hcomp, hFv x hx]
  exact hDc.is_const_of_fderivWithin_eq_zero
    (fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [fderivWithin_of_isOpen hD hx, (hdiff x hx).fderiv]) hp hq

/-- **Loops which lift to paths in a convex open set with the same displacement, under which the
map is invariant, have the same periods.** -/
theorem loopIntegral_eq_of_convex (hD : IsOpen D) (hDc : Convex ℝ D)
    (hF : ∀ p ∈ D, ContMDiffAt 𝓘(ℝ, P) I ∞ F p) (hFU : MapsTo F D U)
    (hν : IsSmoothFormOn I U ν) (hd : ∀ x ∈ U, extDeriv I ν x = 0) {v : P}
    (hDv : ∀ p ∈ D, p + v ∈ D) (hFv : ∀ p ∈ D, F (p + v) = F p) {a b : ℝ → P}
    (ha : ContDiff ℝ 1 a) (haD : ∀ s, a s ∈ D) (hav : a (2 * Real.pi) = a 0 + v)
    (hb : ContDiff ℝ 1 b) (hbD : ∀ s, b s ∈ D) (hbv : b (2 * Real.pi) = b 0 + v) :
    loopIntegral (fun s => F (a s)) ν = loopIntegral (fun s => F (b s)) ν := by
  obtain ⟨h, hh, hhd⟩ := exists_primitive_of_convex hD hDc (haD 0) hF hFU hν hd
  have hh1 : ContDiffOn ℝ 1 h D := hh.of_le (by simp)
  have hFm : ∀ p ∈ D, MDifferentiableAt 𝓘(ℝ, P) I F p := fun p hp =>
    (hF p hp).mdifferentiableAt (by simp)
  rw [loopIntegral_eq_sub hD hh1 hhd hFm ha haD, loopIntegral_eq_sub hD hh1 hhd hFm hb hbD, hav,
    hbv, primitive_add_sub_eq hD hDc hF hh hhd hDv hFv (haD 0) (hbD 0)]

end Manifold

end
