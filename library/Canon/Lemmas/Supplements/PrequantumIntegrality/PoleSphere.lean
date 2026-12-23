/-
The area of a sphere under the curvature form of a circle bundle whose connection is not defined at
two poles.
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.Pole
import Canon.Lemmas.Supplements.PrequantumIntegrality.StripLift

/-!
# Areas of spheres with poles

The curvature form of a circle bundle with connection has an integral area on every sphere, also
when the connection is not defined at the two poles of the sphere, as long as the bundle is a
topological one there and parallel transport into the poles has limits.

## Main result

* `Supplements.PrequantumIntegrality.exists_int_of_poles`
-/

open Set Topology Filter Module QuantumRep.SUn FurtherTheory.Faithful Disproofs
open FurtherNotions.PrequantumIntegrality
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.PrequantumIntegrality

variable {E F P M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P] {π : P → M}
  {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
  (hd : finrank ℝ F = finrank ℝ E + 1)
include h hd

/-- A lift of closed curves with a connection form that does not depend on the time rotates by the
same element along all of them. -/
theorem exists_rotation {f : ℝ × ℝ → M} (hp : ∀ s t, f (s, t + 1) = f (s, t)) {g : ℝ → ℝ}
    {T : ℝ × ℝ → P} (hT : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t,
      IsFormLiftAt π θ f (fun y => g y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) T (s, t)) :
    ∃ k : Circle, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, T (s, t + 1) = k • T (s, t) := by
  have h0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨k, hk⟩ := (h.proj_eq_iff_smul (T (1 / 2, 0)) (T (1 / 2, 0 + 1))).1 (by
    rw [(hT _ h0 _).proj_eq, (hT _ h0 _).proj_eq, hp])
  have h1 : ∀ y ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), IsFormLiftAt π θ f
      (fun y => g y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (fun y => T (y.1, y.2 + 1)) y :=
    fun y hy => by
    have h2 := isFormLiftAt_comp (l := fun y : ℝ × ℝ => (y.1, y.2 + 1)) (y := y) (hT _ hy.1 _)
      (by fun_prop)
    refine ⟨h2.contMDiffAt, h2.proj_eq.trans (hp _ _), h2.form_eq.trans ?_⟩
    have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).add_const (1 : ℝ))
    rw [h3.fderiv]
    rfl
  refine ⟨k, fun s hs t => ?_⟩
  exact IsFormLiftAt.eq_of_isPreconnected h hd (isPreconnected_Ioo.prod isPreconnected_univ)
    (isOpen_Ioo.prod isOpen_univ) h1 (fun y hy => (hT _ hy.1 y.2).smul h k) (x := (1 / 2, 0))
    (y := (s, t)) ⟨h0, mem_univ _⟩ ⟨hs, mem_univ _⟩ hk.symm

/-- **The area of a sphere with poles is an integer.**  Let the closed curves `f (s, ·)`,
`0 < s < 1`, form a sphere without its poles, and let the curvature form of a circle bundle with
connection be `dH ∧ dt` on them.  If a spiral and a meridian into each pole have horizontal lifts
that converge in a space with a free action of the circle, then the area `H 1 - H 0` is an
integer. -/
theorem exists_int_of_poles [T2Space P] (hπ : Function.Surjective π)
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f)
    (hp : ∀ s t, f (s, t + 1) = f (s, t)) {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ s ≤ 0, H s = H 0) (hH1 : ∀ s, 1 ≤ s → H s = H 1)
    (hfH : ∀ y v w, pullTwoForm Ω f y v w =
      deriv (fun x => H (toUnit x)) y.1 * (v.1 * w.2 - v.2 * w.1)) {X : Type*} [TopologicalSpace X]
    [T2Space X] [MulAction Circle X] [ContinuousSMul Circle X]
    (hX : ∀ (c : Circle) (p : X), c • p = p → c = 1) {ι : P → X}
    (hι : ∀ (c : Circle) p, ι (c • p) = c • ι p)
    (h0 : HasConvergentLift π θ ι fun s => f (toUnit.symm s, s⁻¹))
    (h0' : HasConvergentLift π θ ι fun s => f (toUnit.symm s, 0))
    (h1 : HasConvergentLift π θ ι fun s => f (toUnit.symm (1 - s), s⁻¹))
    (h1' : HasConvergentLift π θ ι fun s => f (toUnit.symm (1 - s), 0)) :
    ∃ m : ℤ, H 1 - H 0 = m := by
  obtain ⟨T, hT⟩ := exists_isFormLiftAt_strip h hd hπ hΩ hf hH hfH (H 0)
  obtain ⟨k, hk⟩ := exists_rotation h hd (f := fun y => f (toUnit.symm y.1, y.2))
    (fun s t => hp _ t) (g := fun s => -(2 * Real.pi) * (H s - H 0)) hT
  obtain rfl := eq_one_of_pole h hd hX hι (f := fun y => f (toUnit.symm y.1, y.2))
    (g := fun s => -(2 * Real.pi) * (H s - H 0)) (contDiff_const.mul (hH.sub contDiff_const))
    (fun s hs => by rw [hH0 s hs, sub_self, mul_zero]) hT hk h0 h0'
  -- the lift at the other pole
  have hs' : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 → 1 - s ∈ Ioo (0 : ℝ) 1 := fun hs =>
    ⟨sub_pos.2 hs.2, sub_lt_self 1 hs.1⟩
  set c := 2 * Real.pi * (H 1 - H 0) with hc
  have key := eq_one_of_pole h hd hX hι (f := fun y => f (toUnit.symm (1 - y.1), y.2))
    (g := fun s => -(2 * Real.pi) * (H (1 - s) - H 1)) (k := Circle.exp c)
    (contDiff_const.mul ((hH.comp (contDiff_const.sub contDiff_id)).sub contDiff_const))
    (fun s hs => by rw [hH1 _ (le_sub_self_iff 1 |>.2 hs), sub_self, mul_zero])
    (T := fun y => Circle.exp (c * y.2) • T (1 - y.1, y.2)) (fun s hs t => ?_) (fun s hs t => ?_)
    h1 h1'
  · rw [← Circle.exp_zero, Circle.exp_eq_exp] at key
    obtain ⟨m, hm⟩ := key
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
    linear_combination hm
  · have h2 := isFormLiftAt_exp_smul h (a := fun y : ℝ × ℝ => c * y.2)
      (isFormLiftAt_comp (l := fun y : ℝ × ℝ => (1 - y.1, y.2)) (y := (s, t)) (hT _ (hs' hs) _)
        (by fun_prop)) (by fun_prop)
    refine ⟨h2.contMDiffAt, h2.proj_eq, h2.form_eq.trans ?_⟩
    have h3 : HasFDerivAt (fun y : ℝ × ℝ => (1 - y.1, y.2))
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).const_sub 1).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
    have h4 : HasFDerivAt (fun y : ℝ × ℝ => c * y.2) (c • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      (hasFDerivAt_snd (𝕜 := ℝ)).const_mul c
    rw [h3.fderiv, h4.fderiv]
    ext <;> simp [hc]
    ring
  · show Circle.exp (c * (t + 1)) • T (1 - s, t + 1) = _
    rw [hk _ (hs' hs), one_smul, mul_add, mul_one, add_comm, Circle.exp_add, mul_smul]

end Supplements.PrequantumIntegrality
