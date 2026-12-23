/-
Lifts of maps from a strip to a circle bundle with connection that have a given connection form.
-/
import Canon.Lemmas.FurtherNotions.PrequantumIntegrality.Sphere
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lifts over a strip

The lifts of `FurtherNotions.PrequantumIntegrality.exists_isFormLiftAt` over the balls of a vector space
fit together, so there are such lifts over the whole space, and over the strip `0 < s < 1` of the
plane, which is diffeomorphic to the plane.

## Main definition

* `Supplements.PrequantumIntegrality.toUnit`: the diffeomorphism of the line with an interval.

## Main results

* `Supplements.PrequantumIntegrality.exists_isFormLiftAt_univ`: lifts over a vector space.
* `Supplements.PrequantumIntegrality.exists_isFormLiftAt_strip`: lifts over the strip.
-/

open Set Topology Filter Metric Module QuantumRep.SUn FurtherTheory.Faithful Disproofs
open FurtherNotions.PrequantumIntegrality
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.PrequantumIntegrality

/-- A diffeomorphism of the line with the interval between `0` and `1`. -/
def toUnit : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall (1 / 2) (1 / 2)

/-- The interval as a ball. -/
theorem ball_half : ball (1 / 2 : ℝ) (1 / 2) = Ioo 0 1 := by
  rw [Real.ball_eq_Ioo]
  norm_num

/-- The diffeomorphism is smooth. -/
theorem contDiff_toUnit : ContDiff ℝ ∞ toUnit := OpenPartialHomeomorph.contDiff_univBall

/-- The values of the diffeomorphism. -/
theorem toUnit_mem (x : ℝ) : toUnit x ∈ Ioo (0 : ℝ) 1 := by
  rw [← ball_half, ← OpenPartialHomeomorph.univBall_target (1 / 2 : ℝ) one_half_pos]
  exact toUnit.map_source (by simp [toUnit])

/-- The inverse of the diffeomorphism is smooth. -/
theorem contDiffAt_toUnit_symm {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ toUnit.symm s :=
  OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
    (isOpen_ball.mem_nhds (ball_half ▸ hs))

/-- The inverse of the diffeomorphism. -/
theorem toUnit_symm_apply {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : toUnit (toUnit.symm s) = s :=
  toUnit.right_inv (OpenPartialHomeomorph.ball_subset_univBall_target _ _ (ball_half ▸ hs))

section Comp

variable {E F P M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {π : P → M}
  {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {f : V → M} {β : V → V →L[ℝ] ℝ} {τ : V → P}

/-- The composition of a lift with a smooth map. -/
theorem isFormLiftAt_comp {l : W → V} {y : W} (hτ : IsFormLiftAt π θ f β τ (l y))
    (hl : ContDiffAt ℝ ∞ l y) :
    IsFormLiftAt π θ (f ∘ l) (fun y => (β (l y)).comp (fderiv ℝ l y)) (τ ∘ l) y :=
  ⟨hτ.contMDiffAt.comp y hl.contMDiffAt, hτ.proj_eq,
    (pullForm_comp (hτ.contMDiffAt.mdifferentiableAt (by simp))
      (hl.differentiableAt (by simp))).trans (by rw [hτ.form_eq])⟩

variable [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle P]

/-- The rotation of a lift by a smooth angle. -/
theorem isFormLiftAt_exp_smul
    (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ) {a : V → ℝ}
    {y : V} (hτ : IsFormLiftAt π θ f β τ y) (ha : ContDiffAt ℝ ∞ a y) :
    IsFormLiftAt π θ f (fun y => fderiv ℝ a y + β y) (fun y => Circle.exp (a y) • τ y) y := by
  refine ⟨h.contMDiff_rotation.contMDiffAt.comp y (ha.contMDiffAt.prodMk hτ.contMDiffAt),
    (h.proj_smul _ _).trans hτ.proj_eq, ContinuousLinearMap.ext fun v => ?_⟩
  refine (h.form_smul (ha.contMDiffAt.mdifferentiableAt (by simp))
    (hτ.contMDiffAt.mdifferentiableAt (by simp)) v).trans ?_
  rw [mfderiv_eq_fderiv]
  exact congrArg (fderiv ℝ a y v + ·) (DFunLike.congr_fun hτ.form_eq v)

end Comp

variable {E F P M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P] [T2Space P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
  (hd : finrank ℝ F = finrank ℝ E + 1) (hπ : Function.Surjective π)
  {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
  (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
    Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
include h hd hπ hΩ

/-- **Lifts with a given connection form** exist over a vector space. -/
theorem exists_isFormLiftAt_univ {f : V → M} {β : V → V →L[ℝ] ℝ}
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f) (hβ : ContDiff ℝ ∞ β)
    (hβΩ : ∀ y v w, fderiv ℝ β y v w - fderiv ℝ β y w v =
      -(2 * Real.pi) * pullTwoForm Ω f y v w) : ∃ T : V → P, ∀ y, IsFormLiftAt π θ f β T y := by
  -- lifts over the balls with one value at the centre
  obtain ⟨p, hp⟩ := hπ (f 0)
  have h1 : ∀ n : ℕ, ∃ τ : V → P, τ 0 = p ∧
      ∀ y ∈ ball (0 : V) (n + 1), IsFormLiftAt π θ f β τ y := fun n => by
    obtain ⟨τ, hτ⟩ := exists_isFormLiftAt h hd hπ hΩ hf hβ hβΩ (R := n + 1) (by positivity)
    obtain ⟨k, hk⟩ := (h.proj_eq_iff_smul (τ 0) p).1
      ((hτ 0 (mem_ball_self (by positivity))).proj_eq.trans hp.symm)
    exact ⟨fun y => k • τ y, hk, fun y hy => (hτ y hy).smul h k⟩
  choose τ hτ0 hτ using h1
  have h2 : ∀ {m n : ℕ}, m ≤ n → ∀ y ∈ ball (0 : V) (m + 1), τ m y = τ n y := fun {m n} hmn y hy =>
    IsFormLiftAt.eq_of_isPreconnected h hd (convex_ball (0 : V) _).isPreconnected isOpen_ball (hτ m)
      (fun y hy => hτ n y (ball_subset_ball (by gcongr) hy)) (mem_ball_self (by positivity)) hy
      ((hτ0 m).trans (hτ0 n).symm)
  have h3 : ∀ y : V, y ∈ ball (0 : V) (⌈‖y‖⌉₊ + 1) := fun y =>
    mem_ball_zero_iff.2 ((Nat.le_ceil _).trans_lt (lt_add_one _))
  refine ⟨fun y => τ ⌈‖y‖⌉₊ y, fun y => ?_⟩
  have h4 : (fun y => τ ⌈‖y‖⌉₊ y) =ᶠ[𝓝 y] τ ⌈‖y‖⌉₊ := by
    filter_upwards [isOpen_ball.mem_nhds (h3 y)] with z hz
    rcases le_total ⌈‖z‖⌉₊ ⌈‖y‖⌉₊ with h5 | h5
    · exact h2 h5 z (h3 z)
    · exact (h2 h5 z hz).symm
  have h5 := hτ _ y (h3 y)
  exact ⟨h5.contMDiffAt.congr_of_eventuallyEq h4, h5.proj_eq, (pullForm_congr h4).trans h5.form_eq⟩

/-- **Lifts over a strip.**  If the curvature form of a circle bundle with connection is `dH ∧ dt`
on the family of curves `f (s, ·)`, `0 < s < 1`, this has a lift with the connection form
`-2π(H(s) - c) dt`. -/
theorem exists_isFormLiftAt_strip {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ f)
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hfH : ∀ y v w, pullTwoForm Ω f y v w =
      deriv (fun x => H (toUnit x)) y.1 * (v.1 * w.2 - v.2 * w.1)) (c : ℝ) :
    ∃ T : ℝ × ℝ → P, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t, IsFormLiftAt π θ (fun y => f (toUnit.symm y.1, y.2))
      (fun y => (-(2 * Real.pi) * (H y.1 - c)) • ContinuousLinearMap.snd ℝ ℝ ℝ) T (s, t) := by
  let g : ℝ → ℝ := fun x => -(2 * Real.pi) * (H (toUnit x) - c)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul ((hH.comp contDiff_toUnit).sub contDiff_const)
  have hgd : ∀ y v : ℝ × ℝ, fderiv ℝ (fun y : ℝ × ℝ => g y.1) y v =
      -(2 * Real.pi) * (deriv (fun x => H (toUnit x)) y.1 * v.1) := fun y v => by
    have h1 := (((hH.comp contDiff_toUnit).differentiable (by simp) y.1).hasDerivAt.sub_const
      c).const_mul (-(2 * Real.pi)) |>.comp_hasFDerivAt y
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    rw [show fderiv ℝ (fun y : ℝ × ℝ => g y.1) y = _ from h1.fderiv]
    simp [mul_assoc, Function.comp_def]
  have hβ : ∀ y v w, fderiv ℝ (fun y : ℝ × ℝ => g y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) y v w =
      fderiv ℝ (fun y : ℝ × ℝ => g y.1) y v * w.2 := fun y v w => by
    have h1 := (((hg.comp contDiff_fst).differentiable (by simp) y).hasFDerivAt.smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv
    exact DFunLike.congr_fun (DFunLike.congr_fun h1 v) w
  obtain ⟨T, hT⟩ := exists_isFormLiftAt_univ h hd hπ hΩ (f := f)
    (β := fun y => g y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) hf
    ((hg.comp contDiff_fst).smul contDiff_const) fun y v w => by
      rw [hβ, hβ, hgd, hgd, hfH]
      ring
  refine ⟨fun y => T (toUnit.symm y.1, y.2), fun s hs t => ?_⟩
  have h1 := isFormLiftAt_comp (l := fun y : ℝ × ℝ => (toUnit.symm y.1, y.2)) (y := (s, t)) (hT _)
    (((contDiffAt_toUnit_symm hs).comp (s, t) contDiffAt_fst).prodMk contDiffAt_snd)
  refine ⟨h1.contMDiffAt, h1.proj_eq, h1.form_eq.trans ?_⟩
  have h2 := (((contDiffAt_toUnit_symm hs).differentiableAt (by simp)).hasFDerivAt.comp (s, t)
    (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t)))
  rw [show fderiv ℝ (fun y : ℝ × ℝ => (toUnit.symm y.1, y.2)) (s, t) = _ from h2.fderiv,
    show g _ = -(2 * Real.pi) * (H s - c) from
      congrArg (fun s => -(2 * Real.pi) * (H s - c)) (toUnit_symm_apply hs)]
  rfl

end Supplements.PrequantumIntegrality
