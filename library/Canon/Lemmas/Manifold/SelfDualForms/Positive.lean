/-
Closed self-dual two-forms count the positive part of the intersection form.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.SelfDualForms.Wedge
import Canon.Manifold.DeRham
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Closed self-dual forms and the positive index

On a closed oriented Riemannian four-manifold a one-form `a` with `d⁺a = 0` has `da = 0`, as
`∫ da ∧ da = 0`.

## Main definition

* `Manifold.closedSelfDualForms g o`: the smooth closed self-dual two-forms.

## Main results

* `Manifold.extDeriv_eq_zero_of_selfDualPart`: `d⁺a = 0` implies `da = 0`.
-/

open Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem alternatize_two (L : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 2 → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v = L (v 0) ![v 1] - L (v 1) ![v 0] := by
  have hs : ContinuousAlternatingMap.alternatizeUncurryFin L v =
      ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • L (v i) (i.removeNth v) := by
    apply ContinuousAlternatingMap.alternatizeUncurryFin_apply
  have h0 : ∀ f : E [⋀^Fin 1]→L[ℝ] ℝ, f ((0 : Fin 2).removeNth v) = f ![v 1] := fun f =>
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  have h1 : ∀ f : E [⋀^Fin 1]→L[ℝ] ℝ, f ((1 : Fin 2).removeNth v) = f ![v 0] := fun f =>
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  rw [hs, Fin.sum_univ_two]
  change (-1 : ℤ) ^ 0 • L (v 0) ((0 : Fin 2).removeNth v) +
    (-1 : ℤ) ^ 1 • L (v 1) ((1 : Fin 2).removeNth v) = _
  rw [h0, h1]
  simp only [zsmul_eq_mul]
  push_cast
  ring

private theorem alternatize_three (L : E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      L (v 0) ![v 1, v 2] - L (v 1) ![v 0, v 2] + L (v 2) ![v 0, v 1] := by
  have hs : ContinuousAlternatingMap.alternatizeUncurryFin L v =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • L (v i) (i.removeNth v) := by
    apply ContinuousAlternatingMap.alternatizeUncurryFin_apply
  have h0 : ∀ f : E [⋀^Fin 2]→L[ℝ] ℝ, f ((0 : Fin 3).removeNth v) = f ![v 1, v 2] := fun f =>
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  have h1 : ∀ f : E [⋀^Fin 2]→L[ℝ] ℝ, f ((1 : Fin 3).removeNth v) = f ![v 0, v 2] := fun f =>
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  have h2 : ∀ f : E [⋀^Fin 2]→L[ℝ] ℝ, f ((2 : Fin 3).removeNth v) = f ![v 0, v 1] := fun f =>
    congrArg f (funext fun i => by fin_cases i <;> rfl)
  rw [hs, Fin.sum_univ_three]
  change (-1 : ℤ) ^ 0 • L (v 0) ((0 : Fin 3).removeNth v) +
    (-1 : ℤ) ^ 1 • L (v 1) ((1 : Fin 3).removeNth v) +
    (-1 : ℤ) ^ 2 • L (v 2) ((2 : Fin 3).removeNth v) = _
  rw [h0, h1, h2]
  simp only [zsmul_eq_mul]
  push_cast
  ring

private theorem alternatize_four (L : E →L[ℝ] E [⋀^Fin 3]→L[ℝ] ℝ) (v : Fin 4 → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin L v =
      L (v 0) ![v 1, v 2, v 3] - L (v 1) ![v 0, v 2, v 3] + L (v 2) ![v 0, v 1, v 3] -
        L (v 3) ![v 0, v 1, v 2] := by
  have hs : ContinuousAlternatingMap.alternatizeUncurryFin L v =
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • L (v i) (i.removeNth v) := by
    apply ContinuousAlternatingMap.alternatizeUncurryFin_apply
  have h0 : ∀ f : E [⋀^Fin 3]→L[ℝ] ℝ, f ((0 : Fin 4).removeNth v) = f ![v 1, v 2, v 3] :=
    fun f => congrArg f (funext fun i => by fin_cases i <;> rfl)
  have h1 : ∀ f : E [⋀^Fin 3]→L[ℝ] ℝ, f ((1 : Fin 4).removeNth v) = f ![v 0, v 2, v 3] :=
    fun f => congrArg f (funext fun i => by fin_cases i <;> rfl)
  have h2 : ∀ f : E [⋀^Fin 3]→L[ℝ] ℝ, f ((2 : Fin 4).removeNth v) = f ![v 0, v 1, v 3] :=
    fun f => congrArg f (funext fun i => by fin_cases i <;> rfl)
  have h3 : ∀ f : E [⋀^Fin 3]→L[ℝ] ℝ, f ((3 : Fin 4).removeNth v) = f ![v 0, v 1, v 2] :=
    fun f => congrArg f (funext fun i => by fin_cases i <;> rfl)
  rw [hs, Fin.sum_univ_four]
  change (-1 : ℤ) ^ 0 • L (v 0) ((0 : Fin 4).removeNth v) +
    (-1 : ℤ) ^ 1 • L (v 1) ((1 : Fin 4).removeNth v) +
    (-1 : ℤ) ^ 2 • L (v 2) ((2 : Fin 4).removeNth v) +
    (-1 : ℤ) ^ 3 • L (v 3) ((3 : Fin 4).removeNth v) = _
  rw [h0, h1, h2, h3]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- The wedge product of a one-form and a two-form. -/
private def wedgeOneTwo (a : E [⋀^Fin 1]→L[ℝ] ℝ) (b : E [⋀^Fin 2]→L[ℝ] ℝ) :
    E [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((a.toContinuousMultilinearMap.toContinuousLinearMap 0 0 : E →L[ℝ] ℝ).smulRight b)

private theorem wedgeOneTwo_apply (a : E [⋀^Fin 1]→L[ℝ] ℝ) (b : E [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 3 → E) : wedgeOneTwo a b v =
      a ![v 0] * b ![v 1, v 2] - a ![v 1] * b ![v 0, v 2] + a ![v 2] * b ![v 0, v 1] := by
  have u : ∀ x : E, Function.update (0 : Fin 1 → E) 0 x = ![x] := fun x =>
    funext fun i => by fin_cases i; first | rfl | simp
  refine (alternatize_three _ v).trans ?_
  change a (Function.update (0 : Fin 1 → E) 0 (v 0)) * b ![v 1, v 2] -
    a (Function.update (0 : Fin 1 → E) 0 (v 1)) * b ![v 0, v 2] +
    a (Function.update (0 : Fin 1 → E) 0 (v 2)) * b ![v 0, v 1] = _
  rw [u, u, u]

private theorem wedgeOneTwo_vec (a : E [⋀^Fin 1]→L[ℝ] ℝ) (b : E [⋀^Fin 2]→L[ℝ] ℝ)
    (x y t : E) : wedgeOneTwo a b ![x, y, t] =
      a ![x] * b ![y, t] - a ![y] * b ![x, t] + a ![t] * b ![x, y] :=
  wedgeOneTwo_apply a b ![x, y, t]

private theorem exists_bilinear_wedgeOneTwo :
    ∃ B : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 3]→L[ℝ] ℝ,
      ∀ a b, B a b = wedgeOneTwo a b := by
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ wedgeOneTwo (fun a a' b => ?_)
    (fun c a b => ?_) (fun a b b' => ?_) (fun c a b => ?_)) 3 (fun a b => ?_), fun _ _ => rfl⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.add_apply, wedgeOneTwo_apply]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeOneTwo_apply]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.add_apply, wedgeOneTwo_apply]
    ring
  · refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeOneTwo_apply]
    ring
  · have ha : ∀ x : E, |a ![x]| ≤ ‖a‖ * ‖x‖ := fun x => by simpa using a.le_opNorm ![x]
    have hb : ∀ x y : E, |b ![x, y]| ≤ ‖b‖ * (‖x‖ * ‖y‖) := fun x y => by
      simpa [Fin.prod_univ_two] using b.le_opNorm ![x, y]
    have t : ∀ x y z : E, |a ![x] * b ![y, z]| ≤ ‖a‖ * ‖b‖ * (‖x‖ * ‖y‖ * ‖z‖) :=
      fun x y z => by
        rw [abs_mul]
        calc _ ≤ (‖a‖ * ‖x‖) * (‖b‖ * (‖y‖ * ‖z‖)) :=
              mul_le_mul (ha x) (hb y z) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    apply ContinuousAlternatingMap.opNorm_le_bound
    · positivity
    · intro v
      change ‖wedgeOneTwo a b v‖ ≤ 3 * ‖a‖ * ‖b‖ * ∏ i : Fin 3, ‖v i‖
      rw [Fin.prod_univ_three, wedgeOneTwo_apply, Real.norm_eq_abs, abs_le]
      have t1 := abs_le.1 (t (v 0) (v 1) (v 2))
      have t2 := abs_le.1 (t (v 1) (v 0) (v 2))
      have t3 := abs_le.1 (t (v 2) (v 0) (v 1))
      constructor
      · linarith [t1.1, t2.2, t3.1]
      · linarith [t1.2, t2.1, t3.2]

private theorem wedgeOneTwo_comp (a : F [⋀^Fin 1]→L[ℝ] ℝ) (b : F [⋀^Fin 2]→L[ℝ] ℝ)
    (L : E →L[ℝ] F) : (wedgeOneTwo a b).compContinuousLinearMap L =
      wedgeOneTwo (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  have h1 : ∀ x : E, a.compContinuousLinearMap L ![x] = a ![L x] := fun x =>
    congrArg a (funext fun i => by fin_cases i <;> rfl)
  have h2 : ∀ x y : E, b.compContinuousLinearMap L ![x, y] = b ![L x, L y] := fun x y =>
    congrArg b (funext fun i => by fin_cases i <;> rfl)
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (wedgeOneTwo_apply a b (fun i => L (v i))).trans
    (Eq.trans ?_ (wedgeOneTwo_apply _ _ v).symm)
  simp only [h1, h2]

private theorem wedgeAt_two_two_formula (a b : E [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → E) :
    wedgeAt a b v = a ![v 0, v 1] * b ![v 2, v 3] + a ![v 0, v 2] * b ![v 3, v 1] +
      a ![v 0, v 3] * b ![v 1, v 2] + a ![v 1, v 2] * b ![v 0, v 3] +
      a ![v 3, v 1] * b ![v 0, v 2] + a ![v 2, v 3] * b ![v 0, v 1] := by
  first
  | exact wedgeAt_two_two_apply a b v
  | exact (wedgeAt_two_two_apply a b v).trans (by ring)
  | exact CechDeRham.wedgeAt_two_two_apply a b v
  | exact (CechDeRham.wedgeAt_two_two_apply a b v).trans (by ring)

/-- The Leibniz rule for a one-form and a closed two-form. -/
private theorem extDerivWithin_wedgeOneTwo {f : E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {g : E → E [⋀^Fin 2]→L[ℝ] ℝ} {Θ : E → E [⋀^Fin 3]→L[ℝ] ℝ} {s : Set E} {z : E}
    {P Q : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hf : DifferentiableWithinAt ℝ f s z) (hg : DifferentiableWithinAt ℝ g s z)
    (hu : UniqueDiffWithinAt ℝ s z) (h0 : _root_.extDerivWithin g s z = 0)
    (hP : P = _root_.extDerivWithin f s z) (hQ : g z = Q)
    (hΘ : ∀ y, Θ y = wedgeOneTwo (f y) (g y)) (v : Fin 4 → E) :
    _root_.extDerivWithin Θ s z v = wedgeAt P Q v := by
  subst hQ
  obtain ⟨B, hB⟩ := exists_bilinear_wedgeOneTwo (E := E)
  have hd := B.hasFDerivWithinAt_of_bilinear hf.hasFDerivWithinAt hg.hasFDerivWithinAt
  have hΘ' : Θ = fun y => B (f y) (g y) := funext fun y => (hΘ y).trans (hB _ _).symm
  have hD : ∀ w x y t : E, fderivWithin ℝ Θ s z w ![x, y, t] =
      wedgeOneTwo (f z) (fderivWithin ℝ g s z w) ![x, y, t] +
        wedgeOneTwo (fderivWithin ℝ f s z w) (g z) ![x, y, t] := fun w x y t => by
    rw [hΘ', hd.fderivWithin hu]
    simp [hB]
  have hP' : ∀ x y : E, P ![x, y] =
      fderivWithin ℝ f s z x ![y] - fderivWithin ℝ f s z y ![x] := fun x y => by
    rw [hP]
    exact alternatize_two (fderivWithin ℝ f s z) ![x, y]
  have H : ∀ x y t : E, fderivWithin ℝ g s z x ![y, t] - fderivWithin ℝ g s z y ![x, t] +
      fderivWithin ℝ g s z t ![x, y] = 0 := fun x y t => by
    have h := alternatize_three (fderivWithin ℝ g s z) ![x, y, t]
    have h' : ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ g s z) = 0 := h0
    rw [h'] at h
    exact h.symm
  have hs : g z ![v 3, v 1] = -g z ![v 1, v 3] := by
    have e : (![v 3, v 1] : Fin 2 → E) = ![v 1, v 3] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
      funext i
      fin_cases i <;> first | rfl | simp
    rw [e]
    exact (g z).toAlternatingMap.map_swap ![v 1, v 3] (show (0 : Fin 2) ≠ 1 by decide)
  refine (alternatize_four (fderivWithin ℝ Θ s z) v).trans
    (Eq.trans ?_ (wedgeAt_two_two_formula P (g z) v).symm)
  simp only [hD, wedgeOneTwo_vec, hP']
  linear_combination (-(f z ![v 0])) * H (v 1) (v 2) (v 3) + f z ![v 1] * H (v 0) (v 2) (v 3) -
    f z ![v 2] * H (v 0) (v 1) (v 3) + f z ![v 3] * H (v 0) (v 1) (v 2) -
    (fderivWithin ℝ f s z (v 0) ![v 2] - fderivWithin ℝ f s z (v 2) ![v 0]) * hs

end Pointwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Orientation (𝓡 4) M)

/-- The smooth closed self-dual two-forms. -/
def closedSelfDualForms :
    Submodule ℝ ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (LinearMap.ker (extDerivLinear (𝓡 4) M 2)).map (smoothForms (𝓡 4) M 2).subtype ⊓
    LinearMap.ker (hodgeStar g o (k := 2) 2 - LinearMap.id)

theorem mem_closedSelfDualForms_iff {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} :
    η ∈ closedSelfDualForms g o ↔
      IsSmoothForm (𝓡 4) η ∧ IsSelfDual g o η ∧ extDeriv (𝓡 4) η = 0 := by
  refine ⟨fun ⟨⟨z, hz, h⟩, hη⟩ => ?_, fun ⟨hs, hη, hd⟩ =>
    ⟨⟨⟨η, hs⟩, LinearMap.mem_ker.2 hd, rfl⟩, sub_eq_zero.2 hη⟩⟩
  subst h
  exact ⟨z.2, sub_eq_zero.1 (LinearMap.mem_ker.1 hη), LinearMap.mem_ker.1 hz⟩

variable [T2Space M] [CompactSpace M]

/-- The wedge of an exact two-form with a closed two-form has integral zero. -/
private theorem integral_wedgeForms_exact
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    {b : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (hb : IsSmoothForm (𝓡 4) b) (hd : extDeriv (𝓡 4) b = 0) :
    integral (𝓡 4) o (wedgeForms (extDeriv (𝓡 4) a) b) = 0 := by
  let θ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
    wedgeOneTwo (E := EuclideanSpace ℝ (Fin 4)) (a x) (b x)
  have hθ : IsSmoothForm (𝓡 4) θ := by
    obtain ⟨B, hB⟩ := exists_bilinear_wedgeOneTwo (E := EuclideanSpace ℝ (Fin 4))
    intro x₀
    refine ((B.contDiff.comp_contDiffOn (ha x₀)).clm_apply (hb x₀)).congr fun z _ => ?_
    rw [Function.comp_apply, hB]
    exact wedgeOneTwo_comp (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 4)) _ _ _
  have e : ∀ (x : M) (v : Fin 4 → EuclideanSpace ℝ (Fin 4)),
      extDeriv (𝓡 4) θ x v = wedgeForms (extDeriv (𝓡 4) a) b x v := fun x v => by
    refine extDerivWithin_wedgeOneTwo (E := EuclideanSpace ℝ (Fin 4))
      (P := extDeriv (𝓡 4) a x) (Q := b x)
      (ha.differentiableWithinAt x) (hb.differentiableWithinAt x)
      ((𝓡 4).uniqueDiffOn _ (Set.mem_range_self _)) (congrFun hd x) rfl
      (formInChart_extChartAt_self b x) (fun y => ?_) v
    exact wedgeOneTwo_comp (E := EuclideanSpace ℝ (Fin 4)) (F := EuclideanSpace ℝ (Fin 4)) _ _ _
  have e' : (extDeriv (𝓡 4) θ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ) =
      wedgeForms (extDeriv (𝓡 4) a) b :=
    funext fun x => ContinuousAlternatingMap.ext fun v => e x v
  have hint : integral (𝓡 4) o (extDeriv (𝓡 4) θ) = 0 := by
    apply integral_extDeriv_eq_zero <;>
      first
      | exact hθ
      | exact fun _ _ => BoundarylessManifold.isInteriorPoint
      | simp
  exact (congrArg (fun w : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 4]→L[ℝ] ℝ =>
    integral (𝓡 4) o w) e').symm.trans hint

/-- **A one-form with `d⁺a = 0` on a closed four-manifold is closed.** -/
theorem extDeriv_eq_zero_of_selfDualPart {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (h : selfDualPart g o (extDeriv (𝓡 4) a) = 0) :
    extDeriv (𝓡 4) a = 0 := by
  by_contra hne
  have hasd : IsAntiSelfDual g o (extDeriv (𝓡 4) a) := by
    have h' : (2 : ℝ)⁻¹ • (extDeriv (𝓡 4) a + hodgeStar g o 2 (extDeriv (𝓡 4) a)) = 0 := h
    exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 h').resolve_left (by norm_num))
  exact (integral_wedgeForms_self_neg g o ha.extDeriv hasd hne).ne
    (integral_wedgeForms_exact o ha ha.extDeriv (extDeriv_extDeriv ha))

end Manifold
