import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The sheets of a plane curve over a disc

Where the leading coefficient does not vanish and the roots are simple, the roots of a polynomial
in two variables are, over a small disc in the first variable, finitely many differentiable
functions with different values. For an irreducible polynomial this excludes finitely many points.

## Main results

* `Canon.PlaneCurve.exists_finset_regular`
* `Canon.PlaneCurve.exists_sheets`
-/

noncomputable section

open Polynomial Metric Filter
open scoped Topology

namespace Canon.PlaneCurve

variable {P : ℂ[X][X]} {m₀ : ℂ}

theorem evalEval_eq_eval_map (m y : ℂ) :
    P.evalEval m y = (P.map (evalRingHom m)).eval y :=
  (map_evalRingHom_eval m y P).symm

theorem contDiff_evalEval (P : ℂ[X][X]) {n : WithTop ℕ∞} :
    ContDiff ℂ n fun x : ℂ × ℂ => P.evalEval x.1 x.2 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [evalEval_add] using hp.add hq
  | monomial k a =>
    simp only [evalEval, eval_monomial, eval_mul, eval_pow, eval_C]
    simp only [eval_eq_sum_range]
    fun_prop

theorem hasDerivAt_evalEval (m y : ℂ) :
    HasDerivAt (fun z => P.evalEval m z) (P.derivative.evalEval m y) y := by
  simp only [evalEval_eq_eval_map, ← derivative_map]
  exact Polynomial.hasDerivAt _ _

/-- A simple root continues to a differentiable root, the only root near it. -/
theorem exists_differentiableAt_root {y₀ : ℂ} (h : P.evalEval m₀ y₀ = 0)
    (h' : P.derivative.evalEval m₀ y₀ ≠ 0) :
    ∃ φ : ℂ → ℂ, φ m₀ = y₀ ∧
      (∀ᶠ m in 𝓝 m₀, DifferentiableAt ℂ φ m ∧ P.evalEval m (φ m) = 0) ∧
      ∀ᶠ v in 𝓝 (m₀, y₀), P.evalEval v.1 v.2 = 0 → φ v.1 = v.2 := by
  set f : ℂ × ℂ → ℂ := fun x => P.evalEval x.1 x.2
  have cdf : ContDiffAt ℂ 1 f (m₀, y₀) := (contDiff_evalEval P).contDiffAt
  have hd : fderiv ℂ f (m₀, y₀) (0, 1) = P.derivative.evalEval m₀ y₀ :=
    (((cdf.differentiableAt one_ne_zero).hasFDerivAt.comp y₀
      (hasFDerivAt_prodMk_right m₀ y₀)).hasDerivAt).unique (hasDerivAt_evalEval m₀ y₀)
  have hi : (fderiv ℂ f (m₀, y₀) ∘L .inr ℂ ℂ ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h'),
      ContinuousLinearMap.ext_ring (by simp [hd])⟩
  refine ⟨cdf.implicitFunction one_ne_zero hi, cdf.implicitFunction_apply_self one_ne_zero hi, ?_,
    (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi).mono
      fun v hv hv0 => hv.1 (hv0.trans h.symm)⟩
  filter_upwards [(cdf.contDiffAt_implicitFunction one_ne_zero hi).eventually (by simp),
    cdf.eventually_apply_implicitFunction one_ne_zero hi] with m h₁ h₂
  exact ⟨h₁.differentiableAt one_ne_zero, h₂.trans h⟩

theorem map_evalRingHom_ne_zero {m : ℂ} (h : P.leadingCoeff.eval m ≠ 0) :
    P.map (evalRingHom m) ≠ 0 := by
  refine fun h0 => h ?_
  simpa [coeff_map] using congrArg (fun q => coeff q P.natDegree) h0

theorem nodup_roots_map (hlc : P.leadingCoeff.eval m₀ ≠ 0)
    (hs : ∀ y, P.evalEval m₀ y = 0 → P.derivative.evalEval m₀ y ≠ 0) :
    (P.map (evalRingHom m₀)).roots.Nodup := by
  refine Multiset.nodup_iff_count_le_one.2 fun y => not_lt.1 fun hy => ?_
  rw [count_roots, one_lt_rootMultiplicity_iff_isRoot (map_evalRingHom_ne_zero hlc),
    derivative_map, IsRoot, IsRoot, ← evalEval_eq_eval_map, ← evalEval_eq_eval_map] at hy
  exact hs y hy.1 hy.2

theorem card_roots_map {m : ℂ} (h : P.leadingCoeff.eval m ≠ 0) :
    Multiset.card (P.map (evalRingHom m)).roots = P.natDegree := by
  rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_of_leadingCoeff_ne_zero _ h]

/-- Near a point with simple roots and non-vanishing leading coefficient the roots are finitely
many differentiable functions with different values. -/
theorem exists_sheets (hlc : P.leadingCoeff.eval m₀ ≠ 0)
    (hs : ∀ y, P.evalEval m₀ y = 0 → P.derivative.evalEval m₀ y ≠ 0) :
    ∃ (φ : ℂ → ℂ → ℂ) (r : ℝ), 0 < r ∧
      (∀ θ ∈ (P.map (evalRingHom m₀)).roots,
        φ θ m₀ = θ ∧ DifferentiableOn ℂ (φ θ) (ball m₀ r)) ∧
      ∀ m ∈ ball m₀ r, P.leadingCoeff.eval m ≠ 0 ∧
        (P.map (evalRingHom m)).roots = (P.map (evalRingHom m₀)).roots.map (φ · m) ∧
        ((P.map (evalRingHom m₀)).roots.map (φ · m)).Nodup := by
  set R₀ := (P.map (evalRingHom m₀)).roots with hR₀
  have hne := map_evalRingHom_ne_zero hlc
  have hex : ∀ θ, ∃ φ : ℂ → ℂ, θ ∈ R₀ → φ m₀ = θ ∧
      ∀ᶠ m in 𝓝 m₀, DifferentiableAt ℂ φ m ∧ P.evalEval m (φ m) = 0 := fun θ => by
    by_cases hθ : θ ∈ R₀
    · have h : P.evalEval m₀ θ = 0 := by
        rw [evalEval_eq_eval_map]; exact (mem_roots hne).1 hθ
      obtain ⟨φ, h₁, h₂, -⟩ := exists_differentiableAt_root h (hs θ h)
      exact ⟨φ, fun _ => ⟨h₁, h₂⟩⟩
    · exact ⟨0, fun h => absurd h hθ⟩
  choose φ hφ using hex
  have h₁ : ∀ᶠ m in 𝓝 m₀, ∀ θ ∈ R₀.toFinset,
      DifferentiableAt ℂ (φ θ) m ∧ P.evalEval m (φ θ m) = 0 :=
    (eventually_all_finset _).2 fun θ hθ => (hφ θ (Multiset.mem_toFinset.1 hθ)).2
  have h₂ : ∀ᶠ m in 𝓝 m₀, ∀ p ∈ (R₀.toFinset ×ˢ R₀.toFinset).filter fun p => p.1 ≠ p.2,
      φ p.1 m ≠ φ p.2 m := by
    refine (eventually_all_finset _).2 fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Multiset.mem_toFinset] at hp
    have hc : ∀ θ ∈ R₀, ContinuousAt (φ θ) m₀ := fun θ hθ =>
      (hφ θ hθ).2.self_of_nhds.1.continuousAt
    have h0 : φ p.1 m₀ - φ p.2 m₀ ≠ 0 := by
      rw [(hφ _ hp.1.1).1, (hφ _ hp.1.2).1]; exact sub_ne_zero.2 hp.2
    exact (((hc _ hp.1.1).sub (hc _ hp.1.2)).eventually_ne h0).mono fun m h => sub_ne_zero.1 h
  have h₃ : ∀ᶠ m in 𝓝 m₀, P.leadingCoeff.eval m ≠ 0 :=
    P.leadingCoeff.continuous.continuousAt.eventually_ne hlc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and (h₂.and h₃))
  refine ⟨φ, r, hr, fun θ hθ => ⟨(hφ θ hθ).1, fun m hm =>
    ((hball m hm).1 θ (Multiset.mem_toFinset.2 hθ)).1.differentiableWithinAt⟩, fun m hm => ?_⟩
  obtain ⟨hd, hinj, hlcm⟩ := hball m hm
  have hnd : (R₀.map (φ · m)).Nodup := (nodup_roots_map hlc hs).map_on fun a ha b hb hab =>
    by_contra fun hne' => hinj (a, b) (by simp [ha, hb, hne']) hab
  refine ⟨hlcm, (Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).2 ?_) ?_).symm, hnd⟩
  · intro y hy
    obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hy
    rw [mem_roots (map_evalRingHom_ne_zero hlcm), IsRoot, ← evalEval_eq_eval_map]
    exact (hd θ (Multiset.mem_toFinset.2 hθ)).2
  · rw [Multiset.card_map, card_roots_map hlcm, card_roots_map hlc]

/-- A polynomial that is separable over the rational functions has only simple roots off finitely
many values of the first variable. -/
theorem exists_finset_derivative_ne_zero (Q : ℂ[X][X])
    (hQ : (Q.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable) :
    ∃ S : Finset ℂ, ∀ m ∉ S, ∀ y, Q.evalEval m y = 0 → Q.derivative.evalEval m y ≠ 0 := by
  obtain ⟨u, v, huv⟩ := hQ
  obtain ⟨b, hb₀, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) u
  obtain ⟨c, hc₀, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) v
  set φ := algebraMap ℂ[X] (RatFunc ℂ)
  set u₀ := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) u
  set v₀ := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) v
  have hid : C c * (u₀ * Q) + C b * (v₀ * Q.derivative) = C (b * c) := by
    apply map_injective φ (RatFunc.algebraMap_injective ℂ)
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hb, hc, ← derivative_map,
      Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
    linear_combination C (φ b) * C (φ c) * huv
  refine ⟨(b * c).roots.toFinset, fun m hm y hy hy' => ?_⟩
  have := congrArg (evalEval m y) hid
  simp only [evalEval_add, evalEval_mul, evalEval_C, hy, hy', mul_zero, add_zero] at this
  refine hm (Multiset.mem_toFinset.2 ((mem_roots (mul_ne_zero ?_ ?_)).2 ?_))
  · exact nonZeroDivisors.ne_zero hb₀
  · exact nonZeroDivisors.ne_zero hc₀
  · rw [IsRoot]; exact this.symm

/-- An irreducible polynomial of positive degree stays irreducible over the rational functions. -/
theorem irreducible_map_ratFunc (hP : Irreducible P) (hd : 0 < P.natDegree) :
    Irreducible (P.map (algebraMap ℂ[X] (RatFunc ℂ))) :=
  (hP.isPrimitive hd.ne').irreducible_iff_irreducible_map_fraction_map.1 hP

/-- Off finitely many values of the first variable an irreducible polynomial has full degree and
only simple roots. -/
theorem exists_finset_regular (hP : Irreducible P) (hd : 0 < P.natDegree) :
    ∃ S : Finset ℂ, ∀ m ∉ S, P.leadingCoeff.eval m ≠ 0 ∧
      ∀ y, P.evalEval m y = 0 → P.derivative.evalEval m y ≠ 0 := by
  obtain ⟨S, hS⟩ := exists_finset_derivative_ne_zero P (irreducible_map_ratFunc hP hd).separable
  refine ⟨P.leadingCoeff.roots.toFinset ∪ S, fun m hm => ?_⟩
  rw [Finset.mem_union, not_or, Multiset.mem_toFinset,
    mem_roots (leadingCoeff_ne_zero.2 hP.ne_zero)] at hm
  exact ⟨hm.1, hS m hm.2⟩

end Canon.PlaneCurve

end
