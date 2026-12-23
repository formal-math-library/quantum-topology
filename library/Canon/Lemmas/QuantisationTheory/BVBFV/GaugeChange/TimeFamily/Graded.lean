/-
Operators on families in the time, given order by order.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Transport

/-!
# Operators given order by order

A linear operator on series is known by the coefficients of its values on functions without higher
orders.  So operators given for each order, as the operators with fewer than so many vertices, give
one operator, and its identities pass to the values at single times.

## Main definitions

* `QuantisationTheory.BVBFV.coefficientPart`: one order of a function.
* `QuantisationTheory.BVBFV.gradedLimit`: the operator with the orders of a sequence of operators.
* `QuantisationTheory.BVBFV.timeValue`: an operator on families at one time.

## Main results

* `QuantisationTheory.BVBFV.coeff_map_eq_sum`
* `QuantisationTheory.BVBFV.coeff_timeValue_gradedLimit`: the values at one time.
* `QuantisationTheory.BVBFV.hasLowerRows_gradedLimit`

This file contains lemmas and auxiliary definitions only.
-/

set_option maxSynthPendingDepth 3

universe u v

noncomputable section

namespace QuantisationTheory.BVBFV

open Polynomial _root_.BVBFV

section Series

variable {B : Type u} [CommRing B] {α : Type v}

/-- One order of a function, as a function without higher orders. -/
def coefficientPart (m : ℕ) (F : α → PowerSeries B) : α → PowerSeries B :=
  fun l => PowerSeries.C (PowerSeries.coeff m (F l))

theorem coefficientPart_add (m : ℕ) (F F' : α → PowerSeries B) :
    coefficientPart m (F + F') = coefficientPart m F + coefficientPart m F' :=
  funext fun l => by simp [coefficientPart]

theorem coefficientPart_smul (m : ℕ) (a : PowerSeries B) (F : α → PowerSeries B) :
    coefficientPart m (a • F) = ∑ p ∈ Finset.antidiagonal m,
      PowerSeries.C (PowerSeries.coeff p.1 a) • coefficientPart p.2 F :=
  funext fun l => by simp [coefficientPart, PowerSeries.coeff_mul, Finset.sum_apply]

/-- **A linear operator is known by its values on functions without higher orders.** -/
theorem coeff_map_eq_sum (L : (α → PowerSeries B) →ₗ[PowerSeries B] (α → PowerSeries B))
    (F : α → PowerSeries B) (l : α) (j : ℕ) :
    PowerSeries.coeff j (L F l) = ∑ p ∈ Finset.antidiagonal j,
      PowerSeries.coeff p.1 (L (coefficientPart p.2 F) l) := by
  set R : α → PowerSeries B := fun x =>
    PowerSeries.mk fun k => PowerSeries.coeff (k + (j + 1)) (F x)
  have hF : F = ∑ m ∈ Finset.range (j + 1), (PowerSeries.X ^ m : PowerSeries B) •
      coefficientPart m F + (PowerSeries.X ^ (j + 1) : PowerSeries B) • R := by
    funext x
    refine PowerSeries.ext fun k => ?_
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum,
      PowerSeries.coeff_X_pow_mul', coefficientPart, PowerSeries.coeff_C, R, PowerSeries.coeff_mk]
    by_cases hk : k ≤ j
    · rw [if_neg (by omega), add_zero, Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        split_ifs <;> first | rfl | omega
      · simp; omega
    · rw [if_pos (by omega), Nat.sub_add_cancel (by omega)]
      refine (add_eq_right.2 (Finset.sum_eq_zero fun b hb => ?_)).symm
      have := Finset.mem_range.1 hb
      split_ifs <;> first | rfl | omega
  conv_lhs => rw [hF]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by omega), add_zero,
    ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun m hm => by
    rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
    rfl

variable (T : ℕ → (α → PowerSeries B) →ₗ[PowerSeries B] (α → PowerSeries B))

/-- **The operator with the order `K` of `T K`.** -/
def gradedLimit : (α → PowerSeries B) →ₗ[PowerSeries B] (α → PowerSeries B) where
  toFun F l := PowerSeries.mk fun j => ∑ p ∈ Finset.antidiagonal j,
    PowerSeries.coeff p.1 (T p.1 (coefficientPart p.2 F) l)
  map_add' F F' := funext fun l => PowerSeries.ext fun j => by
    simp [coefficientPart_add, Finset.sum_add_distrib]
  map_smul' a F := funext fun l => PowerSeries.ext fun j => by
    simp only [coefficientPart_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, PowerSeries.coeff_C_mul, RingHom.id_apply, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
      (fun y => ⟨(y.2.1, y.1.1 + y.2.2), (y.1.1, y.2.2)⟩) ?_ ?_ ?_ ?_ ?_
    all_goals rintro ⟨⟨i, m⟩, ⟨b, c⟩⟩ hx
    all_goals simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    · exact ⟨by omega, trivial⟩
    · exact ⟨by omega, trivial⟩
    all_goals obtain ⟨hx₁, rfl⟩ := hx
    all_goals rfl

theorem coeff_gradedLimit (F : α → PowerSeries B) (l : α) (j : ℕ) :
    PowerSeries.coeff j (gradedLimit T F l) = ∑ p ∈ Finset.antidiagonal j,
      PowerSeries.coeff p.1 (T p.1 (coefficientPart p.2 F) l) :=
  (congrArg (PowerSeries.coeff j) rfl).trans (PowerSeries.coeff_mk _ fun j =>
    ∑ p ∈ Finset.antidiagonal j, PowerSeries.coeff p.1 (T p.1 (coefficientPart p.2 F) l))

end Series

variable {A : Type u} [CommRing A] {α : Type v}

/-- An operator on families at one time. -/
def timeValue (L : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])) (a : A) :
    (α → PowerSeries A) →ₗ[PowerSeries A] (α → PowerSeries A) where
  toFun x := evalTime a ∘ L (constTime ∘ x)
  map_add' x y := by
    rw [show constTime ∘ (x + y) = constTime ∘ x + constTime ∘ y from funext fun l => by simp,
      map_add]
    exact funext fun l => by simp
  map_smul' b x := by
    rw [show constTime ∘ (b • x) = constTime b • (constTime ∘ x) from funext fun l => by simp,
      map_smul]
    exact funext fun l => by simp [evalTime_constTime]

/-- Its values are those of the family. -/
theorem timeValue_evalTime (L : (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X]))
    (a : A) (G : α → PowerSeries A[X]) :
    timeValue L a (evalTime a ∘ G) = evalTime a ∘ L G :=
  (evalTime_map L a G).symm

variable (T : ℕ → (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X]))

/-- **The values of the limit at one time** have the orders of the operators of the sequence. -/
theorem coeff_timeValue_gradedLimit (a : A)
    (L : (α → PowerSeries A) →ₗ[PowerSeries A] (α → PowerSeries A)) (F : α → PowerSeries A)
    (l : α) (j : ℕ)
    (h : ∀ i ≤ j, ∀ m, PowerSeries.coeff i (timeValue (T i) a (coefficientPart m F) l) =
      PowerSeries.coeff i (L (coefficientPart m F) l)) :
    PowerSeries.coeff j (timeValue (gradedLimit T) a F l) = PowerSeries.coeff j (L F l) := by
  have hpart : ∀ m, coefficientPart m (constTime ∘ F) = constTime ∘ coefficientPart m F :=
    fun m => funext fun x => by simp [coefficientPart, constTime]
  rw [coeff_map_eq_sum L F l j]
  show PowerSeries.coeff j (evalTime a (gradedLimit T (constTime ∘ F) l)) = _
  rw [coeff_evalTime, coeff_gradedLimit, eval_finsetSum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hpart, ← coeff_evalTime]
  exact h p.1 (by have := Finset.mem_antidiagonal.1 hp; omega) p.2

/-- The commutator with the derivative is the limit of the commutators. -/
theorem timeDeriv_gradedLimit
    {T' : ℕ → (α → PowerSeries A[X]) →ₗ[PowerSeries A[X]] (α → PowerSeries A[X])}
    (h : ∀ i G, timeDeriv ∘ T i G - T i (timeDeriv ∘ G) = T' i G) (G : α → PowerSeries A[X]) :
    timeDeriv ∘ gradedLimit T G - gradedLimit T (timeDeriv ∘ G) = gradedLimit T' G := by
  have hpart : ∀ m, coefficientPart m (timeDeriv ∘ G) = timeDeriv ∘ coefficientPart m G :=
    fun m => funext fun x => PowerSeries.ext fun k => by
      simp only [coefficientPart, Function.comp_apply, PowerSeries.coeff_C, coeff_timeDeriv]
      split_ifs <;> simp
  funext l
  refine PowerSeries.ext fun j => ?_
  simp only [Pi.sub_apply, Function.comp_apply, map_sub, coeff_timeDeriv, coeff_gradedLimit,
    map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hpart, ← h p.1 (coefficientPart p.2 G)]
  simp [coeff_timeDeriv]

/-- **The limit uses finitely many lower coefficients** when the order `i` of `T i` does. -/
theorem hasLowerRows_gradedLimit
    (h : ∀ (i : ℕ) (l : α),
      (timeCoordinate (l, i)).comp (T i).toAddMonoidHom ∈ timeRows A α i) :
    HasLowerRows (gradedLimit T) := by
  classical
  rintro ⟨l, j⟩
  have hsum : (timeCoordinate (l, j)).comp (gradedLimit T).toAddMonoidHom =
      ∑ p ∈ Finset.antidiagonal j, ((timeCoordinate (l, p.1)).comp (T p.1).toAddMonoidHom).comp
        (AddMonoidHom.mk' (coefficientPart p.2) (coefficientPart_add p.2)) :=
    AddMonoidHom.ext fun (G : α → PowerSeries A[X]) => by
      simp [AddMonoidHom.finsetSum_apply, coeff_gradedLimit]
  rw [hsum]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp' := Finset.mem_antidiagonal.1 hp
  suffices key : ∀ φ ∈ timeRows A α p.1,
      φ.comp (AddMonoidHom.mk' (coefficientPart p.2) (coefficientPart_add p.2)) ∈
        timeRows A α j from key _ (h p.1 l)
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q, hq, rfl⟩ := hx
    have hq' : q.2 < p.1 := hq
    by_cases h0 : q.2 = 0
    · have he : (timeCoordinate q).comp
          (AddMonoidHom.mk' (coefficientPart p.2) (coefficientPart_add p.2)) =
          (timeCoordinate (q.1, p.2) : (α → PowerSeries A[X]) →+ A[X]) :=
        AddMonoidHom.ext fun G => by simp [coefficientPart, h0]
      rw [he]
      exact timeCoordinate_mem (show p.2 < j by omega)
    · have he : (timeCoordinate q).comp
          (AddMonoidHom.mk' (coefficientPart p.2) (coefficientPart_add p.2)) =
          (0 : (α → PowerSeries A[X]) →+ A[X]) :=
        AddMonoidHom.ext fun G => by simp [coefficientPart, PowerSeries.coeff_C, h0]
      rw [he]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [AddMonoidHom.add_comp]; exact add_mem hx hy
  | smul a x _ hx =>
    have he : (a • x).comp (AddMonoidHom.mk' (coefficientPart p.2) (coefficientPart_add p.2)) =
        a • x.comp (AddMonoidHom.mk' (coefficientPart p.2) (coefficientPart_add p.2)) :=
      AddMonoidHom.ext fun _ => by simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]
    rw [he]
    exact Submodule.smul_mem _ a hx

end QuantisationTheory.BVBFV

end
