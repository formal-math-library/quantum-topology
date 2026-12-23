/-
The contraction of the complex of a closed braid, crossing by crossing and edge by edge.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.EdgeLevels
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Gluing
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.LocalSums
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The contraction crossing by crossing and edge by edge

The faces of a pole and two points of one crossing are shared by corners at that crossing only,
the faces of a pole and an edge by the two tetrahedra of that edge only. So the contraction is a
sum over the states of the faces at the ends of products of one sum for each crossing and one
for each edge. The edges let only states pass that agree on the two sides of every end.

## Main definitions

* `QuantumHyperbolic.BraidComplex.states`: the states of all faces from those of the three kinds.
* `QuantumHyperbolic.BraidComplex.crossingSum`, `edgeSum`: the local sums.
* `QuantumHyperbolic.BraidComplex.ratio`: the ratio of the roots that the local sums depend on.

## Main results

* `QuantumHyperbolic.BraidComplex.value_eq_sum`: the contraction by the local sums.
* `QuantumHyperbolic.BraidComplex.crossingSum_eq`, `edgeSum_of_isCut`, `edgeSum_of_not_isCut`.
-/

noncomputable section

open Finset SpineCalculus.Dilogarithm
open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {N : ℕ}

/-- The states of all faces from those at the poles and an end, at the crossings and at the
edges. -/
def states (P : End w × Bool → ZMod N) (C : End w → ZMod N) (E : Edge w × Bool → ZMod N) :
    Face w → ZMod N
  | .atCrossing h => C h
  | .atPoles h i => P (h, i)
  | .atEdge e u => E (e, u)

/-- A sum over the states of all faces is one over the three kinds. -/
theorem sum_states [NeZero N] {M : Type*} [AddCommMonoid M] (F : (Face w → ZMod N) → M) :
    ∑ σ, F σ = ∑ P, ∑ C, ∑ E, F (states P C E) := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun σ => (fun p => σ (.atPoles p.1 p.2), fun h => σ (.atCrossing h),
        fun p => σ (.atEdge p.1 p.2))
      invFun := fun q => states q.1 q.2.1 q.2.2
      left_inv := fun σ => funext fun f => by cases f <;> rfl
      right_inv := fun q => rfl } F _ fun σ => ?_
  congr 1
  funext f
  cases f <;> rfl

/-- A sum over two states is a double sum. -/
theorem sum_fun_bool {Z M : Type*} [Fintype Z] [AddCommMonoid M] (g : (Bool → Z) → M) :
    ∑ f, g f = ∑ y, ∑ x, g fun b => bif b then y else x := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun f => (f true, f false)
      invFun := fun p b => bif b then p.1 else p.2
      left_inv := fun f => funext fun b => by cases b <;> rfl
      right_inv := fun p => rfl } g _ fun f => congrArg g (funext fun b => by cases b <;> rfl)

/-- Four sums in the reverse order. -/
theorem sum_reverse {Z M : Type*} [Fintype Z] [AddCommMonoid M] (F : Z → Z → Z → Z → M) :
    ∑ l, ∑ k, ∑ j, ∑ i, F i j k l = ∑ i, ∑ j, ∑ k, ∑ l, F i j k l := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1)
      invFun := fun p => (p.2.2.2, p.2.2.1, p.2.1, p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

/-- Two conditional values agree. -/
theorem ite_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] {x y : ℂ} (h : p ↔ q)
    (hxy : q → x = y) : (if p then x else 0) = if q then y else 0 := by
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.2 hq), hxy hq]
  · rw [if_neg hq, if_neg fun hp => hq (h.1 hp)]

variable [NeZero N] (a : ℕ → ℝ)

/-- The four corners at a crossing, summed over the faces of that crossing and a pole. -/
def crossingSum (P : End w × Bool → ZMod N) (c : Fin w.length) : ℂ :=
  ∑ C : Bool × Bool → ZMod N, ∏ k : Bool × Bool,
    weight w N a (states P (fun h => C h.2) 0) (.inl (c, k))

/-- The two tetrahedra of an edge, summed over the faces of that edge and a pole. -/
def edgeSum (P : End w × Bool → ZMod N) (e : Edge w) : ℂ :=
  ∑ E : Bool → ZMod N, ∏ s : Bool, weight w N a (states P 0 fun p => E p.2) (.inr (e, s))

/-- The ratio of the roots of a tetrahedron that the local sums depend on. -/
def ratio (N : ℕ) (a : ℕ → ℝ) (t : Tet w) : ℂ := -(roots w N a t 1) / roots w N a t 2

/-- A corner sees the faces at its crossing alone. -/
theorem weight_corner_congr (P : End w × Bool → ZMod N) (C : End w → ZMod N)
    (E : Edge w × Bool → ZMod N) (k : Fin w.length × Bool × Bool) :
    weight w N a (states P C E) (.inl k) =
      weight w N a (states P (fun h => C (k.1, h.2)) 0) (.inl k) := by
  have h1 : ∀ o, (cornerEnd w k o).1 = k.1 := fun o => by
    obtain ⟨c, b, v⟩ := k
    cases b <;> rfl
  have h2 : ∀ o, ((k.1, (cornerEnd w k o).2) : End w) = cornerEnd w k o := fun o =>
    Prod.ext (h1 o).symm rfl
  simp [weight, face, states, h2]

/-- An edge sees the faces at it alone. -/
theorem weight_edge_congr (P : End w × Bool → ZMod N) (C : End w → ZMod N)
    (E : Edge w × Bool → ZMod N) (p : Edge w × Bool) :
    weight w N a (states P C E) (.inr p) =
      weight w N a (states P 0 fun q => E (p.1, q.2)) (.inr p) := by
  obtain ⟨e, s⟩ := p
  cases h : reversed w e <;> simp [weight, face, states, h]

/-- The contraction is a sum over the states at the ends of the products of the local sums. -/
theorem value_eq_sum :
    value w N a = ((N : ℂ) ^ (2 + 2 * w.length))⁻¹ *
      ∑ P : End w × Bool → ZMod N, (∏ c, crossingSum a P c) * ∏ e, edgeSum a P e := by
  rw [value, sum_states]
  refine congrArg _ (sum_congr rfl fun P _ => ?_)
  simp only [crossingSum, edgeSum, Fintype.prod_sum, sum_mul_sum]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun C => ?_
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun E => ?_
  rw [Fintype.prod_sum_type]
  congr 1 <;> rw [Fintype.prod_prod_type]
  · exact prod_congr rfl fun c _ => prod_congr rfl fun k _ => weight_corner_congr a P C E (c, k)
  · exact prod_congr rfl fun e _ => prod_congr rfl fun s _ => weight_edge_congr a P C E (e, s)

/-- Distinct parameters at the two poles and the vertices of the crossings. -/
def IsGeneric (w : List (Fin (n - 1) × Bool)) (a : ℕ → ℝ) : Prop :=
  ∀ i j, i < 2 + 2 * w.length → j < 2 + 2 * w.length → a i = a j → i = j

variable {a}

omit [NeZero N] in
/-- The roots of a tetrahedron at distinct parameters are not zero. -/
theorem roots_ne_zero (hN : Odd N) (ha : IsGeneric w a) (t : Tet w) (i : Fin 3) :
    roots w N a t i ≠ 0 := by
  have h : ∀ j k, j ≠ k →
      edgeRoot N ((a (code w t k) - a (code w t j) : ℝ) : ℂ) ≠ 0 := fun j k hjk =>
    edgeRoot_ne_zero hN <| Complex.ofReal_ne_zero.2 <| sub_ne_zero.2 fun e =>
      hjk ((strictMono_code w t).injective (ha _ _ (code_lt w t k) (code_lt w t j) e).symm)
  match i with
  | 0 => exact mul_ne_zero (h 0 1 (by decide)) (h 2 3 (by decide))
  | 1 => exact mul_ne_zero (h 1 2 (by decide)) (h 0 3 (by decide))
  | 2 => exact neg_ne_zero.2 (mul_ne_zero (h 0 2 (by decide)) (h 1 3 (by decide)))

omit [NeZero N] in
/-- The Plücker relation of the roots. -/
theorem roots_pow_add (hN : Odd N) (t : Tet w) :
    roots w N a t 0 ^ N + roots w N a t 1 ^ N + roots w N a t 2 ^ N = 0 := by
  simp [roots, hN.neg_pow, mul_pow, edgeRoot_pow hN]
  ring

variable (hN : Odd N) (ha : IsGeneric w a)

include hN ha

/-- A crossing, at states that agree on the two sides of every end. -/
theorem crossingSum_eq (x : End w → ZMod N) (c : Fin w.length) :
    crossingSum a (fun p => x p.1) c =
      (N : ℂ) * chi N (half N * (x (c, false, false) + x (c, false, true) - x (c, true, false) -
          x (c, true, true)) + (if sgn w c then -1 else 1)) *
        geomMean N (ratio N a (.inl (c, false, false))) ^ 2 *
        crossingEntry (ratio N a (.inl (c, false, false))) (sgn w c) (x (c, false, false))
          (x (c, false, true)) (x (c, true, false)) (x (c, true, true)) := by
  rw [crossingSum, ← Fintype.sum_equiv (Equiv.curry Bool Bool (ZMod N)).symm _ _ fun C => rfl,
    sum_fun_bool]
  simp only [sum_fun_bool (Z := ZMod N)]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, Equiv.curry_symm_apply]
  have hq := roots_pow_add (a := a) hN (.inl (c, false, false))
  have hne := roots_ne_zero hN ha (.inl (c, false, false))
  cases hs : sgn w c <;>
    simp only [weight, face, states, isPos, charge, cornerEnd, cornerSide, hs, ratio,
      Matrix.cons_val, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, cond_false,
      cond_true, Function.uncurry, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      and_true, and_false, and_self, sub_zero, sub_self, ← sub_eq_add_neg, show (1 : ℤ) - 2 = -1 by norm_num,
      show ∀ b v, roots w N a (.inl (c, b, v)) = roots w N a (.inl (c, false, false)) from
        fun _ _ => rfl]
  · rw [← sum_negCrossing (P := True) (P' := False) hN hq hne trivial not_false, ← sum_reverse]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => ?_
    ring
  · rw [← sum_posCrossing (P := True) (P' := False) hN hq hne trivial not_false, ← sum_reverse]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => ?_
    ring

/-- An edge off the cut: the states agree on both sides of its ends, and their difference is
seen through the bracket. -/
theorem edgeSum_of_not_isCut (P : End w × Bool → ZMod N) (e : Edge w) (he : isCut w e = false) :
    edgeSum a P e =
      if P (source w e, false) = P (source w e, true) ∧
          P (target w e, false) = P (target w e, true) then
        let r : ZMod N := bif reversed w e then -1 else 1
        let d : ZMod N := P (target w e, false) - P (source w e, false)
        (N : ℂ) * (ratio N a (.inr (e, false)))⁻¹ ^ (N / 2) * chi N (half N * (r * d)) *
          pairFactor (ratio N a (.inr (e, false))) (r * (d - if wraps w e then 1 else 0))
      else 0 := by
  rw [edgeSum, sum_fun_bool]
  have hq := roots_pow_add (a := a) hN (.inr (e, false))
  have hne := roots_ne_zero hN ha (.inr (e, false))
  have h2 := half_mul_two hN
  cases hr : reversed w e <;> cases hwr : wraps w e <;>
    simp only [Fintype.prod_bool, weight, face, states, isPos, charge, hr, hwr, he, ratio,
      Matrix.cons_val, Bool.false_eq_true, if_false, if_true, cond_false, cond_true,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, sub_zero,
      show roots w N a (.inr (e, true)) = roots w N a (.inr (e, false)) from rfl]
  · have h := sum_pair (P := True) (P' := False) hN hq hne trivial not_false (0) (1)
      (P (source w e, true)) (P (source w e, false)) (P (target w e, true)) (P (target w e, false))
    norm_num at h ⊢
    rw [h]
    refine ite_eq_of_iff (by simp [eq_comm]) fun hP => ?_
    rw [hP.1, hP.2]
  · have h := sum_pair (P := True) (P' := False) hN hq hne trivial not_false (2) (-1)
      (P (source w e, true)) (P (source w e, false)) (P (target w e, true)) (P (target w e, false))
    norm_num at h ⊢
    rw [h]
    refine ite_eq_of_iff (by simp [eq_comm]) fun hP => ?_
    rw [hP.1, hP.2]
    simp only [h2]
    ring_nf
  · have h := sum_pair (P := True) (P' := False) hN hq hne trivial not_false (0) (1)
      (P (target w e, false)) (P (target w e, true)) (P (source w e, false)) (P (source w e, true))
    norm_num at h ⊢
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _]
    rw [h]
    refine ite_eq_of_iff (by simp [and_comm]) fun hP => ?_
    rw [hP.1, hP.2]
  · have h := sum_pair (P := True) (P' := False) hN hq hne trivial not_false (-2) (1)
      (P (target w e, false)) (P (target w e, true)) (P (source w e, false)) (P (source w e, true))
    norm_num at h ⊢
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _]
    rw [h]
    refine ite_eq_of_iff (by simp [and_comm]) fun hP => ?_
    rw [hP.1, hP.2]
    simp only [h2]
    ring_nf

/-- The cut edge: the states agree on both sides of its ends, and leave a character of their
difference. -/
theorem edgeSum_of_isCut (P : End w × Bool → ZMod N) (e : Edge w) (he : isCut w e = true) :
    edgeSum a P e =
      if P (source w e, false) = P (source w e, true) ∧
          P (target w e, false) = P (target w e, true) then
        ratio N a (.inr (e, false)) ^ ((if reversed w e then (1 : ℤ) else -1) * ((N / 2 : ℕ) : ℤ)) *
          chi N (half N * (P (target w e, false) - P (source w e, false)))
      else 0 := by
  rw [edgeSum, sum_fun_bool]
  have hq := roots_pow_add (a := a) hN (.inr (e, false))
  have hne := roots_ne_zero hN ha (.inr (e, false))
  cases hr : reversed w e <;>
    simp only [Fintype.prod_bool, weight, face, states, isPos, charge, hr, he, ratio,
      Matrix.cons_val, Bool.false_eq_true, if_false, if_true, cond_false, cond_true,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, sub_zero,
      show roots w N a (.inr (e, true)) = roots w N a (.inr (e, false)) from rfl]
  · have h := sum_cutPair (P := True) (P' := False) hN hq hne trivial not_false 2 0 0 1 rfl
      (P (source w e, true)) (P (source w e, false)) (P (target w e, true)) (P (target w e, false))
    norm_num at h ⊢
    rw [h]
    refine ite_eq_of_iff (by simp [eq_comm]) fun hP => ?_
    rw [hP.1, hP.2]
  · have h := sum_cutPair (P := True) (P' := False) hN hq hne trivial not_false 0 0 2 (-1) rfl
      (P (target w e, false)) (P (target w e, true)) (P (source w e, false)) (P (source w e, true))
    norm_num at h ⊢
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _, h]
    refine ite_eq_of_iff (by simp [and_comm]) fun hP => ?_
    rw [hP.1, hP.2]
    ring_nf

end QuantumHyperbolic.BraidComplex

end
