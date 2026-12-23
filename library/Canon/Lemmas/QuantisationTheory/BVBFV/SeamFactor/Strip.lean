/-
Cancelling the pairs of a bilinear form in functionals of two lists.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.PairSum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Cancelling crossing pairs

A function `w` of two lists, summed over the divisions of one list, is multiplied by the
exponential of minus the quadratic functional of a bilinear form `S` between the two sides.  The
derivative of the product in the direction of a variable is again such a product, of the function
in which the pairs of `S` at this variable are cancelled.  So the product vanishes on long lists
of given variables in front of a given list when the cancelled functions do.

## Main definitions

* `QuantisationTheory.BVBFV.pairEntries`: the quadratic part of a bilinear form.
* `QuantisationTheory.BVBFV.strippedAll`: the function with the pairs at given entries cancelled.

## Main results

* `QuantisationTheory.BVBFV.mul_exp_neg_pairSum_append`
* `QuantisationTheory.BVBFV.exists_bound_coeff_mul_exp_neg_pairSum`

This file contains lemmas and auxiliary definitions only.
-/

universe u v w

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {W : GradedSpace.{u}} {W₁ W₂ : GradedSpace.{v}} {R : Type w} [CommRing R]

/-- The functional of lists of one entry with the values `φ`. -/
def linearPart {V : GradedSpace.{v}} (φ : V.Point → R) : List V.Point → R
  | [z] => φ z
  | _ => 0

/-- The value on one entry followed by others. -/
theorem linearPart_cons {V : GradedSpace.{v}} (φ : V.Point → R) (y : V.Point)
    (a : List V.Point) : linearPart φ (y :: a) = if a = [] then φ y else 0 := by
  rcases a with _ | ⟨y', a⟩ <;> simp [linearPart]

/-- The function of two lists given by a bilinear form on one entry each. -/
def pairEntries (S : W₁.Point → W₂.Point → R) (a : List W₁.Point) (c : List W₂.Point) : R :=
  linearPart (fun y => linearPart (S y) c) a

/-- The pairs at an entry of the first side cancelled. -/
def strippedLeft (S : W₁.Point → W₂.Point → R) (y : W₁.Point)
    (w : List W₁.Point → List W₂.Point → R) (a : List W₁.Point) (c : List W₂.Point) : R :=
  w (y :: a) c - koszulSign R (W₁.degree y.1) (W₁.listDegree a) * mul (linearPart (S y)) (w a) c

/-- The pairs at an entry of the second side cancelled. -/
def strippedRight (S : W₁.Point → W₂.Point → R) (z : W₂.Point)
    (w : List W₁.Point → List W₂.Point → R) (a : List W₁.Point) (c : List W₂.Point) : R :=
  koszulSign R (W₂.degree z.1) (W₁.listDegree a) * w a (z :: c) -
    mul (linearPart fun y => koszulSign R (W₂.degree z.1) (W₁.degree y.1) * S y z)
      (fun a' => w a' c) a

/-- The pairs at several entries cancelled, the first entry first. -/
def strippedAll (S : W₁.Point → W₂.Point → R) :
    List (W₁.Point ⊕ W₂.Point) → (List W₁.Point → List W₂.Point → R) →
      List W₁.Point → List W₂.Point → R
  | [], w => w
  | Sum.inl y :: xs, w => strippedAll S xs (strippedLeft S y w)
  | Sum.inr z :: xs, w => strippedAll S xs (strippedRight S z w)

/-- The form has degree zero in the parity. -/
def IsParityZero (S : W₁.Point → W₂.Point → R) : Prop :=
  ∀ y z b, koszulSign R b (W₂.degree z.1) * S y z = koszulSign R b (W₁.degree y.1) * S y z

variable (L₁ : GradedMap W W₁ 0) (L₂ : GradedMap W W₂ 0)

/-- The sum on the empty list. -/
theorem pairSum_nil (w : List W₁.Point → List W₂.Point → R) :
    pairSum L₁ L₂ w [] = w [] [] := by
  simp [pairSum, splits, comap, GradedMap.choices]

/-- The zero function gives zero. -/
theorem pairSum_zero (l : List W.Point) :
    pairSum L₁ L₂ (fun _ _ => (0 : R)) l = 0 := by
  simpa using pairSum_mul_left L₁ L₂ (0 : R) (fun _ _ => 0) l

/-- A function of the second side alone is a substitution. -/
theorem pairSum_of_right (u : List W₂.Point → R) (l : List W.Point) :
    pairSum L₁ L₂ (fun a c => if a = [] then u c else 0) l = comap L₂ u l := by
  induction l generalizing u with
  | nil => simp [pairSum_nil, comap, GradedMap.choices]
  | cons x l ih =>
    rw [pairSum_cons, comap_cons]
    simp only [List.cons_ne_nil, if_false, pairSum_zero, List.map_const', List.sum_replicate,
      smul_zero, zero_add]
    refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
    refine Eq.trans (congrArg (pairSum L₁ L₂ · l) (funext fun a => funext fun c => ?_))
      (ih (insertion z u))
    by_cases h : a = []
    · simp [h, GradedSpace.listDegree, insertion]
    · simp [h]

/-- A function of the first side alone is a substitution. -/
theorem pairSum_of_left (u : List W₁.Point → R) (l : List W.Point) :
    pairSum L₁ L₂ (fun a c => if c = [] then u a else 0) l = comap L₁ u l := by
  induction l generalizing u with
  | nil => simp [pairSum_nil, comap, GradedMap.choices]
  | cons x l ih =>
    rw [pairSum_cons, comap_cons]
    simp only [List.cons_ne_nil, if_false, mul_zero, pairSum_zero, List.map_const',
      List.sum_replicate, smul_zero, add_zero]
    exact congrArg List.sum (List.map_congr_left fun y _ => ih (insertion y u))

/-- The twist of a sum over divisions. -/
theorem twist_pairSum (b : ℤ) (w : List W₁.Point → List W₂.Point → R) :
    twist b (pairSum L₁ L₂ w) =
      pairSum L₁ L₂ fun a c => koszulSign R b (W₁.listDegree a + W₂.listDegree c) * w a c := by
  funext l
  induction l generalizing w with
  | nil => simp [twist, pairSum_nil, GradedSpace.listDegree]
  | cons x l ih =>
    simp only [twist, pairSum_cons, listDegree_cons, koszulSign_add_right, mul_add,
      ← List.sum_map_mul_left]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y hy => ?_))
      (congrArg List.sum (List.map_congr_left fun z hz => ?_))
    · rw [mul_assoc, show koszulSign R b (W.listDegree l) * _ = _ from congrFun rfl l |>.trans (ih _),
        ← pairSum_mul_left]
      refine congrArg (pairSum L₁ L₂ · l) (funext fun a => funext fun c => ?_)
      rw [L₁.degree_of_mem_apply hy, add_zero, koszulSign_add_right]
      ring
    · rw [mul_assoc, show koszulSign R b (W.listDegree l) * _ = _ from congrFun rfl l |>.trans (ih _),
        ← pairSum_mul_left]
      refine congrArg (pairSum L₁ L₂ · l) (funext fun a => funext fun c => ?_)
      rw [L₂.degree_of_mem_apply hz, add_zero, koszulSign_add_right]
      ring

/-- A functional of the first side times a sum over divisions. -/
theorem mul_comap_left_pairSum (u : List W₁.Point → R)
    (w : List W₁.Point → List W₂.Point → R) :
    mul (comap L₁ u) (pairSum L₁ L₂ w) =
      pairSum L₁ L₂ fun a c => mul u (fun a' => w a' c) a := by
  funext l
  induction l generalizing u w with
  | nil => simp [pairSum_nil]
  | cons x l ih =>
    have hu : insertion x (comap L₁ u) =
        fun m => ((L₁.apply x).map fun y => comap L₁ (insertion y u) m).sum :=
      funext fun m => comap_cons L₁ u x m
    have hw : insertion x (pairSum L₁ L₂ w) =
        (fun m => ((L₁.apply x).map fun y => pairSum L₁ L₂ (fun a => w (y :: a)) m).sum) +
          fun m => ((L₂.apply x).map fun z => pairSum L₁ L₂
            (fun a c => koszulSign R (W.degree x.1) (W₁.listDegree a) * w a (z :: c)) m).sum :=
      funext fun m => pairSum_cons L₁ L₂ w x m
    rw [mul_cons, hu, hw, ← comap_twist, ← sum_map_mul_left', mul_add', Pi.add_apply,
      ← sum_map_mul_right', ← sum_map_mul_right', pairSum_cons, ← add_assoc,
      ← List.sum_map_add]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y hy => ?_))
      (congrArg List.sum (List.map_congr_left fun z _ => ?_))
    · rw [ih, ih, ← pairSum_add]
      refine congrArg (pairSum L₁ L₂ · l) (funext fun a => funext fun c => ?_)
      rw [mul_cons, L₁.degree_of_mem_apply hy, add_zero]
      rfl
    · rw [ih]
      refine congrArg (pairSum L₁ L₂ · l) (funext fun a => funext fun c => ?_)
      refine Eq.trans ?_ (congrFun (twist_mul (W.degree x.1) u fun a' => w a' (z :: c)) a).symm
      rfl

/-- A functional of parity `m` of the second side times a sum over divisions. -/
theorem mul_comap_right_pairSum {u : List W₂.Point → R} {m : ℤ}
    (hu : ∀ b, twist b u = koszulSign R b m • u) (w : List W₁.Point → List W₂.Point → R) :
    mul (comap L₂ u) (pairSum L₁ L₂ w) =
      pairSum L₁ L₂ fun a c => koszulSign R m (W₁.listDegree a) * mul u (w a) c := by
  funext l
  induction l generalizing u m w with
  | nil => simp [pairSum_nil, GradedSpace.listDegree]
  | cons x l ih =>
    have hu' : insertion x (comap L₂ u) =
        fun m => ((L₂.apply x).map fun z => comap L₂ (insertion z u) m).sum :=
      funext fun m => comap_cons L₂ u x m
    have hw : insertion x (pairSum L₁ L₂ w) =
        (fun m => ((L₁.apply x).map fun y => pairSum L₁ L₂ (fun a => w (y :: a)) m).sum) +
          fun m => ((L₂.apply x).map fun z => pairSum L₁ L₂
            (fun a c => koszulSign R (W.degree x.1) (W₁.listDegree a) * w a (z :: c)) m).sum :=
      funext fun m => pairSum_cons L₁ L₂ w x m
    rw [mul_cons, hu', hw, ← comap_twist, ← sum_map_mul_left', mul_add', Pi.add_apply,
      ← sum_map_mul_right', ← sum_map_mul_right', pairSum_cons, hu, add_left_comm,
      ← List.sum_map_add]
    refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y hy => ?_))
      (congrArg List.sum (List.map_congr_left fun z hz => ?_))
    · rw [comap_smul, _root_.BVBFV.smul_mul', Pi.smul_apply, smul_eq_mul, ih hu, ← pairSum_mul_left]
      refine congrArg (pairSum L₁ L₂ · l) (funext fun a => funext fun c => ?_)
      rw [listDegree_cons, L₁.degree_of_mem_apply hy, add_zero, koszulSign_add_right,
        koszulSign_comm m (W.degree x.1)]
      ring
    · have hp := twist_insertion_of_twist hu z
      rw [L₂.degree_of_mem_apply hz, add_zero] at hp
      rw [comap_smul, _root_.BVBFV.smul_mul', Pi.smul_apply, smul_eq_mul, ih hu, ih hp, ← pairSum_mul_left,
        ← pairSum_add]
      refine congrArg (pairSum L₁ L₂ · l) (funext fun a => funext fun c => ?_)
      rw [mul_cons, L₂.degree_of_mem_apply hz, add_zero, hu, _root_.BVBFV.smul_mul',
        show (fun c' => koszulSign R (W.degree x.1) (W₁.listDegree a) * w a (z :: c')) =
          koszulSign R (W.degree x.1) (W₁.listDegree a) • insertion z (w a) from rfl, mul_smul']
      simp only [Pi.smul_apply, smul_eq_mul, koszulSign_add_left]
      ring

/-- A part of one entry of a form of degree zero has the parity of the other entry. -/
theorem twist_linearPart {S : W₁.Point → W₂.Point → R} (hS : IsParityZero S) (y : W₁.Point)
    (b : ℤ) : twist b (linearPart (S y)) = koszulSign R b (W₁.degree y.1) • linearPart (S y) := by
  funext c
  rcases c with _ | ⟨z, _ | ⟨z', c⟩⟩
  · simp [twist, linearPart]
  · simpa [twist, linearPart, GradedSpace.listDegree] using hS y z b
  · simp [twist, linearPart]

/-- The quadratic functional of a form of degree zero is even. -/
theorem twist_pairSum_pairEntries {S : W₁.Point → W₂.Point → R} (hS : IsParityZero S) (b : ℤ) :
    twist b (pairSum L₁ L₂ (pairEntries S)) = pairSum L₁ L₂ (pairEntries S) := by
  rw [twist_pairSum]
  refine congrArg (pairSum L₁ L₂) (funext fun a => funext fun c => ?_)
  rcases a with _ | ⟨y, _ | ⟨y', a⟩⟩
  · simp [pairEntries, linearPart]
  · rcases c with _ | ⟨z, _ | ⟨z', c⟩⟩
    · simp [pairEntries, linearPart]
    · simp only [pairEntries, linearPart, GradedSpace.listDegree, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, koszulSign_add_right, mul_assoc]
      rw [hS, ← mul_assoc, koszulSign_mul_self, one_mul]
    · simp [pairEntries, linearPart]
  · simp [pairEntries, linearPart]

/-- The derivative of the quadratic functional. -/
theorem insertion_pairSum_pairEntries (S : W₁.Point → W₂.Point → R) (x : W.Point) :
    insertion x (pairSum L₁ L₂ (pairEntries S)) =
      (fun m => ((L₁.apply x).map fun y => comap L₂ (linearPart (S y)) m).sum) +
        fun m => ((L₂.apply x).map fun z => comap L₁ (linearPart fun y =>
          koszulSign R (W₂.degree z.1) (W₁.degree y.1) * S y z) m).sum := by
  funext m
  rw [insertion, pairSum_cons, Pi.add_apply]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y _ => ?_))
    (congrArg List.sum (List.map_congr_left fun z hz => ?_))
  · rw [← pairSum_of_right L₁ L₂]
    refine congrArg (pairSum L₁ L₂ · m) (funext fun a => funext fun c => ?_)
    rw [pairEntries, linearPart_cons]
  · rw [← pairSum_of_left L₁ L₂]
    refine congrArg (pairSum L₁ L₂ · m) (funext fun a => funext fun c => ?_)
    rw [L₂.degree_of_mem_apply hz, add_zero]
    rcases a with _ | ⟨y, _ | ⟨y', a⟩⟩
    · simp [pairEntries, linearPart]
    · by_cases h : c = []
      · simp [pairEntries, linearPart, h, GradedSpace.listDegree]
      · simp [pairEntries, linearPart, h]
    · simp [pairEntries, linearPart]

variable [Algebra ℝ R]

/-- **The derivative of the product with the exponential**: the pairs at the entry are
cancelled. -/
theorem insertion_mul_exp_neg_pairSum {S : W₁.Point → W₂.Point → R} (hS : IsParityZero S)
    (w : List W₁.Point → List W₂.Point → R) (x : W.Point) :
    insertion x (mul (exp (-pairSum L₁ L₂ (pairEntries S))) (pairSum L₁ L₂ w)) =
      mul (exp (-pairSum L₁ L₂ (pairEntries S)))
        ((fun m => ((L₁.apply x).map fun y => pairSum L₁ L₂ (strippedLeft S y w) m).sum) +
          fun m => ((L₂.apply x).map fun z => pairSum L₁ L₂ (strippedRight S z w) m).sum) := by
  set Q := pairSum L₁ L₂ (pairEntries S)
  have hQ : ∀ b, twist b (-Q) = -Q := fun b => by
    funext l
    have h := congrFun (twist_pairSum_pairEntries L₁ L₂ hS b) l
    simp only [twist, Pi.neg_apply, mul_neg] at h ⊢
    rw [h]
  have hE : insertion x (exp (-Q)) = mul (insertion x (-Q)) (exp (-Q)) :=
    funext fun m => exp_cons hQ x m
  funext l
  rw [insertion, mul_cons, hE, twist_exp hQ, ← mul_comm_of_even (twist_exp hQ), mul_assoc',
    ← Pi.add_apply, ← mul_add']
  refine congrFun (congrArg (mul (exp (-Q))) ?_) l
  rw [show insertion x (-Q) = (-1 : R) • insertion x Q from
    funext fun m => by simp [insertion], _root_.BVBFV.smul_mul', insertion_pairSum_pairEntries, add_mul']
  funext m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sum_map_mul_left', insertion,
    pairSum_cons]
  rw [mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left, add_add_add_comm,
    ← List.sum_map_add, ← List.sum_map_add]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun y hy => ?_))
    (congrArg List.sum (List.map_congr_left fun z hz => ?_))
  · rw [mul_comap_right_pairSum L₁ L₂ (twist_linearPart hS y), ← pairSum_mul_left,
      ← pairSum_add]
    refine congrArg (pairSum L₁ L₂ · m) (funext fun a => funext fun c => ?_)
    rw [strippedLeft]
    ring
  · rw [mul_comap_left_pairSum, ← pairSum_mul_left, ← pairSum_add]
    refine congrArg (pairSum L₁ L₂ · m) (funext fun a => funext fun c => ?_)
    rw [strippedRight, L₂.degree_of_mem_apply hz, add_zero]
    ring

/-- The entry has one image, on the given side. -/
def HasImage (x : W.Point) : W₁.Point ⊕ W₂.Point → Prop
  | Sum.inl y => L₁.apply x = [y] ∧ L₂.apply x = []
  | Sum.inr z => L₁.apply x = [] ∧ L₂.apply x = [z]

/-- **The product on entries with one image**: their pairs are cancelled. -/
theorem mul_exp_neg_pairSum_append {S : W₁.Point → W₂.Point → R} (hS : IsParityZero S)
    (side : W.Point → W₁.Point ⊕ W₂.Point) (res : List W.Point)
    (hres : ∀ x ∈ res, HasImage L₁ L₂ x (side x))
    (w : List W₁.Point → List W₂.Point → R) (l : List W.Point) :
    mul (exp (-pairSum L₁ L₂ (pairEntries S))) (pairSum L₁ L₂ w) (res ++ l) =
      mul (exp (-pairSum L₁ L₂ (pairEntries S)))
        (pairSum L₁ L₂ (strippedAll S (res.map side) w)) l := by
  induction res generalizing w with
  | nil => rfl
  | cons x res ih =>
    have hx := hres x (List.mem_cons_self ..)
    have h := congrFun (insertion_mul_exp_neg_pairSum L₁ L₂ hS w x) (res ++ l)
    rw [insertion] at h
    rw [List.cons_append, h]
    have ih' := fun w => ih (fun y hy => hres y (List.mem_cons_of_mem _ hy)) w
    rw [List.map_cons]
    rcases hs : side x with y | z <;> rw [hs] at hx <;>
      simp only [hx.1, hx.2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    · refine Eq.trans ?_ (ih' (strippedLeft S y w))
      refine congrFun (congrArg (mul _) (funext fun m => ?_)) _
      simp
    · refine Eq.trans ?_ (ih' (strippedRight S z w))
      refine congrFun (congrArg (mul _) (funext fun m => ?_)) _
      simp

section Series

variable {A : Type w} [CommRing A] [Algebra ℝ A]

omit [Algebra ℝ A] in
/-- Series without coefficients up to an order stay so under products and sums. -/
theorem coeff_list_sum_eq_zero {α : Type*} {K : ℕ} (L : List α) (p q : α → PowerSeries A)
    (h : ∀ a ∈ L, ∀ K' ≤ K, PowerSeries.coeff K' (q a) = 0) :
    PowerSeries.coeff K (L.map fun a => p a * q a).sum = 0 := by
  rw [map_list_sum, List.map_map]
  refine List.sum_eq_zero fun r hr => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  rw [Function.comp_apply, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [h a ha t.2 (by have := Finset.mem_antidiagonal.1 ht; omega), mul_zero]

/-- **The product vanishes on long lists of entries with one image in front of a given list** if
the cancelled functions do. -/
theorem exists_bound_coeff_mul_exp_neg_pairSum {S : W₁.Point → W₂.Point → PowerSeries A}
    (hS : IsParityZero S) (w : List W₁.Point → List W₂.Point → PowerSeries A)
    (side : W.Point → W₁.Point ⊕ W₂.Point) (p : W.Point → Prop)
    (hside : ∀ x, p x → HasImage L₁ L₂ x (side x))
    (hw : ∀ a c (K : ℕ), ∃ N, ∀ res : List W.Point, (∀ x ∈ res, p x) → N < res.length →
      PowerSeries.coeff K (strippedAll S (res.map side) w a c) = 0)
    (l : List W.Point) (K : ℕ) :
    ∃ N, ∀ res : List W.Point, (∀ x ∈ res, p x) → N < res.length →
      PowerSeries.coeff K
        (mul (exp (-pairSum L₁ L₂ (pairEntries S))) (pairSum L₁ L₂ w) (res ++ l)) = 0 := by
  choose N hN using hw
  set parts : List (List W₁.Point × List W₂.Point × ℕ) :=
    (splits (PowerSeries A) l).flatMap fun s => (splits (PowerSeries A) s.2.1).flatMap fun t =>
      (L₁.choices t.1).flatMap fun a => (L₂.choices t.2.1).flatMap fun c =>
        (List.range (K + 1)).map fun K' => (a, c, K')
  refine ⟨(parts.map fun r => N r.1 r.2.1 r.2.2).sum, fun res hp hlen => ?_⟩
  rw [mul_exp_neg_pairSum_append L₁ L₂ hS side res (fun x hx => hside x (hp x hx))]
  have hzero : ∀ r ∈ parts,
      PowerSeries.coeff r.2.2 (strippedAll S (res.map side) w r.1 r.2.1) = 0 := fun r hr =>
    hN _ _ _ res hp (lt_of_le_of_lt (List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun r => N r.1 r.2.1 r.2.2) hr)) hlen)
  simp only [mul, ← mul_assoc]
  refine coeff_list_sum_eq_zero _ _ _ fun s hs K₁ hK₁ => ?_
  refine coeff_list_sum_eq_zero _ _ _ fun t ht K₂ hK₂ => ?_
  rw [comap, show (fun a => comap L₂ (strippedAll S (res.map side) w a) t.2.1) =
    fun a => ((L₂.choices t.2.1).map fun c =>
      (1 : PowerSeries A) * strippedAll S (res.map side) w a c).sum from
    funext fun a => by simp [comap]]
  simpa using coeff_list_sum_eq_zero (L₁.choices t.1) (fun _ => (1 : PowerSeries A))
    (fun a => ((L₂.choices t.2.1).map fun c =>
      (1 : PowerSeries A) * strippedAll S (res.map side) w a c).sum) fun a ha K₃ hK₃ =>
    coeff_list_sum_eq_zero _ _ _ fun c hc K₄ hK₄ =>
      hzero (a, c, K₄) (List.mem_flatMap.2 ⟨s, hs, List.mem_flatMap.2 ⟨t, ht,
        List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨c, hc,
          List.mem_map.2 ⟨K₄, List.mem_range.2 (by omega), rfl⟩⟩⟩⟩⟩)

end Series

end QuantisationTheory.BVBFV
