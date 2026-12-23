/-
The intersection pairing of loops in the free model of a surface with one boundary circle.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.RoseSurface
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Canon.Lemmas.GroupTheory.JohnsonTrilinear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Intersection numbers in the free model

A loop `x` has the chords from `h` to `h * x` as its lifts. Counting the lifts that separate a
point just after `1` from the point just after `u`, each weighted by `h`, gives a crossed map in
`u` with values in the group ring, whose augmentation is the algebraic intersection of `x` and
`u`. If finitely many loops have an invertible matrix of intersections with a basis, only `u = 1`
is separated from `1` by none of their lifts: the free derivatives of `u` then lie in all powers
of the augmentation ideal.

## Main definitions

* `homClass`: the rational exponent vector.
* `germ`, `gram`, `IsLoopSystem`: the ends of a family of loops at `1`, the intersection number
  read off from their order, and families of disjoint simple loops.
* `crossing`, `intersection`: the weighted count and the intersection number.

## Main results

* `eq_one_of_crossing_eq_zero`: separation by a family with invertible intersection matrix.
-/

namespace StableMappingClass.FreeModel

open Surface Surface.Johnson MonoidAlgebra Chord

noncomputable section

variable {g : ℕ} {ι : Type*}

attribute [local instance] ribbonLinearOrder

/-- In the order of the keys, `<` compares keys. -/
theorem lt_iff_ribbonKey {p q : FreeGroup (Fin g ⊕ Fin g)} : p < q ↔ ribbonKey p < ribbonKey q :=
    Iff.rfl

/-- Translations preserve linking. -/
@[simp] theorem linked_mul_left (u p q r s : FreeGroup (Fin g ⊕ Fin g)) :
    Linked (u * p) (u * q) (u * r) (u * s) ↔ Linked p q r s := by
  simp only [Linked, between_mul_left]

/-- The point `1` is the largest. -/
theorem le_one_key (p : FreeGroup (Fin g ⊕ Fin g)) : p ≤ (1 : FreeGroup (Fin g ⊕ Fin g)) := by
  rcases eq_or_ne p 1 with rfl | hp
  exacts [le_rfl, (ribbonKey_lt_one hp).le]

/-- Every other point is smaller than `1`. -/
theorem lt_one_key {p : FreeGroup (Fin g ⊕ Fin g)} (hp : p ≠ 1) : p < (1 : FreeGroup (Fin g ⊕ Fin
    g)) := ribbonKey_lt_one hp

/-- The relator is the smallest point. -/
theorem relator_le (p : FreeGroup (Fin g ⊕ Fin g)) : surfaceRelator g ≤ p :=
    ribbonKey_surfaceRelator_le p

/-- The rational exponent vector. -/
def homClass (w : FreeGroup (Fin g ⊕ Fin g)) : Fin g ⊕ Fin g → ℚ := fun y => ((expo w y : ℤ) : ℚ)

/-- The class of the identity. -/
@[simp] theorem homClass_one : homClass (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 := by
  funext y; simp [homClass]

/-- The class is additive. -/
@[simp] theorem homClass_mul (u v : FreeGroup (Fin g ⊕ Fin g)) : homClass (u * v) = homClass u +
    homClass v := by
  funext y; simp [homClass]

/-- The class of an inverse. -/
@[simp] theorem homClass_inv (u : FreeGroup (Fin g ⊕ Fin g)) : homClass u⁻¹ = -homClass u := by
  funext y; simp [homClass]

/-- The class of a generator. -/
@[simp] theorem homClass_of (y : Fin g ⊕ Fin g) :
    homClass (FreeGroup.of y) = Pi.single y 1 := by
  funext z
  by_cases h : z = y
  · subst h; simp [homClass]
  · simp [homClass, Finsupp.single_eq_of_ne h, Pi.single_eq_of_ne h]

/-- The ends at `1` of a family of loops: `(i, true)` is `x i` and `(i, false)` its inverse. -/
def germ (x : ι → (FreeGroup (Fin g ⊕ Fin g))) (d : ι × Bool) : FreeGroup (Fin g ⊕ Fin g) := bif d.2
    then x d.1 else (x d.1)⁻¹

/-- The end of a loop leaving `1`. -/
@[simp] theorem germ_true (x : ι → (FreeGroup (Fin g ⊕ Fin g))) (i : ι) : germ x (i, true) = x i :=
    rfl

/-- The end of a loop arriving at `1`. -/
@[simp] theorem germ_false (x : ι → (FreeGroup (Fin g ⊕ Fin g))) (i : ι) : germ x (i, false) =
    (x i)⁻¹ := rfl

/-- The reversed end gives the inverse element. -/
theorem germ_not (x : ι → (FreeGroup (Fin g ⊕ Fin g))) (d : ι × Bool) : germ x (d.1, !d.2) =
    (germ x d)⁻¹ := by
  rcases d with ⟨i, _ | _⟩ <;> simp

/-- A family of disjoint simple loops, with all ends at `1` different. -/
structure IsLoopSystem (x : ι → (FreeGroup (Fin g ⊕ Fin g))) : Prop where
  /-- No loop is trivial. -/
  ne_one : ∀ i, x i ≠ 1
  /-- The ends at `1` are different. -/
  germ_injective : Function.Injective (germ x)
  /-- No lifts are linked. -/
  not_linked : ∀ i j h, ¬Linked 1 (x i) h (h * x j)

section Gram

variable {α : Type*} [LinearOrder α]

/-- The intersection number of the `i`-th and the `j`-th loop read off from the order `κ` of the
ends at the base point. -/
def gram (κ : ι × Bool → α) (i j : ι) : ℤ :=
  ((if κ (i, false) ≤ κ (j, true) then 1 else 0) - if κ (i, true) < κ (j, true) then 1 else 0) -
    ((if κ (i, false) ≤ κ (j, false) then 1 else 0) - if κ (i, true) ≤ κ (j, false) then 1 else 0)

/-- The intersection numbers depend only on the order of the ends. -/
theorem gram_congr {β : Type*} [LinearOrder β] {κ : ι × Bool → α} {κ' : ι × Bool → β}
    (h : ∀ d e, κ d < κ e ↔ κ' d < κ' e) (i j : ι) : gram κ i j = gram κ' i j := by
  have hle : ∀ d e, κ d ≤ κ e ↔ κ' d ≤ κ' e := fun d e => by
    rw [← not_lt, ← not_lt, h]
  simp only [gram, hle, h]

end Gram

/-- The crossed count of the lifts of `x` separating the points just after `1` and just after
`u`, each weighted by its translation. -/
def crossing (x u : FreeGroup (Fin g ⊕ Fin g)) : MonoidAlgebra ℚ (FreeGroup (Fin g ⊕ Fin g)) :=
  MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun h => (linking 1 u h (h * x) : ℚ))
    ((finite_linking u x).subset fun _ hh => by
      simpa using hh))

/-- The coefficients of the crossed count. -/
@[simp] theorem coeff_crossing (x u h : FreeGroup (Fin g ⊕ Fin g)) :
    (crossing x u).coeff h = (linking 1 u h (h * x) : ℚ) := rfl

/-- The crossed count is a crossed map in the loop that crosses. -/
theorem crossing_mul_right (x u v : FreeGroup (Fin g ⊕ Fin g)) :
    crossing x (u * v) = crossing x u + single u 1 * crossing x v := by
  ext h
  have := linking_mul_left u 1 v (u⁻¹ * h) (u⁻¹ * h * x)
  rw [mul_one, mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel_left] at this
  simp [← linking_add_left 1 u (u * v), this]

/-- Nothing separates a point from itself. -/
@[simp] theorem crossing_one (x : FreeGroup (Fin g ⊕ Fin g)) : crossing x 1 = 0 := by
  ext h; simp [linking]

/-- The crossed count is additive in the loop that is crossed, translated from the right. -/
theorem crossing_mul_left (x y u : FreeGroup (Fin g ⊕ Fin g)) :
    crossing (x * y) u = crossing x u + crossing y u * single x⁻¹ 1 := by
  ext h
  simp [← linking_add_right 1 u h (h * x) (h * (x * y)), mul_assoc]

/-- The crossed count vanishes exactly when no lift of `x` separates the two points. -/
theorem crossing_eq_zero_iff {x u : FreeGroup (Fin g ⊕ Fin g)} :
    crossing x u = 0 ↔ ∀ h, linking 1 u h (h * x) = 0 := by
  rw [MonoidAlgebra.ext_iff]
  simp [Finsupp.ext_iff]

/-- The algebraic intersection number of `x` and `u`. -/
def intersection (x u : FreeGroup (Fin g ⊕ Fin g)) : ℚ := GroupAlgebra.aug ℚ
    (FreeGroup (Fin g ⊕ Fin g)) (crossing x u)

/-- Additivity in the second loop. -/
@[simp] theorem intersection_mul_right (x u v : FreeGroup (Fin g ⊕ Fin g)) :
    intersection x (u * v) = intersection x u + intersection x v := by
  simp [intersection, crossing_mul_right]

/-- Additivity in the first loop. -/
@[simp] theorem intersection_mul_left (x y u : FreeGroup (Fin g ⊕ Fin g)) :
    intersection (x * y) u = intersection x u + intersection y u := by
  simp [intersection, crossing_mul_left]

/-- The intersection number as a sum. -/
theorem intersection_eq_sum (x u : FreeGroup (Fin g ⊕ Fin g))
    {S : Finset (FreeGroup (Fin g ⊕ Fin g))}
    (hS : ∀ h, linking 1 u h (h * x) ≠ 0 → h ∈ S) :
    intersection x u = ∑ h ∈ S, (linking 1 u h (h * x) : ℚ) := by
  have hsub : (crossing x u).coeff.support ⊆ S := fun h hh => hS h (by
    simpa using hh)
  have h1 : crossing x u = ∑ h ∈ S, single h ((crossing x u).coeff h) := by
    ext h
    simp only [MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finset.sum_ite_eq']
    split_ifs with hh
    · rfl
    · exact Finsupp.notMem_support_iff.1 fun h' => hh (hsub h')
  rw [intersection, h1, map_sum]
  simp

/-- The intersection number is the bilinear form of the classes with the matrix of the
generators. -/
theorem intersection_eq_sum_homClass (x u : FreeGroup (Fin g ⊕ Fin g)) :
    intersection x u = ∑ i, ∑ j, homClass x i * homClass u j *
      intersection (FreeGroup.of i) (FreeGroup.of j) := by
  have h1 : ∀ v : FreeGroup (Fin g ⊕ Fin g), intersection 1 v = 0 := fun v => by
    have := intersection_mul_left (1 : FreeGroup (Fin g ⊕ Fin g)) 1 v
    rw [mul_one] at this; linarith
  have h1' : ∀ v : FreeGroup (Fin g ⊕ Fin g), intersection v 1 = 0 := fun v => by
    have := intersection_mul_right v (1 : FreeGroup (Fin g ⊕ Fin g)) 1
    rw [mul_one] at this; linarith
  induction x using FreeGroup.induction_on with
  | C1 => simp [h1]
  | of a =>
    simp only [homClass_of, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    induction u using FreeGroup.induction_on with
    | C1 => simp [h1']
    | of b => simp [Pi.single_apply, ite_mul]
    | inv_of b ih =>
      have := intersection_mul_right (FreeGroup.of a) (FreeGroup.of b)⁻¹ (FreeGroup.of b)
      rw [inv_mul_cancel, h1'] at this
      simp [Pi.single_apply, ite_mul] at ih ⊢
      linarith
    | mul p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]
  | inv_of a ih =>
    have := intersection_mul_left (FreeGroup.of a)⁻¹ (FreeGroup.of a) u
    rw [inv_mul_cancel, h1] at this
    simp only [homClass_inv, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    linarith
  | mul p q hp hq => simp [add_mul, Finset.sum_add_distrib, hp, hq]

/-- For disjoint loops only translates with a common end contribute to the linking. -/
theorem linking_eq_zero_of_not_linked {u h x : FreeGroup (Fin g ⊕ Fin g)} (hx : x ≠ 1)
    (hl : ¬Linked 1 u h (h * x)) (h₁ : h ≠ 1) (h₂ : h ≠ u) (h₃ : h ≠ x⁻¹)
    (h₄ : h ≠ u * x⁻¹) : linking 1 u h (h * x) = 0 := by
  have e₃ : h * x ≠ 1 := fun e => h₃ (eq_inv_of_mul_eq_one_left e)
  have e₄ : h * x ≠ u := fun e => h₄ (eq_mul_inv_iff_mul_eq.2 e)
  have e₅ : h * x ≠ h := fun e => hx (mul_eq_left.1 e)
  simp only [linking, keyLe, Linked, Between, lt_iff_ribbonKey, ne_eq,
    ← ribbonKey_injective.eq_iff] at *
  revert hl h₁ h₂ e₃ e₄ e₅
  generalize ribbonKey (1 : FreeGroup (Fin g ⊕ Fin g)) = a, ribbonKey u = b, ribbonKey h = c,
      ribbonKey (h * x) = d
  intros
  grind

/-- The intersection numbers of a loop system are read off from the order of its ends. -/
theorem intersection_eq_gram {x : ι → (FreeGroup (Fin g ⊕ Fin g))} (hx : IsLoopSystem x) (i j : ι) :
    intersection (x i) (x j) = gram (germ x) i j := by
  classical
  rw [intersection_eq_sum (x i) (x j) (S := {1, x j, (x i)⁻¹, x j * (x i)⁻¹})]
  swap
  · intro h hh
    by_contra hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact hh (linking_eq_zero_of_not_linked (hx.ne_one i) (hx.not_linked j i h)
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
  have hle : ∀ {p q : FreeGroup (Fin g ⊕ Fin g)}, (p ≤ q) = (ribbonKey p ≤ ribbonKey q) := fun {_ _}
      => rfl
  have k1 : ∀ {p : FreeGroup (Fin g ⊕ Fin g)}, p ≠ 1 →
      ¬ribbonKey (1 : FreeGroup (Fin g ⊕ Fin g)) ≤ ribbonKey p ∧ ribbonKey p ≤ ribbonKey
          (1 : FreeGroup (Fin g ⊕ Fin g)) :=
    fun {_} hp => ⟨not_le.2 (ribbonKey_lt_one hp), (ribbonKey_lt_one hp).le⟩
  have shift : ∀ v : FreeGroup (Fin g ⊕ Fin g), linking 1 (x j) (x j * v) (x j * v * x i) =
      linking (x j)⁻¹ 1 v (v * x i) := fun v => by
    have := linking_mul_left (x j) (x j)⁻¹ 1 v (v * x i)
    rwa [mul_inv_cancel, mul_one, ← mul_assoc] at this
  have hj := hx.ne_one j
  have hj' : (x j)⁻¹ ≠ 1 := inv_ne_one.2 hj
  have hi := hx.ne_one i
  have hi' : (x i)⁻¹ ≠ 1 := inv_ne_one.2 hi
  rcases eq_or_ne i j with rfl | hij
  · have hne : x i ≠ (x i)⁻¹ := fun e => by
      have := hx.germ_injective (a₁ := (i, true)) (a₂ := (i, false)) (by simpa using e)
      simp at this
    rw [mul_inv_cancel]
    have s := shift 1
    rw [mul_one] at s
    rw [show ({1, x i, (x i)⁻¹, 1} : Finset (FreeGroup (Fin g ⊕ Fin g))) = {1, x i, (x i)⁻¹} by
      ext; simp; tauto]
    rw [Finset.sum_insert (by simp [Ne.symm hj, Ne.symm hj']),
      Finset.sum_insert (by simpa using hne), Finset.sum_singleton, s]
    simp only [gram, germ_true, germ_false, linking, keyLe, one_mul, inv_mul_cancel, hle,
      (k1 hj).1, (k1 hj).2, (k1 hj').1, (k1 hj').2, le_refl]
    have hk : ribbonKey (x i) ≠ ribbonKey (x i)⁻¹ := ribbonKey_injective.ne hne
    push_cast
    generalize ribbonKey (x i) = a, ribbonKey (x i)⁻¹ = b at hk ⊢
    split_ifs <;> simp <;> grind
  · have hd : ∀ a b, germ x (i, a) ≠ germ x (j, b) := fun a b e =>
      hij (congrArg Prod.fst (hx.germ_injective e))
    have n₁ : x j ≠ (x i)⁻¹ := fun e => hd false true (by simpa using e.symm)
    have n₂ : (1 : FreeGroup (Fin g ⊕ Fin g)) ≠ x j * (x i)⁻¹ := fun e => hd true true (by
      simpa using (mul_inv_eq_one.1 e.symm).symm)
    have n₃ : x j ≠ x j * (x i)⁻¹ := fun e => hi' (mul_eq_left.1 e.symm)
    have n₄ : (x i)⁻¹ ≠ x j * (x i)⁻¹ := fun e => hj (mul_eq_right.1 e.symm)
    have s := shift 1
    rw [mul_one] at s
    have t := shift (x i)⁻¹
    rw [Finset.sum_insert (by simp [Ne.symm hj, Ne.symm hi', n₂]),
      Finset.sum_insert (by simp [n₁, n₃]), Finset.sum_insert (by simp [n₄]),
      Finset.sum_singleton, s, t]
    simp only [gram, germ_true, germ_false, linking, keyLe, one_mul, inv_mul_cancel, hle,
      lt_iff_ribbonKey, (k1 hj).2, (k1 hj').2, (k1 hi).1, (k1 hi').1, le_refl]
    push_cast
    have hd' : ∀ a b, ribbonKey (germ x (i, a)) ≠ ribbonKey (germ x (j, b)) :=
      fun a b => ribbonKey_injective.ne (hd a b)
    have q₁ := hd' true true
    have q₂ := hd' true false
    have q₃ := hd' false true
    have q₄ := hd' false false
    simp only [germ_true, germ_false] at q₁ q₂ q₃ q₄
    generalize ribbonKey (x i) = a, ribbonKey (x i)⁻¹ = a', ribbonKey (x j) = b,
      ribbonKey (x j)⁻¹ = b' at q₁ q₂ q₃ q₄ ⊢
    grind

/-- The affine action that defines the free derivative. -/
private def leftShift (i a : Fin g ⊕ Fin g) : Equiv.Perm (MonoidAlgebra ℚ
    (FreeGroup (Fin g ⊕ Fin g))) :=
  (Units.mulLeft (Units.map (MonoidAlgebra.of ℚ (FreeGroup (Fin g ⊕ Fin g)))
      (toUnits (FreeGroup.of a)))).trans
    (Equiv.addLeft (if a = i then 1 else 0))

/-- The free derivative by a generator. -/
private def leftDeriv (i : Fin g ⊕ Fin g) (w : FreeGroup (Fin g ⊕ Fin g)) : MonoidAlgebra ℚ
    (FreeGroup (Fin g ⊕ Fin g)) :=
  FreeGroup.lift (leftShift i) w 0

/-- The affine action in terms of its value at `0`. -/
private theorem lift_leftShift_apply (i : Fin g ⊕ Fin g) (w : FreeGroup (Fin g ⊕ Fin g))
    (d : MonoidAlgebra ℚ (FreeGroup (Fin g ⊕ Fin g))) :
    FreeGroup.lift (leftShift i) w d = leftDeriv i w + single w 1 * d := by
  induction w using FreeGroup.induction_on generalizing d with
  | C1 => simp [leftDeriv, ← MonoidAlgebra.one_def]
  | of a => simp [leftDeriv, leftShift, MonoidAlgebra.of_apply]
  | inv_of a ih =>
    have key : ∀ e, FreeGroup.lift (leftShift i) (FreeGroup.of a)⁻¹ e =
        single (FreeGroup.of a)⁻¹ 1 * (e - leftDeriv i (FreeGroup.of a)) := fun e => by
      have h := ih (FreeGroup.lift (leftShift i) (FreeGroup.of a)⁻¹ e)
      simp only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply] at h
      conv_rhs => rw [h, add_sub_cancel_left, ← mul_assoc, single_mul_single, inv_mul_cancel,
        one_mul, ← MonoidAlgebra.one_def, one_mul]
    rw [key d, show leftDeriv i (FreeGroup.of a)⁻¹ =
      FreeGroup.lift (leftShift i) (FreeGroup.of a)⁻¹ 0 from rfl, key 0, zero_sub, mul_sub, mul_neg]
    abel
  | mul u v hu hv =>
    rw [leftDeriv, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv d, hu, hv 0, hu
      (leftDeriv i v + single v 1 * 0)]
    simp [mul_add, ← mul_assoc, add_assoc]

/-- The product rule of the free derivative. -/
private theorem leftDeriv_mul (i : Fin g ⊕ Fin g) (u v : FreeGroup (Fin g ⊕ Fin g)) :
    leftDeriv i (u * v) = leftDeriv i u + single u 1 * leftDeriv i v := by
  conv_lhs => rw [leftDeriv, map_mul, Equiv.Perm.mul_apply, lift_leftShift_apply]
  rfl

/-- A crossed map is the combination of the free derivatives with its values on the
generators. -/
private theorem crossed_eq_sum (d : (FreeGroup (Fin g ⊕ Fin g)) → MonoidAlgebra ℚ
    (FreeGroup (Fin g ⊕ Fin g)))
    (hd : ∀ u v, d (u * v) = d u + single u 1 * d v) (w : FreeGroup (Fin g ⊕ Fin g)) :
    d w = ∑ j, leftDeriv j w * d (FreeGroup.of j) := by
  have h1 : d 1 = 0 := by simpa [← MonoidAlgebra.one_def] using hd 1 1
  have l1 : ∀ j : Fin g ⊕ Fin g, leftDeriv j 1 = 0 := fun j => by simp [leftDeriv]
  have lof : ∀ j a : Fin g ⊕ Fin g, leftDeriv j (FreeGroup.of a) = if a = j then 1 else 0 :=
    fun j a => by simp [leftDeriv, leftShift]
  induction w using FreeGroup.induction_on with
  | C1 => simp [h1, l1]
  | of a => simp [lof, ite_mul]
  | inv_of a _ =>
    have e := hd (FreeGroup.of a)⁻¹ (FreeGroup.of a)
    have el : ∀ j, leftDeriv j (FreeGroup.of a)⁻¹ =
        -(single (FreeGroup.of a)⁻¹ 1 * leftDeriv j (FreeGroup.of a)) := fun j => by
      have := leftDeriv_mul j (FreeGroup.of a)⁻¹ (FreeGroup.of a)
      rw [inv_mul_cancel, l1] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [inv_mul_cancel, h1] at e
    rw [eq_neg_of_add_eq_zero_left e.symm]
    simp [el, lof, ite_mul, mul_ite]
  | mul u v hu hv =>
    simp [hd, hu, hv, leftDeriv_mul, add_mul, mul_assoc, Finset.sum_add_distrib, mul_add,
      Finset.mul_sum]

/-- If no lift of a family of loops with invertible intersection matrix against a basis separates
`u` from `1`, then `u = 1`. -/
theorem eq_one_of_crossing_eq_zero {x : Fin g ⊕ Fin g → (FreeGroup (Fin g ⊕ Fin g))}
    (hdet : (Matrix.of fun j i => intersection (x i) (FreeGroup.of j)).det ≠ 0) {u : FreeGroup
        (Fin g ⊕ Fin g)}
    (hu : ∀ i, crossing (x i) u = 0) : u = 1 := by
  set A := Matrix.of fun j i => intersection (x i) (FreeGroup.of j) with hA
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (Ne.isUnit hdet)
  have hmem : ∀ n j, leftDeriv j u ∈ GroupAlgebra.augPow ℚ (FreeGroup (Fin g ⊕ Fin g)) n := by
    intro n
    induction n with
    | zero => intro j; exact Submodule.mem_top
    | succ n ih =>
      intro k
      have hB : ∀ i, ∑ j, A j i • leftDeriv j u ∈ GroupAlgebra.augPow ℚ (FreeGroup (Fin g ⊕ Fin g))
          (n + 1) := by
        intro i
        have h0 : ∑ j, leftDeriv j u * crossing (x i) (FreeGroup.of j) = 0 := by
          rw [← crossed_eq_sum (crossing (x i)) (crossing_mul_right _), hu i]
        have hj : ∀ j, leftDeriv j u * crossing (x i) (FreeGroup.of j) - A j i • leftDeriv j u ∈
            GroupAlgebra.augPow ℚ (FreeGroup (Fin g ⊕ Fin g)) (n + 1) := fun j => by
          have hc : crossing (x i) (FreeGroup.of j) - A j i • (1 : MonoidAlgebra ℚ
              (FreeGroup (Fin g ⊕ Fin g))) ∈
              GroupAlgebra.augSub ℚ (FreeGroup (Fin g ⊕ Fin g)) := by
            rw [GroupAlgebra.mem_augSub, map_sub, map_smul, map_one, hA]
            simp [intersection]
          have := GroupAlgebra.mul_mem_augPow_add (ih j) ((GroupAlgebra.augPow_one ℚ
              (FreeGroup (Fin g ⊕ Fin g))).symm ▸ hc)
          simpa [mul_sub] using this
        have := Submodule.sum_mem _ (t := Finset.univ) fun j _ => hj j
        rw [Finset.sum_sub_distrib, h0, zero_sub] at this
        simpa using neg_mem this
      have := Submodule.sum_mem _ (t := Finset.univ) fun i _ =>
        Submodule.smul_mem _ (A⁻¹ i k) (hB i)
      simp only [Finset.smul_sum, smul_smul] at this
      rw [Finset.sum_comm] at this
      have key : ∀ j, ∑ i, (A⁻¹ i k * A j i) • leftDeriv j u =
          (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) j k • leftDeriv j u := fun j => by
        rw [← Finset.sum_smul, ← hinv, Matrix.mul_apply]
        simp only [mul_comm (A⁻¹ _ k)]
      simp only [key, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      exact this
  by_contra hne
  obtain ⟨m, hm⟩ := GroupAlgebra.exists_single_sub_one_notMem_augPow
    (GroupAlgebra.dimSeparated_freeGroup _) ℚ hne
  apply hm
  rw [crossed_eq_sum (fun w : (FreeGroup (Fin g ⊕ Fin g)) => single w (1 : ℚ) - 1) (fun a b => by
    simp [mul_sub]) u]
  exact Submodule.sum_mem _ fun j _ => GroupAlgebra.mul_mem_augPow_right (hmem m j) _

end

end StableMappingClass.FreeModel
