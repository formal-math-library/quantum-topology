import Canon.PlanarAlgebra.Operations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

/-!
# The charge of a tangle

Count one for every cap whose inside is shaded and minus one for every cup whose inside is
unshaded.  The total is an isotopy invariant of tangles, additive for stacking, unchanged by
adding a string on either side, and shifted by a constant when a tangle is put into the hole
of an annular tangle.  A unit of the ring of scalars raised to the charge therefore gives
homomorphisms from the algebras of tangles to the scalars whose kernels are stable under
surrounding by annular tangles: a planar algebra all of whose levels are the scalars, with the
unit and its inverse as the values of the two closed loops.
-/

namespace PlanarAlgebraB

universe u

variable {L : ℕ → Type u}

/-- The charge of a slice, the far left region being shaded iff `s`: one for a cap whose inside
is shaded, minus one for a cup whose inside is unshaded, zero otherwise. -/
def Slice.charge (s : Bool) : Slice L → ℤ
  | (i, Sum.inl true) => if shade s (i + 1) then 1 else 0
  | (i, Sum.inl false) => if shade s (i + 1) then 0 else -1
  | (_, Sum.inr _) => 0

/-- The charge of a list of slices: the sum of the charges of its slices. -/
def charge (s : Bool) (w : List (Slice L)) : ℤ :=
  (w.map (Slice.charge s)).sum

/-- The charge of the empty list of slices is `0`. -/
theorem charge_nil (s : Bool) : charge (L := L) s [] = 0 :=
  rfl

/-- The charge of a list of slices is the charge of its first slice plus the charge of the
remaining slices. -/
theorem charge_cons (s : Bool) (g : Slice L) (w : List (Slice L)) :
    charge s (g :: w) = g.charge s + charge s w := by
  simp [charge]

/-- The charge of a concatenation of two lists of slices is the sum of their charges. -/
theorem charge_append (s : Bool) (w w' : List (Slice L)) :
    charge s (w ++ w') = charge s w + charge s w' := by
  simp [charge]

/-- The reversed list of slices has the same charge. -/
theorem charge_reverse (s : Bool) (w : List (Slice L)) : charge s w.reverse = charge s w := by
  simp [charge, List.sum_reverse]

/-- The charge of a slice does not change when it moves two strings to the left. -/
theorem Slice.charge_add_two_add (s : Bool) (p d : ℕ) (t : Bool ⊕ Sigma L) :
    Slice.charge s (p + 2 + d, t) = Slice.charge s (p + d, t) := by
  have e : shade s (p + 2 + d + 1) = shade s (p + d + 1) := shade_add_two_add s p (d + 1)
  rcases t with (_ | _) | x
  · show (if shade s (p + 2 + d + 1) then (0 : ℤ) else -1) = if shade s (p + d + 1) then 0 else -1
    rw [e]
  · show (if shade s (p + 2 + d + 1) then (1 : ℤ) else 0) = if shade s (p + d + 1) then 1 else 0
    rw [e]
  · rfl

/-- The caps that lead the strings of a box around it have as many shaded as unshaded
insides. -/
theorem charge_caps (s : Bool) (j k : ℕ) :
    charge (L := L) s ((List.range (k + k)).map fun t => Slice.cap (j + t)) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : k + 1 + (k + 1) = k + k + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.map_append, List.map_append, charge_append,
      charge_append, ih]
    show (k : ℤ) + ((if shade s (j + (k + k) + 1) then (1 : ℤ) else 0) + 0) +
      ((if (!shade s (j + (k + k) + 1)) then (1 : ℤ) else 0) + 0) = ((k + 1 : ℕ) : ℤ)
    cases shade s (j + (k + k) + 1) <;> simp

/-- The cups that lead the strings of a box around it have as many shaded as unshaded
insides. -/
theorem charge_cups (s : Bool) (j k : ℕ) :
    charge (L := L) s ((List.range (k + k)).reverse.map fun t => Slice.cup (j + t)) = -k := by
  rw [List.map_reverse, charge_reverse]
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : k + 1 + (k + 1) = k + k + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.map_append, List.map_append, charge_append,
      charge_append, ih]
    show -(k : ℤ) + ((if shade s (j + (k + k) + 1) then (0 : ℤ) else -1) + 0) +
      ((if (!shade s (j + (k + k) + 1)) then (0 : ℤ) else -1) + 0) = -((k + 1 : ℕ) : ℤ)
    cases shade s (j + (k + k) + 1) <;> simp <;> ring

/-- The charge is unchanged by an isotopy move. -/
theorem charge_eq_of_step {p : Sigma L → Prop} (s : Bool) {w w' : List (Slice L)}
    (h : Step p w w') : charge s w = charge s w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  rw [charge_append, charge_append, charge_append, charge_append]
  suffices hl : charge s l = charge s l' by rw [hl]
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
  · show (if shade s (i + 1) then (1 : ℤ) else 0) +
      ((if (!shade s (i + 1)) then (0 : ℤ) else -1) + 0) = 0
    cases shade s (i + 1) <;> rfl
  · show (if (!shade s (i + 1)) then (1 : ℤ) else 0) +
      ((if shade s (i + 1) then (0 : ℤ) else -1) + 0) = 0
    cases shade s (i + 1) <;> rfl
  · rw [charge_cons, charge_cons, charge_cons, charge_cons, charge_nil, add_zero, add_zero,
      add_comm]
    congr 1
    rcases g with ⟨q, (_ | _) | x⟩
    · exact (Slice.charge_add_two_add s q d t).symm
    · exact Slice.charge_add_two_add s q d t
    · rfl
  · rw [charge_append, charge_caps, charge_cons, charge_cons, charge_cups, charge_nil]
    show (0 : ℤ) + 0 = (k : ℤ) + (0 + -(k : ℤ))
    ring
  · rw [charge_append, charge_caps, charge_cons, charge_cons, charge_cups, charge_nil]
    show (0 : ℤ) + 0 = (k : ℤ) + (0 + -(k : ℤ))
    ring

/-- The charge of a list of slices moved to the right is its charge for the shading found
there. -/
theorem charge_map_shift (s : Bool) (i : ℕ) (w : List (Slice L)) :
    charge s (w.map (Slice.shift i)) = charge (shade s i) w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, charge_cons, charge_cons, ih]
    congr 1
    rcases g with ⟨q, (_ | _) | x⟩
    · show (if shade s (i + (q + 1)) then (0 : ℤ) else -1) =
        if shade (shade s i) (q + 1) then 0 else -1
      rw [shade_add]
    · show (if shade s (i + (q + 1)) then (1 : ℤ) else 0) =
        if shade (shade s i) (q + 1) then 1 else 0
      rw [shade_add]
    · rfl

/-- Filling the holes of a list of slices adds the charge of the filling once for each hole. -/
theorem charge_fill {s : Bool} {a b : ℕ} (t : List (Slice L)) {w : List (Slice (Holed L))}
    (hw : Valid s a w b) :
    charge s (fill t w) = charge s w + (holes w).length * charge false t := by
  induction w generalizing a with
  | nil => simp [fill, holes, charge]
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [fill_cons, holes_cons, charge_append, charge_cons, ih hw, List.length_append]
    rcases g with ⟨i, (_ | _) | ⟨k, _ | x⟩⟩
    · show Slice.charge s ((i, Sum.inl false) : Slice L) + 0 + _ =
        Slice.charge s ((i, Sum.inl false) : Slice (Holed L)) + _ + ((0 + _ : ℕ) : ℤ) * _
      rw [Nat.zero_add, add_zero, add_assoc]
      rfl
    · show Slice.charge s ((i, Sum.inl true) : Slice L) + 0 + _ =
        Slice.charge s ((i, Sum.inl true) : Slice (Holed L)) + _ + ((0 + _ : ℕ) : ℤ) * _
      rw [Nat.zero_add, add_zero, add_assoc]
      rfl
    · have hi : shade s i = false := hg.2
      show charge s (t.map (Slice.shift i)) + _ = (0 : ℤ) + _ + ((1 + _ : ℕ) : ℤ) * _
      rw [charge_map_shift, hi]
      push_cast
      ring
    · show (0 : ℤ) + 0 + _ = (0 : ℤ) + _ + ((0 + _ : ℕ) : ℤ) * _
      rw [Nat.zero_add, add_zero, add_assoc]

namespace TangleB

variable {s : Bool} {a b k : ℕ}

/-- The charge of a tangle: the number of its caps with shaded inside minus the number of its
cups with unshaded inside, in any of its lists of slices. -/
def charge : TangleB L s a b → ℤ :=
  Quot.lift (fun w => PlanarAlgebraB.charge s w.1) fun _ _ h => charge_eq_of_step s h

/-- The identity tangle has charge `0`. -/
theorem charge_one : (1 : TangleB L s k k).charge = 0 :=
  rfl

/-- The charge is additive for stacking. -/
theorem charge_mul (T T' : TangleB L s k k) : (T * T').charge = T.charge + T'.charge := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  exact charge_append s w w'

/-- A string added on the right does not change the charge. -/
theorem charge_addStrand (T : TangleB L s a b) : T.addStrand.charge = T.charge := by
  obtain ⟨w, hw⟩ := T
  rfl

/-- A string added on the left does not change the charge. -/
theorem charge_addStrandLeft (T : TangleB L s a b) : T.addStrandLeft.charge = T.charge := by
  obtain ⟨w, hw⟩ := T
  show PlanarAlgebraB.charge (!s) (w.map (Slice.shift 1)) = PlanarAlgebraB.charge s w
  rw [charge_map_shift]
  show PlanarAlgebraB.charge (!(!s)) w = PlanarAlgebraB.charge s w
  rw [Bool.not_not]

/-- Closing a tangle with one string around the right adds one to the charge when the outer
region is unshaded, and subtracts one when it is shaded. -/
theorem charge_closeRight (T : TangleB L s 1 1) :
    T.closeRight.charge = T.charge + if s then -1 else 1 := by
  obtain ⟨w, hw⟩ := T
  show PlanarAlgebraB.charge s (Slice.cap 0 :: (w ++ [Slice.cup 0])) = PlanarAlgebraB.charge s w + _
  rw [charge_cons, charge_append, charge_cons, charge_nil]
  show (if (!s) then (1 : ℤ) else 0) + (PlanarAlgebraB.charge s w +
    ((if (!s) then (0 : ℤ) else -1) + 0)) = _
  cases s
  · simp
    ring
  · simp

/-- Closing a tangle with one string around the left subtracts one from the charge when its
outer region is unshaded, and adds one when it is shaded. -/
theorem charge_closeLeft (T : TangleB L s 1 1) :
    T.closeLeft.charge = T.charge + if s then 1 else -1 := by
  obtain ⟨w, hw⟩ := T
  show PlanarAlgebraB.charge (!s) (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) =
    PlanarAlgebraB.charge s w + _
  rw [charge_cons, charge_append, charge_cons, charge_nil, charge_map_shift]
  show (if (!(!s)) then (1 : ℤ) else 0) + (PlanarAlgebraB.charge (!(!s)) w +
    ((if (!(!s)) then (0 : ℤ) else -1) + 0)) = _
  rw [Bool.not_not]
  cases s
  · simp
  · simp
    ring

end TangleB

/-- Putting a tangle into the hole of an annular tangle adds a constant to its charge. -/
theorem AnnularTangle.exists_charge_act {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ c : ℤ, ∀ T : TangleB L false j j, (A.act T).charge = c + T.charge := by
  obtain ⟨w, hw, hj⟩ := A
  refine ⟨charge false w, ?_⟩
  rintro ⟨t, ht⟩
  show charge false (fill t w) = _
  rw [charge_fill t hw, hj, List.length_singleton, Nat.cast_one, one_mul]
  rfl

section Scalars

variable {K : Type*} [CommRing K]

/-- The unit `u` raised to the charge of a tangle: a multiplicative function of tangles. -/
noncomputable def chargeHom (u : Kˣ) (s : Bool) (k : ℕ) : TangleB L s k k →* K where
  toFun T := ((u ^ T.charge : Kˣ) : K)
  map_one' := by rw [TangleB.charge_one, zpow_zero, Units.val_one]
  map_mul' T T' := by rw [TangleB.charge_mul, zpow_add, Units.val_mul]

/-- The unit `u` raised to the charge, extended linearly to formal combinations of tangles: a
homomorphism of algebras to the scalars. -/
noncomputable def chargeFun (u : Kˣ) (k : ℕ) : MonoidAlgebra K (TangleB L false k k) →ₐ[K] K :=
  MonoidAlgebra.lift K K (TangleB L false k k) (chargeHom u false k)

/-- On the multiple `c` of a tangle `T`, the charge homomorphism takes the value
`c * u ^ T.charge`. -/
theorem chargeFun_single (u : Kˣ) (k : ℕ) (T : TangleB L false k k) (c : K) :
    chargeFun u k (MonoidAlgebra.single T c) = c * ((u ^ T.charge : Kˣ) : K) :=
  MonoidAlgebra.lift_single _ _ _

/-- On a tangle `T`, the charge homomorphism takes the value `u ^ T.charge`. -/
theorem chargeFun_of (u : Kˣ) (k : ℕ) (T : TangleB L false k k) :
    chargeFun u k (MonoidAlgebra.of K _ T) = ((u ^ T.charge : Kˣ) : K) :=
  MonoidAlgebra.lift_of _ _

/-- The charge homomorphism is onto the scalars. -/
theorem chargeFun_surjective (u : Kˣ) (k : ℕ) : Function.Surjective (chargeFun (L := L) u k) :=
  fun c => ⟨algebraMap K _ c, (chargeFun u k).commutes c⟩

/-- The values of a tangle and of the tangle with one more string on the right agree. -/
theorem chargeFun_addStrand (u : Kˣ) (k : ℕ) (T : TangleB L false k k) :
    chargeFun u (k + 1) (MonoidAlgebra.of K _ T.addStrand) =
      chargeFun u k (MonoidAlgebra.of K _ T) := by
  rw [chargeFun_of, chargeFun_of, TangleB.charge_addStrand]

/-- Surrounding a combination of tangles by an annular tangle multiplies its value by a
scalar. -/
theorem chargeFun_mapDomain_act (u : Kˣ) {j k : ℕ} (A : AnnularTangle L j k) :
    ∃ c : K, ∀ x : MonoidAlgebra K (TangleB L false j j),
      chargeFun u k (MonoidAlgebra.mapDomain A.act x) = c * chargeFun u j x := by
  obtain ⟨n, hn⟩ := A.exists_charge_act
  refine ⟨((u ^ n : Kˣ) : K), fun x => ?_⟩
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg, mul_add]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, chargeFun_single, chargeFun_single, hn, zpow_add,
      Units.val_mul]
    ring

/-- The kernels of the values are stable under surrounding by annular tangles. -/
theorem chargeFun_annular (u : Kˣ) {j k : ℕ} (A : AnnularTangle L j k)
    (x : MonoidAlgebra K (TangleB L false j j)) (h : chargeFun u j x = 0) :
    chargeFun u k (MonoidAlgebra.mapDomain A.act x) = 0 := by
  obtain ⟨c, hc⟩ := chargeFun_mapDomain_act u A
  rw [hc, h, mul_zero]

end Scalars

end PlanarAlgebraB
