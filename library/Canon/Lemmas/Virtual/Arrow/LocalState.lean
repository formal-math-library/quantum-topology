/-
Local data of a state near the crossings of a move, and formal sums of such data.
-/
import Canon.GaussDiagram.Reidemeister
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-!
# States near the crossings of a Reidemeister move

Near a move a state of an oriented diagram is given by finite data on the sides `((a, b), b')` of
the ends of the arrows that take part: the splice `δ` joins the sides, and `w z` is the signed cusp
met when the splice is left from `z`.  An arc `x — y` between two of these sides is contracted: the
two splices at its ends become one splice with the sum of the cusps, and the arc is left as a loop
of its own.  The sums over the states are then compared as formal sums of contracted data with
Laurent polynomials in `A` as coefficients.

* `Virtual.Arrow.contract`, `Virtual.Arrow.contractAll`: the contraction.
* `Virtual.Arrow.LocalTerms`: the formal sum of the states of finitely many arrows.
* `Virtual.Arrow.localValue_eq_of_sameCoeff`: formal sums with equal coefficients have equal
  values, whatever is substituted for `A` and for the contracted data.
-/

namespace Virtual.Arrow

variable {L : Type*} [DecidableEq L]

/-- The data `(δ, w)` with the arc from `x` to `y` contracted: `δ x` and `δ y` become partners,
with the cusps of the two splices added, and `x`, `y` become partners without cusp. -/
def contract (D : (L → L) × (L → ℤ)) (x y : L) : (L → L) × (L → ℤ) :=
  (fun z => Equiv.swap (D.1 x) y (D.1 (Equiv.swap (D.1 x) y z)),
    fun z => if z = x ∨ z = y then 0 else
      D.2 z + (if z = D.1 x then D.2 y else 0) + if z = D.1 y then D.2 x else 0)

/-- The data with the arcs of the list contracted one after the other. -/
def contractAll (D : (L → L) × (L → ℤ)) : List (L × L) → (L → L) × (L → ℤ)
  | [] => D
  | (x, y) :: ps => contractAll (contract D x y) ps

/-- The number of steps of `contractAll` in which the arc and one splice already form a loop. -/
def closedCount (D : (L → L) × (L → ℤ)) : List (L × L) → ℕ
  | [] => 0
  | (x, y) :: ps => (if D.1 x = y then 1 else 0) + closedCount (contract D x y) ps

/-- In every step of `contractAll` in which a loop closes, the loop has no cusp left. -/
def ClosedFlat (D : (L → L) × (L → ℤ)) : List (L × L) → Prop
  | [] => True
  | (x, y) :: ps => (D.1 x = y → D.2 x = 0) ∧ ClosedFlat (contract D x y) ps

/-- Whether every loop that closes in `contractAll` is free of cusps is decidable. -/
instance decidableClosedFlat : ∀ (ps : List (L × L)) (D : (L → L) × (L → ℤ)),
    Decidable (ClosedFlat D ps)
  | [], _ => inferInstanceAs (Decidable True)
  | (x, y) :: ps, D =>
    haveI := decidableClosedFlat ps (contract D x y)
    inferInstanceAs (Decidable ((D.1 x = y → D.2 x = 0) ∧ ClosedFlat (contract D x y) ps))

/-- The sides at the ends of `k` arrows. -/
abbrev Side (k : ℕ) : Type := (Fin k × Bool) × Bool

/-- The splice of a state `t` at `k` arrows: the other end of the arrow, on the other side of it
exactly where `t` respects the directions. -/
def localSplice {k : ℕ} (t : Fin k → ℤˣ) (z : Side k) : Side k :=
  ((z.1.1, !z.1.2), if t z.1.1 = 1 then !z.2 else z.2)

/-- The signed cusp met on leaving the splice of the state `t` from a side, for arrows with the
signs `e`: none where `t` respects the directions, and otherwise the sign of the arrow, negated
once at a head and once after an end. -/
def localCusp {k : ℕ} (e t : Fin k → ℤˣ) (z : Side k) : ℤ :=
  if t z.1.1 = 1 then 0 else
    (e z.1.1 : ℤ) * (if z.1.2 then -1 else 1) * (if z.2 then -1 else 1)

/-- The data of the state `t` at arrows with the signs `e`. -/
def localData {k : ℕ} (e t : Fin k → ℤˣ) : (Side k → Side k) × (Side k → ℤ) :=
  (localSplice t, localCusp e t)

/-- The data of arrows that are left out: the strands run straight on. -/
def straightData (k : ℕ) : (Side k → Side k) × (Side k → ℤ) :=
  (fun z => (z.1, !z.2), fun _ => 0)

/-- The data read in other positions: the end at the position `i` is the end `π i`. -/
def positionData {k : ℕ} (π : Equiv.Perm (Fin k × Bool))
    (D : (Side k → Side k) × (Side k → ℤ)) : (Side k → Side k) × (Side k → ℤ) :=
  (fun z => (π.symm (D.1 (π z.1, z.2)).1, (D.1 (π z.1, z.2)).2), fun z => D.2 (π z.1, z.2))

/-- The exponent of `A` of the state `t` at arrows with the signs `e`. -/
def localExponent {k : ℕ} (e t : Fin k → ℤˣ) : ℤ :=
  ((List.finRange k).map fun a => (t a : ℤ) * (e a : ℤ)).sum

/-- The exponent of `A` is the sum over the arrows of the products of state and sign. -/
theorem localExponent_eq {k : ℕ} (e t : Fin k → ℤˣ) :
    localExponent e t = ∑ a, (t a : ℤ) * (e a : ℤ) := by
  simp [localExponent, Fin.sum_univ_def]

/-- All states of `k` arrows. -/
def stateList : (k : ℕ) → List (Fin k → ℤˣ)
  | 0 => [Fin.elim0]
  | k + 1 => (stateList k).flatMap fun t => [Fin.cons 1 t, Fin.cons (-1) t]

/-- Summing over the list of states is summing over all states. -/
theorem sum_stateList {M : Type*} [AddCommMonoid M] :
    ∀ {k : ℕ} (f : (Fin k → ℤˣ) → M), ((stateList k).map f).sum = ∑ t, f t
  | 0, f => by
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    simp [stateList]
  | k + 1, f => by
    rw [← (Fin.consEquiv fun _ => ℤˣ).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
      ← sum_stateList (k := k)]
    have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    simp [stateList, hu, List.flatMap_def, List.map_flatten, List.sum_flatten, Function.comp_def,
      Fin.consEquiv]

/-- A state of arrows with its exponent of `A`, the number of loops that closed and the contracted
data. -/
abbrev LocalTerm (k : ℕ) : Type := ℤ × ℕ × ((Side k → Side k) × (Side k → ℤ))

/-- The contracted states of data `D t` along the arcs `ps`. -/
def LocalTerms {k : ℕ} (p : (Fin k → ℤˣ) → ℤ)
    (D : (Fin k → ℤˣ) → (Side k → Side k) × (Side k → ℤ)) (ps : List (Side k × Side k)) :
    List (LocalTerm k) :=
  (stateList k).map fun t => (p t, closedCount (D t) ps, contractAll (D t) ps)

/-- The exponents and coefficients of the `n`-th power of `-A ^ 2 - A ^ (-2)`. -/
def loopPowerTerms : ℕ → List (ℤ × ℤ)
  | 0 => [(0, 1)]
  | n + 1 => (loopPowerTerms n).flatMap fun q => [(q.1 + 2, -q.2), (q.1 - 2, -q.2)]

/-- All sides of `k` arrows. -/
def sideList (k : ℕ) : List (Side k) :=
  (List.finRange k).flatMap fun a =>
    [((a, false), false), ((a, false), true), ((a, true), false), ((a, true), true)]

/-- Every side is in the list of sides. -/
theorem mem_sideList {k : ℕ} (z : Side k) : z ∈ sideList k := by
  obtain ⟨⟨a, b⟩, b'⟩ := z
  cases b <;> cases b' <;> simp [sideList]

/-- The table of the data. -/
def dataTable {k : ℕ} (D : (Side k → Side k) × (Side k → ℤ)) : List (Side k × ℤ) :=
  (sideList k).map fun z => (D.1 z, D.2 z)

/-- Data with the same table are equal. -/
theorem dataTable_injective {k : ℕ} : Function.Injective (dataTable (k := k)) := by
  intro D D' h
  have h' : ∀ z, (D.1 z, D.2 z) = (D'.1 z, D'.2 z) :=
    fun z => (List.map_inj_left.1 h) z (mem_sideList z)
  exact Prod.ext (funext fun z => congrArg Prod.fst (h' z))
    (funext fun z => congrArg Prod.snd (h' z))

/-- The monomials of a formal sum of contracted states, the powers of `-A ^ 2 - A ^ (-2)`
expanded. -/
def expandTerms {k : ℕ} (l : List (LocalTerm k)) : List ((List (Side k × ℤ) × ℤ) × ℤ) :=
  l.flatMap fun x => (loopPowerTerms x.2.1).map fun q => ((dataTable x.2.2, x.1 + q.1), q.2)

/-- The coefficient of a monomial in a list of monomials. -/
def coeffOf {ι : Type*} [DecidableEq ι] (l : List (ι × ℤ)) (i : ι) : ℤ :=
  (l.map fun m => if m.1 = i then m.2 else 0).sum

/-- Two lists of monomials have the same coefficients. -/
def SameCoeff {ι : Type*} [DecidableEq ι] (l l' : List (ι × ℤ)) : Prop :=
  ∀ m ∈ l ++ l', coeffOf l m.1 = coeffOf l' m.1

/-- Whether two lists of monomials have the same coefficients is decidable. -/
instance decidableSameCoeff {ι : Type*} [DecidableEq ι] (l l' : List (ι × ℤ)) :
    Decidable (SameCoeff l l') := by
  unfold SameCoeff; infer_instance

/-- Lists of monomials with the same coefficients have the same sum, whatever is substituted for
the monomials. -/
theorem SameCoeff.sum_eq {ι R : Type*} [DecidableEq ι] [AddCommGroup R]
    {l l' : List (ι × ℤ)} (h : SameCoeff l l') (g : ι → R) :
    (l.map fun m => m.2 • g m.1).sum = (l'.map fun m => m.2 • g m.1).sum := by
  classical
  let toFun : List (ι × ℤ) → ι →₀ ℤ := fun r => (r.map fun m => Finsupp.single m.1 m.2).sum
  have happ : ∀ (r : List (ι × ℤ)) i, toFun r i = coeffOf r i := by
    intro r i
    induction r with
    | nil => rfl
    | cons m r ih =>
      have h1 : toFun (m :: r) i = Finsupp.single m.1 m.2 i + toFun r i := rfl
      rw [h1, ih, Finsupp.single_apply]
      rfl
  have heq : toFun l = toFun l' := by
    ext i
    rw [happ, happ]
    by_cases hi : ∃ m ∈ l ++ l', m.1 = i
    · obtain ⟨m, hm, rfl⟩ := hi
      exact h m hm
    · push Not at hi
      simp only [List.mem_append] at hi
      have hz : ∀ r : List (ι × ℤ), (∀ m ∈ r, m.1 ≠ i) → coeffOf r i = 0 := fun r hr =>
        List.sum_eq_zero fun x hx => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
          exact if_neg (hr m hm)
      rw [hz l fun m hm => hi m (Or.inl hm), hz l' fun m hm => hi m (Or.inr hm)]
  have hsum : ∀ r : List (ι × ℤ),
      (toFun r).sum (fun i c => c • g i) = (r.map fun m => m.2 • g m.1).sum := by
    intro r
    induction r with
    | nil => exact Finsupp.sum_zero_index
    | cons m r ih =>
      have h1 : toFun (m :: r) = Finsupp.single m.1 m.2 + toFun r := rfl
      rw [h1, Finsupp.sum_add_index' (fun i => zero_smul ℤ (g i)) (fun i a b => add_smul a b _),
        Finsupp.sum_single_index (zero_smul ℤ (g m.1)), ih]
      rfl
  rw [← hsum, ← hsum, heq]

variable {R : Type*} [CommRing R]

/-- The value `-u ^ 2 - u ^ (-2)` of a closed loop, for the unit `u` substituted for `A`. -/
def loopValue (u : Rˣ) : R := -((u ^ (2 : ℤ) : Rˣ) : R) - ((u ^ (-2 : ℤ) : Rˣ) : R)

/-- The expansion of the powers of the value of a loop. -/
theorem sum_loopPowerTerms (u : Rˣ) (n : ℕ) :
    ((loopPowerTerms n).map fun q => q.2 • ((u ^ q.1 : Rˣ) : R)).sum = loopValue u ^ n := by
  induction n with
  | zero => simp [loopPowerTerms]
  | succ n ih =>
    have hstep : ∀ q : ℤ × ℤ,
        (-q.2) • ((u ^ (q.1 + 2) : Rˣ) : R) + (-q.2) • ((u ^ (q.1 - 2) : Rˣ) : R) =
          (q.2 • ((u ^ q.1 : Rˣ) : R)) * loopValue u := by
      intro q
      simp only [loopValue, sub_eq_add_neg, zpow_add, Units.val_mul, zsmul_eq_mul, Int.cast_neg]
      ring
    rw [pow_succ, ← ih, ← List.sum_map_mul_right]
    simp only [loopPowerTerms, List.flatMap_def, List.map_flatten, List.sum_flatten,
      List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hstep]

/-- The value of a formal sum of contracted states, for a unit `u` substituted for `A` and a
value `F` of contracted data. -/
def localValue {k : ℕ} (u : Rˣ) (F : (Side k → Side k) × (Side k → ℤ) → R)
    (l : List (LocalTerm k)) : R :=
  (l.map fun x => ((u ^ x.1 : Rˣ) : R) * loopValue u ^ x.2.1 * F x.2.2).sum

/-- The value of a formal sum of contracted states is that of its monomials. -/
theorem localValue_eq_expandTerms {k : ℕ} (u : Rˣ)
    (F : (Side k → Side k) × (Side k → ℤ) → R) (l : List (LocalTerm k)) :
    localValue u F l = ((expandTerms l).map fun m =>
      m.2 • (((u ^ m.1.2 : Rˣ) : R) * Function.extend dataTable F 0 m.1.1)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 : localValue u F (x :: l) =
        ((u ^ x.1 : Rˣ) : R) * loopValue u ^ x.2.1 * F x.2.2 + localValue u F l := rfl
    have hx : ∀ q : ℤ × ℤ, q.2 • (((u ^ (x.1 + q.1) : Rˣ) : R) * F x.2.2) =
        ((u ^ x.1 : Rˣ) : R) * F x.2.2 * (q.2 • ((u ^ q.1 : Rˣ) : R)) := by
      intro q
      simp only [zpow_add, Units.val_mul, zsmul_eq_mul]
      ring
    rw [h1, ih]
    simp only [expandTerms, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, dataTable_injective.extend_apply, hx, List.sum_map_mul_left,
      sum_loopPowerTerms]
    ring

/-- Formal sums of contracted states with the same coefficients have the same value. -/
theorem localValue_eq_of_sameCoeff {k : ℕ} {l l' : List (LocalTerm k)}
    (h : SameCoeff (expandTerms l) (expandTerms l')) (u : Rˣ)
    (F : (Side k → Side k) × (Side k → ℤ) → R) : localValue u F l = localValue u F l' := by
  rw [localValue_eq_expandTerms, localValue_eq_expandTerms]
  exact h.sum_eq fun i : List (Side k × ℤ) × ℤ =>
    ((u ^ i.2 : Rˣ) : R) * Function.extend dataTable F 0 i.1

/-- The value of the contracted states as a sum over all states. -/
theorem localValue_localTerms {k : ℕ} (u : Rˣ) (F : (Side k → Side k) × (Side k → ℤ) → R)
    (p : (Fin k → ℤˣ) → ℤ) (D : (Fin k → ℤˣ) → (Side k → Side k) × (Side k → ℤ))
    (ps : List (Side k × Side k)) :
    localValue u F (LocalTerms p D ps) =
      ∑ t, ((u ^ p t : Rˣ) : R) * loopValue u ^ closedCount (D t) ps * F (contractAll (D t) ps) := by
  rw [← sum_stateList]
  simp [localValue, LocalTerms, Function.comp_def]

end Virtual.Arrow
