/-
The closed curves of a plat: pairs of places, base pairs and the order of the strands.
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Iterate

/-!
# The closed curves of a plat

Let `2 * n` strands run from a bottom line to a top line, the strand that starts at the bottom
place `b` ending at the top place `τ b`.  The places `2 * j` and `2 * j + 1` form the pair `j`.
At the top the two strands that end at the places of a pair are joined by a cap, and at the
bottom the two strands that start at the places of a pair are joined by a cup.  When `τ` keeps
the parity of the places, the strands, caps and cups form closed curves on which the strands at
even places run upwards and the strands at odd places run downwards.

A closed curve runs up the strand that starts at the even place of the bottom pair `j`, over a
cap, down the partner strand, and through the cup of the bottom pair `rho τ j`, where it goes on.
A family `f` of bottom pairs, one on each closed curve, numbers the closed curves
(`Plat.IsBase`), and the closed curve number `i` runs through the strands in the order
`Plat.edgeOrder τ f i` (strands named by their bottom places) or `Plat.order τ f i` (strands
named by their top places).

## Main definitions

* `Plat.even`, `Plat.odd`, `Plat.slot`, `Plat.partner`: the places of a pair, the pair of a place,
  the other place of its pair; `Plat.isUp`: the strands at even places run upwards.
* `Plat.rho`: the map of the bottom pairs along the closed curves.
* `Plat.IsBase`: `τ` keeps the parity, and every bottom pair lies on the closed curve of exactly
  one of the base pairs `f i`.
* `Plat.period`, `Plat.edgeOrder`, `Plat.order`, `Plat.edgeComp`, `Plat.comp`, `Plat.edgeSucc`.

## Main results

* `Plat.IsBase.mem_edgeOrder_iff`, `Plat.IsBase.nodup_edgeOrder`, `Plat.IsBase.mem_order_iff`,
  `Plat.IsBase.nodup_order`: the lists of the closed curves share the strands among them.
* `Plat.IsBase.formPerm_edgeOrder`: the strand after a strand on its closed curve.
* `Plat.IsBase.exists_cap`, `Plat.IsBase.exists_cup`: the two strands of a cap follow each other
  in the list of their closed curve, and so do, cyclically, the two strands of a cup.
-/

namespace StrandChord

namespace Plat

variable {n k : ℕ}

/-- The even place of the pair `j`. -/
def even (j : Fin n) : Fin (2 * n) := ⟨2 * j.val, by omega⟩

/-- The odd place of the pair `j`. -/
def odd (j : Fin n) : Fin (2 * n) := ⟨2 * j.val + 1, by omega⟩

/-- The pair of a place. -/
def slot (a : Fin (2 * n)) : Fin n := ⟨a.val / 2, by omega⟩

@[simp]
theorem val_even (j : Fin n) : (even j).val = 2 * j.val := rfl

@[simp]
theorem val_odd (j : Fin n) : (odd j).val = 2 * j.val + 1 := rfl

@[simp]
theorem val_slot (a : Fin (2 * n)) : (slot a).val = a.val / 2 := rfl

@[simp]
theorem slot_even (j : Fin n) : slot (even j) = j :=
  Fin.ext (by simp)

@[simp]
theorem slot_odd (j : Fin n) : slot (odd j) = j :=
  Fin.ext (by simp only [val_slot, val_odd]; omega)

/-- An even place is the even place of its pair. -/
theorem even_slot {a : Fin (2 * n)} (h : a.val % 2 = 0) : even (slot a) = a :=
  Fin.ext (by simp only [val_even, val_slot]; omega)

/-- An odd place is the odd place of its pair. -/
theorem odd_slot {a : Fin (2 * n)} (h : a.val % 2 = 1) : odd (slot a) = a :=
  Fin.ext (by simp only [val_odd, val_slot]; omega)

theorem even_injective : Function.Injective (even (n := n)) := fun i j h => by
  have := congrArg slot h
  simpa using this

theorem odd_injective : Function.Injective (odd (n := n)) := fun i j h => by
  have := congrArg slot h
  simpa using this

/-- An even place is not an odd place. -/
theorem even_ne_odd (i j : Fin n) : even i ≠ odd j := fun h => by
  have := congrArg Fin.val h
  simp only [val_even, val_odd] at this
  omega

/-- The strands at even places run upwards along the closed curves of a plat. -/
def isUp (a : Fin (2 * n)) : Bool :=
  decide (a.val % 2 = 0)

@[simp]
theorem isUp_even (j : Fin n) : isUp (even j) = true := by
  simp [isUp]

@[simp]
theorem isUp_odd (j : Fin n) : isUp (odd j) = false := by
  simp [isUp]

/-- A permutation that keeps the parity of the places keeps the direction of the strands. -/
theorem isUp_apply {τ : Equiv.Perm (Fin (2 * n))} (hτ : ∀ a, (τ a).val % 2 = a.val % 2)
    (a : Fin (2 * n)) : isUp (τ a) = isUp a := by
  unfold isUp
  rw [hτ a]

/-- The other place of the pair of a place. -/
def partner (a : Fin (2 * n)) : Fin (2 * n) :=
  if a.val % 2 = 0 then odd (slot a) else even (slot a)

@[simp]
theorem partner_even (j : Fin n) : partner (even j) = odd j := by
  unfold partner
  rw [if_pos (by simp), slot_even]

@[simp]
theorem partner_odd (j : Fin n) : partner (odd j) = even j := by
  unfold partner
  rw [if_neg (by simp only [val_odd]; omega), slot_odd]

@[simp]
theorem partner_partner (a : Fin (2 * n)) : partner (partner a) = a := by
  rcases Nat.mod_two_eq_zero_or_one a.val with h | h
  · rw [← even_slot h, partner_even, partner_odd]
  · rw [← odd_slot h, partner_odd, partner_even]

theorem partner_injective : Function.Injective (partner (n := n)) :=
  Function.LeftInverse.injective partner_partner

/-- The partner of an even place is odd. -/
theorem val_partner_of_even {a : Fin (2 * n)} (h : a.val % 2 = 0) : (partner a).val % 2 = 1 := by
  rw [← even_slot h, partner_even, val_odd]
  omega

/-- The partner of an odd place is even. -/
theorem val_partner_of_odd {a : Fin (2 * n)} (h : a.val % 2 = 1) : (partner a).val % 2 = 0 := by
  rw [← odd_slot h, partner_odd, val_even]
  omega

/-- The map of the bottom pairs along the closed curves of a plat: up the strand that starts at
the even place of the pair `j`, over the cap at its top, down the partner strand; the pair of the
bottom place where this strand arrives is `rho τ j`. -/
def rho (τ : Equiv.Perm (Fin (2 * n))) (j : Fin n) : Fin n :=
  slot (τ.symm (partner (τ (even j))))

section Parity

variable {τ : Equiv.Perm (Fin (2 * n))} (hτ : ∀ a, (τ a).val % 2 = a.val % 2)

include hτ

/-- The inverse of a permutation that keeps the parity of the places keeps it. -/
theorem val_symm_mod_two (a : Fin (2 * n)) : (τ.symm a).val % 2 = a.val % 2 := by
  have := hτ (τ.symm a)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- The strand that starts at an even place ends at the even place of a pair. -/
theorem even_slot_apply_even (j : Fin n) : even (slot (τ (even j))) = τ (even j) :=
  even_slot (by rw [hτ, val_even]; omega)

/-- The strand that starts at an odd place ends at the odd place of a pair. -/
theorem odd_slot_apply_odd (j : Fin n) : odd (slot (τ (odd j))) = τ (odd j) :=
  odd_slot (by rw [hτ, val_odd]; omega)

/-- The strand joined by a cap to the strand from the even place of the pair `j` starts at the
odd place of the pair `rho τ j`. -/
theorem odd_rho (j : Fin n) : odd (rho τ j) = τ.symm (partner (τ (even j))) := by
  unfold rho
  refine odd_slot ?_
  rw [val_symm_mod_two hτ]
  exact val_partner_of_even (by rw [hτ, val_even]; omega)

/-- The strand from the odd place of the pair `rho τ j` ends at the partner of the top place of
the strand from the even place of the pair `j`. -/
theorem apply_odd_rho (j : Fin n) : τ (odd (rho τ j)) = partner (τ (even j)) := by
  rw [odd_rho hτ, Equiv.apply_symm_apply]

/-- The map of the bottom pairs along the closed curves is one-to-one. -/
theorem rho_injective : Function.Injective (rho τ) := fun i j h => by
  have h1 := congrArg odd h
  rw [odd_rho hτ, odd_rho hτ] at h1
  exact even_injective (τ.injective (partner_injective (τ.symm.injective h1)))

/-- Every bottom pair comes back to itself along its closed curve. -/
theorem mem_periodicPts_rho (j : Fin n) : j ∈ Function.periodicPts (rho τ) :=
  (rho_injective hτ).mem_periodicPts j

end Parity

/-- The base pairs of the closed curves of a plat: the permutation `τ` of the places keeps their
parity, and every bottom pair lies on the closed curve of exactly one of the pairs `f i`. -/
structure IsBase (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n) : Prop where
  /-- The strands that start at even places end at even places. -/
  parity : ∀ a, (τ a).val % 2 = a.val % 2
  /-- Every bottom pair lies on the closed curve of exactly one base pair. -/
  existsUnique : ∀ j : Fin n, ∃! i : Fin k, ∃ m : ℕ, (rho τ)^[m] (f i) = j

/-- The number of bottom pairs on the closed curve number `i`; the curve has twice as many
strands, and as many caps and cups. -/
noncomputable def period (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n) (i : Fin k) : ℕ :=
  Function.minimalPeriod (rho τ) (f i)

/-- The strands of the closed curve number `i`, named by their bottom places, in the order in
which the curve runs through them: up the strand from the even place of the base pair, down the
strand to the odd place of the next pair, up the strand from the even place of that pair, and
so on. -/
noncomputable def edgeOrder (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n) (i : Fin k) :
    List (Fin (2 * n)) :=
  (List.iterate (rho τ) (f i) (period τ f i)).flatMap fun j => [even j, odd (rho τ j)]

/-- The strands of the closed curve number `i`, named by their top places, in the order in
which the curve runs through them. -/
noncomputable def order (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n) (i : Fin k) :
    List (Fin (2 * n)) :=
  (edgeOrder τ f i).map τ

/-- The strand after a strand on its closed curve, the strands named by their bottom places:
after a strand going up comes the strand joined to it by a cap, after a strand going down the
strand joined to it by a cup. -/
def edgeSucc (τ : Equiv.Perm (Fin (2 * n))) (e : Fin (2 * n)) : Fin (2 * n) :=
  if e.val % 2 = 0 then odd (rho τ (slot e)) else partner e

section Lists

variable {α β : Type*}

/-- The length of a list of pairs written out. -/
theorem length_flatMap_pair (g h : α → β) (l : List α) :
    (l.flatMap fun j => [g j, h j]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons,
      List.length_cons, List.length_nil]
    omega

/-- The entries at the even places of a list of pairs written out. -/
theorem getElem_flatMap_pair_even (g h : α → β) (l : List α) (m : ℕ) (hm : m < l.length)
    (hm' : 2 * m < (l.flatMap fun j => [g j, h j]).length) :
    (l.flatMap fun j => [g j, h j])[2 * m] = g l[m] := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a l ih =>
    rcases m with _ | m
    · simp
    · have hl : m < l.length := by simpa using hm
      have hl' : 2 * m < (l.flatMap fun j => [g j, h j]).length := by
        rw [length_flatMap_pair]
        omega
      have := ih m hl hl'
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_cons, List.length_nil]
      have e : 2 * (m + 1) - (0 + 1 + 1) = 2 * m := by omega
      simp only [e]
      exact this

/-- The entries at the odd places of a list of pairs written out. -/
theorem getElem_flatMap_pair_odd (g h : α → β) (l : List α) (m : ℕ) (hm : m < l.length)
    (hm' : 2 * m + 1 < (l.flatMap fun j => [g j, h j]).length) :
    (l.flatMap fun j => [g j, h j])[2 * m + 1] = h l[m] := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a l ih =>
    rcases m with _ | m
    · simp
    · have hl : m < l.length := by simpa using hm
      have hl' : 2 * m + 1 < (l.flatMap fun j => [g j, h j]).length := by
        rw [length_flatMap_pair]
        omega
      have := ih m hl hl'
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      have e : 2 * (m + 1) + 1 - (0 + 1 + 1) = 2 * m + 1 := by omega
      simp only [e]
      exact this

end Lists

variable (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n)

/-- A closed curve has twice as many strands as bottom pairs. -/
theorem length_edgeOrder (i : Fin k) : (edgeOrder τ f i).length = 2 * period τ f i := by
  unfold edgeOrder
  rw [length_flatMap_pair, List.length_iterate]

theorem length_order (i : Fin k) : (order τ f i).length = 2 * period τ f i := by
  unfold order
  rw [List.length_map, length_edgeOrder]

/-- The strand number `2 * m` of a closed curve goes up from the even place of the `m`-th pair
of the curve. -/
theorem getElem_edgeOrder_even (i : Fin k) (m : ℕ) (hm : m < period τ f i)
    (hm' : 2 * m < (edgeOrder τ f i).length) :
    (edgeOrder τ f i)[2 * m] = even ((rho τ)^[m] (f i)) := by
  refine (getElem_flatMap_pair_even (fun j => even j) (fun j => odd (rho τ j))
    (List.iterate (rho τ) (f i) (period τ f i)) m (by rw [List.length_iterate]; exact hm)
    hm').trans ?_
  simp only [List.getElem_iterate]

/-- The strand number `2 * m + 1` of a closed curve goes down to the odd place of the next
pair of the curve. -/
theorem getElem_edgeOrder_odd (i : Fin k) (m : ℕ) (hm : m < period τ f i)
    (hm' : 2 * m + 1 < (edgeOrder τ f i).length) :
    (edgeOrder τ f i)[2 * m + 1] = odd ((rho τ)^[m + 1] (f i)) := by
  refine (getElem_flatMap_pair_odd (fun j => even j) (fun j => odd (rho τ j))
    (List.iterate (rho τ) (f i) (period τ f i)) m (by rw [List.length_iterate]; exact hm)
    hm').trans ?_
  simp only [List.getElem_iterate, Function.iterate_succ_apply']

/-- The strand number `q` of a closed curve, named by its top place. -/
theorem getElem_order (i : Fin k) (q : ℕ) (hq : q < (order τ f i).length) :
    (order τ f i)[q] =
      τ ((edgeOrder τ f i)[q]'(by rw [length_order] at hq; rw [length_edgeOrder]; exact hq)) :=
  List.getElem_map _

/-- The strands of a closed curve: those going up from the even places of its pairs and those
going down to the odd places of its pairs. -/
theorem mem_edgeOrder {i : Fin k} {e : Fin (2 * n)} :
    e ∈ edgeOrder τ f i ↔
      ∃ m < period τ f i, e = even ((rho τ)^[m] (f i)) ∨ e = odd ((rho τ)^[m + 1] (f i)) := by
  unfold edgeOrder
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iterate.mp hj
    refine ⟨m, hm, ?_⟩
    rw [Function.iterate_succ_apply']
    simpa using he
  · rintro ⟨m, hm, he⟩
    refine ⟨(rho τ)^[m] (f i), List.mem_iterate.mpr ⟨m, hm, rfl⟩, ?_⟩
    rw [Function.iterate_succ_apply'] at he
    simpa using he

namespace IsBase

variable {τ f} (hf : IsBase τ f)

include hf

/-- Every closed curve has a pair. -/
theorem period_pos (i : Fin k) : 0 < period τ f i :=
  Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_rho hf.parity (f i))

/-- A pair on the closed curve of a base pair is reached in fewer steps than the curve has
pairs. -/
theorem exists_lt_period {i : Fin k} {j : Fin n} (h : ∃ m, (rho τ)^[m] (f i) = j) :
    ∃ m < period τ f i, (rho τ)^[m] (f i) = j := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨m % period τ f i, Nat.mod_lt _ (hf.period_pos i),
    Function.iterate_mod_minimalPeriod_eq⟩

/-- The closed curve of a strand, the strands named by their bottom places. -/
noncomputable def edgeComp (e : Fin (2 * n)) : Fin k :=
  (hf.existsUnique (slot e)).exists.choose

/-- The closed curve of a strand, the strands named by their top places. -/
noncomputable def comp (a : Fin (2 * n)) : Fin k :=
  hf.edgeComp (τ.symm a)

theorem edgeComp_spec (e : Fin (2 * n)) : ∃ m, (rho τ)^[m] (f (hf.edgeComp e)) = slot e :=
  (hf.existsUnique (slot e)).exists.choose_spec

theorem edgeComp_eq {e : Fin (2 * n)} {i : Fin k} (h : ∃ m, (rho τ)^[m] (f i) = slot e) :
    hf.edgeComp e = i :=
  (hf.existsUnique (slot e)).unique (hf.edgeComp_spec e) h

/-- A strand lies in the list of its closed curve and in no other. -/
theorem mem_edgeOrder_iff (e : Fin (2 * n)) (i : Fin k) :
    e ∈ edgeOrder τ f i ↔ hf.edgeComp e = i := by
  rw [mem_edgeOrder]
  constructor
  · rintro ⟨m, -, rfl | rfl⟩
    · exact hf.edgeComp_eq ⟨m, by rw [slot_even]⟩
    · exact hf.edgeComp_eq ⟨m + 1, by rw [slot_odd]⟩
  · rintro rfl
    obtain ⟨m, hm, hms⟩ := hf.exists_lt_period (hf.edgeComp_spec e)
    rcases Nat.mod_two_eq_zero_or_one e.val with h | h
    · exact ⟨m, hm, Or.inl (by rw [hms, even_slot h])⟩
    · rcases m with _ | m
      · refine ⟨period τ f (hf.edgeComp e) - 1, Nat.sub_lt (hf.period_pos _) Nat.one_pos,
          Or.inr ?_⟩
        rw [Nat.sub_add_cancel (hf.period_pos _)]
        have : (rho τ)^[period τ f (hf.edgeComp e)] (f (hf.edgeComp e)) = f (hf.edgeComp e) :=
          Function.iterate_minimalPeriod
        rw [this]
        rw [Function.iterate_zero, id] at hms
        rw [hms, odd_slot h]
      · exact ⟨m, by omega, Or.inr (by rw [hms, odd_slot h])⟩

/-- The list of a closed curve does not repeat a strand. -/
theorem nodup_edgeOrder (i : Fin k) : (edgeOrder τ f i).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  simp only at hab
  have hlen := length_edgeOrder τ f i
  have hp := hf.period_pos i
  have key : ∀ m m', m < period τ f i → m' < period τ f i →
      (rho τ)^[m] (f i) = (rho τ)^[m'] (f i) → m = m' := fun m m' hm hm' h =>
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hm hm').mp h
  have key' : ∀ m m', m < period τ f i → m' < period τ f i →
      (rho τ)^[m + 1] (f i) = (rho τ)^[m' + 1] (f i) → m = m' := fun m m' hm hm' h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact key m m' hm hm' (rho_injective hf.parity h)
  ext
  simp only
  obtain ⟨m, rfl | rfl⟩ : ∃ m, a = 2 * m ∨ a = 2 * m + 1 := ⟨a / 2, by omega⟩ <;>
  obtain ⟨m', rfl | rfl⟩ : ∃ m', b = 2 * m' ∨ b = 2 * m' + 1 := ⟨b / 2, by omega⟩
  · rw [getElem_edgeOrder_even τ f i m (by omega), getElem_edgeOrder_even τ f i m' (by omega)]
      at hab
    rw [key m m' (by omega) (by omega) (even_injective hab)]
  · rw [getElem_edgeOrder_even τ f i m (by omega), getElem_edgeOrder_odd τ f i m' (by omega)]
      at hab
    exact absurd hab (even_ne_odd _ _)
  · rw [getElem_edgeOrder_odd τ f i m (by omega), getElem_edgeOrder_even τ f i m' (by omega)]
      at hab
    exact absurd hab.symm (even_ne_odd _ _)
  · rw [getElem_edgeOrder_odd τ f i m (by omega), getElem_edgeOrder_odd τ f i m' (by omega)]
      at hab
    rw [key' m m' (by omega) (by omega) (odd_injective hab)]

/-- A strand, named by its top place, lies in the list of its closed curve and in no other. -/
theorem mem_order_iff (a : Fin (2 * n)) (i : Fin k) : a ∈ order τ f i ↔ hf.comp a = i := by
  unfold order comp
  rw [← hf.mem_edgeOrder_iff, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, Equiv.apply_symm_apply _ _⟩

/-- The list of a closed curve, the strands named by their top places, does not repeat a
strand. -/
theorem nodup_order (i : Fin k) : (order τ f i).Nodup :=
  (hf.nodup_edgeOrder i).map τ.injective

theorem comp_apply (e : Fin (2 * n)) : hf.comp (τ e) = hf.edgeComp e := by
  unfold comp
  rw [Equiv.symm_apply_apply]

/-- The strand after a strand in the cyclic order of the list of its closed curve. -/
theorem formPerm_edgeOrder_of_mem {i : Fin k} {e : Fin (2 * n)} (hmem : e ∈ edgeOrder τ f i) :
    (edgeOrder τ f i).formPerm e = edgeSucc τ e := by
  have hnd := hf.nodup_edgeOrder i
  have hlen := length_edgeOrder τ f i
  have hp := hf.period_pos i
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hmem
  rw [List.formPerm_apply_getElem _ hnd a ha]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, a = 2 * m ∨ a = 2 * m + 1 := ⟨a / 2, by omega⟩
  · have e1 : (2 * m + 1) % (edgeOrder τ f i).length = 2 * m + 1 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [e1]
    rw [getElem_edgeOrder_odd τ f i m (by omega), getElem_edgeOrder_even τ f i m (by omega)]
    unfold edgeSucc
    rw [if_pos (by simp), slot_even, Function.iterate_succ_apply']
  · rw [getElem_edgeOrder_odd τ f i m (by omega)]
    unfold edgeSucc
    rw [if_neg (by simp only [val_odd]; omega), partner_odd]
    by_cases hm : m + 1 < period τ f i
    · have e1 : (2 * m + 1 + 1) % (edgeOrder τ f i).length = 2 * (m + 1) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [e1]
      rw [getElem_edgeOrder_even τ f i (m + 1) hm]
    · have hm' : m + 1 = period τ f i := by omega
      have e1 : (2 * m + 1 + 1) % (edgeOrder τ f i).length = 2 * 0 := by
        rw [hlen, ← hm']
        have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [this, Nat.mod_self]
      simp only [e1]
      rw [getElem_edgeOrder_even τ f i 0 hp, hm']
      have : (rho τ)^[period τ f i] (f i) = f i := Function.iterate_minimalPeriod
      rw [this]
      rfl

/-- The strand after a strand in the cyclic order of the list of its closed curve. -/
theorem formPerm_edgeOrder (e : Fin (2 * n)) :
    (edgeOrder τ f (hf.edgeComp e)).formPerm e = edgeSucc τ e :=
  hf.formPerm_edgeOrder_of_mem ((hf.mem_edgeOrder_iff e _).mpr rfl)

/-- The strand number `2 * m` of a closed curve, named by its top place, ends at the even place
of a pair, and the strand number `2 * m + 1` ends at the odd place of the same pair: they are
joined by a cap. -/
theorem getElem_order_odd (i : Fin k) (m : ℕ) (hm : m < period τ f i)
    (hm' : 2 * m + 1 < (order τ f i).length) :
    (order τ f i)[2 * m + 1] = partner ((order τ f i)[2 * m]) := by
  rw [getElem_order, getElem_order, getElem_edgeOrder_odd τ f i m hm,
    getElem_edgeOrder_even τ f i m hm, Function.iterate_succ_apply', apply_odd_rho hf.parity]

/-- The two strands that end at the places of a pair follow each other in the list of their
closed curve, the one that ends at the even place first. -/
theorem exists_cap (k₀ : Fin n) :
    ∃ (i : Fin k) (q : ℕ) (hq : q + 1 < (order τ f i).length),
      (order τ f i)[q] = even k₀ ∧ (order τ f i)[q + 1] = odd k₀ := by
  have hpar : (τ.symm (even k₀)).val % 2 = 0 := by
    rw [val_symm_mod_two hf.parity, val_even]
    omega
  obtain ⟨m, hm, hms⟩ := hf.exists_lt_period (hf.edgeComp_spec (τ.symm (even k₀)))
  have hlen := length_order τ f (hf.edgeComp (τ.symm (even k₀)))
  have h0 : (order τ f (hf.edgeComp (τ.symm (even k₀))))[2 * m]'(by omega) = even k₀ := by
    rw [getElem_order, getElem_edgeOrder_even τ f _ m hm, hms, even_slot hpar,
      Equiv.apply_symm_apply]
  refine ⟨_, 2 * m, by omega, h0, ?_⟩
  rw [hf.getElem_order_odd _ m hm, h0, partner_even]

/-- The two strands that start at the places of a pair follow each other, cyclically, in the
list of their closed curve, the one that starts at the odd place first. -/
theorem exists_cup (k₀ : Fin n) :
    ∃ (i : Fin k) (q : ℕ) (hq : q < (order τ f i).length),
      (order τ f i)[q] = τ (odd k₀) ∧
        (order τ f i)[(q + 1) % (order τ f i).length]'(Nat.mod_lt _ (by omega)) =
          τ (even k₀) := by
  obtain ⟨m, hm, hms⟩ := hf.exists_lt_period (hf.edgeComp_spec (even k₀))
  rw [slot_even] at hms
  generalize hf.edgeComp (even k₀) = i at hm hms
  have hlen := length_order τ f i
  have hlen' := length_edgeOrder τ f i
  have hp := hf.period_pos i
  rcases m with _ | m
  · rw [Function.iterate_zero, id] at hms
    refine ⟨i, 2 * (period τ f i - 1) + 1, by omega, ?_, ?_⟩
    · rw [getElem_order, getElem_edgeOrder_odd τ f i _ (by omega), Nat.sub_add_cancel hp]
      have : (rho τ)^[period τ f i] (f i) = f i := Function.iterate_minimalPeriod
      rw [this, hms]
    · have e1 : (2 * (period τ f i - 1) + 1 + 1) % (order τ f i).length = 2 * 0 := by
        rw [hlen]
        have : 2 * (period τ f i - 1) + 1 + 1 = 2 * period τ f i := by omega
        rw [this, Nat.mod_self]
      simp only [e1]
      rw [getElem_order, getElem_edgeOrder_even τ f i 0 hp, Function.iterate_zero, id, hms]
  · refine ⟨i, 2 * m + 1, by omega, ?_, ?_⟩
    · rw [getElem_order, getElem_edgeOrder_odd τ f i m (by omega), hms]
    · have e1 : (2 * m + 1 + 1) % (order τ f i).length = 2 * (m + 1) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [e1]
      rw [getElem_order, getElem_edgeOrder_even τ f i (m + 1) hm, hms]

end IsBase

end Plat

end StrandChord
