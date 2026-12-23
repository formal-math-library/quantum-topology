/-
The tests on lists of gluings and coordinates in polynomial time.
-/
import Canon.Lemmas.JonesCounting.RecordCode
import Canon.Lemmas.NormalSurfaces.PolyTimeTools
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.NormalSurface.Gluing.EdgeSearch

/-!
# Tests on lists of gluings in polynomial time

The readers of the list of a gluing and of a list of coordinates, and the tests built from them,
are computed in polynomial time.  The number of tetrahedra is written in binary at the head of the
list, so the tests that loop over the tetrahedra are polynomial on lists whose head does not exceed
their length, as is the case for the lists of gluings.

## Main results

* `NormalSurfaces.polyTime_allBelow`, `NormalSurfaces.polyTime_sumBelow`: bounded loops.
* `NormalSurfaces.polyTime_isSameClass`: the classes of end pairs.
* `NormalSurfaces.polyTime_isMatchingList`: the matching equations.
-/

namespace NormalSurfaces

open Complexity Complexity.PCode NormalSurface

variable {α : Type} [PCode α] {c l : α → List ℕ} {t a b i j : α → ℕ}

/-- A conjunction over the numbers below a number computed in unary is computed in polynomial
time. -/
@[fun_prop]
theorem polyTime_allBelow {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : PolyTime fun x => List.replicate (n x) ()) (hp : PolyTime fun q : α × ℕ => p q.1 q.2) :
    PolyTime fun x => allBelow (n x) (p x) :=
  (PolyTime.all hp (PolyTime.listRange hn)).congr fun x => by
    rw [Bool.eq_iff_iff]
    simp [allBelow_iff]

/-- A disjunction over the numbers below a number computed in unary is computed in polynomial
time. -/
@[fun_prop]
theorem polyTime_anyBelow {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : PolyTime fun x => List.replicate (n x) ()) (hp : PolyTime fun q : α × ℕ => p q.1 q.2) :
    PolyTime fun x => anyBelow (n x) (p x) :=
  (polyTime_allBelow hn hp.bnot).bnot

/-- A sum over the numbers below a number computed in unary is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_sumBelow {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : PolyTime fun x => List.replicate (n x) ()) (hf : PolyTime fun q : α × ℕ => f q.1 q.2) :
    PolyTime fun x => sumBelow (n x) (f x) := by
  have hlist : PolyTime fun x => (List.range (n x)).map (f x) :=
    PolyTime.map hf (PolyTime.listRange hn)
  exact (polyTime_listSum hlist).congr fun x => by
    rw [sumBelow_eq, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- Whether two numbers computed in polynomial time are equal is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_natBeq (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => a x == b x :=
  (ha.natEq hb).congr fun _ => (beq_eq_decide _ _).symm

/-- The member of a list at a place written in binary is read in polynomial time. -/
@[fun_prop]
theorem polyTime_getD_nat {β : Type} [PCode β] {s : α → List β} {d : β}
    (hs : PolyTime s) (hi : PolyTime i) : PolyTime fun x => (s x).getD (i x) d :=
  PolyTime.listGetD_nat hs hi (polyTime_const d)

/-- A number read from a list is no larger than the list. -/
theorem size_getD_le (l : List ℕ) (i : ℕ) : size (l.getD i 0) ≤ size l := by
  rcases lt_or_ge i l.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact size_le_of_mem (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h, size_nat, Nat.size_zero]
    exact Nat.zero_le _

/-- The head of a list of numbers, or zero, is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_headI (hc : PolyTime c) : PolyTime fun x => (c x).headI :=
  (hc.head?.getD (polyTime_const 0)).congr fun x => by cases c x <;> rfl

/-- The head of a list of numbers is computed in unary when it does not exceed the length of the
list. -/
theorem polyTime_unary_headI (hc : PolyTime c) (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => List.replicate (c x).headI () :=
  PolyTime.unary_of_le (polyTime_headI hc) hc.length hle

/-- A fixed multiple of a number computed in unary is computed in unary. -/
theorem polyTime_unary_mul (d : ℕ) {n : α → ℕ} (hn : PolyTime fun x => List.replicate (n x) ()) :
    PolyTime fun x => List.replicate (d * n x) () :=
  (PolyTime.flatMap (g := fun (_ : α) (_ : Unit) => List.replicate d ()) (polyTime_const _)
    hn).congr fun x => by
    induction n x with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, List.replicate_append_replicate, mul_add,
        mul_one, add_comm]

/-- The number of end pairs is computed in unary. -/
theorem polyTime_unary_numCodes (hc : PolyTime c) (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => List.replicate (16 * (c x).headI) () :=
  polyTime_unary_mul 16 (polyTime_unary_headI hc hle)

/-- The partner tetrahedron is read in polynomial time. -/
@[fun_prop]
theorem polyTime_partnerAt (hc : PolyTime c) (ht : PolyTime t) (ha : PolyTime a) :
    PolyTime fun x => partnerAt (c x) (t x) (a x) := by
  unfold partnerAt
  fun_prop

/-- The partner face is read in polynomial time. -/
@[fun_prop]
theorem polyTime_partnerFaceAt (hc : PolyTime c) (ht : PolyTime t) (ha : PolyTime a) :
    PolyTime fun x => partnerFaceAt (c x) (t x) (a x) := by
  unfold partnerFaceAt
  fun_prop

/-- The image of a corner is read in polynomial time. -/
@[fun_prop]
theorem polyTime_imageAt (hc : PolyTime c) (ht : PolyTime t) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => imageAt (c x) (t x) (a x) (b x) := by
  unfold imageAt
  fun_prop

/-- The number of an end pair is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_pairCode (ht : PolyTime t) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => pairCode (t x) (a x) (b x) :=
  (((polyTime_const 16).mul ht).add ((polyTime_const 4).mul ha)).add hb

/-- An entry of a list of coordinates is read in polynomial time. -/
@[fun_prop]
theorem polyTime_coordAt (hl : PolyTime l) (ht : PolyTime t) (ha : PolyTime a) :
    PolyTime fun x => coordAt (l x) (t x) (a x) := by
  unfold coordAt
  fun_prop

/-- The table of arc numbers is read in polynomial time. -/
@[fun_prop]
theorem polyTime_arcNat (hi : PolyTime i) (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun x => arcNat (i x) (a x) (b x) := by
  let tab : List ℕ := (List.range 160).map fun k => arcNat (k / 16) (k / 4 % 4) (k % 4)
  have h : PolyTime fun x => if i x < 10 then (if a x < 4 then (if b x < 4 then
      tab.getD (16 * i x + 4 * a x + b x) 0 else 0) else 0) else 0 := by fun_prop
  refine h.congr fun x => ?_
  by_cases hk : i x < 10 ∧ a x < 4 ∧ b x < 4
  · obtain ⟨hk, ha', hb'⟩ := hk
    rw [if_pos hk, if_pos ha', if_pos hb', List.getD_eq_getElem _ _ (by simp [tab]; omega)]
    simp only [tab, List.getElem_map, List.getElem_range]
    congr 1 <;> omega
  · rw [arcNat, if_neg hk]
    split_ifs <;> simp_all

/-- The number of arcs around a corner is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_arcListSum (hl : PolyTime l) (ht : PolyTime t) (ha : PolyTime a)
    (hb : PolyTime b) : PolyTime fun x => arcListSum (l x) (t x) (a x) (b x) := by
  unfold arcListSum
  fun_prop

/-- The matching equations are checked in polynomial time. -/
theorem polyTime_isMatchingList (hc : PolyTime c) (hl : PolyTime l)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isMatchingList (c x) (l x) := by
  have := polyTime_unary_headI hc hle
  -- the variables are `((x, t), a), b`
  have hx : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.fst')
  have ht : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.fst')
  have ha : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have hb : PolyTime fun q : ((α × ℕ) × ℕ) × ℕ => q.2 := PolyTime.snd'
  have hc' := hc.comp hx
  have h := polyTime_natBeq (polyTime_arcListSum (hl.comp hx) ht ha hb)
    (polyTime_arcListSum (hl.comp hx) (polyTime_partnerAt hc' ht ha)
      (polyTime_partnerFaceAt hc' ht ha) (polyTime_imageAt hc' ht ha hb))
  exact polyTime_allBelow (polyTime_unary_headI hc hle)
    (polyTime_allBelow (polyTime_const (List.replicate 4 ()))
      (polyTime_allBelow (polyTime_const (List.replicate 4 ())) h))

/-- One gluing step between the numbers of two end pairs is tested in polynomial time. -/
@[fun_prop]
theorem polyTime_isGluedCode (hc : PolyTime c) (hi : PolyTime i) (hj : PolyTime j) :
    PolyTime fun x => isGluedCode (c x) (i x) (j x) := by
  -- the variables are `x, d`
  have hc' : PolyTime fun q : α × ℕ => c q.1 := hc.comp PolyTime.fst'
  have hd : PolyTime fun q : α × ℕ => q.2 := PolyTime.snd'
  have hj' : PolyTime fun q : α × ℕ => j q.1 := hj.comp PolyTime.fst'
  have hi' : PolyTime fun q : α × ℕ => i q.1 := hi.comp PolyTime.fst'
  have ht := PolyTime.natDiv hi' (polyTime_const 16)
  have ha := PolyTime.natMod (PolyTime.natDiv hi' (polyTime_const 4)) (polyTime_const 4)
  have hb := PolyTime.natMod hi' (polyTime_const 4)
  have himg := fun {u : α × ℕ → ℕ} (hu : PolyTime u) => polyTime_imageAt hc' ht hd hu
  have hcode := (((polyTime_const 16).mul (polyTime_partnerAt hc' ht hd)).add
    ((polyTime_const 4).mul (himg ha))).add (himg hb)
  exact polyTime_anyBelow (polyTime_const (List.replicate 4 ()))
    ((polyTime_natBeq hd ha).bnot.band
      ((polyTime_natBeq hd hb).bnot.band (polyTime_natBeq hj' hcode)))

/-- One round of the search for a class is computed in polynomial time. -/
theorem polyTime_classStep {S : α → List Bool} (hc : PolyTime c) (hS : PolyTime S)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => classStep (c x) (S x) := by
  have hn := polyTime_unary_numCodes hc hle
  -- the variables are `(x, j), i`
  have hx : PolyTime fun q : (α × ℕ) × ℕ => q.1.1 := PolyTime.fst'.comp PolyTime.fst'
  have hj : PolyTime fun q : (α × ℕ) × ℕ => q.1.2 := PolyTime.snd'.comp PolyTime.fst'
  have h := (polyTime_getD_nat (d := false) (hS.comp hx) PolyTime.snd').band
    ((polyTime_isGluedCode (hc.comp hx) PolyTime.snd' hj).bor
      (polyTime_isGluedCode (hc.comp hx) hj PolyTime.snd'))
  exact PolyTime.map ((polyTime_getD_nat (d := false) (hS.comp PolyTime.fst') PolyTime.snd').bor
    (polyTime_anyBelow (hn.comp PolyTime.fst') h)) (PolyTime.listRange hn)

/-- The classes of end pairs are tested in polynomial time. -/
theorem polyTime_isSameClass (hc : PolyTime c) (hi : PolyTime i) (hj : PolyTime j)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => isSameClass (c x) (i x) (j x) := by
  have hn := polyTime_unary_numCodes hc hle
  obtain ⟨q, hq⟩ := hn.size_le
  have hrange := PolyTime.listRange hn
  have hinit : PolyTime fun x => (List.range (16 * (c x).headI)).map fun k => k == i x :=
    PolyTime.map (polyTime_natBeq PolyTime.snd' (hi.comp PolyTime.fst')) hrange
  have hstep : PolyTime fun p : α × List Bool => classStep (c p.1) p.2 :=
    polyTime_classStep (hc.comp PolyTime.fst') PolyTime.snd' fun p => hle p.1
  have hlen : ∀ (x : α) (m : ℕ), ((classStep (c x))^[m]
      ((List.range (16 * (c x).headI)).map fun k => k == i x)).length = 16 * (c x).headI := by
    intro x m
    cases m with
    | zero => simp
    | succ m => rw [Function.iterate_succ_apply']; simp [classStep]
  have hiter : PolyTime fun x => (classStep (c x))^[16 * (c x).headI]
      ((List.range (16 * (c x).headI)).map fun k => k == i x) :=
    PolyTime.iterate (f := fun x S => classStep (c x) S) hstep hinit hn (2 * q) fun x m _ => by
      have h := hq x
      rw [size_replicate_unit] at h
      rw [size_list_bool, hlen, Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega
  exact polyTime_getD_nat hiter hj

/-- Whether the class of an end pair has no smaller number is computed in polynomial time, the
bound on the smaller numbers being cut at the number of all end pairs. -/
theorem polyTime_allBelow_not_isSameClass (hc : PolyTime c) (hi : PolyTime i)
    (hle : ∀ x, (c x).headI ≤ (c x).length) :
    PolyTime fun x => allBelow (min (i x) (16 * (c x).headI)) fun j =>
      !isSameClass (c x) (i x) j :=
  polyTime_allBelow (hi.unaryMin (polyTime_unary_numCodes hc hle))
    (polyTime_isSameClass (hc.comp PolyTime.fst') (hi.comp PolyTime.fst') PolyTime.snd'
      fun q => hle q.1).bnot

end NormalSurfaces
