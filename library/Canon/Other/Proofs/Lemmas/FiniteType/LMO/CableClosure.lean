import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Group
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.PartialProducts
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableCups

/-!
# The closure of a cable with a letter on top

A braid is closed and the component through the first position is doubled; a letter between the
second and the third place of the cable joins one copy to the component through the second
position. The circles of the closure are those of the braid, read on the first places of the
blocks, except that the joined one runs first along the second places of the doubled component.

## Main definitions

* `Canon.FiniteType.CupTree.firstPlace`, `lastPlace`: the outer and inner place of a block.
* `Canon.FiniteType.CupTree.bothSides`: a map of places on returning and braided strands.

## Main results

* `Canon.FiniteType.CupTree.closureGluing_cable_of_ne_one`, `closureGluing_cable_one`,
  `period_firstPlace`, `period_lastPlace`: the circles of the closure of the cable.
* `Canon.FiniteType.CupTree.isGluing_closureGluing_cable`
* `Canon.FiniteType.CupTree.cable_double`, `cable_single`: the strands over a strand.
-/

noncomputable section

namespace Canon.FiniteType.CupTree

open _root_.Canon.FiniteType.Gluing BraidWord CableFormula Function StrandBlocks

variable {n N k l : ℕ}

/-- A map of places, on the returning and on the braided strands. -/
def bothSides (g : Fin n → Fin N) : Fin (n + n) → Fin (N + N) :=
  Fin.addCases (fun q => leftStrand (g q)) fun q => rightStrand (g q)

theorem bothSides_leftStrand (g : Fin n → Fin N) (q : Fin n) :
    bothSides g (leftStrand q) = leftStrand (g q) := by
  simp [bothSides, leftStrand]

theorem bothSides_rightStrand (g : Fin n → Fin N) (q : Fin n) :
    bothSides g (rightStrand q) = rightStrand (g q) := by
  simp [bothSides, rightStrand, -Fin.natAdd_eq_addNat]

/-- A circle of a closure is the list of its positions, each with a returning and a braided
strand. -/
theorem closureGluing_eq (π : Equiv.Perm (Fin n)) (x : Fin k → Fin n) (c : Fin k) :
    closureGluing π x c = ((List.range (minimalPeriod π (x c))).map fun j => π^[j] (x c)).flatMap
      fun q => [(leftStrand q, false), (rightStrand q, true)] := by
  simp [closureGluing, List.flatMap_map, Equiv.Perm.iterate_eq_pow]

/-- A circle mapped by a map of places. -/
theorem map_closureGluing (g : Fin n → Fin N) (π : Equiv.Perm (Fin n)) (x : Fin k → Fin n)
    (c : Fin k) : (closureGluing π x c).map (Prod.map (bothSides g) id) =
      ((List.range (minimalPeriod π (x c))).map fun j => g (π^[j] (x c))).flatMap
        fun q => [(leftStrand q, false), (rightStrand q, true)] := by
  simp only [closureGluing_eq, List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun j _ => by simp [bothSides_leftStrand, bothSides_rightStrand]

/-- A circle ends with the braided strand of the position before its start. -/
theorem exists_closureGluing_eq_append (π : Equiv.Perm (Fin n)) (x : Fin k → Fin n) (c : Fin k) :
    ∃ P, closureGluing π x c = P ++ [(rightStrand (π.symm (x c)), true)] := by
  obtain ⟨j, hj⟩ : ∃ j, minimalPeriod π (x c) = j + 1 := Nat.exists_eq_succ_of_ne_zero
    (minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts (x c))).ne'
  have hlast : π^[j] (x c) = π.symm (x c) := by
    rw [Equiv.eq_symm_apply, ← iterate_succ_apply' π]
    exact (congrArg (fun L => π^[L] (x c)) hj).symm.trans iterate_minimalPeriod
  rw [closureGluing_eq, hj, List.range_succ, List.map_append, List.flatMap_append]
  refine ⟨((List.range j).map fun i => π^[i] (x c)).flatMap
    (fun q => [(leftStrand q, false), (rightStrand q, true)]) ++
      [(leftStrand (π.symm (x c)), false)], ?_⟩
  simp [hlast]

/-- Permutations that agree along an orbit iterate alike. -/
theorem iterate_map_eq {α β : Type*} {f : α → α} {f' : β → β} {g : α → β} {y : α} :
    ∀ {L : ℕ}, (∀ i < L, f' (g (f^[i] y)) = g (f^[i + 1] y)) →
      f'^[L] (g y) = g (f^[L] y)
  | 0, _ => rfl
  | L + 1, h => by
    rw [iterate_succ_apply', iterate_map_eq fun i hi => h i (by omega), h L (by omega)]

/-- The least return of a point. -/
theorem minimalPeriod_eq_of_iterate {α : Type*} {f : α → α} {y : α} {L : ℕ} (hL : 0 < L)
    (h : f^[L] y = y) (h' : ∀ i, 0 < i → i < L → f^[i] y ≠ y) : minimalPeriod f y = L := by
  refine (IsPeriodicPt.minimalPeriod_le hL h).antisymm (not_lt.1 fun hlt => ?_)
  exact h' _ (minimalPeriod_pos_of_mem_periodicPts ⟨L, hL, h⟩) hlt iterate_minimalPeriod

/-- The first block starts at the first place. -/
theorem blockStart_zero (s : Fin (n + 1) → ℕ) : blockStart s 0 = 0 :=
  Finset.sum_eq_zero fun q hq => absurd (Finset.mem_Iio.1 hq) (Fin.not_lt_zero q)

/-- The second block starts after the first. -/
theorem blockStart_one (s : Fin (n + 2) → ℕ) : blockStart s 1 = s 0 := by
  rw [show (1 : Fin (n + 2)) = BraidGroup.right (⟨0, by omega⟩ : Fin (n + 2 - 1)) from rfl,
    blockStart_right]
  exact (congrArg (· + s 0) (blockStart_zero s)).trans (zero_add _)

variable {s : Fin n → ℕ}

/-- The first place of the block of a position. -/
def firstPlace (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N) (q : Fin n) : Fin N :=
  ⟨blockStart s q, by have := add_le_sum s q; have := hs q; omega⟩

/-- The last place of the block of a position. -/
def lastPlace (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N) (q : Fin n) : Fin N :=
  ⟨blockStart s q + (s q - 1), by have := add_le_sum s q; have := hs q; omega⟩

section Places

variable {w : BraidWord n} (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N)
  (hfix : s ∘ BraidGroup.toPerm (BraidGroup.ofWord w) = s)

theorem firstPlace_injective : Injective (firstPlace hs hN) := fun p q h =>
  blockPlace_unique s (x := blockStart s p) ⟨le_rfl, by have := hs p; omega⟩
    (by rw [show blockStart s p = blockStart s q from congrArg Fin.val h]
        exact ⟨le_rfl, by have := hs q; omega⟩)

theorem lastPlace_injective : Injective (lastPlace hs hN) := fun p q h =>
  blockPlace_unique s (x := blockStart s p + (s p - 1)) ⟨by omega, by have := hs p; omega⟩
    (by rw [show blockStart s p + (s p - 1) = blockStart s q + (s q - 1) from congrArg Fin.val h]
        exact ⟨by omega, by have := hs q; omega⟩)

/-- Two places of blocks agree only at one position. -/
theorem eq_of_firstPlace_eq_lastPlace {p q : Fin n}
    (h : firstPlace hs hN p = lastPlace hs hN q) : p = q ∧ s q = 1 := by
  have h' : blockStart s p = blockStart s q + (s q - 1) := congrArg Fin.val h
  have := hs p
  have := hs q
  obtain rfl := blockPlace_unique s (p := p) (q := q) (x := blockStart s p) ⟨le_rfl, by omega⟩
    ⟨by omega, by omega⟩
  exact ⟨rfl, by omega⟩

include hfix hN in
/-- The cable takes the place of a block back to the same place of the block before. -/
theorem symm_toPerm_cable_apply (p : Fin n) {i : ℕ} (hi : i < s p) {y y' : Fin N}
    (hy : (y : ℕ) = blockStart s p + i)
    (hy' : (y' : ℕ) = blockStart s ((BraidGroup.toPerm (BraidGroup.ofWord w)).symm p) + i) :
    (BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockLetters w s)))).symm y = y' := by
  rw [Equiv.symm_apply_eq,
    ofWord_toWord fun b hb => (add_two_le_of_mem_blockLetters hb).trans hN.le]
  refine Fin.ext ?_
  show _ = (BraidGroup.toPerm (cableValue N w s) y' : ℕ)
  rw [toPerm_cableValue_apply w s hN _ (k := i) (by rwa [Equiv.apply_symm_apply]) y'
      (by rwa [hfix]),
    Equiv.apply_symm_apply, hy]

/-- The perm of the cable with a letter at the end, backwards. -/
theorem inv_toPerm_cable_append_apply (i : Fin (N - 1)) (b : Bool) (y : Fin N) :
    ((BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N)) y =
      Equiv.swap (BraidGroup.left i) (BraidGroup.right i)
        ((BraidGroup.toPerm (BraidGroup.ofWord (toWord N (blockLetters w s)))).symm y) := by
  rw [BraidGroup.ofWord_append, map_mul, BraidGroup.toPerm_ofWord_cons, BraidGroup.ofWord_nil,
    map_one,
    mul_one, mul_inv_rev, Equiv.swap_inv]
  rfl

end Places

section Closure

variable {n : ℕ} {s : Fin (n + 2) → ℕ} {w : BraidWord (n + 2)} {x : Fin (k + 2) → Fin (n + 2)}
  (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N)
  (hs2 : ∀ q, s q =
    if (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle 0 q then 2 else 1)
  (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x))
  (hx0 : x 0 = 0) (hx1 : x 1 = 1) (i : Fin (N - 1)) (hi : (i : ℕ) = 1) (b : Bool)

/-- The starts of the circles of the closure of the cable: the first places, and the second place
of the first block for the joined circle. -/
def cableStart (x : Fin (k + 2) → Fin (n + 2)) (c : Fin (k + 2)) : Fin N :=
  if c = 1 then lastPlace hs hN 0 else firstPlace hs hN (x c)

include hp in
/-- Different circles run through different positions. -/
theorem orbit_disjoint {c d : Fin (k + 2)} (hcd : c ≠ d) (i j : ℕ) :
    (⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[i] (x c) ≠
      (⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[j] (x d) := fun h => by
  have mem : ∀ c i, (leftStrand ((⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[i] (x c)), false) ∈
      closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x c := fun c i => by
    rw [closureGluing_eq, ← iterate_mod_minimalPeriod_eq]
    exact List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _
      (minimalPeriod_pos_of_mem_periodicPts
        ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹.injective.mem_periodicPts _))), rfl⟩,
      List.mem_cons_self⟩
  exact hcd (hp.eq_of_mem (mem c i) (h ▸ mem d j))

include hs2 in
theorem comp_toPerm_of_sameCycle : s ∘ BraidGroup.toPerm (BraidGroup.ofWord w) = s :=
  funext fun q => by simp [hs2, Equiv.Perm.sameCycle_apply_right]

include hs2 in
theorem sameCycle_of_eq_two {q : Fin (n + 2)} (h : s q = 2) :
    (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle 0 q := by
  by_contra hq; rw [hs2, if_neg hq] at h; omega

include hs2 in
theorem size_iterate_zero (j : ℕ) :
    s ((⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[j] 0) = 2 := by
  rw [hs2, if_pos]
  rw [Equiv.Perm.iterate_eq_pow, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact Equiv.Perm.sameCycle_zpow_right.2 (Equiv.Perm.SameCycle.refl _ _)

include hs2 hp hx0 in
theorem size_of_ne_zero {c : Fin (k + 2)} (hc : c ≠ 0) (j : ℕ) :
    s ((⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[j] (x c)) = 1 := by
  rw [hs2, if_neg fun h => ?_]
  obtain ⟨i, hi⟩ := (Equiv.Perm.sameCycle_inv.2 h).exists_nat_pow_eq
  refine orbit_disjoint hp hc j i ?_
  rw [hx0, ← hi, Equiv.Perm.iterate_eq_pow]

include hi in
/-- One step back along a first place. -/
theorem step_firstPlace (hfix : s ∘ BraidGroup.toPerm (BraidGroup.ofWord w) = s)
    (h01 : s 0 = 2) (p : Fin (n + 2))
    (hp1 : (BraidGroup.toPerm (BraidGroup.ofWord w)).symm p ≠ 1) :
    ((BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
        (firstPlace hs hN p) =
      firstPlace hs hN ((BraidGroup.toPerm (BraidGroup.ofWord w)).symm p) := by
  set q := (BraidGroup.toPerm (BraidGroup.ofWord w)).symm p
  rw [inv_toPerm_cable_append_apply, symm_toPerm_cable_apply hN hfix p (hs p)
    (y' := firstPlace hs hN q) rfl rfl]
  refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) fun h => hp1 ?_
  · have h' : blockStart s q = 1 := (congrArg Fin.val h).trans (by simp [BraidGroup.left, hi])
    rw [blockPlace_unique s (p := q) (q := 0) (x := 1) ⟨h'.le, by have := hs q; omega⟩
      ⟨by simp [blockStart_zero], by simp [blockStart_zero, h01]⟩, blockStart_zero] at h'
    exact absurd h' zero_ne_one
  · refine firstPlace_injective hs hN (h.trans (Fin.ext ?_))
    simp [firstPlace, BraidGroup.right, hi, blockStart_one, h01]

include hi in
/-- One step back along a second place of a doubled block. -/
theorem step_lastPlace (hfix : s ∘ BraidGroup.toPerm (BraidGroup.ofWord w) = s)
    (h01 : s 0 = 2) (p : Fin (n + 2)) (hp2 : s p = 2) :
    ((BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
        (lastPlace hs hN p) =
      if (BraidGroup.toPerm (BraidGroup.ofWord w)).symm p = 0 then firstPlace hs hN 1
      else lastPlace hs hN ((BraidGroup.toPerm (BraidGroup.ofWord w)).symm p) := by
  set q := (BraidGroup.toPerm (BraidGroup.ofWord w)).symm p
  have hq : s q = 2 := by
    have := congrFun hfix q
    rw [comp_apply, show BraidGroup.toPerm (BraidGroup.ofWord w) q = p from
      Equiv.apply_symm_apply _ _] at this
    omega
  rw [inv_toPerm_cable_append_apply, symm_toPerm_cable_apply hN hfix p (i := 1) (by omega)
    (y' := lastPlace hs hN q) (by simp [lastPlace, hp2]) (by simp [lastPlace, hq, q])]
  split_ifs with h0
  · rw [h0, show lastPlace hs hN 0 = BraidGroup.left i from
      Fin.ext (by simp [lastPlace, BraidGroup.left, blockStart_zero, h01, hi]),
      Equiv.swap_apply_left]
    exact Fin.ext (by simp [firstPlace, BraidGroup.right, blockStart_one, h01, hi])
  · refine Equiv.swap_apply_of_ne_of_ne (fun h => h0 ?_) fun h => ?_
    · refine lastPlace_injective hs hN (h.trans (Fin.ext ?_))
      simp [lastPlace, BraidGroup.left, blockStart_zero, h01, hi]
    · have h' : blockStart s q + 1 = 2 := by
        simpa [lastPlace, BraidGroup.right, hi, hq] using congrArg Fin.val h
      exact h0 (blockPlace_unique s (p := q) (q := 0) (x := 1) ⟨by omega, by omega⟩
        ⟨by simp [blockStart_zero], by simp [blockStart_zero, h01]⟩)

include hs2 hi hp hx1 in
/-- A circle off the joined one keeps to the first places. -/
theorem period_firstPlace {c : Fin (k + 2)} (hc : c ≠ 1) :
    minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord
        (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
      (firstPlace hs hN (x c)) =
        minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ : Equiv.Perm _) (x c) ∧
      ∀ j, (⇑((BraidGroup.toPerm (BraidGroup.ofWord
          (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹))^[j]
        (firstPlace hs hN (x c)) =
          firstPlace hs hN ((⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[j] (x c)) := by
  have hit : ∀ j, (⇑((BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹))^[j] (firstPlace hs hN (x c)) =
      firstPlace hs hN ((⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[j] (x c)) := fun j =>
    iterate_map_eq fun e _ => by
      rw [iterate_succ_apply']
      refine step_firstPlace hs hN i hi b (comp_toPerm_of_sameCycle hs2)
        (by simpa using size_iterate_zero hs2 0) _ fun h => orbit_disjoint hp hc (e + 1) 0 ?_
      rw [iterate_succ_apply', iterate_zero_apply, hx1, ← h]
      rfl
  refine ⟨minimalPeriod_eq_minimalPeriod_iff.2 fun L => ?_, hit⟩
  simp only [IsPeriodicPt, IsFixedPt, hit, (firstPlace_injective hs hN).eq_iff]

include hs2 hi hx1 hx0 in
/-- The joined circle runs along the second places of the doubled one and then along the first
places of the other one. -/
theorem period_lastPlace :
    minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord
        (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
      (lastPlace hs hN 0) =
        minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ : Equiv.Perm _) (x 0) +
          minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ : Equiv.Perm _) (x 1) ∧
      (∀ j, j < minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ : Equiv.Perm _) (x 0) →
        (⇑((BraidGroup.toPerm (BraidGroup.ofWord
            (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹))^[j]
          (lastPlace hs hN 0) =
            lastPlace hs hN ((⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[j] (x 0))) ∧
      ∀ j, j < minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ : Equiv.Perm _) (x 1) →
        (⇑((BraidGroup.toPerm (BraidGroup.ofWord
            (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹))^[
          minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ : Equiv.Perm _) (x 0) + j]
          (lastPlace hs hN 0) =
            firstPlace hs hN ((⇑(BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹)^[j] (x 1)) := by
  set π := (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ with hπ
  set π' := (BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ with hπ'
  set m := minimalPeriod π (x 0) with hm
  set l := minimalPeriod π (x 1) with hl
  have hfix := comp_toPerm_of_sameCycle hs2
  have h01 : s 0 = 2 := by simpa using size_iterate_zero hs2 0
  have s2 : ∀ j, s (π^[j] (x 0)) = 2 := fun j => hx0 ▸ size_iterate_zero hs2 j
  have hm0 : 0 < m := minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
  have hl0 : 0 < l := minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts _)
  have hlow : ∀ j < m, π'^[j] (lastPlace hs hN 0) = lastPlace hs hN (π^[j] (x 0)) := fun j hj => by
    conv_lhs => rw [← hx0]
    refine iterate_map_eq fun e he => ?_
    rw [iterate_succ_apply', hπ', step_lastPlace hs hN i hi b hfix h01 _ (s2 e), if_neg fun h => ?_]
    · rfl
    refine not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := π) (x := x 0) (n := e + 1)
      (by omega) (by omega) ?_
    show π^[e + 1] (x 0) = x 0
    rw [iterate_succ_apply', hx0]
    exact (hx0 ▸ h : _)
  have hjump : π'^[m] (lastPlace hs hN 0) = firstPlace hs hN (x 1) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    rw [he, iterate_succ_apply', hlow e (by omega), hπ',
      step_lastPlace hs hN i hi b hfix h01 _ (s2 e), if_pos, hx1]
    show π (π^[e] (x 0)) = 0
    rw [← iterate_succ_apply' π]
    exact (congrArg (fun L => π^[L] (x 0)) (he.symm.trans hm)).trans
      (iterate_minimalPeriod.trans hx0)
  have hhigh : ∀ j < l, π'^[m + j] (lastPlace hs hN 0) = firstPlace hs hN (π^[j] (x 1)) :=
    fun j hj => by
    rw [add_comm, iterate_add_apply, hjump]
    refine iterate_map_eq fun e he => ?_
    rw [iterate_succ_apply', hπ']
    refine step_firstPlace hs hN i hi b hfix h01 _ fun h => ?_
    refine not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := π) (x := x 1) (n := e + 1)
      (by omega) (by omega) ?_
    show π^[e + 1] (x 1) = x 1
    rw [iterate_succ_apply', hx1]
    exact (hx1 ▸ h : _)
  refine ⟨minimalPeriod_eq_of_iterate (by omega) ?_ fun j hj0 hj => ?_, hlow, hhigh⟩
  · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hl0.ne'
    rw [he, Nat.add_succ, iterate_succ_apply', hhigh e (by omega), hπ',
      inv_toPerm_cable_append_apply,
      symm_toPerm_cable_apply hN hfix (π^[e] (x 1)) (i := 0) (hs _) (y' := firstPlace hs hN 1)
        (by simp [firstPlace]) ?_]
    · rw [show firstPlace hs hN 1 = BraidGroup.right i from
        Fin.ext (by simp [firstPlace, BraidGroup.right, blockStart_one, h01, hi]),
        Equiv.swap_apply_right]
      exact Fin.ext (by simp [lastPlace, BraidGroup.left, blockStart_zero, h01, hi])
    · have h : (BraidGroup.toPerm (BraidGroup.ofWord w)).symm (π^[e] (x 1)) = 1 := by
        show π (π^[e] (x 1)) = 1
        rw [← iterate_succ_apply' π]
        exact (congrArg (fun L => π^[L] (x 1)) (he.symm.trans hl)).trans
          (iterate_minimalPeriod.trans hx1)
      simp [firstPlace, h]
  · intro hret
    by_cases hjm : j < m
    · rw [hlow j hjm] at hret
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod (f := π) (x := x 0) hj0.ne' hjm
        ((lastPlace_injective hs hN hret).trans hx0.symm)
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjm)
      rw [hhigh e (by omega)] at hret
      obtain ⟨-, h⟩ := eq_of_firstPlace_eq_lastPlace hs hN hret
      omega

include hs2 hi hp hx1 in
/-- A circle off the joined one, on the first places. -/
theorem closureGluing_cable_of_ne_one {c : Fin (k + 2)} (hc : c ≠ 1) :
    closureGluing (BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ (cableStart hs hN x) c =
      (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x c).map
        (Prod.map (bothSides (firstPlace hs hN)) id) := by
  obtain ⟨hper, hit⟩ := period_firstPlace hs hN hs2 hp hx1 i hi b hc
  rw [map_closureGluing, closureGluing_eq, cableStart, if_neg hc, hper]
  simp only [hit]

include hs2 hi hx1 hx0 in
/-- The joined circle: the second places of the doubled one, then the first places of its own. -/
theorem closureGluing_cable_one :
    closureGluing (BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ (cableStart hs hN x) 1 =
      (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 0).map
          (Prod.map (bothSides (lastPlace hs hN)) id) ++
        (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 1).map
          (Prod.map (bothSides (firstPlace hs hN)) id) := by
  obtain ⟨hper, hlow, hhigh⟩ := period_lastPlace hs hN hs2 hx0 hx1 i hi b
  rw [map_closureGluing, map_closureGluing, closureGluing_eq, cableStart, if_pos rfl, hper,
    List.range_add, List.map_append, List.flatMap_append, List.map_map]
  refine congrArg₂ (· ++ ·) ?_ ?_ <;>
    refine congrArg (List.flatMap _) (List.map_congr_left fun j hj => ?_)
  · exact hlow j (List.mem_range.1 hj)
  · exact hhigh j (List.mem_range.1 hj)

variable {f : Fin (N + N) → Fin ((n + 2) + (n + 2))}
  (hf : ∀ a, cablePlaces N s a = some (f a))

include hf in
/-- The strands over a strand are those on the places of its block. -/
theorem apply_eq_iff_cablePlaces (a : Fin (N + N)) (z : Fin ((n + 2) + (n + 2)))
    (h2 : ∀ q, s q = 1 ∨ s q = 2) : f a = z ↔
      a = bothSides (firstPlace hs hN) z ∨ a = bothSides (lastPlace hs hN) z := by
  have hy : ∀ (y : Fin N) q, blockPlace N s y = some q ↔
      y = firstPlace hs hN q ∨ y = lastPlace hs hN q := fun y q => by
    rw [blockPlace_eq_some]
    have := h2 q
    simp only [Fin.ext_iff, firstPlace, lastPlace]
    omega
  induction a using strand_cases with
  | hl y =>
    induction z using strand_cases with
    | hl q =>
      rw [← Option.some_inj, ← hf, cablePlaces_leftStrand, bothSides_leftStrand,
        bothSides_leftStrand]
      simp [← hy, leftStrand]
    | hr q =>
      rw [← Option.some_inj, ← hf, cablePlaces_leftStrand, bothSides_rightStrand,
        bothSides_rightStrand]
      simp [leftStrand_ne_rightStrand]
  | hr y =>
    induction z using strand_cases with
    | hl q =>
      rw [← Option.some_inj, ← hf, cablePlaces_rightStrand, bothSides_leftStrand,
        bothSides_leftStrand]
      simp [fun p => (leftStrand_ne_rightStrand q p).symm,
        fun p => (leftStrand_ne_rightStrand p y).symm]
    | hr q =>
      rw [← Option.some_inj, ← hf, cablePlaces_rightStrand, bothSides_rightStrand,
        bothSides_rightStrand]
      simp [← hy, rightStrand, -Fin.natAdd_eq_addNat]

include hs2 hx0 hf in
/-- The strands over a strand of the doubled circle. -/
theorem cable_double {z : Fin ((n + 2) + (n + 2)) × Bool}
    (hz : z ∈ closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 0) :
    bothSides (firstPlace hs hN) z.1 ≠ bothSides (lastPlace hs hN) z.1 ∧
      ∀ a, f a = z.1 ↔
        a = bothSides (firstPlace hs hN) z.1 ∨ a = bothSides (lastPlace hs hN) z.1 := by
  refine ⟨?_, fun a => apply_eq_iff_cablePlaces hs hN hf a z.1 fun q => by
    rw [hs2]; split_ifs <;> simp⟩
  simp only [closureGluing_eq, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hz
  obtain ⟨q, ⟨j, -, rfl⟩, hz⟩ := hz
  have hne : ∀ p, s p = 2 → firstPlace hs hN p ≠ lastPlace hs hN p := fun p hp h => by
    have := (eq_of_firstPlace_eq_lastPlace hs hN h).2
    omega
  have h2 := hx0 ▸ size_iterate_zero hs2 j
  rcases hz with rfl | rfl
  · rw [bothSides_leftStrand, bothSides_leftStrand]
    exact fun h => hne _ h2 (Fin.castAdd_injective N N h)
  · rw [bothSides_rightStrand, bothSides_rightStrand]
    exact fun h => hne _ h2 (Fin.natAdd_injective N N h)

include hs2 hx0 hf in
/-- The strand over a strand off the doubled circle. -/
theorem cable_single {z : Fin ((n + 2) + (n + 2))}
    (hz : z ∉ (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 0).map Prod.fst)
    (a : Fin (N + N)) : f a = z ↔ a = bothSides (firstPlace hs hN) z := by
  rw [apply_eq_iff_cablePlaces hs hN hf a z fun q => by rw [hs2]; split_ifs <;> simp]
  have h1 : ∀ q, s q = 1 → lastPlace hs hN q = firstPlace hs hN q := fun q hq =>
    Fin.ext (by simp [firstPlace, lastPlace, hq])
  have hmem : ∀ q, s q = 2 → ∀ st ∈ ([leftStrand q, rightStrand q] : List _),
      st ∈ (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 0).map Prod.fst :=
      fun q hq st hst => by
    obtain ⟨e, he⟩ := (Equiv.Perm.sameCycle_inv.2
      (sameCycle_of_eq_two hs2 hq)).exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow, ← iterate_mod_minimalPeriod_eq] at he
    simp only [closureGluing_eq, hx0, List.map_flatMap, List.mem_flatMap, List.mem_map]
    exact ⟨q, ⟨_, List.mem_range.2 (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts
      ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹.injective.mem_periodicPts _))), he⟩,
      by simpa [eq_comm] using hst⟩
  induction z using strand_cases with
  | hl q =>
    have hq : s q = 1 := by
      by_contra h
      exact hz (hmem q (by have := hs2 q; split_ifs at this <;> omega) _ List.mem_cons_self)
    rw [bothSides_leftStrand, bothSides_leftStrand, h1 q hq, or_self]
  | hr q =>
    have hq : s q = 1 := by
      by_contra h
      exact hz (hmem q (by have := hs2 q; split_ifs at this <;> omega) _ (by simp))
    rw [bothSides_rightStrand, bothSides_rightStrand, h1 q hq, or_self]

include hs2 hi hp hx1 hx0 hf in
/-- The closure of the cable runs through every strand once. -/
theorem isGluing_closureGluing_cable :
    IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ (cableStart hs hN x)) :=
  fun a => by
  classical
  set p := closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x with hpdef
  set p' := closureGluing (BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(i, b)] : BraidWord N)))⁻¹ (cableStart hs hN x)
  set κ := bothSides (firstPlace hs hN)
  set μ := bothSides (lastPlace hs hN)
  have h2 : ∀ q, s q = 1 ∨ s q = 2 := fun q => by rw [hs2]; split_ifs <;> simp
  have hcount : ∀ (g : Fin ((n + 2) + (n + 2)) → Fin (N + N)) c,
      (((p c).map (Prod.map g id)).map Prod.fst).count a =
        ((p c).map fun z => if g z.1 = a then 1 else 0).sum := fun g c => by
    induction p c with
    | nil => rfl
    | cons z L ih => simp [List.count_cons, ← ih, add_comm]
  have htot : ∑ c, ((p' c).map Prod.fst).count a =
      (((p 0).map (Prod.map μ id)).map Prod.fst).count a +
        ∑ c, (((p c).map (Prod.map κ id)).map Prod.fst).count a := by
    have h₁ : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id) :=
      closureGluing_cable_one hs hN hs2 hx0 hx1 i hi b
    have h₂ : ∀ c, c ≠ 1 → p' c = (p c).map (Prod.map κ id) := fun c hc =>
      closureGluing_cable_of_ne_one hs hN hs2 hp hx1 i hi b hc
    rw [Fintype.sum_eq_add_sum_compl (1 : Fin (k + 2)),
      Fintype.sum_eq_add_sum_compl (1 : Fin (k + 2)) (fun c =>
        (((p c).map (Prod.map κ id)).map Prod.fst).count a),
      h₁, List.map_append, List.count_append,
      Finset.sum_congr rfl fun c hc => by rw [h₂ c (by simpa using hc)], add_assoc]
  have hκ : ∀ z, κ z = a ↔ f a = z ∧ κ (f a) = a := fun z =>
    ⟨fun h => by
      have := (apply_eq_iff_cablePlaces hs hN hf a z h2).2 (.inl h.symm)
      exact ⟨this, this.symm ▸ h⟩, fun h => h.1 ▸ h.2⟩
  have hμ : ∀ z, μ z = a → f a = z := fun z h =>
    (apply_eq_iff_cablePlaces hs hN hf a z h2).2 (.inr h.symm)
  rw [htot, Finset.sum_congr rfl fun c _ => hcount κ c,
    hp.sum_pieces fun z => if κ z = a then 1 else 0, hcount μ 0]
  by_cases hmem : f a ∈ (p 0).map Prod.fst
  · obtain ⟨z, hz, hza⟩ := List.mem_map.1 hmem
    obtain ⟨hne, hiff⟩ := cable_double hs hN hs2 hx0 hf hz
    rw [hza] at hne hiff
    have hnd := hp.nodup 0
    have hsum : ((p 0).map fun z => if μ z.1 = a then 1 else 0).sum =
        if μ (f a) = a then 1 else 0 := by
      rw [← List.sum_toFinset _ hnd.of_map, Finset.sum_eq_single z (fun z' hz' hne' => if_neg
        fun h => hne' (List.inj_on_of_nodup_map hnd (List.mem_toFinset.1 hz') hz
          ((hμ _ h).symm.trans hza.symm))) fun h => absurd (List.mem_toFinset.2 hz) h, hza]
    rw [hsum, Fintype.sum_eq_single (f a) fun z hz => if_neg fun h => hz ((hκ z).1 h).1.symm]
    change κ (f a) ≠ μ (f a) at hne
    rcases (hiff a).1 rfl with h | h
    · rw [if_pos (show κ (f a) = a from h.symm), if_neg fun h' => hne (h.symm.trans h'.symm)]
    · rw [if_pos (show μ (f a) = a from h.symm), if_neg fun h' => hne (h'.trans h), add_zero]
  · have hzero : ((p 0).map fun z => if μ z.1 = a then 1 else 0).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        exact if_neg fun h => hmem (List.mem_map.2 ⟨z, hz, (hμ _ h).symm⟩)
    rw [hzero, zero_add, Fintype.sum_eq_single (f a) fun z hz => if_neg fun h =>
      hz ((hκ z).1 h).1.symm, if_pos ((cable_single hs hN hs2 hx0 hf hmem a).1 rfl).symm]

end Closure

end Canon.FiniteType.CupTree
