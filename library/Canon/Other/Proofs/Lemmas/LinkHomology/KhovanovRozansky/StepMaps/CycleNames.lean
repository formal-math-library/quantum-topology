import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MarkNames
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Marks named along the cycles of a permutation

A permutation of the names whose cycles match the edges and free circles, with a first name given
for each, puts the names in order: along each cycle from the first name. A name is next after
another when the permutation carries the one to the other and the other does not end an edge.

## Main definitions

* `cycleNames`: these names.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Equiv (Perm)

/-- A relation that holds along the steps of a permutation holds along its cycles. -/
lemma rel_of_sameCycle {K : Type*} [Finite K] {π : Perm K} (r : Setoid K) (h : ∀ x, r x (π x))
    {a b : K} (hab : π.SameCycle a b) : r a b := by
  obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
  induction n with
  | zero => exact r.refl' _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact r.trans' (ih (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))) (h _)

/-- Two neighbours in a list, the later first. -/
lemma mem_zip_tail_iff {α : Type*} {l : List α} {a b : α} :
    (a, b) ∈ l.tail.zip l ↔ ∃ n, ∃ h : n + 1 < l.length, l[n + 1] = a ∧ l[n] = b := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zip, List.length_tail, List.getElem_zip, List.getElem_tail,
    Prod.mk.injEq]
  exact exists_congr fun n => ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

/-- Two neighbours round a list, the later first. -/
lemma mem_zip_rotate_iff {α : Type*} {l : List α} {a b : α} :
    (a, b) ∈ (l.rotate 1).zip l ↔ ∃ n, ∃ h : n < l.length,
      l[(n + 1) % l.length]'(Nat.mod_lt _ (by omega)) = a ∧ l[n] = b := by
  rw [List.mem_iff_getElem]
  simp only [List.length_zip, List.length_rotate, List.getElem_zip, List.getElem_rotate,
    Prod.mk.injEq]
  exact exists_congr fun n => ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

variable {D : LinkDiagram} {K : Type*} [Finite K] (π : Perm K) (base : Mark D → K)

/-- The names on the cycle of the first name of an edge or circle, in their order. -/
def cycleList (z : Mark D) : List K :=
  (List.range (Function.minimalPeriod π (base z))).map fun n => (π ^ n) (base z)

lemma minimalPeriod_base_pos (k : K) : 0 < Function.minimalPeriod π k :=
  Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts k)

omit [Finite K] in
lemma pow_minimalPeriod (k : K) : (π ^ Function.minimalPeriod π k) k = k := by
  rw [Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

lemma mem_cycleList {k : K} {z : Mark D} : k ∈ cycleList π base z ↔ π.SameCycle (base z) k := by
  simp only [cycleList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    refine ⟨n % Function.minimalPeriod π (base z), Nat.mod_lt _ (minimalPeriod_base_pos π _), ?_⟩
    simp only [Equiv.Perm.coe_pow]
    exact Function.iterate_mod_minimalPeriod_eq

variable (hbase : ∀ k, ∃! z, π.SameCycle (base z) k)

/-- The names along the cycles, each from its first name. -/
def cycleNames : MarkNames D K where
  list := cycleList π base
  owner k := (hbase k).choose
  list_ne_nil z := by simp [cycleList, (minimalPeriod_base_pos π (base z)).ne']
  nodup z := List.Nodup.map_on (fun m hm n hn h => by
    simp only [List.mem_range] at hm hn
    simp only [Equiv.Perm.coe_pow] at h
    exact Function.iterate_injOn_Iio_minimalPeriod hm hn h) List.nodup_range
  mem_list k z := (mem_cycleList π base).trans
    ⟨fun h => ((hbase k).choose_spec.2 z h).symm, fun h => h ▸ (hbase k).choose_spec.1⟩

lemma cycleNames_owner_iff {k : K} {z : Mark D} :
    (cycleNames π base hbase).owner k = z ↔ π.SameCycle (base z) k :=
  ((cycleNames π base hbase).mem_list k z).symm.trans (mem_cycleList π base)

lemma cycleNames_isArc {a b : K} : (cycleNames π base hbase).IsArc a b ↔
    a = π b ∧ ∀ y, π b ≠ base (.inl y) := by
  have hget : ∀ (z : Mark D) (m : ℕ) (h : m < (cycleList π base z).length),
      (cycleList π base z)[m] = (π ^ m) (base z) := fun z m h => by simp [cycleList]
  have hlen : ∀ z : Mark D,
      (cycleList π base z).length = Function.minimalPeriod π (base z) := fun z => by
    simp [cycleList]
  have hsucc : ∀ (m : ℕ) (k : K), (π ^ (m + 1)) k = π ((π ^ m) k) := fun m k => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hother : ∀ {z z' : Mark D} {k : K}, π.SameCycle (base z) k → π k = base z' → z = z' :=
    fun {z z' k} h h' => (hbase k).unique h (by
      rw [← h']
      exact (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
  constructor
  · rintro (⟨y, h⟩ | ⟨f, h⟩)
    · obtain ⟨n, hn, ha, hb⟩ := (mem_zip_tail_iff (l := cycleList π base (.inl y))).1 h
      rw [hget] at ha hb
      subst ha hb
      refine ⟨hsucc _ _, fun y' hy' => ?_⟩
      have hyy := hother (z := Sum.inl y)
        (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl π _)) hy'
      rw [← hyy, ← hsucc, Equiv.Perm.coe_pow] at hy'
      rw [hlen] at hn
      have h0 : (0 : ℕ) < Function.minimalPeriod π (base (.inl y)) := by omega
      exact Nat.succ_ne_zero n (Function.iterate_injOn_Iio_minimalPeriod hn h0 hy')
    · obtain ⟨n, hn, ha, hb⟩ := (mem_zip_rotate_iff (l := cycleList π base (.inr f))).1 h
      rw [hget] at ha hb
      subst ha hb
      refine ⟨?_, fun y' hy' => ?_⟩
      · rw [hlen, ← hsucc]
        simp only [Equiv.Perm.coe_pow]
        exact Function.iterate_mod_minimalPeriod_eq
      · exact absurd (hother (z := Sum.inr f)
          (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl π _)) hy') Sum.inr_ne_inl
  · rintro ⟨rfl, hb⟩
    obtain ⟨z, hz, -⟩ := hbase b
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ((mem_cycleList π base).2 hz)
    rcases z with y | f
    · refine .inl ⟨y, (mem_zip_tail_iff (l := cycleList π base (.inl y))).2 ⟨n, ?_, ?_, rfl⟩⟩
      · rw [hlen] at hn ⊢
        refine lt_of_le_of_ne hn fun he => hb y ?_
        rw [hget, ← hsucc, show n + 1 = _ from he, pow_minimalPeriod]
      · rw [hget, hget, hsucc]
    · refine .inr ⟨f, (mem_zip_rotate_iff (l := cycleList π base (.inr f))).2 ⟨n, hn, ?_, rfl⟩⟩
      rw [hget, hget, hlen, ← hsucc]
      simp only [Equiv.Perm.coe_pow]
      exact Function.iterate_mod_minimalPeriod_eq

lemma cycleNames_slotName (y : Fin D.numCrossings × Fin 4) :
    (cycleNames π base hbase).slotName y =
      if D.isOutgoing y = true then base (markAt D y) else π.symm (base (markAt D y)) := by
  unfold MarkNames.slotName
  have hpos := minimalPeriod_base_pos π (base (markAt D y))
  split
  · show (cycleList π base (markAt D y)).head _ = _
    simp [List.head_eq_getElem, cycleList]
  · show (cycleList π base (markAt D y)).getLast _ = _
    rw [eq_comm, Equiv.symm_apply_eq]
    refine Eq.symm ((congrArg π (List.getLast_eq_getElem _)).trans ?_)
    simp only [cycleList, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, pow_minimalPeriod]

end Canon.LinkHomology.KhovanovRozansky
