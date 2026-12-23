/-
The boundary cycles of a fat graph as periodic sequences of darts.
-/
import Canon.Lemmas.Surface.FatGraph.PathEquiv
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Boundary cycles

* `Surface.FatGraph.cyclePeriod`: the length of the boundary cycle of a dart.
* `Surface.FatGraph.cycleDart`: the darts of a boundary cycle, counted by the integers.
* `Surface.FatGraph.cycleWord`: the boundary cycle as a closed edge path.
* `Surface.FatGraph.OnCycle`: two darts are on one boundary cycle.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G : FatGraph} {d e f : G.Dart}

theorem next_injective (G : FatGraph) : Function.Injective G.next :=
  G.σ.injective.comp (Function.Involutive.injective G.τ_τ)

/-- The number of darts on the boundary cycle of a dart. -/
def cyclePeriod (G : FatGraph) (d : G.Dart) : ℕ :=
  Function.minimalPeriod G.next d

theorem cyclePeriod_pos (d : G.Dart) : 0 < G.cyclePeriod d :=
  Function.minimalPeriod_pos_of_mem_periodicPts (G.next_injective.mem_periodicPts d)

/-- The boundary cycle starting with a dart, as a list of darts. -/
def cycleWord (G : FatGraph) (d : G.Dart) : List G.Dart :=
  (List.range (G.cyclePeriod d)).map (G.next^[·] d)

@[simp] theorem length_cycleWord (d : G.Dart) : (G.cycleWord d).length = G.cyclePeriod d := by
  simp [cycleWord]

/-- The dart so many steps after a dart along its boundary cycle. -/
def cycleDart (G : FatGraph) (d : G.Dart) (k : ℤ) : G.Dart :=
  G.next^[(k % (G.cyclePeriod d : ℤ)).toNat] d

theorem cycleDart_eq_iterate {k : ℤ} {i : ℕ} (h : (G.cyclePeriod d : ℤ) ∣ k - i) :
    G.cycleDart d k = G.next^[i] d := by
  rw [cycleDart, ← Function.iterate_mod_minimalPeriod_eq (n := i)]
  congr 2
  have hn : (0 : ℤ) < G.cyclePeriod d := Int.natCast_pos.2 (cyclePeriod_pos d)
  have he : k % (G.cyclePeriod d : ℤ) = (i : ℤ) % (G.cyclePeriod d : ℤ) :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h))
  rw [he, ← Int.natCast_mod, Int.toNat_natCast]
  rfl

theorem cycleDart_natCast (d : G.Dart) (i : ℕ) : G.cycleDart d i = G.next^[i] d :=
  cycleDart_eq_iterate (by simp)

@[simp] theorem cycleDart_zero (d : G.Dart) : G.cycleDart d 0 = d :=
  cycleDart_natCast d 0

/-- The next dart is one step further. -/
theorem next_cycleDart (d : G.Dart) (k : ℤ) :
    G.next (G.cycleDart d k) = G.cycleDart d (k + 1) := by
  rw [cycleDart, ← Function.iterate_succ_apply' G.next, cycleDart_eq_iterate]
  have hn : (G.cyclePeriod d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (cyclePeriod_pos d).ne'
  rw [Nat.cast_succ, Int.toNat_of_nonneg (Int.emod_nonneg _ hn)]
  simpa using Int.dvd_self_sub_emod

/-- Two places of a cycle have one dart exactly when they differ by whole turns. -/
theorem cycleDart_eq_iff {j k : ℤ} :
    G.cycleDart d j = G.cycleDart d k ↔ (G.cyclePeriod d : ℤ) ∣ j - k := by
  have hn : (0 : ℤ) < G.cyclePeriod d := Int.natCast_pos.2 (cyclePeriod_pos d)
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [cycleDart, cycleDart, h]⟩
  have hb : ∀ i : ℤ, (i % (G.cyclePeriod d : ℤ)).toNat < Function.minimalPeriod G.next d :=
    fun i => (Int.toNat_lt (Int.emod_nonneg _ hn.ne')).2 (Int.emod_lt_of_pos i hn)
  have := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hb j) (hb k)).1 h
  rw [← Int.toNat_of_nonneg (Int.emod_nonneg j hn.ne'), this,
    Int.toNat_of_nonneg (Int.emod_nonneg k hn.ne')]

/-- Two darts are on one boundary cycle. -/
def OnCycle (G : FatGraph) (d e : G.Dart) : Prop :=
  ∃ k : ℤ, G.cycleDart d k = e

theorem onCycle_refl (d : G.Dart) : G.OnCycle d d :=
  ⟨0, cycleDart_zero d⟩

theorem OnCycle.next (h : G.OnCycle d e) : G.OnCycle d (G.next e) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, (next_cycleDart d k).symm⟩

theorem onCycle_next_iff : G.OnCycle d (G.next e) ↔ G.OnCycle d e := by
  refine ⟨fun ⟨k, hk⟩ => ⟨k - 1, G.next_injective ?_⟩, OnCycle.next⟩
  rw [next_cycleDart, sub_add_cancel, hk]

theorem onCycle_cycleDart_iff (k : ℤ) : G.OnCycle d (G.cycleDart e k) ↔ G.OnCycle d e := by
  rw [cycleDart]
  induction (k % (G.cyclePeriod e : ℤ)).toNat with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', onCycle_next_iff, ih]

theorem OnCycle.symm (h : G.OnCycle d e) : G.OnCycle e d := by
  obtain ⟨k, rfl⟩ := h
  exact (onCycle_cycleDart_iff (G := G) (d := G.cycleDart d k) (e := d) k).1 (onCycle_refl _)

theorem OnCycle.trans (h : G.OnCycle d e) (h' : G.OnCycle e f) : G.OnCycle d f := by
  obtain ⟨k, rfl⟩ := h'
  exact (onCycle_cycleDart_iff k).2 h

theorem OnCycle.cyclePeriod_eq (h : G.OnCycle d e) : G.cyclePeriod e = G.cyclePeriod d := by
  obtain ⟨k, rfl⟩ := h
  exact Function.minimalPeriod_apply_iterate (G.next_injective.mem_periodicPts d) _

theorem OnCycle.cycleDart_eq {j : ℤ} (h : G.cycleDart d j = e) (k : ℤ) :
    G.cycleDart e k = G.cycleDart d (j + k) := by
  subst h
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [← next_cycleDart, ih, next_cycleDart, add_assoc]
  | pred i ih =>
    refine G.next_injective ?_
    rw [next_cycleDart, next_cycleDart, sub_add_cancel, ih, add_assoc, sub_add_cancel]

theorem OnCycle.exists_iterate {d e : G.Dart} (h : G.OnCycle d e) :
    ∃ n, n < G.cyclePeriod d ∧ G.next^[n] d = e := by
  obtain ⟨k, rfl⟩ := h
  have hn : (0 : ℤ) < G.cyclePeriod d := Int.natCast_pos.2 (cyclePeriod_pos d)
  exact ⟨_, (Int.toNat_lt (Int.emod_nonneg _ hn.ne')).2 (Int.emod_lt_of_pos k hn), rfl⟩

theorem onCycle_iterate (d : G.Dart) (n : ℕ) : G.OnCycle d (G.next^[n] d) :=
  ⟨n, cycleDart_natCast d n⟩

/-- The cycle word lists the darts of the cycle. -/
theorem mem_cycleWord_iff : e ∈ G.cycleWord d ↔ G.OnCycle d e := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact onCycle_iterate d i
  · obtain ⟨n, hn, rfl⟩ := h.exists_iterate
    exact List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩

theorem nodup_cycleWord (d : G.Dart) : (G.cycleWord d).Nodup :=
  List.nodup_range.map_on fun _ hi _ hj h =>
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (List.mem_range.1 hi)
      (List.mem_range.1 hj)).1 h

theorem sameVertex_τ_next (d : G.Dart) : G.SameVertex (G.τ d) (G.next d) :=
  sameVertex_σ _

/-- The darts along a boundary cycle form an edge path. -/
theorem isWalk_iterate_next (d : G.Dart) (n : ℕ) :
    G.IsWalk d ((List.range n).map (G.next^[·] d)) (G.next^[n] d) := by
  induction n with
  | zero => exact isWalk_refl d
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine ih.append ((isWalk_singleton _).congr_end ?_)
    rw [Function.iterate_succ_apply']
    exact sameVertex_τ_next _

/-- A boundary cycle is a closed edge path. -/
theorem isWalk_cycleWord (d : G.Dart) : G.IsWalk d (G.cycleWord d) d := by
  have := isWalk_iterate_next d (G.cyclePeriod d)
  rwa [show G.next^[G.cyclePeriod d] d = d from Function.iterate_minimalPeriod] at this

end FatGraph

end Surface

end
