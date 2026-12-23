/-
The census of a numbered family of pieces, and pieces lying in slots.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Lifts
import Canon.Lemmas.NormalSurfaces.OrbitCount.Sound
import Mathlib.Algebra.BigOperators.Fin

/-!
# Classes of numbered pieces

When finitely many pieces are numbered by `[0, N)` and a relation on them with signs is the one
of the pairings of a system, the orbits found by the reduction are the classes of the pieces,
each with its total weight and with whether it joins the two lifts of one of its pieces.

The pieces met in practice lie in slots, in each of which they are linearly ordered.  They are
paired with the order reversed, avoiding finitely many places, and their weights change at few
places.

## Main definitions

* `OrbitCount.classOf`: the classes.
* `OrbitCount.freeRuns`, `OrbitCount.reversedPairings`: pairings that avoid given places.
* `OrbitCount.changeJumps`: the jumps in one slot of a weight that changes at given places.

## Main results

* `OrbitCount.census_of_numbering`: the census of a numbering.
* `OrbitCount.exists_edge_reversedPairings_iff`, `OrbitCount.valueAt_changeJumps`.
-/

namespace NormalSurfaces.OrbitCount

open Relation Finset

variable {α : Type*} (R : α → α → Bool → Prop)

open Classical in
/-- The pieces of the class of a piece, signs forgotten. -/
noncomputable def classOf [Fintype α] (a : α) : Finset α :=
  univ.filter (EqvGen (fun b c => ∃ o, R b c o) a)

variable {R}

section Census

variable [Fintype α] {N : ℕ} (e : α ≃ Fin N) {G : ℕ × Bool → ℕ × Bool → Prop}
  (hG : ∀ u v, G u v ↔ ∃ a b o, R a b o ∧ u.1 = (e a : ℕ) ∧ v.1 = (e b : ℕ) ∧
    v.2 = Bool.xor u.2 o)

include hG in
open scoped Classical in
/-- **The census of a numbering is that of the classes of pieces.** -/
theorem census_of_numbering [DecidableEq α] {M : Type*} [AddCommMonoid M] {f : ℕ → M} {w : α → M}
    (hf : ∀ a, f (e a) = w a) :
    census N G f = (univ.image (classOf R)).val.map fun c =>
      (∑ a ∈ c, w a, decide (∃ a ∈ c, EqvGen (LiftedRel R) (a, false) (a, true))) := by
  have hnum : ∀ a b s s',
      EqvGen G ((e a : ℕ), s) ((e b : ℕ), s') ↔ EqvGen (LiftedRel R) (a, s) (b, s') :=
    fun a b s s' => eqvGen_position_iff (pos := fun a => (e a : ℕ)) (A := Set.univ)
      (fun a _ b _ h => e.injective (Fin.ext h)) (fun _ _ _ _ => ⟨trivial, trivial⟩) hG
      (Set.mem_univ a) (Set.mem_univ b) s s'
  have horb : ∀ a, orbit N G (e a) = (classOf R a).image fun b => (e b : ℕ) := by
    intro a
    ext y
    simp only [orbit, classOf, mem_filter, mem_image, mem_range, mem_univ, true_and]
    constructor
    · rintro ⟨hy, s, s', h⟩
      refine ⟨e.symm ⟨y, hy⟩, ?_, by simp⟩
      exact eqvGen_of_eqvGen_liftedRel
        ((hnum a (e.symm ⟨y, hy⟩) s s').1 (by simpa using h))
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨s', h⟩ := (exists_liftedRel hb).1 false
      exact ⟨(e b).isLt, false, s', (hnum a b _ _).2 h⟩
  have himg : (range N).image (orbit N G) =
      (univ.image (classOf R)).image fun c => c.image fun b => (e b : ℕ) := by
    ext c
    simp only [mem_image, mem_range, mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.symm ⟨i, hi⟩, by simpa using (horb (e.symm ⟨i, hi⟩)).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e a, (e a).isLt, horb a⟩
  have hinj : Function.Injective fun b => (e b : ℕ) := fun a b h => e.injective (Fin.ext h)
  rw [census, himg, image_val_of_injOn (fun c _ d _ h => image_injective hinj h),
    Multiset.map_map]
  refine Multiset.map_congr rfl fun c _ => Prod.ext ?_ ?_
  · simp only [Function.comp_apply]
    rw [sum_image fun a _ b _ h => hinj h]
    exact sum_congr rfl fun a _ => hf a
  · simp only [Function.comp_apply, decide_eq_decide, mem_image, exists_exists_and_eq_and]
    exact exists_congr fun a => and_congr_right fun _ => hnum a a false true

end Census

section Slots

variable {m : ℕ} (len : Fin m → ℕ)

/-- The first number of a slot when the slots follow one another. -/
def slotStart (i : Fin m) : ℕ :=
  ∑ j : Fin i, len (Fin.castLE i.2.le j)

/-- The numbers of a slot follow its start. -/
theorem finSigmaFinEquiv_eq_slotStart (a : (i : Fin m) × Fin (len i)) :
    (finSigmaFinEquiv a : ℕ) = slotStart len a.1 + a.2 :=
  finSigmaFinEquiv_apply a

/-- The start of a slot as a sum over a list. -/
theorem slotStart_eq_sum_range {len' : ℕ → ℕ} (h : ∀ i : Fin m, len' i = len i) (i : Fin m) :
    ((List.range i).map len').sum = slotStart len i := by
  have e : ((List.range i).map len').sum = ∑ j ∈ range (i : ℕ), len' j := by
    simp [Finset.sum, Multiset.range]
  rw [e, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => h (Fin.castLE i.2.le j)

/-- A number lies in one slot only. -/
theorem eq_of_slotStart_le {a : (i : Fin m) × Fin (len i)} {i : Fin m}
    (h₁ : slotStart len i ≤ (finSigmaFinEquiv a : ℕ))
    (h₂ : (finSigmaFinEquiv a : ℕ) < slotStart len i + len i) : a.1 = i := by
  have e : (finSigmaFinEquiv a : ℕ) = (finSigmaFinEquiv
      (⟨i, ⟨(finSigmaFinEquiv a : ℕ) - slotStart len i, by omega⟩⟩ :
        (i : Fin m) × Fin (len i)) : ℕ) := by
    rw [finSigmaFinEquiv_eq_slotStart len ⟨i, _⟩]
    dsimp only
    omega
  exact congrArg Sigma.fst (finSigmaFinEquiv.injective (Fin.ext e))

end Slots

section Runs

/-- The maximal intervals of `[lo, hi)` without the given places, as starts and lengths. -/
def freeRuns (pts : List ℕ) (lo hi : ℕ) : List (ℕ × ℕ) :=
  ((lo :: pts.map fun p => max lo (p + 1)).map fun s =>
    (s, (pts.filter fun p => decide (s ≤ p)).foldl min hi - s)).filter fun r => decide (0 < r.2)

/-- The free runs cover exactly the other places of the interval. -/
theorem exists_mem_freeRuns_iff (pts : List ℕ) (lo hi i : ℕ) :
    (∃ r ∈ freeRuns pts lo hi, r.1 ≤ i ∧ i < r.1 + r.2) ↔ lo ≤ i ∧ i < hi ∧ i ∉ pts := by
  constructor
  · rintro ⟨r, hr, h₁, h₂⟩
    obtain ⟨hr, hpos⟩ := List.mem_filter.1 hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hr
    dsimp only at h₁ h₂
    have hlt : i < (pts.filter fun p => decide (s ≤ p)).foldl min hi := by omega
    rw [lt_foldl_min_iff] at hlt
    refine ⟨?_, hlt.1, fun hi' => ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact h₁
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hs
        omega
    · exact lt_irrefl i (hlt.2 i (List.mem_filter.2 ⟨hi', decide_eq_true h₁⟩))
  · rintro ⟨hlo, hhi, hni⟩
    let S := insert lo ((pts.toFinset.filter (· < i)).image fun p => max lo (p + 1))
    obtain ⟨s, hs, hmax⟩ := S.exists_max_image id ⟨lo, mem_insert_self _ _⟩
    have hs' : s ∈ lo :: pts.map fun p => max lo (p + 1) := by
      simp only [S, mem_insert, mem_image, mem_filter, List.mem_toFinset] at hs
      rcases hs with rfl | ⟨p, ⟨hp, -⟩, rfl⟩
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, hp, rfl⟩)]
    have hsi : s ≤ i := by
      simp only [S, mem_insert, mem_image, mem_filter, List.mem_toFinset] at hs
      rcases hs with rfl | ⟨p, ⟨-, hp⟩, rfl⟩ <;> omega
    have hlt : i < (pts.filter fun p => decide (s ≤ p)).foldl min hi := by
      refine (lt_foldl_min_iff _ _ _).2 ⟨hhi, fun p hp => ?_⟩
      obtain ⟨hp, hsp⟩ := List.mem_filter.1 hp
      rcases lt_trichotomy p i with h | rfl | h
      · have := hmax (max lo (p + 1)) (mem_insert_of_mem
          (mem_image.2 ⟨p, mem_filter.2 ⟨List.mem_toFinset.2 hp, h⟩, rfl⟩))
        simp only [id, decide_eq_true_eq] at this hsp
        omega
      · exact absurd hp hni
      · exact h
    exact ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨s, hs', rfl⟩, by simp; omega⟩, hsi, by
      dsimp only; omega⟩

/-- The free places `i` of an interval of the slot starting at `off` paired with the places `K - i`
of the slot starting at `off'`. -/
def reversedPairings (off off' K lo hi : ℕ) (pts : List ℕ) : List Pairing :=
  (freeRuns pts lo hi).map fun r => ⟨off + r.1, off' + (K + 1 - (r.1 + r.2)), r.2, true, false⟩

/-- The edges of reversed pairings. -/
theorem exists_edge_reversedPairings_iff {off off' K lo hi : ℕ} (hK : hi ≤ K + 1) (pts : List ℕ)
    (u v : ℕ × Bool) :
    (∃ p ∈ reversedPairings off off' K lo hi pts, p.Edge u v) ↔
      ∃ i, (lo ≤ i ∧ i < hi ∧ i ∉ pts) ∧ u.1 = off + i ∧ v.1 = off' + (K - i) ∧ v.2 = u.2 := by
  constructor
  · rintro ⟨p, hp, x, hx, hu, hv, hs⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have hfree := (exists_mem_freeRuns_iff pts lo hi (r.1 + x)).1
      ⟨r, hr, by omega, by dsimp only at hx; omega⟩
    have hlast := (exists_mem_freeRuns_iff pts lo hi (r.1 + r.2 - 1)).1
      ⟨r, hr, by dsimp only at hx; omega, by dsimp only at hx; omega⟩
    simp only [Pairing.image, ↓reduceIte, Bool.xor_false] at hu hv hx hs
    exact ⟨r.1 + x, hfree, by omega, by omega, hs⟩
  · rintro ⟨i, hi', hu, hv, hs⟩
    obtain ⟨r, hr, h₁, h₂⟩ := (exists_mem_freeRuns_iff pts lo hi i).2 hi'
    have hlast := (exists_mem_freeRuns_iff pts lo hi (r.1 + r.2 - 1)).1
      ⟨r, hr, by omega, by omega⟩
    refine ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, i - r.1, by dsimp only; omega, ?_, ?_, by simp [hs]⟩
    · dsimp only
      omega
    · simp only [Pairing.image, ↓reduceIte]
      omega

/-- Pairings of positive width whose edges stay below `N` stay below `N`. -/
theorem Pairing.add_width_le_of_edge {p : Pairing} {N : ℕ} (hw : 0 < p.width)
    (h : ∀ u v, p.Edge u v → u.1 < N ∧ v.1 < N) : p.low + p.width ≤ N ∧ p.high + p.width ≤ N := by
  have key : ∀ x < p.width, p.low + x < N ∧ p.image x < N := fun x hx =>
    h (p.low + x, false) (p.image x, Bool.xor false p.odd) ⟨x, hx, rfl, rfl, rfl⟩
  obtain ⟨h₁, h₂⟩ := key (p.width - 1) (by omega)
  obtain ⟨-, h₃⟩ := key 0 hw
  simp only [Pairing.image] at h₂ h₃
  split_ifs at h₂ h₃ <;> omega

variable {M : Type*} [AddCommGroup M]

/-- The jumps of a weight given by `f` on the places `[0, c]` of the slot starting at `off` and
changing there only at the given places. -/
def changeJumps (off c : ℕ) (cand : List ℕ) (f : ℕ → M) : List (ℕ × M) :=
  (off + (c + 1), -f c) ::
    (0 :: cand.filter fun i => decide (i ≤ c)).dedup.map fun i =>
      (off + i, f i - if i = 0 then 0 else f (i - 1))

/-- The jumps give the weight on their slot and nothing elsewhere. -/
theorem valueAt_changeJumps (off c : ℕ) (cand : List ℕ) (f : ℕ → M)
    (hf : ∀ i, 0 < i → i ≤ c → i ∉ cand → f i = f (i - 1)) (y : ℕ) :
    valueAt (changeJumps off c cand f) y =
      if off ≤ y ∧ y ≤ off + c then f (y - off) else 0 := by
  classical
  set L := (0 :: cand.filter fun i => decide (i ≤ c)).dedup with hL
  set g : ℕ → M := fun i => f i - if i = 0 then 0 else f (i - 1) with hg
  have htel : ∀ k, ∑ i ∈ range (k + 1), g i = f k := by
    intro k
    induction k with
    | zero => simp [hg]
    | succ k ih => rw [sum_range_succ, ih]; simp [hg]
  have hsum : ∀ l : List ℕ, l.Nodup → valueAt (l.map fun i => (off + i, g i)) y =
      ∑ i ∈ l.toFinset.filter (fun i => off + i ≤ y), g i := by
    intro l hl
    induction l with
    | nil => simp [valueAt_nil]
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
      rw [List.map_cons, valueAt_cons, ih hl, List.toFinset_cons, filter_insert]
      split_ifs
      · rw [sum_insert (by simp [ha])]
      · simp
  have hmem : ∀ i, i ∈ L.toFinset ↔ i = 0 ∨ (i ∈ cand ∧ i ≤ c) := by simp [hL]
  have hpart : ∀ k ≤ c, ∑ i ∈ L.toFinset.filter (· ≤ k), g i = f k := by
    intro k hk
    rw [← htel k]
    refine sum_subset (fun i hi => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hi).2))
      fun i hi hi' => ?_
    rw [mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact (hi' (mem_filter.2 ⟨(hmem 0).2 (.inl rfl), Nat.zero_le _⟩)).elim
    · have : i ∉ cand := fun h =>
        hi' (mem_filter.2 ⟨(hmem i).2 (.inr ⟨h, by omega⟩), by omega⟩)
      simp [hg, hf i hpos (by omega) this, hpos.ne']
  show valueAt ((off + (c + 1), -f c) :: L.map fun i => (off + i, g i)) y = _
  rw [valueAt_cons, hsum L (List.nodup_dedup _)]
  by_cases hoff : off ≤ y
  · by_cases hc : y ≤ off + c
    · rw [if_neg (by dsimp only; omega), zero_add, if_pos ⟨hoff, hc⟩, ← hpart (y - off) (by omega)]
      exact sum_congr (filter_congr fun i _ => by omega) fun _ _ => rfl
    · rw [if_pos (by dsimp only; omega), if_neg (by omega),
        show L.toFinset.filter (fun i => off + i ≤ y) = L.toFinset.filter (· ≤ c) from
          filter_congr fun i hi => by
            rcases (hmem i).1 hi with rfl | ⟨-, h⟩ <;> omega, hpart c le_rfl]
      exact neg_add_cancel _
  · rw [if_neg (by dsimp only; omega), if_neg (by omega), zero_add]
    exact sum_eq_zero fun i hi => absurd (mem_filter.1 hi).2 (by omega)

end Runs

end NormalSurfaces.OrbitCount
