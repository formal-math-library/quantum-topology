/-
The list of a walk of two involutions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Mathlib.Data.List.Nodup

/-!
# Walks of two involutions

Two involutions, the first without fixed points, lead from a fixed point of the second along one
walk to the other fixed point of its class.

## Main results

* `Knottedness.exists_walk`: the list of a walk of two involutions between its two ends.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- A stretch of a walk between two fixed ends is its class. -/
private theorem exists_zpow_iff {H : Type*} {a b : Perm H} (ha : ∀ x, a (a x) = x)
    (hb : ∀ x, b (b x) = x) {x : H} (hx : b x = x) {h : ℕ} (hh : 0 < h)
    (hlast : b (((a * b) ^ (h : ℤ)) x) = ((a * b) ^ (h : ℤ)) x) (y : H) :
    (∃ n : ℤ, -(h : ℤ) < n ∧ n ≤ h ∧ ((a * b) ^ n) x = y) ↔ circleSetoid a b x y := by
  set f := a * b with hf
  have hwalk := apply_walk_of_fixed hb ha hx
  let T : H → Prop := fun z => ∃ n : ℤ, -(h : ℤ) < n ∧ n ≤ h ∧ (f ^ n) x = z
  constructor
  · rintro ⟨n, -, -, rfl⟩
    exact circleSetoid_zpow b a x n |> fun e => (circleSetoid_le (r := circleSetoid a b)
      (circleSetoid_right a b) (circleSetoid_left a b)) e
  · intro e
    have key : ∀ z, T z → T (a z) ∧ T (b z) := by
      rintro _ ⟨n, hn, hn', rfl⟩
      refine ⟨⟨1 - n, by omega, by omega, ((hwalk n).2).symm⟩, ?_⟩
      rcases eq_or_ne n (h : ℤ) with rfl | hne
      · exact ⟨h, by omega, le_refl _, hlast.symm⟩
      · exact ⟨-n, by omega, by omega, ((hwalk n).1).symm⟩
    have hle : circleSetoid a b ≤ Setoid.ker T := circleSetoid_le
      (fun z => propext ⟨fun e => (key z e).1, fun e => ha z ▸ (key _ e).1⟩)
      fun z => propext ⟨fun e => (key z e).2, fun e => hb z ▸ (key _ e).2⟩
    exact (Eq.to_iff (hle e)).1 ⟨0, by omega, by omega, by simp⟩

/-- **The walk from an end.** In a class of two involutions that holds a fixed point of the second
one, the first having none, a list passes each side once, from one end to the other. -/
theorem exists_walk {H : Type*} [Finite H] {a b : Perm H} (ha : ∀ x, a (a x) = x)
    (haf : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) {x : H} (hx : b x = x) :
    ∃ l : List H, (l ++ l.map a).Nodup ∧
      (∀ y, y ∈ l ∨ a y ∈ l ↔ circleSetoid a b x y) ∧
      (∀ p ∈ l.zip l.tail, b p.1 = a p.2 ∧ b p.1 ≠ p.1) ∧
      l.head? = some (a x) ∧ ∀ z ∈ l.getLast?, b z = z ∧ z ≠ x := by
  classical
  set f := a * b with hf
  have hwalk := apply_walk_of_fixed hb ha hx
  have hex : ∃ n : ℕ, b ((f ^ ((n : ℤ) + 1)) x) = (f ^ ((n : ℤ) + 1)) x :=
    ⟨orderOf f - 1, by
      have : ((orderOf f - 1 : ℕ) : ℤ) + 1 = (orderOf f : ℕ) := by
        have := orderOf_pos f
        omega
      rw [this, zpow_natCast, pow_orderOf_eq_one, Perm.one_apply, hx]⟩
  set h := Nat.find hex + 1 with hh
  have hlast : b ((f ^ (h : ℤ)) x) = (f ^ (h : ℤ)) x := by
    rw [hh, Nat.cast_succ]
    exact Nat.find_spec hex
  have hmin : ∀ k : ℕ, 0 < k → k < h → b ((f ^ (k : ℤ)) x) ≠ (f ^ (k : ℤ)) x := fun k hk hkh => by
    have := Nat.find_min hex (show k - 1 < Nat.find hex by omega)
    rwa [show ((k - 1 : ℕ) : ℤ) + 1 = k by omega] at this
  have hadd : ∀ m n : ℤ, (f ^ (m + n)) x = (f ^ m) ((f ^ n) x) := fun m n => by
    rw [zpow_add, Perm.mul_apply]
  have hdist : ∀ m n : ℤ, -(h : ℤ) < n → n < m → m ≤ h → (f ^ m) x ≠ (f ^ n) x := by
    intro m n hn hnm hm e
    obtain ⟨d, hd⟩ : ∃ d : ℕ, m - n = d := ⟨(m - n).toNat, by omega⟩
    have hper : (f ^ (d : ℤ)) x = x := by
      refine (f ^ n).injective ?_
      rw [← hadd, show n + (d : ℤ) = m by omega, e]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
    · refine hmin j (by omega) (by omega) ?_
      rw [(hwalk _).1]
      conv_lhs => rw [← hper, ← hadd]
      congr 2
      omega
    · refine haf ((f ^ ((j : ℤ) + 1)) x) ?_
      rw [(hwalk _).2]
      conv_lhs => rw [← hper, ← hadd]
      congr 2
      omega
  have heq : ∀ m n : ℤ, -(h : ℤ) < n → n ≤ h → -(h : ℤ) < m → m ≤ h →
      (f ^ m) x = (f ^ n) x → m = n := fun m n hn hn' hm hm' e => by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact absurd e.symm (hdist n m hm hlt hn')
    · exact heq
    · exact absurd e (hdist m n hn hgt hm')
  let l : List H := (List.range h).map fun i : ℕ => (f ^ ((i : ℤ) + 1)) x
  have hmem : ∀ y, y ∈ l ↔ ∃ i : ℕ, i < h ∧ (f ^ ((i : ℤ) + 1)) x = y := fun y => by
    simp [l]
  refine ⟨l, ?_, fun y => ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range,
      List.Nodup.map a.injective (List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range),
      fun y hy z hz e => ?_⟩
    · rw [List.mem_range] at hi hj
      have := heq _ _ (by omega) (by omega) (by omega) (by omega) e
      omega
    · rw [List.mem_range] at hi hj
      have := heq _ _ (by omega) (by omega) (by omega) (by omega) e
      omega
    · obtain ⟨i, hi, rfl⟩ := (hmem y).1 hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨j, hj, rfl⟩ := (hmem w).1 hw
      rw [(hwalk _).2] at e
      have := heq _ _ (by omega) (by omega) (by omega) (by omega) e
      omega
  · let T : H → Prop := fun z => ∃ n : ℤ, -(h : ℤ) < n ∧ n ≤ h ∧ (f ^ n) x = z
    have hT : ∀ z, (z ∈ l ∨ a z ∈ l) ↔ T z := fun z => by
      refine ⟨?_, fun ⟨n, hn, hn', e⟩ => ?_⟩
      · rintro (e | e)
        · obtain ⟨i, hi, e⟩ := (hmem z).1 e
          exact ⟨_, by omega, by omega, e⟩
        · obtain ⟨i, hi, e⟩ := (hmem _).1 e
          exact ⟨1 - ((i : ℤ) + 1), by omega, by omega, by rw [← (hwalk _).2, e, ha]⟩
      · rcases lt_or_ge 0 n with hpos | hnon
        · exact .inl ((hmem z).2 ⟨(n - 1).toNat, by omega, by
            rw [show ((n - 1).toNat : ℤ) + 1 = n by omega, e]⟩)
        · exact .inr ((hmem _).2 ⟨(-n).toNat, by omega, by
            rw [← e, (hwalk _).2, show ((-n).toNat : ℤ) + 1 = 1 - n by omega]⟩)
    rw [hT]
    exact exists_zpow_iff ha hb hx (by omega) hlast y
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip, List.length_tail, l, List.length_map, List.length_range] at hi
    simp only [l, List.getElem_zip, List.getElem_tail, List.getElem_map, List.getElem_range]
    refine ⟨?_, ?_⟩
    · rw [(hwalk _).1, (hwalk _).2]
      congr 2
    · have := hmin (i + 1) (by omega) (by omega)
      simpa using this
  · simp only [l, List.head?_map, List.head?_range]
    rw [if_neg (by omega), Option.map_some]
    simp [f, hx]
  · intro z hz
    simp only [l, List.getLast?_map, List.getLast?_range] at hz
    rw [if_neg (by omega), Option.map_some, Option.mem_some_iff] at hz
    subst hz
    rw [show ((h - 1 : ℕ) : ℤ) + 1 = h by omega]
    refine ⟨hlast, fun e => ?_⟩
    have := heq (h : ℤ) 0 (by omega) (by omega) (by omega) le_rfl (by simpa using e)
    omega

end NormalSurfaces.Knottedness
