/-
Signs of increasing tetrahedra from the parities of their faces.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Pairing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Signs from parities

For tetrahedra listed once each with increasing labels, a triangle has the coefficient zero in the
signed faces when it lies in two with opposite parities, and a unit when it lies in one.

## Main results

* `LowDimensionalTopology.ListedGroup.mem_signedFaces`, `faceCoeff_signedFaces`.
* `LowDimensionalTopology.ListedGroup.exists_signs_of_parity`.
-/

namespace LowDimensionalTopology.ListedGroup

/-- The face of four labels opposite to the one of the given place. -/
def faceWithout (l : List ℕ) : Fin 4 → List ℕ :=
  ![[l.getD 1 0, l.getD 2 0, l.getD 3 0], [l.getD 0 0, l.getD 2 0, l.getD 3 0],
    [l.getD 0 0, l.getD 1 0, l.getD 3 0], [l.getD 0 0, l.getD 1 0, l.getD 2 0]]

/-- The sign of a parity. -/
def paritySign (p : ZMod 2) : ℤ := if p = 0 then 1 else -1

theorem tetraFaces_eq (l : List ℕ) (σ : Bool) :
    tetraFaces l σ = (List.finRange 4).map fun j =>
      (faceWithout l j, paritySign ((if σ then 0 else 1) + ((j : ℕ) : ZMod 2))) := by
  rw [show List.finRange 4 = [0, 1, 2, 3] from rfl]
  cases σ <;> simp [tetraFaces, faceWithout, paritySign, signOf] <;> decide

/-- Different places of increasing labels give different faces. -/
theorem faceWithout_injective {l : List ℕ} (hl : l.Pairwise (· < ·)) (h4 : l.length = 4) :
    Function.Injective (faceWithout l) := by
  obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w, l = [x, y, z, w] := by
    match l, h4 with
    | [x, y, z, w], _ => exact ⟨x, y, z, w, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hl
  obtain ⟨⟨hxy, hxz, hxw⟩, ⟨hyz, hyw⟩, hzw, -⟩ := hl
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [faceWithout] at h ⊢ <;> omega

/-- The faces are the three-element sublists. -/
theorem exists_faceWithout_iff {l u : List ℕ} (hl : l.Pairwise (· < ·)) (h4 : l.length = 4)
    (hu : u.Pairwise (· < ·)) (h3 : u.length = 3) :
    (∃ j, faceWithout l j = u) ↔ u ⊆ l := by
  obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w, l = [x, y, z, w] := by
    match l, h4 with
    | [x, y, z, w], _ => exact ⟨x, y, z, w, rfl⟩
  obtain ⟨p, q, r, rfl⟩ : ∃ p q r, u = [p, q, r] := by
    match u, h3 with
    | [p, q, r], _ => exact ⟨p, q, r, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hl hu
  simp [faceWithout, Fin.exists_fin_succ, List.subset_def]
  omega

variable {T : List (List ℕ)} {s : List Bool}

/-- The places of a list at which the tetrahedron has the triangle as a face. -/
def facePlaces (T : List (List ℕ)) (u : List ℕ) : Finset ℕ :=
  (Finset.range T.length).filter fun i => u ⊆ T.getD i []

/-- A term of the signed faces. -/
theorem mem_signedFaces {q : List ℕ × ℤ} (hq : q ∈ signedFaces T s) :
    ∃ i < T.length, ∃ j, q.1 = faceWithout (T.getD i []) j := by
  obtain ⟨i, hi, hq⟩ := List.mem_flatMap.1 hq
  rw [tetraFaces_eq] at hq
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
  exact ⟨i, List.mem_range.1 hi, j, rfl⟩

/-- The coefficient of a triangle is the sum over its places. -/
theorem faceCoeff_signedFaces (hT : ∀ l ∈ T, l.Pairwise (· < ·) ∧ l.length = 4) {u : List ℕ}
    (hu : u.Pairwise (· < ·)) (h3 : u.length = 3) (ε : ℕ → ZMod 2) (δ : ℕ → ZMod 2)
    (hs : ∀ i < T.length, (if s.getD i false then (0 : ZMod 2) else 1) = ε i)
    (hδ : ∀ i < T.length, ∀ j, faceWithout (T.getD i []) j = u → ((j : ℕ) : ZMod 2) = δ i) :
    faceCoeff (signedFaces T s) u = ∑ i ∈ facePlaces T u, paritySign (ε i + δ i) := by
  have hget : ∀ i < T.length, T.getD i [] ∈ T := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hterm : ∀ i < T.length, faceCoeff (tetraFaces (T.getD i []) (s.getD i false)) u =
      if u ⊆ T.getD i [] then paritySign (ε i + δ i) else 0 := by
    intro i hi
    obtain ⟨hinc, h4⟩ := hT _ (hget i hi)
    rw [tetraFaces_eq, faceCoeff, List.map_map, hs i hi, ← List.sum_toFinset _
      (List.nodup_finRange 4), List.toFinset_finRange]
    simp only [Function.comp_apply]
    by_cases hsub : u ⊆ T.getD i []
    · obtain ⟨j, hj⟩ := (exists_faceWithout_iff hinc h4 hu h3).2 hsub
      rw [if_pos hsub, Finset.sum_eq_single j (fun k _ hk => ?_)
        fun h => absurd (Finset.mem_univ j) h]
      · rw [decide_eq_true hj, cond_true, hδ i hi j hj]
      · rw [decide_eq_false fun e : faceWithout (T.getD i []) k = u =>
          hk (faceWithout_injective hinc h4 (e.trans hj.symm)), cond_false]
    · rw [if_neg hsub]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [decide_eq_false fun e : faceWithout (T.getD i []) k = u =>
        hsub ((exists_faceWithout_iff hinc h4 hu h3).1 ⟨k, e⟩), cond_false]
  have happ : ∀ A B : List (List ℕ × ℤ), faceCoeff (A ++ B) u = faceCoeff A u + faceCoeff B u :=
    fun A B => by simp [faceCoeff]
  have hflat : ∀ L : List ℕ,
      faceCoeff (L.flatMap fun i => tetraFaces (T.getD i []) (s.getD i false)) u =
        (L.map fun i => faceCoeff (tetraFaces (T.getD i []) (s.getD i false)) u).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.flatMap_cons, happ, ih, List.map_cons, List.sum_cons]
  rw [signedFaces, hflat, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, facePlaces,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i hi => hterm i (Finset.mem_range.1 hi)

/-- **Signs from parities**: when each triangle is in at most two of the tetrahedra, the two with
opposite parities, signs exist that cancel exactly off the triangles in one. -/
theorem exists_signs_of_parity (hT : ∀ l ∈ T, l.Pairwise (· < ·) ∧ l.length = 4)
    (ε : ℕ → ZMod 2) (δ : ℕ → List ℕ → ZMod 2)
    (hδ : ∀ i < T.length, ∀ j, δ i (faceWithout (T.getD i []) j) = ((j : ℕ) : ZMod 2))
    (htwo : ∀ u : List ℕ, u.Pairwise (· < ·) → u.length = 3 → (facePlaces T u).card ≤ 2 ∧
      ∀ i ∈ facePlaces T u, ∀ k ∈ facePlaces T u, i ≠ k → ε i + δ i u + (ε k + δ k u) = 1) :
    ∃ s : List Bool, ∀ u : List ℕ, u.Pairwise (· < ·) → u.length = 3 →
      ((facePlaces T u).card ≠ 1 → faceCoeff (signedFaces T s) u = 0) ∧
      ((facePlaces T u).card = 1 →
        faceCoeff (signedFaces T s) u = 1 ∨ faceCoeff (signedFaces T s) u = -1) := by
  refine ⟨(List.range T.length).map fun i => decide (ε i = 0), fun u hu h3 => ?_⟩
  rw [faceCoeff_signedFaces hT hu h3 ε (δ · u) (fun i hi => ?_)
    fun i hi j hj => (hj ▸ hδ i hi j).symm]
  · obtain ⟨hle, hopp⟩ := htwo u hu h3
    refine ⟨fun hne => ?_, fun hone => ?_⟩
    · rcases Nat.lt_or_ge (facePlaces T u).card 1 with h | h
      · simp [Finset.card_eq_zero.1 (Nat.lt_one_iff.1 h)]
      · obtain ⟨i, k, hik, he⟩ := Finset.card_eq_two.1 (show (facePlaces T u).card = 2 by omega)
        have hsum := hopp i (by simp [he]) k (by simp [he]) hik
        rw [he, Finset.sum_pair hik]
        generalize ε i + δ i u = x, ε k + δ k u = y at hsum
        revert x y
        decide
    · obtain ⟨i, he⟩ := Finset.card_eq_one.1 hone
      rw [he, Finset.sum_singleton, paritySign]
      split_ifs <;> simp
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    generalize ε i = x
    revert x
    decide

end LowDimensionalTopology.ListedGroup
