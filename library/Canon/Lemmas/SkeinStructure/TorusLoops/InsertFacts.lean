/-
Braids round an axis with one more still or turning strand inside or outside.
-/
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.Braid.GeometricSymmetry
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.Garside.ArtinDelta
import Canon.Lemmas.SkeinStructure.TorusLoops.Insert

/-!
# One more strand round an axis

A braid round an axis with one more strand outside, still or turning once round the axis, and one
with one more strand inside, close to products with the closures of those single strands.

## Main definitions

* `SkeinStructure.TorusLoops.IsInserted g G`: `G` is `g` with a strand inserted next to the axis.

## Main results

* `SkeinStructure.TorusLoops.closure_shiftHom_zero`, `closure_desc_turn_asc_shiftHom`: a strand
  outside.
* `SkeinStructure.TorusLoops.IsInserted.closure_eq`, `closure_mul_turn`: a strand inside.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Braid Braid.ClosedBraid

variable {R : Type*} [CommRing R] (a z δ : R)

/-- A braid which fixes a slot has a word which fixes it. -/
theorem exists_word_fixing {n : ℕ} {g : BraidGroup n} {o : Fin n}
    (hg : BraidGroup.toPerm n g o = o) :
    ∃ w, BraidGroup.mk n (FreeGroup.mk w) = g ∧ strandPerm w o = o := by
  obtain ⟨w, rfl⟩ := Homfly.LoopBands.exists_word g
  exact ⟨w, rfl, strandPerm_apply_eq_self hg⟩

/-- A full turn of two neighbours moves no slot. -/
theorem strandPerm_turn {n : ℕ} (i : Fin (n - 1)) (b : Bool) (k : Fin n) :
    strandPerm [(i, b), (i, b)] k = k := by
  rw [strandPerm_cons, strandPerm_cons, strandPerm_nil, one_mul, Equiv.Perm.mul_apply]
  exact adjSwap_adjSwap i k

/-- The slots of the letters of a word moved to the first slots are the same. -/
theorem map_val_map_shiftLetter_zero {n N : ℕ} (h : 0 + n ≤ N)
    (w : List (Fin (n - 1) × Bool)) :
    (w.map (shiftLetter 0 h)).map (fun l => ((l.1 : ℕ), l.2)) =
      w.map fun l => ((l.1 : ℕ), l.2) := by
  simp [List.map_map, Function.comp_def, shiftLetter]

/-- **A still strand outside.** -/
theorem closure_shiftHom_zero {n : ℕ} {g : BraidGroup (n + 2)}
    (hg : BraidGroup.toPerm (n + 2) g 0 = 0) (h : 0 + (n + 2) ≤ n + 3) :
    closure a z δ (0 : Fin (n + 3)) (BraidGroup.shiftHom 0 h g) =
      closure a z δ (0 : Fin 2) 1 * closure a z δ (0 : Fin (n + 2)) g := by
  obtain ⟨v, rfl, hv⟩ := exists_word_fixing hg
  rw [← mk_map_shiftLetter, closure_eq_mul_of_slots a z δ (c := n + 1) (m := 1) (u := [])
    (v := v) (by omega) rfl (by rw [strandPerm_nil]; rfl) hv
    (by simp [shiftLetter, insertRow]), ← FreeGroup.one_eq_mk, map_one]

/-- The letters from the slot `i` upwards make the ascending product. -/
theorem mk_ofFn_up {N : ℕ} (i : ℕ) : ∀ (k : ℕ) (h : i + k ≤ N - 1),
    BraidGroup.mk N (FreeGroup.mk (List.ofFn fun t : Fin k =>
      ((⟨i + t, by omega⟩ : Fin (N - 1)), true))) =
      Garside.ascProd (fun l => BraidGroup.σNat N (i + l)) k
  | 0, _ => by simp [Garside.ascProd_zero, ← FreeGroup.one_eq_mk]
  | k + 1, h => by
    rw [List.ofFn_succ', List.concat_eq_append, ← FreeGroup.mul_mk, map_mul, Garside.ascProd_succ,
      ← mk_ofFn_up i k (by omega)]
    congr 1
    show BraidGroup.σ _ = _
    rw [BraidGroup.σNat_of_lt (show i + k < N - 1 by omega)]
    congr 1

/-- The letters down to the slot `i` make the descending product. -/
theorem mk_ofFn_down {N : ℕ} (i : ℕ) : ∀ (k : ℕ) (h : i + k ≤ N - 1),
    BraidGroup.mk N (FreeGroup.mk (List.ofFn fun t : Fin k =>
      ((⟨i + (k - 1 - t), by omega⟩ : Fin (N - 1)), true))) =
      Garside.descProd (fun l => BraidGroup.σNat N (i + l)) k
  | 0, _ => by simp [Garside.descProd_zero, ← FreeGroup.one_eq_mk]
  | k + 1, h => by
    rw [List.ofFn_succ, ← List.singleton_append, ← FreeGroup.mul_mk, map_mul,
      Garside.descProd_succ, ← mk_ofFn_down i k (by omega)]
    congr 1
    · show BraidGroup.σ _ = _
      rw [BraidGroup.σNat_of_lt (show i + k < N - 1 by omega)]
      congr 1
    · congr 3
      funext t
      simp only [Fin.val_succ, Prod.mk.injEq, Fin.mk.injEq, and_true]
      omega

/-- The word of two turns at the axis with the row is the passage in and back out. -/
theorem insertRow_turn (c : ℕ) (b : Bool) :
    (insertRow c [((⟨0, by omega⟩ : Fin (1 + 1 - 1)), b), (⟨0, by omega⟩, b)] 0) =
      List.ofFn (fun t : Fin (c + 1) => ((⟨0 + (c + 1 - 1 - t), by omega⟩ : Fin (c + 2 - 1)), b)) ++
        List.ofFn fun t : Fin (c + 1) => ((⟨0 + t, by omega⟩ : Fin (c + 2 - 1)), b) := by
  simp [insertRow, insertLetter, slotSwap]

/-- **A turning strand outside.** -/
theorem closure_desc_turn_asc_shiftHom {n : ℕ} {g : BraidGroup (n + 2)}
    (hg : BraidGroup.toPerm (n + 2) g 0 = 0) (h : 0 + (n + 2) ≤ n + 3) :
    closure a z δ (0 : Fin (n + 3))
        (Garside.descProd (fun l => BraidGroup.σNat (n + 3) (l + 1)) (n + 1) *
          (BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩) *
          Garside.ascProd (fun l => BraidGroup.σNat (n + 3) (l + 1)) (n + 1) *
          BraidGroup.shiftHom 0 h g) =
      closure a z δ (0 : Fin 2) (BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩) *
        closure a z δ (0 : Fin (n + 2)) g := by
  obtain ⟨v, rfl, hv⟩ := exists_word_fixing hg
  set u : List (Fin (1 + 1 - 1) × Bool) := [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)]
  have hu : BraidGroup.mk 2 (FreeGroup.mk u) =
      BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩ := by
    rw [show u = [(⟨0, by omega⟩, true)] ++ [(⟨0, by omega⟩, true)] from rfl, ← FreeGroup.mul_mk,
      map_mul]
    rfl
  have hd : ∀ k, Garside.descProd (fun l => BraidGroup.σNat (n + 3) (0 + l)) (k + 1) =
      Garside.descProd (fun l => BraidGroup.σNat (n + 3) (l + 1)) k *
        BraidGroup.σNat (n + 3) 0 := fun k => by
    induction k with
    | zero => simp [Garside.descProd]
    | succ k ih =>
      rw [Garside.descProd_succ, ih, Garside.descProd_succ _ k]
      simp [mul_assoc]
  have ha : ∀ k, Garside.ascProd (fun l => BraidGroup.σNat (n + 3) (0 + l)) (k + 1) =
      BraidGroup.σNat (n + 3) 0 *
        Garside.ascProd (fun l => BraidGroup.σNat (n + 3) (l + 1)) k := fun k => by
    induction k with
    | zero => simp [Garside.ascProd]
    | succ k ih =>
      rw [Garside.ascProd_succ, ih, Garside.ascProd_succ _ k]
      simp [mul_assoc]
  have hW : Garside.descProd (fun l => BraidGroup.σNat (n + 3) (l + 1)) (n + 1) *
      (BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩) *
      Garside.ascProd (fun l => BraidGroup.σNat (n + 3) (l + 1)) (n + 1) *
      BraidGroup.shiftHom 0 h (BraidGroup.mk _ (FreeGroup.mk v)) =
      BraidGroup.mk (n + 3) (FreeGroup.mk ((List.ofFn fun t : Fin (n + 1 + 1) =>
          ((⟨0 + (n + 1 + 1 - 1 - t), by omega⟩ : Fin (n + 3 - 1)), true)) ++
        (List.ofFn fun t : Fin (n + 1 + 1) => ((⟨0 + t, by omega⟩ : Fin (n + 3 - 1)), true)) ++
          v.map (shiftLetter 0 h))) := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, mk_map_shiftLetter,
      mk_ofFn_down 0 (n + 1 + 1) (by omega), mk_ofFn_up 0 (n + 1 + 1) (by omega), hd, ha,
      BraidGroup.σNat_of_lt (show 0 < n + 3 - 1 by omega)]
    simp [mul_assoc]
  rw [hW, ← hu]
  refine closure_eq_mul_of_slots a z δ (c := n + 1) (m := 1) (by omega) rfl ?_ hv ?_
  · show strandPerm u 0 = 0
    exact strandPerm_turn _ _ _
  · simp only [u, insertRow_turn, List.map_append, map_val_map_shiftLetter_zero, List.map_ofFn,
      Function.comp_def]

/-- The word read with a row after two words in succession. -/
theorem insertRow_append {m c : ℕ} (u w : List (Fin (m + 1 - 1) × Bool)) (k : Fin (m + 1)) :
    insertRow c (u ++ w) k = insertRow c u k ++ insertRow c w (strandPerm u k) := by
  induction u generalizing k with
  | nil => rw [strandPerm_nil]; rfl
  | cons l u ih =>
    rw [List.cons_append, insertRow, insertRow, ih, List.append_assoc, strandPerm_cons]
    rfl

/-- The letters read at an undone letter undo those read at the letter. -/
theorem invRev_insertLetter {m c : ℕ} (i : Fin (m + 1 - 1)) (b : Bool) (k : Fin (m + 1)) :
    FreeGroup.invRev (insertLetter c (i, b) k) = insertLetter c (i, !b) (slotSwap i k) := by
  have hs : (slotSwap i k : ℕ) = if (k : ℕ) = i then (i : ℕ) + 1 else
      if (k : ℕ) = i + 1 then (i : ℕ) else k := slotSwap_trans_val (Equiv.refl _) i k
  unfold insertLetter
  dsimp only
  rw [hs]
  rcases eq_or_ne (k : ℕ) i with hk | hk
  · rw [if_pos hk.symm, if_pos hk, if_neg (show (i : ℕ) ≠ i + 1 by omega), if_pos rfl]
    refine List.ext_getElem (by simp [FreeGroup.invRev]) fun j h₁ h₂ => ?_
    simp only [FreeGroup.invRev, List.length_reverse, List.length_map, List.length_ofFn] at h₁ h₂
    simp only [FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.getElem_ofFn,
      List.length_map, List.length_ofFn, Prod.mk.injEq, Fin.ext_iff, and_true]
    omega
  rcases eq_or_ne (k : ℕ) (i + 1) with hk' | hk'
  · rw [if_neg hk.symm, if_pos hk'.symm, if_neg hk, if_pos hk', if_pos rfl]
    refine List.ext_getElem (by simp [FreeGroup.invRev]) fun j h₁ h₂ => ?_
    simp only [FreeGroup.invRev, List.length_reverse, List.length_map, List.length_ofFn] at h₁ h₂
    simp only [FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.getElem_ofFn,
      List.length_map, List.length_ofFn, Prod.mk.injEq, Fin.ext_iff, and_true]
    omega
  rw [if_neg hk.symm, if_neg hk'.symm, if_neg hk, if_neg hk', if_neg hk.symm, if_neg hk'.symm]
  split_ifs <;> simp [FreeGroup.invRev]

/-- The word read at an undone word undoes the word read. -/
theorem invRev_insertRow {m c : ℕ} (u : List (Fin (m + 1 - 1) × Bool)) (k : Fin (m + 1)) :
    FreeGroup.invRev (insertRow c u k) = insertRow c (FreeGroup.invRev u) (strandPerm u k) := by
  induction u generalizing k with
  | nil => simp [insertRow, FreeGroup.invRev]
  | cons l u ih =>
    rw [FreeGroup.invRev_cons, insertRow, FreeGroup.invRev_append, insertRow_append, ih,
      strandPerm_cons, strandPerm_invRev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply]
    congr 1
    rw [show FreeGroup.invRev [l] = [(l.1, !l.2)] by simp [FreeGroup.invRev]]
    simp only [insertRow, List.append_nil]
    exact invRev_insertLetter l.1 l.2 k

/-- The braid `G` is the braid `g`, which fixes the axis, with one strand inserted next to the
axis, which it follows. -/
def IsInserted {n : ℕ} (g : BraidGroup (n + 2)) (G : BraidGroup (n + 3)) : Prop :=
  ∃ u : List (Fin (n + 1 + 1 - 1) × Bool), strandPerm u 0 = 0 ∧
    BraidGroup.mk (n + 2) (FreeGroup.mk u) = g ∧
    BraidGroup.mk (n + 3) (FreeGroup.mk ((insertRow 1 u 0).map
      (shiftLetter 0 (show 0 + (1 + (n + 1 + 1)) ≤ n + 3 by omega)))) = G

variable {n : ℕ} {g g' : BraidGroup (n + 2)} {G G' : BraidGroup (n + 3)}

/-- Inserting a strand respects products. -/
theorem IsInserted.mul (h : IsInserted g G) (h' : IsInserted g' G') :
    IsInserted (g * g') (G * G') := by
  obtain ⟨u, hu, rfl, rfl⟩ := h
  obtain ⟨w, hw, rfl, rfl⟩ := h'
  refine ⟨u ++ w, ?_, ?_, ?_⟩
  · rw [strandPerm_append, Equiv.Perm.mul_apply, hu, hw]
  · rw [← FreeGroup.mul_mk, map_mul]
  · rw [insertRow_append, hu, List.map_append, ← FreeGroup.mul_mk, map_mul]

/-- Inserting a strand in the trivial braid gives the trivial braid. -/
theorem IsInserted.one : IsInserted (1 : BraidGroup (n + 2)) 1 :=
  ⟨[], by rw [strandPerm_nil]; rfl, by rw [← FreeGroup.one_eq_mk, map_one],
    by rw [insertRow, List.map_nil, ← FreeGroup.one_eq_mk, map_one]⟩

/-- Inserting a strand respects inverses. -/
theorem IsInserted.inv (h : IsInserted g G) : IsInserted g⁻¹ G⁻¹ := by
  obtain ⟨u, hu, rfl, rfl⟩ := h
  refine ⟨FreeGroup.invRev u, ?_, by rw [← map_inv, FreeGroup.inv_mk], ?_⟩
  · rw [strandPerm_invRev, Equiv.Perm.inv_eq_iff_eq, hu]
  · rw [← map_inv, FreeGroup.inv_mk]
    congr 2
    have := invRev_insertRow (c := 1) u (0 : Fin (n + 1 + 1))
    rw [hu] at this
    rw [← this]
    simp [FreeGroup.invRev, List.map_map, Function.comp_def, shiftLetter]

/-- A generator away from the axis moves one slot outwards. -/
theorem isInserted_σNat_succ {i : ℕ} (hi : i < n) :
    IsInserted (BraidGroup.σNat (n + 2) (i + 1)) (BraidGroup.σNat (n + 3) (i + 2)) := by
  refine ⟨[(⟨i + 1, by omega⟩, true)], ?_, ?_, ?_⟩
  · simp only [strandPerm_cons, strandPerm_nil, one_mul]
    exact Fin.ext (adjSwap_val_other _ (by simp) (by simp))
  · rw [BraidGroup.σNat_of_lt (show i + 1 < n + 2 - 1 by omega)]
    rfl
  · rw [BraidGroup.σNat_of_lt (show i + 2 < n + 3 - 1 by omega)]
    simp [insertRow, insertLetter, shiftLetter]
    rfl

/-- The turn of the inner strand becomes a passage over the inserted strand. -/
theorem isInserted_turn :
    IsInserted (BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩ : BraidGroup (n + 2))
      (BraidGroup.σ ⟨1, by omega⟩ * (BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩) *
        BraidGroup.σ ⟨1, by omega⟩) := by
  refine ⟨[(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)], ?_, ?_, ?_⟩
  · exact strandPerm_turn _ _ _
  · rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
    rfl
  · simp only [insertRow, insertLetter, slotSwap]
    simp [List.ofFn_succ, shiftLetter]
    rw [show ∀ p q r s : Fin (n + 3 - 1) × Bool, [p, q, r, s] = [p] ++ ([q] ++ [r]) ++ [s] from
      fun _ _ _ _ => rfl, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul,
      map_mul, map_mul]
    rfl

/-- **A still strand inside.** -/
theorem IsInserted.closure_eq (h : IsInserted g G) :
    closure a z δ (0 : Fin (n + 3)) G =
      closure a z δ (0 : Fin (n + 2)) g * closure a z δ (0 : Fin 2) 1 := by
  obtain ⟨u, hu, rfl, rfl⟩ := h
  rw [closure_eq_mul_of_slots a z δ (c := 1) (m := n + 1) (u := u) (v := []) (by omega) rfl hu
    (by rw [strandPerm_nil]; rfl) (by simp [shiftLetter]),
    ← FreeGroup.one_eq_mk, map_one]

/-- **A turning strand inside.** -/
theorem IsInserted.closure_mul_turn (h : IsInserted g G) :
    closure a z δ (0 : Fin (n + 3))
        (G * (BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩)) =
      closure a z δ (0 : Fin (n + 2)) g *
        closure a z δ (0 : Fin 2) (BraidGroup.σ ⟨0, by omega⟩ * BraidGroup.σ ⟨0, by omega⟩) := by
  obtain ⟨u, hu, rfl, rfl⟩ := h
  have hG : ∀ (N : ℕ) (i : Fin (N - 1)), BraidGroup.σ i * BraidGroup.σ i =
      BraidGroup.mk N (FreeGroup.mk [(i, true), (i, true)]) := fun N i => by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul]
    rfl
  rw [hG, hG, ← map_mul, FreeGroup.mul_mk]
  refine closure_eq_mul_of_slots a z δ (c := 1) (m := n + 1) (u := u)
    (v := [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true)]) (by omega) rfl hu ?_
    (by simp [shiftLetter])
  exact strandPerm_turn _ _ _

end SkeinStructure.TorusLoops
