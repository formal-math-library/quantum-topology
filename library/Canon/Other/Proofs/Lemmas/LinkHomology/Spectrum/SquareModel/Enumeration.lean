import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Code
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.HexagonsFirstUnshaded
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.HexagonsLastShaded
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.HexagonsMiddleShaded
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.HexagonsUnshaded
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Squares

/-!
# Every small planar code passes the checks

A planar code has a checkerboard shading, so it is one of the codes that join the unshaded slots
to the shaded ones, all of which were run through the model.
-/

namespace Canon

namespace LinkHomology

namespace SquareModel

open UnorientedDiagram

theorem mem_orders : ∀ {l p : List ℕ}, l.Perm p → p ∈ orders l
  | [], p, h => by simp [orders, h.nil_eq]
  | a :: l, p, h => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.mem_iff.1 List.mem_cons_self)
    have h' : l.Perm (s ++ t) := (List.perm_cons a).1 (h.trans List.perm_middle)
    simp only [orders, List.mem_flatMap, List.mem_map, List.mem_range]
    refine ⟨s ++ t, mem_orders h', s.length, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · simp

theorem pack_congr {f g : ℕ → ℕ} : ∀ {N : ℕ}, (∀ i < N, f i = g i) → pack f N = pack g N
  | 0, _ => rfl
  | k + 1, h => by rw [pack, pack, pack_congr fun i hi => h i (by omega), h k (by omega)]

theorem exists_codeOf {E : UnorientedDiagram} (hE : E.IsPlanar) (hpos : 0 < E.numCrossings) :
    ∃ (r : List Bool) (p : List ℕ), r.length = E.numCrossings ∧ r.getD 0 false = false ∧
      (List.range (2 * E.numCrossings)).Perm p ∧ edgeCode E = codeOf E.numCrossings r p := by
  obtain ⟨S₀⟩ := hE.nonempty_shading
  obtain ⟨S, hS⟩ : ∃ S : E.Shading, S.shaded (⟨0, hpos⟩, 0) = false := by
    cases h : S₀.shaded (⟨0, hpos⟩, 0)
    · exact ⟨S₀, h⟩
    · exact ⟨⟨fun x => !S₀.shaded x, fun x => by simp [S₀.shaded_edge],
        fun x => by simp [S₀.shaded_turn]⟩, by simp [h]⟩
  set m := E.numCrossings with hm
  let ρ : Fin m → Bool := fun c => S.shaded (c, 0)
  have hshade : ∀ c s, S.shaded (c, s) = (ρ c != decide ((s : ℕ) % 2 = 1)) := by
    intro c s
    have h₁ := S.shaded_turn (c, 0)
    have h₂ := S.shaded_turn (c, 1)
    have h₃ := S.shaded_turn (c, 2)
    simp only [turn, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
      show (2 : Fin 4) + 1 = 3 from rfl] at h₁ h₂ h₃
    cases hc : ρ c <;> fin_cases s <;> simp_all [ρ]
  have hr : ∀ c : Fin m, (List.ofFn ρ).getD c false = ρ c := fun c => by simp [List.getD]
  -- the slot with a given unshaded number
  have hu : ∀ j < 2 * m, ∃ x : Fin m × Fin 4, slotIndex x = unshaded (List.ofFn ρ) j ∧
      S.shaded x = false := by
    intro j hj
    have hbit := hr ⟨j / 2, by omega⟩
    refine ⟨(⟨j / 2, by omega⟩, ⟨2 * (j % 2) + (ρ ⟨j / 2, by omega⟩).toNat,
      by cases ρ ⟨j / 2, by omega⟩ <;> simp <;> omega⟩), ?_, ?_⟩
    · simp only [slotIndex, unshaded, hbit]
      cases ρ ⟨j / 2, by omega⟩ <;> simp <;> omega
    · rw [hshade]
      cases ρ ⟨j / 2, by omega⟩ <;> simp
  -- a slot is the unshaded or the shaded one with half its number
  have hkind : ∀ x : Fin m × Fin 4, (S.shaded x = false → slotIndex x =
      unshaded (List.ofFn ρ) (slotIndex x / 2)) ∧
      (S.shaded x = true → slotIndex x = shaded (List.ofFn ρ) (slotIndex x / 2) ∧
        slotIndex x ≠ unshaded (List.ofFn ρ) (slotIndex x / 2)) := by
    rintro ⟨c, s⟩
    have hc : slotIndex (c, s) / 2 / 2 = c := by simp only [slotIndex]; omega
    rw [hshade]
    simp only [unshaded, shaded, hc, hr]
    simp only [slotIndex]
    constructor <;> intro h <;> cases hρ : ρ c <;> simp [hρ] at h ⊢ <;> omega
  let partner : ℕ → ℕ := fun j =>
    if hj : j < 2 * m then slotIndex (E.edge (hu j hj).choose) / 2 else 0
  let p := (List.range (2 * m)).map partner
  have hsh : ∀ j (hj : j < 2 * m), S.shaded (E.edge (hu j hj).choose) = true := fun j hj => by
    rw [S.shaded_edge, (hu j hj).choose_spec.2]; rfl
  have hlt : ∀ j (hj : j < 2 * m), slotIndex (E.edge (hu j hj).choose) / 2 < 2 * m := fun j hj => by
    have := slotIndex_lt (E.edge (hu j hj).choose)
    omega
  have hinj : ∀ i, i < 2 * m → ∀ j, j < 2 * m → partner i = partner j → i = j := by
    intro i hi j hj h
    simp only [partner, dif_pos hi, dif_pos hj] at h
    have e := slotIndex_injective <| ((hkind _).2 (hsh i hi)).1.trans
      ((congrArg (shaded _) h).trans ((hkind _).2 (hsh j hj)).1.symm)
    have := ((hu i hi).choose_spec.1).symm.trans
      ((congrArg slotIndex (E.edge.injective e)).trans (hu j hj).choose_spec.1)
    simp only [unshaded] at this
    have hd : i / 2 = j / 2 := by split_ifs at this <;> omega
    rw [hd] at this
    omega
  have hnodup : p.Nodup := List.nodup_range.map_on fun i hi j hj h =>
    hinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) h
  have hperm : (List.range (2 * m)).Perm p := by
    refine ((List.subperm_of_subset hnodup fun x hx => ?_).perm_of_length_le
      (by simp [p])).symm
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    simp only [partner, dif_pos (List.mem_range.1 hj), List.mem_range]
    exact hlt j (List.mem_range.1 hj)
  refine ⟨List.ofFn ρ, p, by simp, ?_, hperm, ?_⟩
  · simpa using (hr ⟨0, hpos⟩).trans hS
  rw [edgeCode, codeOf, ← hm]
  refine pack_congr fun i hi => ?_
  obtain ⟨x, rfl⟩ := exists_slot hi
  rw [edgeIndex, dif_pos hi, show (⟨slotIndex x / 4, _⟩, ⟨slotIndex x % 4, _⟩) = x from
    slotIndex_injective (by simp only [slotIndex]; omega)]
  have hx2 : slotIndex x / 2 < 2 * m := by omega
  cases hx : S.shaded x
  · have e : (hu _ hx2).choose = x :=
      slotIndex_injective ((hu _ hx2).choose_spec.1.trans ((hkind x).1 hx).symm)
    rw [if_pos (beq_iff_eq.2 ((hkind x).1 hx))]
    have hget : p.getD (slotIndex x / 2) 0 = partner (slotIndex x / 2) := by
      simp [p, List.getD, hx2]
    rw [hget]
    simp only [partner, dif_pos hx2]
    rw [e]
    exact ((hkind _).2 (by rw [S.shaded_edge, hx]; rfl)).1
  · rw [if_neg (fun h => ((hkind x).2 hx).2 (beq_iff_eq.1 h))]
    have hy : S.shaded (E.edge x) = false := by rw [S.shaded_edge, hx]; rfl
    have hy2 : slotIndex (E.edge x) / 2 < 2 * m := by
      have := slotIndex_lt (E.edge x)
      omega
    have e : (hu _ hy2).choose = E.edge x :=
      slotIndex_injective ((hu _ hy2).choose_spec.1.trans ((hkind _).1 hy).symm)
    have hp : p[slotIndex (E.edge x) / 2]'(by simpa [p] using hy2) = slotIndex x / 2 := by
      simp only [p, List.getElem_map, List.getElem_range, partner, dif_pos hy2]
      rw [e, E.edge_edge]
    rw [← hp, hnodup.idxOf_getElem, ← (hkind _).1 hy]

theorem cons_mem_orders {l p : List ℕ} {j : ℕ} {rest : List ℕ} (h : l.Perm (j :: p))
    (hl : l.erase j = rest) : p ∈ orders rest :=
  mem_orders (hl ▸ (List.erase_cons_head j p ▸ h.erase j))

theorem squareOK_edgeCode {E : UnorientedDiagram} (hE : E.IsPlanar) (hn : E.numCrossings = 2) :
    squareOK (edgeCode E) = true := by
  obtain ⟨r, p, hr, h0, hp, he⟩ := exists_codeOf hE (by omega)
  rw [hn] at hr hp he
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hr
  obtain rfl : a = false := h0
  have hmem : p ∈ orders [0, 1, 2, 3] := mem_orders hp
  have h := all_squareOK [false, b] (by cases b <;> simp)
  simp only [List.all_eq_true, Bool.or_eq_true] at h
  rw [he]
  refine (h p hmem).resolve_right fun h' => not_isPlanar_of_isNotPlanar (by omega) ?_ hE
  rw [he, hn]; exact h'

theorem hexagonOK_edgeCode {E : UnorientedDiagram} (hE : E.IsPlanar) (hn : E.numCrossings = 3) :
    hexagonOK (edgeCode E) = true := by
  obtain ⟨r, p, hr, h0, hp, he⟩ := exists_codeOf hE (by omega)
  rw [hn] at hr hp he
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hr
  obtain rfl : a = false := h0
  obtain ⟨j, p, rfl⟩ : ∃ j q, p = j :: q := by
    cases p with
    | nil => simp at hp
    | cons j q => exact ⟨j, q, rfl⟩
  have hj : j < 6 := by simpa using hp.mem_iff.2 List.mem_cons_self
  have hlist := hp
  rw [show List.range (2 * 3) = [0, 1, 2, 3, 4, 5] from rfl] at hlist
  suffices key : (hexagonOK (codeOf 3 [false, b, c] (j :: p)) ||
      isNotPlanar (codeOf 3 [false, b, c] (j :: p)) 3) = true by
    rw [Bool.or_eq_true] at key
    rw [he]
    refine key.resolve_right fun h' => not_isPlanar_of_isNotPlanar (by omega) ?_ hE
    rw [he, hn]; exact h'
  interval_cases j <;>
    have hmem := cons_mem_orders hlist rfl <;>
    simp only [List.erase_cons_head, List.erase_cons_tail, beq_iff_eq, Nat.reduceEqDiff,
      not_false_eq_true] at hmem <;>
    cases b <;> cases c
  exacts [List.all_eq_true.1 hexagonOK_unshaded_zero p hmem,
    List.all_eq_true.1 hexagonOK_lastShaded_zero p hmem,
    List.all_eq_true.1 hexagonOK_middleShaded_zero p hmem,
    List.all_eq_true.1 hexagonOK_firstUnshaded_zero p hmem,
    List.all_eq_true.1 hexagonOK_unshaded_one p hmem,
    List.all_eq_true.1 hexagonOK_lastShaded_one p hmem,
    List.all_eq_true.1 hexagonOK_middleShaded_one p hmem,
    List.all_eq_true.1 hexagonOK_firstUnshaded_one p hmem,
    List.all_eq_true.1 hexagonOK_unshaded_two p hmem,
    List.all_eq_true.1 hexagonOK_lastShaded_two p hmem,
    List.all_eq_true.1 hexagonOK_middleShaded_two p hmem,
    List.all_eq_true.1 hexagonOK_firstUnshaded_two p hmem,
    List.all_eq_true.1 hexagonOK_unshaded_three p hmem,
    List.all_eq_true.1 hexagonOK_lastShaded_three p hmem,
    List.all_eq_true.1 hexagonOK_middleShaded_three p hmem,
    List.all_eq_true.1 hexagonOK_firstUnshaded_three p hmem,
    List.all_eq_true.1 hexagonOK_unshaded_four p hmem,
    List.all_eq_true.1 hexagonOK_lastShaded_four p hmem,
    List.all_eq_true.1 hexagonOK_middleShaded_four p hmem,
    List.all_eq_true.1 hexagonOK_firstUnshaded_four p hmem,
    List.all_eq_true.1 hexagonOK_unshaded_five p hmem,
    List.all_eq_true.1 hexagonOK_lastShaded_five p hmem,
    List.all_eq_true.1 hexagonOK_middleShaded_five p hmem,
    List.all_eq_true.1 hexagonOK_firstUnshaded_five p hmem]

end SquareModel

end LinkHomology

end Canon
