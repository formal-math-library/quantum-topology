import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.AlternatingForm
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlatWord
import Mathlib.Data.List.Count

/-!
# An alternating rational plat is adequate

In each of the two extreme states of an alternating plat of four strands the crossings of one pair
of positions are cut across. So the circles are counted by the crossings of that pair below, and
the two arcs at each crossing lie on different circles when the lowest and the highest crossing
are on the left pair.

## Main results

* `Canon.UnorientedDiagram.isAdequate_of_edge`
* `Canon.UnorientedVirtualTangleDiagram.exists_rationalPlatWord_eq`
* `Canon.UnorientedVirtualTangleDiagram.isAdequate_denominatorClosure_alternating`
-/

namespace Canon

open Sum

namespace UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- A function of the slots that is kept by the edges and by a smoothing is constant on the
circles of the state. -/
theorem not_mem_closureUnder_of_apply_ne {α : Type*} (g : Fin D.numCrossings × Fin 4 → α)
    {B : Finset (Fin D.numCrossings)} (he : ∀ x, g (D.edge x) = g x)
    (hs : ∀ x, g (D.smoothPartner B x) = g x) {x y : Fin D.numCrossings × Fin 4} (h : g x ≠ g y) :
    y ∉ closureUnder D.edge (D.smoothPartner B) x := by
  rw [mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive _).injective]
  intro hxy
  refine h ?_
  clear h
  induction hxy with
  | rel a b hab => rcases hab with rfl | rfl <;> simp [he, hs]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- Renumbering keeps adequacy; the free circles do not enter. -/
theorem isAdequate_of_edge (hD : D.IsAdequate) (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : Fin D.numCrossings → Bool)
    (hedge : ∀ x, (fun x : Fin D.numCrossings × Fin 4 =>
        (e x.1, x.2 + if r x.1 then 2 else 0)) (D.edge x) =
      D'.edge (e x.1, x.2 + if r x.1 then 2 else 0)) :
    D'.IsAdequate := by
  have key : ∀ (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)),
      (∀ c, e c ∈ B' ↔ c ∈ B) →
      (∀ c, (c, 2) ∉ closureUnder D.edge (D.smoothPartner B) (c, 0)) →
      ∀ c, (c, 2) ∉ closureUnder D'.edge (D'.smoothPartner B') (c, 0) := by
    intro B B' hB h c hc
    obtain ⟨c, rfl⟩ := e.surjective c
    rw [mem_closureUnder_iff D'.edge_injective (D'.smoothPartner_involutive _).injective] at hc
    let ψ : Fin D'.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 :=
      fun x => (e.symm x.1, x.2 + if r (e.symm x.1) then 2 else 0)
    let φ : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4 :=
      fun x => (e x.1, x.2 + if r x.1 then 2 else 0)
    have h22 : ∀ (s : Fin 4) (b : Bool), s + (if b then 2 else 0) + (if b then 2 else 0) = s := by
      decide
    have hψφ : ∀ x, ψ (φ x) = x := fun x => by simp [ψ, φ, h22]
    have hφψ : ∀ x, φ (ψ x) = x := fun x => by simp [ψ, φ, h22]
    have hmove : ∀ x, ψ (D'.edge x) = D.edge (ψ x) ∧
        ψ (D'.smoothPartner B' x) = D.smoothPartner B (ψ x) := fun x => by
      obtain ⟨y, rfl⟩ : ∃ y, φ y = x := ⟨ψ x, hφψ x⟩
      refine ⟨by rw [hψφ y]; exact (congrArg ψ (hedge y)).symm.trans (hψφ _), ?_⟩
      obtain ⟨d, s⟩ := y
      rw [hψφ]
      have := hB d
      by_cases hd : d ∈ B <;> simp only [hd, iff_true, iff_false] at this <;>
        cases hr : r d <;> simp [ψ, φ, smoothPartner, hd, this, hr] <;> revert s <;> decide
    have lift : generatedSetoid D.edge (D.smoothPartner B) (ψ (e c, 0)) (ψ (e c, 2)) := by
      refine Relation.EqvGen.rec (fun a b hab => ?_) (fun a => .refl _)
        (fun a b _ ih => .symm _ _ ih) (fun a b d _ _ ih ih' => .trans _ _ _ ih ih') hc
      rcases hab with rfl | rfl
      · exact .rel _ _ (.inl (hmove a).1.symm)
      · exact .rel _ _ (.inr (hmove a).2.symm)
    refine h c ?_
    rw [mem_closureUnder_iff D.edge_injective (D.smoothPartner_involutive _).injective]
    cases hr : r c <;> simp [ψ, hr] at lift
    · exact lift
    · exact .symm _ _ lift
  exact ⟨key ∅ ∅ (by simp) hD.1, key Finset.univ Finset.univ (by simp) hD.2⟩

end UnorientedDiagram

namespace UnorientedVirtualTangleDiagram

open SlicedTangle (alternatingLetter)

/-- An alternating word is the plat word of a rational tangle on nested arcs. -/
theorem exists_rationalPlatWord_eq (s : Bool) (ns : List Bool) : ∃ l : List ℤ,
    rationalPlatWord true l = ns.map (alternatingLetter s) ∧ rationalPlatBase true l = true := by
  induction ns using List.reverseRecOn with
  | nil => exact ⟨[], rfl, rfl⟩
  | append_singleton ns m ih =>
    obtain ⟨l, h₁, h₂⟩ := ih
    refine ⟨(if m then [if s then 1 else -1, 0] else [0, if s then 1 else -1]) ++ l, ?_, ?_⟩ <;>
      cases m <;> cases s <;>
        simp [rationalPlatWord, rationalPlatBase, bandLetters, alternatingLetter, h₁, h₂]

/-- The circles of the two extreme states, by level and position. -/
def stateLevel (cutMiddle : Bool) (ns : List Bool) (k : ℕ) (p : Fin 4) : ℕ :=
  let c := (ns.take k).count cutMiddle
  if cutMiddle then (if p = 0 ∨ p = 3 then 0 else c + 1)
  else if 2 ≤ (p : ℕ) ∨ c = ns.count cutMiddle then 0 else c

/-- An alternating plat whose lowest and highest crossings are on the left pair has an adequate
diagram. -/
theorem isAdequate_denominatorClosure_alternating {s : Bool} {l : List ℤ} {x : List Bool}
    (hl : rationalPlatWord true l = (false :: (x ++ [false])).map (alternatingLetter s))
    (hbase : rationalPlatBase true l = true) :
    (denominatorClosure (rationalTangle l)).IsAdequate := by
  set ns := false :: (x ++ [false]) with hns
  set L := rationalPlatWord true l with hL
  have hlen : L.length = ns.length := by rw [hl, List.length_map]
  have hN : 2 ≤ ns.count false := by simp [hns, List.count_append]
  have hn : (denominatorClosure (rationalTangle l)).numCrossings = ns.length := by
    have := (respects_rationalTangleAux true l (fun _ _ => ()) (fun _ _ => ())
      (by cases rationalPlatBase true l <;> exact ⟨rfl, rfl⟩)
      (fun _ _ => ⟨fun _ _ _ => rfl, fun _ => rfl⟩)).2
    exact this.trans hlen
  suffices key : ∀ (v : Bool)
      (B : Finset (Fin (denominatorClosure (rationalTangle l)).numCrossings)),
      (∀ c, (c ∈ B) ↔ v ≠ s) →
      ∀ c, (c, 2) ∉ closureUnder (denominatorClosure (rationalTangle l)).edge
        ((denominatorClosure (rationalTangle l)).smoothPartner B) (c, 0) from
    ⟨key s ∅ (by simp), key (!s) Finset.univ (by simp)⟩
  intro v B hB
  set f := stateLevel v ns
  let F : ℕ → Fin 4 → ℕ := fun k q =>
    if hk : k < L.length then
      ![f k (BraidGroup.right L[k].1), f (k + 1) (BraidGroup.right L[k].1),
        f (k + 1) (BraidGroup.left L[k].1), f k (BraidGroup.left L[k].1)]
          (q + if L[k].2 then 0 else 1)
    else 0
  have step : ∀ (k : ℕ) (hk : k < L.length) (hk' : k < ns.length),
      (∀ p, p ≠ BraidGroup.left L[k].1 → p ≠ BraidGroup.right L[k].1 → f (k + 1) p = f k p) ∧
      (∀ q, F k (![1, 0, 3, 2] q) = F k q ∨ v ≠ s) ∧
      (∀ q, F k (![3, 2, 1, 0] q) = F k q ∨ v = s) ∧ F k 0 ≠ F k 2 := by
    intro k hk hk'
    have hLk : L[k] = alternatingLetter s ns[k] := by simp [hl]
    have hc : (ns.take (k + 1)).count v = (ns.take k).count v + if ns[k] = v then 1 else 0 := by
      rw [List.take_succ_eq_append_getElem hk', List.count_append]
      simp [List.count_singleton]
    have hle : (ns.take (k + 1)).count v ≤ ns.count v :=
      (List.take_sublist _ _).count_le v
    have hmid : ns[k] = true → v = false → 1 ≤ (ns.take k).count v ∧
        (ns.take k).count v < ns.count v := by
      intro hkt hv
      subst hv
      have h0 : k ≠ 0 := by rintro rfl; simp [hns] at hkt
      have hlast : k + 1 < ns.length := by
        refine lt_of_le_of_ne hk' fun h => ?_
        have : ns[k] = ns.getLast (by simp [hns]) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hkt] at this
        simp [hns] at this
      refine ⟨?_, ?_⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp [hns]
      · conv_rhs => rw [← List.take_append_drop k ns, List.count_append]
        have : false ∈ ns.drop k := by
          refine List.mem_of_getLast? ?_
          rw [List.getLast?_drop, if_neg (by omega), hns, ← List.cons_append,
            List.getLast?_concat]
        have := List.count_pos_iff.2 this
        omega
    have hF : ∀ q, F k q = ![f k (BraidGroup.right L[k].1), f (k + 1) (BraidGroup.right L[k].1),
        f (k + 1) (BraidGroup.left L[k].1), f k (BraidGroup.left L[k].1)]
          (q + if L[k].2 then 0 else 1) := fun q => dif_pos hk
    simp only [hF, hLk, f, stateLevel, hc]
    clear hF
    generalize ns[k] = m at hmid hc ⊢
    generalize (ns.take k).count v = c at *
    refine ⟨fun p => ?_, fun q => ?_, fun q => ?_, ?_⟩ <;> cases v <;> cases m <;> cases s <;>
      simp [alternatingLetter, BraidGroup.left, BraidGroup.right] <;>
      first
        | (fin_cases p <;> simp)
        | (fin_cases q <;> simp)
        | omega
        | exact ⟨by have := hmid rfl rfl; omega, by have := hmid rfl rfl; omega⟩
        | (split_ifs <;> simp at * <;> omega)
  have hthread : IsThreaded f F L := fun k hk =>
    ⟨(step k hk (hlen ▸ hk)).1, fun q => dif_pos hk⟩
  have hedge : ∀ y, F ((denominatorClosure (rationalTangle l)).edge y).1
      ((denominatorClosure (rationalTangle l)).edge y).2 = F y.1 y.2 := by
    refine apply_edge_denominatorClosure l f F ?_ hthread ?_
    · rw [hbase]
      cases v <;> simp [IsBaseValue, f, stateLevel]
    · show IsBaseValue true (f L.length)
      cases v <;> simp [IsBaseValue, f, stateLevel, hlen]
  intro c
  have hcl : (c : ℕ) < L.length := hlen ▸ hn ▸ c.isLt
  refine UnorientedDiagram.not_mem_closureUnder_of_apply_ne (fun y => F y.1 y.2) hedge
    (fun y => ?_) (step c hcl (hlen ▸ hcl)).2.2.2
  obtain ⟨d, q⟩ := y
  have hdl : (d : ℕ) < L.length := hlen ▸ hn ▸ d.isLt
  obtain ⟨-, hA, hB', -⟩ := step d hdl (hlen ▸ hdl)
  by_cases hv : v = s
  · simpa [UnorientedDiagram.smoothPartner, (not_congr (hB d)).2 (not_not.2 hv)] using
      (hA q).resolve_right (not_not.2 hv)
  · simpa [UnorientedDiagram.smoothPartner, (hB d).2 hv] using (hB' q).resolve_right hv

end UnorientedVirtualTangleDiagram

end Canon
