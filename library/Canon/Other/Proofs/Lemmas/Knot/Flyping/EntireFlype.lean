import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Flyping.CutFlype
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The flype of a whole code

A flype at a crossing with nothing on its side turns the whole code over. So a planar code with a
crossing and the code turned over are flype-related.

## Main results

* `Canon.UnorientedDiagram.IsPlanar.flypeEquiv_turnedOver`
-/

noncomputable section

namespace Canon.UnorientedDiagram

variable {D D' : UnorientedDiagram}

/-- At a crossing of a planar code one pair of opposite corners lies on two faces: otherwise every
cycle of edges would meet the four slots alike, and a walk along a face would not. -/
theorem IsPlanar.exists_faceAt_ne (hD : D.IsPlanar) (c : Fin D.numCrossings) :
    ∃ k : Fin 4, D.faceAt (c, k) ≠ D.faceAt (c, k + 2) := by
  classical
  by_contra! hall
  let f : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun z => D.turn (D.edge z)
  have hf : Function.Injective f := D.turn_injective.comp D.edge.injective
  have hface : ∀ i, D.faceAt (f^[i] (c, 0)) = D.faceAt (c, 0) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact (D.faceAt_turn_edge _).trans ih
  have hex : ∃ m, 0 < m ∧ (f^[m] (c, 0)).1 = c := by
    obtain ⟨m, hm, hper⟩ := hf.mem_periodicPts (c, (0 : Fin 4))
    exact ⟨m, hm, by rw [hper.eq]⟩
  obtain ⟨hm, hmc⟩ := Nat.find_spec hex
  let p : ℕ → Fin D.numCrossings × Fin 4 := fun i => f^[i] (c, 0)
  let G : Fin D.numCrossings × Fin 4 → ZMod 2 := fun z => ∑ i ∈ Finset.range (Nat.find hex),
    ((if z = p i then 1 else 0) + if z = D.edge (p i) then 1 else 0)
  have hG : ∀ z, G (D.edge z) = G z := fun z => Finset.sum_congr rfl fun i _ => by
    rw [add_comm]
    congr 1 <;> refine if_congr ?_ rfl rfl
    · exact D.edge.apply_eq_iff_eq
    · exact ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
  have hstep : ∀ i, (D.edge (p i)).1 = (p (i + 1)).1 := fun i => by
    simp only [p, Function.iterate_succ_apply']
    rfl
  have hat : ∀ (d : Fin D.numCrossings) (y : Fin D.numCrossings × Fin 4),
      (∑ s, if (d, s) = y then (1 : ZMod 2) else 0) = if y.1 = d then 1 else 0 := by
    rintro d ⟨e, t⟩
    by_cases h : e = d <;> simp [h, eq_comm (a := d), Finset.sum_ite_eq']
  have hGsum : ∀ d, ∑ s, G (d, s) = 0 := fun d => by
    have h := Finset.sum_range_sub (fun i => if (p i).1 = d then (1 : ZMod 2) else 0) (Nat.find hex)
    rw [show (p (Nat.find hex)).1 = (p 0).1 from hmc, sub_self] at h
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, hat, hstep]
    refine Eq.trans ?_ h
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg, ZModModule.neg_eq_self, add_comm]
  obtain ⟨F, hturn, hedge⟩ := hD.exists_faceFunction hG hGsum
  have hle : D.faceSetoid ≤ Setoid.ker F := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show F x = F (D.turn (D.edge x))
      rw [hturn, hedge, hG, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rfl
  have hopp : ∀ k : Fin 4, G (c, k) = G (c, k + 1) := fun k => by
    have h : F (c, k + 2) = F (c, k) := hle (Quotient.exact (hall k).symm)
    have h₁ : F (c, k + 1) = F (c, k) + G (c, k) := hturn (c, k)
    have h₂ : F (c, k + 1 + 1) = F (c, k + 1) + G (c, k + 1) := hturn (c, k + 1)
    rw [add_assoc, show (1 : Fin 4) + 1 = 2 from rfl, h, h₁, add_assoc, left_eq_add,
      CharTwo.add_eq_zero] at h₂
    exact h₂
  obtain ⟨t, ht⟩ : ∃ t, D.edge (p (Nat.find hex - 1)) = (c, t) := ⟨_, Prod.ext (by
    rw [hstep, Nat.sub_add_cancel hm]; exact hmc) rfl⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    refine hD.faceAt_turn_ne (c, 0) ?_
    have := hface (Nat.find hex)
    rw [← Nat.sub_add_cancel hm, Function.iterate_succ_apply'] at this
    change D.faceAt (D.turn (D.edge (p (Nat.find hex - 1)))) = _ at this
    rw [ht] at this
    exact this
  have hval : ∀ s, G (c, s) = (if s = 0 then 1 else 0) + if s = t then 1 else 0 := fun s => by
    simp only [G, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0 (fun i hi hi0 => if_neg fun h => ?_) (by simp [hm])]
      · exact if_congr (by simp [p]) rfl rfl
      · exact Nat.find_min hex (Finset.mem_range.1 hi)
          ⟨Nat.pos_of_ne_zero hi0, (congrArg Prod.fst h).symm⟩
    · rw [Finset.sum_eq_single (Nat.find hex - 1) (fun i hi hi0 => if_neg fun h => ?_)
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      · rw [ht]
        simp
      · refine Nat.find_min hex (m := i + 1) ?_ ⟨by omega, ?_⟩
        · have := Finset.mem_range.1 hi
          omega
        · exact (hstep i).symm.trans (congrArg Prod.fst h).symm
  exact (by decide : ∀ t : Fin 4, t ≠ 0 → ¬ ((∀ k : Fin 4,
    (if k = 0 then (1 : ZMod 2) else 0) + (if k = t then 1 else 0) =
      (if k + 1 = 0 then 1 else 0) + (if k + 1 = t then 1 else 0)))) t ht0
    fun k => by rw [← hval, ← hval]; exact hopp k

/-- The cut at a crossing with nothing on its side. -/
def entireCut (c : Fin D.numCrossings) (k : Fin 4)
    (hne : D.faceAt (c, k) ≠ D.faceAt (c, k + 2)) : D.FlypeCut where
  c := c
  k := k
  side _ := false
  x := (c, k)
  y := (c, k + 1)
  inSide_x := by simp [inSide]
  inSide_y := by simp [inSide]
  cut_iff z := by
    have hkink : D.edge (c, k) ≠ (c, k + 1) := fun h => hne <| by
      rw [← D.faceAt_turn_edge (c, k), h, turn, add_assoc]
      rfl
    have hkink' : D.edge (c, k + 1) ≠ (c, k) := fun h => hkink (by rw [← h, D.edge_edge])
    have hin : ∀ z, D.inSide c k (fun _ => false) z = true ↔ z = (c, k) ∨ z = (c, k + 1) := by
      rintro ⟨d, s⟩
      by_cases h : d = c <;> simp [inSide, h]
    have hflip : ∀ z w, D.edge z = w ↔ z = D.edge w := fun z w =>
      ⟨fun h => by rw [← h, D.edge_edge], fun h => by rw [h, D.edge_edge]⟩
    have hz : ¬ (D.inSide c k (fun _ => false) z = true ∧
        D.inSide c k (fun _ => false) (D.edge z) = true) := by
      rw [hin, hin]
      rintro ⟨rfl | rfl, h | h⟩
      exacts [D.edge_ne _ h, hkink h, hkink' h, D.edge_ne _ h]
    have h₁ := hin z
    have h₂ := hin (D.edge z)
    rw [hflip, hflip] at h₂
    revert h₁ h₂ hz
    cases D.inSide c k (fun _ => false) z <;> cases D.inSide c k (fun _ => false) (D.edge z) <;>
      simp <;> tauto
  faceAt_x := rfl
  faceAt_turn_x := rfl
  faceAt_turn_y := by
    rw [turn, add_assoc]
    rfl
  faceAt_ne := hne

/-- A planar code with a crossing and without free circles is flype-related to the code turned
over, the one in which every slot `s` is numbered `1 - s`. -/
theorem IsPlanar.flypeEquiv_turnedOver (hD : D.IsPlanar) (hfree : D.numFreeCircles = 0)
    (hn : D.numCrossings ≠ 0) (hfree' : D'.numFreeCircles = 0)
    (ε : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (h : ∀ c s, D'.edge (ε c, 1 - s) = (ε (D.edge (c, s)).1, 1 - (D.edge (c, s)).2)) :
    D.FlypeEquiv D' := by
  let c : Fin D.numCrossings := ⟨0, Nat.pos_of_ne_zero hn⟩
  obtain ⟨k, hk⟩ := hD.exists_faceAt_ne c
  let C := entireCut c k hk
  let r : Fin D'.numCrossings → Bool := fun d => decide (d = ε c ∧ (k + k = 2))
  let ρ : Fin D'.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4 :=
    slotEquiv (D := D') (D' := D') (Equiv.refl _) r
  let E : UnorientedDiagram :=
    { numCrossings := D'.numCrossings
      numFreeCircles := 0
      edge := ρ.permCongr D'.edge
      edge_edge := fun x => by simp [D'.edge_edge]
      edge_ne := fun x hx => D'.edge_ne (ρ.symm x) (ρ.injective (by simpa using hx)) }
  have hiso : D'.IsIso E := isIso_iff.2 ⟨hfree', Equiv.refl _, r, fun x => by
    show ρ (D'.edge x) = ρ (D'.edge (ρ.symm (ρ x)))
    rw [ρ.symm_apply_apply]⟩
  have hρ : ∀ d s, ρ (ε d, 1 - s) = (ε d, if d = c then k + k + 1 - s else 1 - s) := fun d s => by
    have key : ∀ k s : Fin 4, (1 - s + if k + k = 2 then 2 else 0) = k + k + 1 - s := by decide
    by_cases hd : d = c <;> simp [ρ, r, slotEquiv, hd, key]
  have hE : ∀ z : Fin D.numCrossings × Fin 4, E.edge (ρ (ε z.1, 1 - z.2)) =
      ρ (ε (D.edge z).1, 1 - (D.edge z).2) := fun z => by
    show ρ (D'.edge (ρ.symm (ρ _))) = _
    rw [ρ.symm_apply_apply, h]
  have hcut : D.IsFlype E := by
    refine C.isFlype (ε := ε) hD hfree rfl (fun z _ _ hs => absurd hs (by simp [C, entireCut]))
      (fun z w hz _ hw _ he => ?_) (fun hx => absurd rfl hx) (fun hy => absurd rfl hy)
      (fun hx => ?_) (fun hy => ?_) fun j hj => ?_
    · have := hE z
      rw [hρ, he, hρ, if_neg (show ¬ z.1 = c from hz), if_neg (show ¬ w.1 = c from hw)] at this
      exact this
    · have := hE (D.edge C.x)
      rw [D.edge_edge, hρ, hρ, if_neg (show ¬ (D.edge C.x).1 = c from hx)] at this
      refine this.trans (Prod.ext rfl ?_)
      simp only [C, entireCut]
      exact (by decide : ∀ k : Fin 4, k + k + 1 - k = k + 1) k
    · have := hE (D.edge C.y)
      rw [D.edge_edge, hρ, hρ, if_neg (show ¬ (D.edge C.y).1 = c from hy)] at this
      refine this.trans (Prod.ext rfl ?_)
      simp only [C, entireCut]
      exact (by decide : ∀ k : Fin 4, k + k + 1 - (k + 1) = k) k
    · have hin : C.reachIn (D.edge (c, j)) = (c, k + k + 1 - (j + 2)) := by
        have hne : D.edge (c, k + 1) ≠ D.edge (c, k) := fun h => by
          simpa using D.edge.injective h
        rcases hj with hj | hj
        · rw [show j = k from hj]
          simp only [C, FlypeCut.reachIn, entireCut]
          exact Prod.ext rfl ((by decide : ∀ k : Fin 4, k + 3 = k + k + 1 - (k + 2)) k)
        · rw [show j = k + 1 from hj]
          simp only [C, FlypeCut.reachIn, entireCut, if_neg hne]
          exact Prod.ext rfl ((by decide : ∀ k : Fin 4, k + 2 = k + k + 1 - (k + 1 + 2)) k)
      have hj' : j + 2 = C.k + 2 ∨ j + 2 = C.k + 3 :=
        hj.imp (fun h => by rw [h]) fun h => by rw [h, add_assoc]; rfl
      have hout : C.reachOut (D.edge (c, j + 2)) = ((D.edge (c, j + 2)).1,
          if (D.edge (c, j + 2)).1 = c then k + k + 1 - (D.edge (c, j + 2)).2
          else 1 - (D.edge (c, j + 2)).2) := by
        have hcs := C.reachOut_edge hD (j + 2) hj'
        simp only [show C.c = c from rfl] at hcs
        rcases hcs with ⟨hc, -, e⟩ | ⟨e₁, e⟩ | ⟨e₁, e⟩
        · rw [e, if_neg hc]
        · rw [e, e₁]
          exact Prod.ext rfl (by
            simp only [C, entireCut]
            exact (by decide : ∀ k : Fin 4, k + 1 = k + k + 1 - k) k)
        · rw [e, e₁]
          exact Prod.ext rfl (by
            simp only [C, entireCut]
            exact (by decide : ∀ k : Fin 4, k = k + k + 1 - (k + 1)) k)
      have := hE (c, j + 2)
      rw [hρ, hρ, if_pos rfl] at this
      show E.edge (ε (C.reachIn (D.edge (c, j))).1, (C.reachIn (D.edge (c, j))).2) =
        (ε (C.reachOut (D.edge (c, j + 2))).1, (C.reachOut (D.edge (c, j + 2))).2)
      rw [hin, hout]
      exact this
  exact .trans _ _ _ (.rel _ _ (.inr hcut)) (.rel _ _ (.inl hiso.symm))

end Canon.UnorientedDiagram

end
