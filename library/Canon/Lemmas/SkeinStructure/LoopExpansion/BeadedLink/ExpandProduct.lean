/-
Products and connected parts of the series of marked diagrams.
-/
import Canon.Lemmas.Jacobi.LegBound
import Canon.Lemmas.Jacobi.KeepConnected
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Iso
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Marked

/-!
# Products of the series of marked diagrams

Attaching legs along the edges commutes with stacking, so the series of a stacked marked diagram
is the product of the two series.  Attaching legs keeps connectedness, so the projection on the
connected diagrams keeps the series of a connected diagram and kills the others.

## Main results

* `SkeinStructure.LoopExpansion.Beads.expand_stack`: the series of a stacked diagram.
* `SkeinStructure.LoopExpansion.Beads.keepConnected_expand`: the connected part of a series.
* `SkeinStructure.LoopExpansion.Beads.card_legs_le_and_degree_le_of_connected`: few legs when
  connected.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

namespace SkeinStructure.LoopExpansion.Beads

variable {S : Type} {D E : TangleDiagram S}

/-- The half-edges of a stacked diagram. -/
abbrev stackHalf (D E : TangleDiagram S) :
    HalfEdge D.V D.L ⊕ HalfEdge E.V E.L ≃ HalfEdge (D.stack E).V (D.stack E).L :=
  sumEquiv D.V E.V D.L E.L

/-- The beads of a stacked diagram are those of the two factors. -/
def stackBead (n : HalfEdge (D.stack E).V (D.stack E).L → ℕ) :
    Bead (fun h => n (stackHalf D E (Sum.inl h))) ⊕ Bead (fun h => n (stackHalf D E (Sum.inr h))) ≃
      Bead n :=
  (Equiv.sumSigmaDistrib fun x => Fin (n (stackHalf D E x))).symm.trans
    (Equiv.sigmaCongrLeft (β := fun h => Fin (n h)) (stackHalf D E))

/-- **Attaching legs commutes with stacking.** -/
theorem iso_stack_attach (κ : S → SiteKind) (n : HalfEdge (D.stack E).V (D.stack E).L → ℕ) :
    TangleDiagram.Iso (withColour κ)
      ((attach D fun h => n (stackHalf D E (Sum.inl h))).stack
        (attach E fun h => n (stackHalf D E (Sum.inr h))))
      (attach (D.stack E) n) := by
  set n₁ := fun h => n (stackHalf D E (Sum.inl h))
  set n₂ := fun h => n (stackHalf D E (Sum.inr h))
  let F : (D.V ⊕ Bead n₁) ⊕ (E.V ⊕ Bead n₂) ≃ (D.V ⊕ E.V) ⊕ Bead n :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (stackBead n))
  let G : (D.L ⊕ Bead n₁) ⊕ (E.L ⊕ Bead n₂) ≃ (D.L ⊕ E.L) ⊕ Bead n :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (stackBead n))
  have hl : ∀ x : BeadedHalfEdge n₁, halfEdgeEquiv F G (sumEquiv _ _ _ _ (Sum.inl x)) =
      embedHalf (fun h => stackHalf D E (Sum.inl h)) n x := by
    rintro (⟨v | b, j⟩ | l | b) <;> rfl
  have hr : ∀ x : BeadedHalfEdge n₂, halfEdgeEquiv F G (sumEquiv _ _ _ _ (Sum.inr x)) =
      embedHalf (fun h => stackHalf D E (Sum.inr h)) n x := by
    rintro (⟨v | b, j⟩ | l | b) <;> rfl
  refine TangleDiagram.Iso.of_pair F G (fun x => ?_) fun s => ?_
  · obtain ⟨x | x, rfl⟩ := (sumEquiv _ _ _ _).surjective x
    · refine (congrArg (attachFun (D.stack E).graph n) (hl x)).trans ?_
      refine (attachFun_natural _ n (fun h => stack_pair_inl D E h) x).symm.trans ?_
      exact (hl _).symm.trans (congrArg (halfEdgeEquiv F G)
        (stack_pair_inl (attach D n₁) (attach E n₂) x).symm)
    · refine (congrArg (attachFun (D.stack E).graph n) (hr x)).trans ?_
      refine (attachFun_natural _ n (fun h => stack_pair_inr D E h) x).symm.trans ?_
      exact (hr _).symm.trans (congrArg (halfEdgeEquiv F G)
        (stack_pair_inr (attach D n₁) (attach E n₂) x).symm)
  · rcases s with _ | s
    · change List.Perm _ _
      refine (List.perm_ext_iff_of_nodup ((attach (D.stack E) n).legs_nodup none)
        ((((attach D n₁).stack (attach E n₂)).legs_nodup none).map G.injective)).2 fun a => ?_
      constructor <;> intro ha
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨c | c, rfl⟩ := (stackBead n).surjective b
        · exact List.mem_map.2 ⟨Sum.inl (Sum.inr c), List.mem_append_left _ (List.mem_map_of_mem
            (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _)))), rfl⟩
        · exact List.mem_map.2 ⟨Sum.inr (Sum.inr c), List.mem_append_right _ (List.mem_map_of_mem
            (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _)))), rfl⟩
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
        rcases List.mem_append.1 ha' with h | h <;>
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 hc <;>
          exact List.mem_map.2 ⟨_, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    · refine SiteKind.SameLegs.of_eq _ ?_
      change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).map Sum.inl =
        (((D.legs s).map Sum.inl).map Sum.inl ++ ((E.legs s).map Sum.inl).map Sum.inr).map G
      simp only [List.map_append, List.map_map]
      rfl

variable (k : Type*) [CommRing k] (κ : S → SiteKind)
  (hκ : ∀ s, withColour κ s = SiteKind.interval ∨ withColour κ s = SiteKind.asterisk)

/-- The term of a stacked diagram is the product of the terms. -/
theorem term_stack (n : HalfEdge (D.stack E).V (D.stack E).L → ℕ) :
    term k κ (D.stack E) n =
      TangleSpace.stack k (withColour κ) hκ
        (term k κ D fun h => n (stackHalf D E (Sum.inl h)))
        (term k κ E fun h => n (stackHalf D E (Sum.inr h))) :=
  (TangleSpace.of_iso (iso_stack_attach κ n)).trans (TangleSpace.stack_of_of ..).symm

/-- **The series of a stacked marked diagram** is the product of the two series. -/
theorem expand_stack (f : HalfEdge D.V D.L → PowerSeries k)
    (g : HalfEdge E.V E.L → PowerSeries k) (d : ℕ) :
    expand k κ (D.stack E) (fun h => Sum.elim f g ((stackHalf D E).symm h)) d =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        TangleSpace.stack k (withColour κ) hκ (expand k κ D f p.1) (expand k κ E g p.2) := by
  classical
  simp only [expand, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, Finset.sum_sigma']
  have hsum : ∀ n : HalfEdge (D.stack E).V (D.stack E).L → ℕ, ∑ h, n h =
      (∑ h, n (stackHalf D E (Sum.inl h))) + ∑ h, n (stackHalf D E (Sum.inr h)) := fun n =>
    (Fintype.sum_equiv (stackHalf D E) (fun x => n (stackHalf D E x)) n fun _ => rfl).symm.trans
      (Fintype.sum_sum_type _)
  refine Finset.sum_bij'
    (fun n _ => ⟨(D.degree + ∑ h, n (stackHalf D E (Sum.inl h)),
      E.degree + ∑ h, n (stackHalf D E (Sum.inr h))),
      fun h => n (stackHalf D E (Sum.inr h)), fun h => n (stackHalf D E (Sum.inl h))⟩)
    (fun x _ h => Sum.elim x.2.2 x.2.1 ((stackHalf D E).symm h)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_degreeSet,
      and_true] at hn ⊢
    rw [TangleDiagram.degree_stack, hsum] at hn
    omega
  · rintro ⟨⟨p, q⟩, b, a⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_degreeSet] at hx ⊢
    rw [TangleDiagram.degree_stack, hsum]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    omega
  · intro n _
    funext h
    obtain ⟨x | x, rfl⟩ := (stackHalf D E).surjective h <;>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  · rintro ⟨⟨p, q⟩, b, a⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, mem_degreeSet] at hx
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hx.2.1, hx.2.2]
  · intro n _
    refine congrArg₂ (· • ·) ?_ (term_stack k κ hκ n)
    refine (Fintype.prod_equiv (stackHalf D E)
      (fun x => PowerSeries.coeff (n (stackHalf D E x)) (Sum.elim f g x))
      (fun h => PowerSeries.coeff (n h) (Sum.elim f g ((stackHalf D E).symm h)))
      fun x => by rw [Equiv.symm_apply_apply]).symm.trans ?_
    rw [Fintype.prod_sum_type, mul_comm]
    simp only [Sum.elim_inl, Sum.elim_inr]

omit hκ in
/-- Attaching legs keeps connectedness. -/
theorem connected_attach_iff (D : TangleDiagram S) (n : HalfEdge D.V D.L → ℕ) :
    (attach D n).graph.Connected ↔ D.graph.Connected :=
  connected_attachGraph_iff D.graph n

open Classical in
omit hκ in
/-- **The connected part of a series.** -/
theorem keepConnected_expand (hp : ∀ t, withColour κ t = SiteKind.asterisk) (D : TangleDiagram S)
    (f : HalfEdge D.V D.L → PowerSeries k) (d : ℕ) :
    TangleSpace.keepConnected k (withColour κ) (expand k κ D f d) =
      if D.graph.Connected then expand k κ D f d else 0 := by
  rw [expand, map_sum]
  simp only [map_smul, term, TangleSpace.keepConnected_of]
  by_cases hc : D.graph.Connected
  · rw [if_pos hc]
    exact Finset.sum_congr rfl fun n _ => by
      rw [if_pos fun _ => (connected_attach_iff D n).2 hc]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_neg fun h => hc ((connected_attach_iff D n).1 (h hp)), smul_zero]

omit hκ in
/-- A connected diagram has at most two legs more than trivalent vertices, and so a degree at
most one more. -/
theorem card_legs_le_and_degree_le_of_connected (D : TangleDiagram S) (h : D.graph.Connected) :
    Fintype.card D.L ≤ Fintype.card D.V + 2 ∧ D.degree ≤ Fintype.card D.V + 1 := by
  have h1 := D.graph.card_legs_le_of_connected h
  refine ⟨h1, ?_⟩
  rw [TangleDiagram.degree]
  omega

end SkeinStructure.LoopExpansion.Beads

end
