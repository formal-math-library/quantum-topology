/-
The pairing over the rings of a marked diagram beside marked struts.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.RingValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Total

/-!
# Marked struts between rings

A marked diagram at the rings beside `N` struts marked by the entries of a matrix `D`, weighted by
`1 / (2 ^ N N!)` and summed over `N` and over the colours of the ends, has as pairing over the
rings the total value of the marked graph.

## Main definitions

* `SkeinStructure.LoopExpansion.strutsBeside`: a diagram with struts between its sites.

## Main results

* `SkeinStructure.LoopExpansion.sum_loopComponent_ringPairing_strutsBeside`: the pairing.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

/-- A vertex joined to a leg is joined to one beside struts. -/
theorem linked_addStruts {V L U : Type} [Finite V] [Finite L] [Finite U] (G : Diagram V L)
    {a b : V ⊕ L} (h : G.Linked a b) :
    (addStruts G U).Linked (Sum.map id Sum.inl a) (Sum.map id Sum.inl b) := by
  have hof : ∀ x, vertexOf (keptHalf (V := V) (L := L) U x) = Sum.map id Sum.inl (vertexOf x) := by
    rintro (v | l) <;> rfl
  induction h with
  | refl => exact Linked.refl _ _
  | tail _ hbc ih =>
    obtain ⟨x, rfl, rfl⟩ := hbc
    have h := linked_pair (addStruts G U) (keptHalf U x)
    rw [addStruts_keptHalf, hof, hof] at h
    exact ih.trans h

variable {S : Type} [DecidableEq S]

/-- The diagram beside `N` struts whose ends are at the sites `ξ`. -/
def strutsBeside (T : TangleDiagram S) {N : ℕ} (ξ : Fin N → S × S) : TangleDiagram S where
  V := T.V
  L := T.L ⊕ Fin N × Bool
  graph := addStruts T.graph (Fin N)
  legs s := (Finset.univ.filter fun x => Sum.elim T.site (endColour ξ) x = s).toList
  legs_nodup _ := Finset.nodup_toList _
  legs_disjoint s t hst l hs ht := by
    simp only [Finset.mem_toList, Finset.mem_filter] at hs ht
    exact hst (hs.2.symm.trans ht.2)
  legs_cover x := ⟨Sum.elim T.site (endColour ξ) x, by simp⟩
  linked_leg v := by
    obtain ⟨l, hl⟩ := T.linked_leg v
    exact ⟨Sum.inl l, linked_addStruts T.graph hl⟩

/-- The site of a leg. -/
theorem site_strutsBeside (T : TangleDiagram S) {N : ℕ} (ξ : Fin N → S × S) :
    (strutsBeside T ξ).site = Sum.elim T.site (endColour ξ) :=
  funext fun (x : T.L ⊕ Fin N × Bool) => TangleDiagram.site_eq_of_mem _
    (show x ∈ (Finset.univ.filter fun y => Sum.elim T.site (endColour ξ) y =
      Sum.elim T.site (endColour ξ) x).toList by simp)

/-- A site has at most all legs of the diagram and both ends of every strut. -/
theorem numLegs_strutsBeside_le (T : TangleDiagram S) {N : ℕ} (ξ : Fin N → S × S) (s : S) :
    (strutsBeside T ξ).numLegs s ≤ Fintype.card T.L + 2 * N := by
  refine (List.toFinset_card_of_nodup ((strutsBeside T ξ).legs_nodup s)).symm.trans_le
    ((Finset.card_le_univ _).trans ?_)
  change Fintype.card (T.L ⊕ Fin N × Bool) ≤ _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- **The pairing over the rings beside marked struts** is the total value of the marked graph,
whatever the bounds on the numbers of struts once they are large enough. -/
theorem sum_loopComponent_ringPairing_strutsBeside (ℓ : ℕ) (T : TangleDiagram (Fin m))
    (f : HalfEdge T.V T.L → PowerSeries k) (a : Fin m → k)
    {D : Matrix (Fin m) (Fin m) (PowerSeries k)} (hD0 : ∀ i j, PowerSeries.X ∣ D i j) (d : ℕ)
    {M N' : ℕ} (hM : d < M) (hN' : Fintype.card T.L + 2 * M ≤ 2 * N' + 1) :
    ∑ N ∈ Finset.range M, strutWeight k N • ∑ ξ : Fin N → Fin m × Fin m,
        loopComponent k ℓ (ringPairing SiteKind.asterisk (Or.inl rfl) a N' d
          (ringExpand (strutsBeside T ξ) (strutMarks D ξ f))) =
      if Fintype.card T.V / 2 ≤ d then
        totalValue ℓ (Matrix.diagonal fun i => 2 * a i) D T.graph T.site f
          (d - Fintype.card T.V / 2)
      else 0 := by
  have hstep : ∀ N ∈ Finset.range M, ∀ ξ : Fin N → Fin m × Fin m,
      loopComponent k ℓ (ringPairing SiteKind.asterisk (Or.inl rfl) a N' d
          (ringExpand (strutsBeside T ξ) (strutMarks D ξ f))) =
        if Fintype.card T.V / 2 ≤ d then
          pairValue ℓ (Matrix.diagonal fun i => 2 * a i) (addStruts T.graph (Fin N))
            (Sum.elim T.site (endColour ξ)) (strutMarks D ξ f) (d - Fintype.card T.V / 2)
        else 0 := fun N hN ξ => by
    have key := loopComponent_ringPairing_ringExpand ℓ (strutsBeside T ξ) (strutMarks D ξ f) a
      (N := N') (fun i => (numLegs_strutsBeside_le T ξ i).trans
        (by have := Finset.mem_range.1 hN; omega)) d
    rw [site_strutsBeside] at key
    exact key
  rw [Finset.sum_congr rfl fun N hN => congrArg (_ • ·)
    (Finset.sum_congr rfl fun ξ _ => hstep N hN ξ)]
  by_cases hd : Fintype.card T.V / 2 ≤ d
  swap
  · simp only [if_neg hd, Finset.sum_const_zero, smul_zero]
  simp only [if_pos hd]
  rw [totalValue]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun N _ hN => ?_).symm
  refine smul_eq_zero_of_right _ (strutValue_eq_zero_of_dvd hD0 N (o := fun _ => 0)
    (fun _ => by simp) ?_)
  simp at hN ⊢
  omega

end SkeinStructure.LoopExpansion

end
