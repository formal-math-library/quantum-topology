/-
A code in several pieces, split along one piece.
-/
import Canon.Diagram.TuraevGenus.Genus
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Tangle.ResolveSemantics
import Canon.Lemmas.TuraevGenus.RibbonGraph

/-!
# Splitting off pieces of a code

When the crossings of a code fall into two sets with no arc between them, the faces and the state
circles are those of the two codes on these sets.  A code of Turaev genus zero with a crossing is,
in this way, a connected code of genus zero beside a code of genus zero with fewer crossings.

* `StandardForms.TuraevGenusZero.IsSplit`: two codes on complementary sets of crossings.
* `StandardForms.TuraevGenusZero.exists_split_of_turaevGenus_eq_zero`: the splitting.
-/

open Diagram Diagram.PD

namespace StandardForms.TuraevGenusZero

/-- The codes `D₁`, `D₂` are the restrictions of `D` to the two complementary sets of crossings
that `e` gives, no arc of `D` joining the two sets. -/
structure IsSplit (D D₁ D₂ : PD) (e : D₁.Crossing ⊕ D₂.Crossing ≃ D.Crossing) : Prop where
  /-- The arcs of the first code are arcs of `D`. -/
  edge_inl : ∀ d : D₁.Dart,
    D.edge (e (.inl d.1), d.2) = (e (.inl (D₁.edge d).1), (D₁.edge d).2)
  /-- The arcs of the second code are arcs of `D`. -/
  edge_inr : ∀ d : D₂.Dart,
    D.edge (e (.inr d.1), d.2) = (e (.inr (D₂.edge d).1), (D₂.edge d).2)
  /-- The overcrossings of the first code are those of `D`. -/
  isOver_inl : ∀ d : D₁.Dart, D.isOver (e (.inl d.1), d.2) = D₁.isOver d
  /-- The overcrossings of the second code are those of `D`. -/
  isOver_inr : ∀ d : D₂.Dart, D.isOver (e (.inr d.1), d.2) = D₂.isOver d

variable {D D₁ D₂ : PD} {e : D₁.Crossing ⊕ D₂.Crossing ≃ D.Crossing}

/-- The darts of the two codes are the darts of `D`. -/
def splitDart (e : D₁.Crossing ⊕ D₂.Crossing ≃ D.Crossing) : D₁.Dart ⊕ D₂.Dart ≃ D.Dart :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (e.prodCongr (Equiv.refl _))

/-- The cycles of a permutation of the darts that respects a splitting. -/
theorem numCycles_split (σ : Equiv.Perm D.Dart) (σ₁ : Equiv.Perm D₁.Dart)
    (σ₂ : Equiv.Perm D₂.Dart)
    (h₁ : ∀ d : D₁.Dart, σ (e (.inl d.1), d.2) = (e (.inl (σ₁ d).1), (σ₁ d).2))
    (h₂ : ∀ d : D₂.Dart, σ (e (.inr d.1), d.2) = (e (.inr (σ₂ d).1), (σ₂ d).2)) :
    numCycles σ = numCycles σ₁ + numCycles σ₂ := by
  rw [← numCycles_sumCongr]
  refine (numCycles_eq_of_conj (splitDart e) _ _ ?_).symm
  rintro (d | d)
  · exact h₁ d
  · exact h₂ d

/-- Faces add up over a splitting. -/
theorem IsSplit.numFaces_eq (h : IsSplit D D₁ D₂ e) :
    D.numFaces = D₁.numFaces + D₂.numFaces := by
  refine numCycles_split (e := e) _ _ _ (fun d => ?_) fun d => ?_
  · show D.rot (D.edge _) = _
    rw [h.edge_inl]
    rfl
  · show D.rot (D.edge _) = _
    rw [h.edge_inr]
    rfl

/-- The crossings add up over a splitting. -/
theorem IsSplit.numCrossings_eq (_h : IsSplit D D₁ D₂ e) :
    D.numCrossings = D₁.numCrossings + D₂.numCrossings := by
  simpa using (Fintype.card_congr e).symm

/-- The circles of the all-`A` and of the all-`B` state add up over a splitting, the loops of
`D` being counted apart. -/
theorem IsSplit.numCircles_eq (h : IsSplit D D₁ D₂ e) (b : Bool) :
    D.numCircles (fun _ => b) + D₁.loops + D₂.loops =
      D₁.numCircles (fun _ => b) + D₂.numCircles (fun _ => b) + D.loops := by
  have hsm₁ : ∀ d : D₁.Dart, D.smooth (fun _ => b) (e (.inl d.1), d.2) =
      (e (.inl (D₁.smooth (fun _ => b) d).1), (D₁.smooth (fun _ => b) d).2) := by
    intro d
    simp only [PD.smooth, h.isOver_inl]
    split_ifs <;> rfl
  have hsm₂ : ∀ d : D₂.Dart, D.smooth (fun _ => b) (e (.inr d.1), d.2) =
      (e (.inr (D₂.smooth (fun _ => b) d).1), (D₂.smooth (fun _ => b) d).2) := by
    intro d
    simp only [PD.smooth, h.isOver_inr]
    split_ifs <;> rfl
  have hc := numCycles_split (e := e) (D.smoothPerm (fun _ => b) * D.edgePerm)
    (D₁.smoothPerm (fun _ => b) * D₁.edgePerm) (D₂.smoothPerm (fun _ => b) * D₂.edgePerm)
    (fun d => (congrArg (D.smooth fun _ => b) (h.edge_inl d)).trans (hsm₁ (D₁.edge d)))
    (fun d => (congrArg (D.smooth fun _ => b) (h.edge_inr d)).trans (hsm₂ (D₂.edge d)))
  have key : ∀ P : PD, numCycles (P.smoothPerm (fun _ => b) * P.edgePerm) =
      2 * StateCircles.numCircles P.edge (P.smooth fun _ => b) := fun P =>
    numCycles_mul_eq (α := P.edgePerm) (τ := P.smoothPerm fun _ => b) P.edge_edge P.edge_ne
      (P.smooth_involutive fun _ => b) (P.smooth_ne fun _ => b)
  rw [key, key, key] at hc
  rw [PD.numCircles_eq, PD.numCircles_eq, PD.numCircles_eq]
  omega

/-- **A code of genus zero with a crossing splits off a connected code of genus zero.** -/
theorem exists_split_of_turaevGenus_eq_zero (hg : D.turaevGenus = 0) (hn : 0 < D.numCrossings) :
    ∃ (D₁ D₂ : PD) (e : D₁.Crossing ⊕ D₂.Crossing ≃ D.Crossing), IsSplit D D₁ D₂ e ∧
      D₁.IsConnected ∧ D₁.turaevGenus = 0 ∧ D₂.turaevGenus = 0 ∧
      D₂.numCrossings < D.numCrossings := by
  classical
  obtain ⟨c₀, -⟩ : ∃ c₀ : D.Crossing, c₀ = ⟨0, hn⟩ := ⟨_, rfl⟩
  let side : D.Crossing → Prop := fun c => Relation.ReflTransGen D.Adj c₀ c
  let σ := (Fintype.equivFin {c // side c}).symm
  let τ := (Fintype.equivFin {c // ¬ side c}).symm
  let e₁ : Fin (Fintype.card {c // side c}) ↪ D.Crossing :=
    σ.toEmbedding.trans (Function.Embedding.subtype _)
  let e₂ : Fin (Fintype.card {c // ¬ side c}) ↪ D.Crossing :=
    τ.toEmbedding.trans (Function.Embedding.subtype _)
  have he₁ : ∀ j i, ∃ j', e₁ j' = (D.edge (e₁ j, i)).1 := by
    intro j i
    have hj : side (D.edge (e₁ j, i)).1 := (σ j).2.tail ⟨i, rfl⟩
    exact ⟨σ.symm ⟨_, hj⟩, by simp [e₁]⟩
  have he₂ : ∀ j i, ∃ j', e₂ j' = (D.edge (e₂ j, i)).1 := by
    intro j i
    have hj : ¬ side (D.edge (e₂ j, i)).1 := fun hs =>
      (τ j).2 (hs.tail (D.adj_symm ⟨i, rfl⟩))
    exact ⟨τ.symm ⟨_, hj⟩, by simp [e₂]⟩
  have hsplit : IsSplit D (D.restrictPieces e₁ he₁) (D.restrictPieces e₂ he₂)
      ((Equiv.sumCongr σ τ).trans (Equiv.sumCompl side)) :=
    ⟨fun d => (D.restrictDart_edge e₁ he₁ d).symm, fun d => (D.restrictDart_edge e₂ he₂ d).symm,
      fun _ => rfl, fun _ => rfl⟩
  have hc₁ : (D.restrictPieces e₁ he₁).IsConnected := by
    have hc0 : e₁ (σ.symm ⟨c₀, .refl⟩) = c₀ := by simp [e₁]
    refine isConnected_of_forall_reflTransGen rfl (σ.symm ⟨c₀, .refl⟩) fun j => ?_
    have key : ∀ c, Relation.ReflTransGen D.Adj c₀ c → ∀ j, e₁ j = c →
        Relation.ReflTransGen (D.restrictPieces e₁ he₁).Adj (σ.symm ⟨c₀, .refl⟩) j := by
      intro c hc
      induction hc with
      | refl =>
        intro j hj
        rw [e₁.injective (hj.trans hc0.symm)]
        exact .refl
      | @tail c c' hcx hcc ih =>
        intro j hj
        obtain ⟨i, hi⟩ := hcc
        have hcc0 : e₁ (σ.symm ⟨c, hcx⟩) = c := by simp [e₁]
        refine (ih _ hcc0).tail ⟨i, e₁.injective ?_⟩
        have h' : e₁ ((D.restrictPieces e₁ he₁).edge (σ.symm ⟨c, hcx⟩, i)).1 =
            (D.edge (e₁ (σ.symm ⟨c, hcx⟩), i)).1 :=
          congrArg Prod.fst (D.restrictDart_edge e₁ he₁ (σ.symm ⟨c, hcx⟩, i))
        rw [h', hcc0, hi, hj]
    exact key _ (σ j).2 j rfl
  refine ⟨_, _, _, hsplit, hc₁, ?_⟩
  have hn₁ : 0 < (D.restrictPieces e₁ he₁).numCrossings := (σ.symm ⟨c₀, .refl⟩).pos
  have hl₁ : (D.restrictPieces e₁ he₁).loops = 0 := rfl
  have hl₂ : (D.restrictPieces e₂ he₂).loops = 0 := rfl
  have hk := (D.restrictPieces e₁ he₁).isConnected_iff_numPieces_add_loops.1 hc₁
  have hF := hsplit.numFaces_eq
  rw [PD.numFaces_eq, PD.numFaces_eq, PD.numFaces_eq] at hF
  have hC := hsplit.numCrossings_eq
  have hA := hsplit.numCircles_eq false
  have hB := hsplit.numCircles_eq true
  have g := D.two_mul_turaevGenus
  have g₁ := (D.restrictPieces e₁ he₁).two_mul_turaevGenus
  have g₂ := (D.restrictPieces e₂ he₂).two_mul_turaevGenus
  have n₁ := (D.restrictPieces e₁ he₁).turaevGenus_nonneg
  have n₂ := (D.restrictPieces e₂ he₂).turaevGenus_nonneg
  refine ⟨?_, ?_, ?_⟩ <;> omega

end StandardForms.TuraevGenusZero
