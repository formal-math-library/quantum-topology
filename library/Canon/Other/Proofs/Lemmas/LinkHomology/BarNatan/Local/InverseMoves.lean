import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.FirstMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.SecondMove
import Canon.Other.Proofs.LinkHomology.BarNatan.CobordismMaps

/-!
# Moves undone through cuts

The formal inverse of a first or second move splits the formal map of the move. If that map is,
up to homotopy and sign, the map of a homotopy equivalence in one piece, then every chain map
that splits it is, up to homotopy and sign, the map of the inverse equivalence.

## Main results

* `Canon.LinkHomology.ReidemeisterMove.comp_eq_id_one`,
  `Canon.LinkHomology.ReidemeisterMove.comp_eq_id_two`;
* `Canon.BarNatan.Cut.homotopic_map_slot_inv`.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open BarNatan

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar}
  {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD ⟶
    (VirtualTangleDiagram.ofLinkDiagram D').bracket k hD'}
  {χ : (VirtualTangleDiagram.ofLinkDiagram D').bracket k hD' ⟶
    (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD}

/-- A chain map that splits a matrix of entries composes with a chain map that has them to the
identity. -/
theorem comp_eq_id_of_entries
    {F : ∀ B B', StateHom k hD hD' B B'}
    (hφ : ∀ r B B', chainEntry k hD hD' φ r B B' = F (layerState B) (layerState B'))
    (hχ : ∀ r B B₁, ∑ A, F (layerState B) (layerState A) ≫ chainEntry k hD' hD χ r A B₁ =
      chainEntry k hD hD (𝟙 _) r B B₁) :
    φ ≫ χ = 𝟙 _ :=
  HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun B B₁ =>
    ((Mat_.comp_apply (φ.f r) (χ.f r) B B₁).trans
      (Finset.sum_congr rfl fun A _ => congrArg (· ≫ _) (hφ r B A))).trans (hχ r B B₁)

namespace ReidemeisterMove

/-- A formal inverse of a first move splits its formal map. -/
theorem comp_eq_id_one {M : ReidemeisterOneData D D'}
    (hφ : (one M).IsFormalMoveMap k hD hD' φ) (hχ : (one M).IsFormalInverseMoveMap k hD hD' χ) :
    φ ≫ χ = 𝟙 _ :=
  comp_eq_id_of_entries (F := M.formalEntry k hD hD') hφ hχ.split_one

/-- A formal inverse of a second move splits its formal map. -/
theorem comp_eq_id_two {M : ReidemeisterTwoData D D'}
    (hφ : (two M).IsFormalMoveMap k hD hD' φ) (hχ : (two M).IsFormalInverseMoveMap k hD hD' χ) :
    φ ≫ χ = 𝟙 _ :=
  comp_eq_id_of_entries (F := M.formalEntry k hD hD') hφ hχ.split_two

end ReidemeisterMove

end Canon.LinkHomology

namespace Canon.BarNatan.Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : VirtualTangleDiagram 0} {R : Type} [CommRing R] {hT : ∀ i, (T i).IsPlanar}
  {hT' : ∀ i, (T' i).IsPlanar} (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar)
  (hD' : D'.IsPlanar) {i₀ : Fin d}

/-- What splits a map homotopic up to sign to that of an equivalence in one piece is homotopic up
to sign to that of its inverse. -/
theorem homotopic_map_slot_inv (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    (E : HomotopyEquiv ((T i₀).bracket R (hT i₀)) ((T' i₀).bracket R (hT' i₀)))
    {φ : D.bracket R hD ⟶ D'.bracket R hD'} {χ : D'.bracket R hD' ⟶ D.bracket R hD}
    (hφ : Nonempty (Homotopy φ (c.map c' hD hD' (slotFamily i₀ E.hom))) ∨
      Nonempty (Homotopy φ (-c.map c' hD hD' (slotFamily i₀ E.hom))))
    (hsplit : φ ≫ χ = 𝟙 _) :
    Nonempty (Homotopy χ (c'.map c hD' hD (slotFamily i₀ E.inv))) ∨
      Nonempty (Homotopy χ (-c'.map c hD' hD (slotFamily i₀ E.inv))) := by
  set u := c.map c' hD hD' (slotFamily i₀ E.hom)
  set v := c'.map c hD' hD (slotFamily i₀ E.inv)
  obtain ⟨hvu⟩ := c.nonempty_homotopy_map_slot_inv c' hD hD' hsame E
  have hχ : Homotopy χ (v ≫ u ≫ χ) :=
    ((Homotopy.ofEq (Category.id_comp χ).symm).trans (hvu.symm.compRight χ)).trans
      (Homotopy.ofEq (Category.assoc _ _ _))
  rcases hφ with h | h <;> obtain ⟨h⟩ := h
  · exact .inl ⟨(hχ.trans (((h.symm).compRight χ).compLeft v)).trans
      (Homotopy.ofEq (by rw [hsplit, Category.comp_id]))⟩
  · refine .inr ⟨hχ.trans ((Homotopy.ofEq ?_).trans
      ((((h.symm).compRight χ).compLeft (-v)).trans (Homotopy.ofEq ?_)))⟩
    · simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    · rw [hsplit, Category.comp_id]

end Canon.BarNatan.Cut

end
