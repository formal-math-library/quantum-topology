import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.TensorCat.TC.Criterion.Proofs.PathCells
import Canon.Lemmas.TensorCat.TC.Witnesses.Recognition

/-!
# Maps that carry exhausting cells to exhausting cells

A map of complete n-fold Segal spaces is a levelwise weak equivalence as soon as it carries labelled
cells that exhaust its source to cells that exhaust its target.

## Main results

* `TensorCat.Criterion.isWeakEquivalence_of_isExhaustive`
* `TensorCat.Criterion.isWeakEquivalence_homSpaceMap_of_isExhaustive`: on the arrows between two
  objects.
-/

universe a u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherCat.Bridge ComparisonTheorems.TCPresentation
open Canon.MultiSimplicialSpace (Hom mapHom isInjectivelyFibrant_hom)

noncomputable section

namespace TensorCat.Criterion

/-- The strict space of morphisms of a complete (n+1)-fold Segal space is complete. -/
theorem isCompleteNFoldSegal_hom {n : ℕ} {X : NUpleSimplicialSpace.{a} (n + 1)}
    (hX : Canon.IsInjectivelyFibrant X) (cX : IsCompleteNFoldSegal X) (x y : X.Obj) :
    IsCompleteNFoldSegal (Hom (X := X) x y : NUpleSimplicialSpace.{a} n) :=
  (isCompleteNFoldSegal_iff_of_levelwise (homTo X x y)
    (kanComplex_of_isInjectivelyFibrant (isInjectivelyFibrant_hom x y hX))
    (kanComplex_homSpace_obj (kanComplex_of_isInjectivelyFibrant hX) x y)
    (isWeakEquivalence_homTo hX x y)).2
    (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace cX x y)

/-- A space whose components are labelled and contractible is homotopy discrete. -/
theorem isHomotopyDiscrete_of_isExhaustive {O : Type u} {X : NUpleSimplicialSpace.{a} 0}
    (hX : Canon.IsInjectivelyFibrant X) {c : Cells (.last O) X} (h : c.IsExhaustive) :
    IsHomotopyDiscrete (X.obj (op (zeroIndex 0))) := by
  have := kanComplex_of_isInjectivelyFibrant hX (op (zeroIndex 0))
  refine (isWeakEquivalence_toComponents_iff_exists _).1
    (isWeakEquivalence_toComponents_of_components fun d => ?_)
  obtain ⟨i, rfl⟩ := h.1.2 d
  exact h.2 i

/-- A map of injectively fibrant spaces that is a levelwise weak equivalence on the strict space of
morphisms between two objects is one on the space of arrows between them. -/
theorem isWeakEquivalence_homSpaceMap_of_mapHom {n : ℕ} {X Y : NUpleSimplicialSpace.{a} (n + 1)}
    (hX : Canon.IsInjectivelyFibrant X) (hY : Canon.IsInjectivelyFibrant Y) {φ : X ⟶ Y} {x y : X.Obj}
    (h : ∀ K, IsWeakEquivalence ((mapHom φ x y).app K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap φ x y).app K) := by
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_homTo hX _ _ K) ?_
  have e := congrArg (fun ψ => ψ.app K) (mapHom_comp_homTo φ x y)
  exact (congrArg IsWeakEquivalence e).mp ((h K).comp (isWeakEquivalence_homTo hY _ _ K))

/-- **Maps that carry exhausting cells to exhausting cells.** A map of complete n-fold Segal spaces
that carries labelled cells that exhaust its source to cells that exhaust its target is a weak
homotopy equivalence at every level. -/
theorem isWeakEquivalence_of_isExhaustive {n : ℕ} {I : CellLabels.{u} n}
    {X Y : NUpleSimplicialSpace.{a} n} (hX : Canon.IsInjectivelyFibrant X)
    (hY : Canon.IsInjectivelyFibrant Y) (cX : IsCompleteNFoldSegal X) (cY : IsCompleteNFoldSegal Y)
    {φ : X ⟶ Y} {c : Cells I X} (h : c.IsExhaustive) (h' : (c.map (ofHom φ)).IsExhaustive)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (φ.app K) := by
  suffices IsDwyerKanEquivalence φ from this.isWeakEquivalence_app_of_isCompleteNFoldSegal cX cY K
  clear K
  induction I with
  | last O =>
    refine isWeakEquivalence_of_isHomotopyDiscrete (isHomotopyDiscrete_of_isExhaustive hX h)
      (isHomotopyDiscrete_of_isExhaustive hY h') ((Function.Bijective.of_comp_iff _ h.1).1 h'.1)
  | @cons n O H ih =>
    refine isDwyerKanEquivalence_of_labels cX cY (l := c.1) (fun _ => rfl) (fun x => ?_)
      (fun y => ?_) fun i j => ?_
    · obtain ⟨i, hi⟩ := h.1 (SSet.π₀.mk x)
      exact ⟨i, (isEquivalentObj_iff_of_isCompleteNFoldSegal cX _ _).2 hi⟩
    · obtain ⟨i, hi⟩ := h'.1 (SSet.π₀.mk y)
      exact ⟨i, (isEquivalentObj_iff_of_isCompleteNFoldSegal cY _ _).2 hi⟩
    · have cH := isCompleteNFoldSegal_hom hX cX (c.1 i) (c.1 j)
      have cH' := isCompleteNFoldSegal_hom hY cY (objMap φ (c.1 i)) (objMap φ (c.1 j))
      exact isDwyerKanEquivalence_of_forall_isWeakEquivalence _
        (kanComplex_homSpace_obj (kanComplex_of_isInjectivelyFibrant hX) _ _)
        (kanComplex_homSpace_obj (kanComplex_of_isInjectivelyFibrant hY) _ _)
        (isWeakEquivalence_homSpaceMap_of_mapHom hX hY
          ((ih i j (isInjectivelyFibrant_hom _ _ hX) (isInjectivelyFibrant_hom _ _ hY) cH cH'
            (φ := mapHom φ _ _) (h.2 i j) (h'.2 i j)).isWeakEquivalence_app_of_isCompleteNFoldSegal
              cH cH'))

/-- A map of complete (n+1)-fold Segal spaces is a levelwise weak equivalence on the arrows between
two objects if it carries labelled cells that exhaust the cells between the two objects to cells
that exhaust those between their images. -/
theorem isWeakEquivalence_homSpaceMap_of_isExhaustive {n : ℕ} {I : CellLabels.{u} n}
    {X Y : NUpleSimplicialSpace.{a} (n + 1)} (hX : Canon.IsInjectivelyFibrant X)
    (hY : Canon.IsInjectivelyFibrant Y) (cX : IsCompleteNFoldSegal X) (cY : IsCompleteNFoldSegal Y)
    {φ : X ⟶ Y} {x y : X.Obj} {c : Cells I (Hom (X := X) x y)} (h : c.IsExhaustive)
    (h' : (c.map (ofHom (mapHom φ x y))).IsExhaustive) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap φ x y).app K) :=
  isWeakEquivalence_homSpaceMap_of_mapHom hX hY
    (isWeakEquivalence_of_isExhaustive (isInjectivelyFibrant_hom _ _ hX)
      (isInjectivelyFibrant_hom _ _ hY) (isCompleteNFoldSegal_hom hX cX x y)
      (isCompleteNFoldSegal_hom hY cY _ _) h h') K

end TensorCat.Criterion
