import Canon.HigherCat.Duals
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BoxGeneration
import Canon.Lemmas.Supplements.CobordismAction.Proofs.ConstantCells
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EndomorphismCategories
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EquivariantCalculus
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EvaluationEquivalence

/-!
# The rotations of rigid braided categories come from the cobordism hypothesis

Let `π` be a symmetric monoidal functor between symmetric monoidal (∞,3)-categories with duals.  A
framed theory `Z` with values in its source has the rigid braided category of the 2-endomorphisms
of `Z(pt)` that lie over the identity of `π(Z(pt))`.  The cobordism hypothesis lets the rotations
act on the objects `Z(pt)`, that is on the theories `Z`, by turning the framings of bordisms.  They
act on the ∞-groupoid of rigid braided categories accordingly.

## Main results

* `Supplements.exists_isModHom_of_areEquivalent`: an equivariant map from its values on cells.
* `Supplements.exists_isModHom_framedTheories`: the map from the framed theories.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open CobordismLow.Local CobordismSingularities

noncomputable section

namespace Supplements

open pictureSimplices

variable {X : SSet.{0}} [ModObj smallRotations X] {E D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The simplex that the box over a vertex of `X` carries is a degeneracy of this vertex. -/
def vertexArrow (x : X _⦋0⦌) (J : BoxCellᵒᵖ) :
    X.elementsMk _ x ⟶ ((boxSimplices X).obj ((boxesAt x).obj J)).1 :=
  ⟨(SimplexCategory.isTerminalZero.from _).op, (congrArg (fun θ => X.map (Quiver.Hom.op θ) x)
    (SimplexCategory.isTerminalZero.hom_ext _ _)).trans (oneApp_smulApp smallRotations X _).symm⟩

/-- The value at a vertex of a functor on simplices, as its values on the boxes over the vertex. -/
def toBoxesAt (F : X.Elements ⥤ NUpleSimplicialSpace.{0} 3) (x : X _⦋0⦌) :
    BoxCell.toIndex.op ⋙ F.obj (X.elementsMk _ x) ⟶
      boxesAt x ⋙ boxSimplices X ⋙ Functor.uncurry.obj F where
  app J := (F.map (vertexArrow x J)).app _
  naturality J K f := by
    have h : vertexArrow x J ≫ ((boxSimplices X).map ((boxesAt x).map f)).1 = vertexArrow x K :=
      Subtype.ext (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    refine ((F.map (vertexArrow x K)).naturality _).trans ?_
    rw [← h, F.map_comp, NatTrans.comp_app, Category.assoc]
    rfl

/-- **The cells over a vertex.**  Over a vertex of a space of objects the cells of 2-endomorphisms
are those of the 2-endomorphisms of one object. -/
theorem areEquivalent_boxesAt (hE : ∀ k, SSet.KanComplex ((E.obj (1 : ℕ)).obj k))
    (hD : ∀ k, SSet.KanComplex ((D.obj (1 : ℕ)).obj k)) (v : X ⟶ (E.obj (1 : ℕ)).core) (π : E ⟶ D)
    (x : X _⦋0⦌) : AreEquivalent (boxesAt x ⋙ endomorphismCellsOf v π)
      (BoxCell.toIndex.op ⋙ (endomorphismFamilies v (π.app (1 : ℕ))).obj (X.elementsMk _ x)) :=
  ((areEquivalent_endomorphismFamilies hE hD v π).restrict (boxesAt x)).trans
    (AreEquivalent.of_isWeakEquivalence (fun _ => kanComplex_liftSpace _ hE hD _)
      (toBoxesAt (endomorphismFamilies v (π.app (1 : ℕ))) x)
      fun _ => isWeakEquivalence_twoEndomorphismFamilies_map _ hE hD _ _).symm

/-- **An equivariant map to the rigid braided categories from its values on cells.** Let the
rotations act on a space `X` of objects of `E`.  A diagram on the boxes with simplices of `X` that
is equivalent on cells to the 2-endomorphisms of the objects gives a map from `X` to the ∞-groupoid
of rigid braided categories that respects the rotations and takes an object to its
2-endomorphisms. -/
theorem exists_isModHom_of_areEquivalent (hE : IsSymmetricMonoidalComplete E)
    (hD : IsSymmetricMonoidalComplete D) (hdE : HasDuals E) (v : X ⟶ (E.obj (1 : ℕ)).core)
    (π : E ⟶ D) {H₀ : (pictureSimplices X).Elements ⥤ SSet.{0}}
    (hH₀ : ∀ x, SSet.KanComplex (H₀.obj x))
    (h : AreEquivalent (ofBoxes ⋙ H₀) (endomorphismCellsOf v π)) :
    ∃ (Φ : CobordismLurie.liftSSet.{1} X ⟶ Brd) (H : (pictureSimplices X).Elements ⥤ SSet.{0}),
      (∀ {n : SimplexCategoryᵒᵖ} (g : rotations.obj n) (x : (CobordismLurie.liftSSet.{1} X).obj n),
        Φ.app n (smulApp rotations _ g x) = Brd.rotationAction.smul.app n (g, Φ.app n x)) ∧
      (∀ {p : SimplexCategory} (x : X.obj (op p)),
        (Φ.app (op p) (ULift.up x)).1 = CategoryOfElements.map (ofSimplex x) ⋙ H) ∧
      AreEquivalent (ofBoxes ⋙ H) (endomorphismCellsOf v π) := by
  obtain ⟨H, hH, e⟩ := exists_isCalculusFamily hH₀ h
    (fun f hf => isWeakEquivalence_lifts_map (fun k => (hE.2 _).2.1 k.unop)
      (fun k => (hD.2 _).2.1 k.unop) _ _ hf) fun x =>
      ⟨_, isKMonoidal_twoEndomorphismFamilies _ (hE.2 _) (hD.2 _) _,
        hasAdjoints_twoEndomorphismFamilies (hE.2 _) (hD.2 _) (hdE.2 2 (by decide) (by decide)) _ _,
        areEquivalent_boxesAt (fun k => (hE.2 _).2.1 k.unop) (fun k => (hD.2 _).2.1 k.unop) v π x⟩
  obtain ⟨Φ, hΦ, hx⟩ := exists_isModHom_brd hH
  exact ⟨Φ, H, (isModHom_iff_smulApp _ _ _ _).1 hΦ _, hx, e⟩

/-- **The rotations act on rigid braided categories as the cobordism hypothesis says.** Let `π` be a
symmetric monoidal functor from `E` to `D`, both symmetric monoidal (∞,3)-categories with duals.
There is a map `Φ` from the space of framed theories with values in `E`, on which the rotations act
by turning the framings of bordisms, to the ∞-groupoid `Brd` that respects the actions of the
rotations and takes a theory `Z` to the rigid braided category of the 2-endomorphisms of `Z(pt)`
over the identity of `π(Z(pt))`: the graphical calculi of all theories come from one functor `H` on
the boxes with families of theories, and on cells it is equivalent to that of these
2-endomorphisms. -/
theorem exists_isModHom_framedTheories (hE : IsSymmetricMonoidalComplete E)
    (hD : IsSymmetricMonoidalComplete D) (hdE : HasDuals E) (hdD : HasDuals D) (π : E ⟶ D) :
    ∃ (Φ : CobordismLurie.liftSSet.{1} (framedTheories E) ⟶ Brd)
      (H : (pictureSimplices (framedTheories E)).Elements ⥤ SSet.{0}),
      (∀ {n : SimplexCategoryᵒᵖ} (g : rotations.obj n)
        (Z : (CobordismLurie.liftSSet.{1} (framedTheories E)).obj n),
          Φ.app n (smulApp rotations _ g Z) = Brd.rotationAction.smul.app n (g, Φ.app n Z)) ∧
      (∀ {p : SimplexCategory} (Z : (framedTheories E).obj (op p)),
        (Φ.app (op p) (ULift.up Z)).1 =
          CategoryOfElements.map (pictureSimplices.ofSimplex Z) ⋙ H) ∧
      AreEquivalent (Functor.Elements.precomp BoxCell.toPicture.op _ ⋙ H) (endomorphismCells π) :=
  exists_isModHom_of_areEquivalent hE hD hdE _ π
    (kanComplex_theoryLifts π (fun m k => (hE.2 m).2.1 k.unop) fun m k => (hD.2 m).2.1 k.unop)
    (areEquivalent_theoryLifts_of_standard (isTarget_of_isSymmetricMonoidalComplete hE)
      (isTarget_of_isSymmetricMonoidalComplete hD) π (isGeneratedByBoxes_standard hE hdE)
      (isGeneratedByBoxes_standard hD hdD))

end Supplements

end
