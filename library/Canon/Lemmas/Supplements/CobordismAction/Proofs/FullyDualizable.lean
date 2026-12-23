import Canon.Lemmas.Supplements.CobordismAction.Proofs.DualizableResolution
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EquivariantEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.Proofs.HomotopicObjects

/-!
# The rotations of rigid braided categories and of fully dualisable objects

The cobordism hypothesis gives an action of `O(3)` on the fully dualisable objects of a symmetric
monoidal (∞,3)-category `E` with duals.  For a symmetric monoidal functor `π` from `E` to another
one every such object `x` has a rigid braided category, that of the 2-endomorphisms of `x` over the
identity of `π x`.  The rotations act on the ∞-groupoid of rigid braided categories as they act on
these objects.

## Main result

* `Supplements.exists_map_brd_of_isFullyDualizableAction`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

namespace pictureSimplices

variable {X Y : SSet.{0}} [ModObj smallRotations X] [ModObj smallRotations Y] (f : X ⟶ Y)
  [IsModHom smallRotations f]

/-- A map that respects the rotations on the simplices over boxes. -/
def map : pictureSimplices X ⟶ pictureSimplices Y where
  app _ := f.app _
  naturality J K g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine ((isModHom_iff_smulApp smallRotations X Y f).1 inferInstance _ _ _).trans ?_
    exact congrArg (smulApp smallRotations Y _) (NatTrans.naturality_apply f _ _)

/-- The map of the image of a simplex. -/
theorem ofSimplex_comp_map {p : SimplexCategory} (x : X.obj (op p)) :
    ofSimplex x ≫ map f = ofSimplex (f.app _ x) := by
  refine NatTrans.ext (funext fun J => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine ((isModHom_iff_smulApp smallRotations X Y f).1 inferInstance _ _ _).trans ?_
  exact congrArg (smulApp smallRotations Y _) (NatTrans.naturality_apply f _ _)

end pictureSimplices

open CobordismLurie in
/-- **The rotations act on rigid braided categories as the cobordism hypothesis says.** Let `π` be a
symmetric monoidal functor from `E` to `D`, both symmetric monoidal (∞,3)-categories with duals, and
let `A`, with `e` to the fully dualisable objects of `E`, be a Kan complex that carries the action
of `O(3)` which the cobordism hypothesis gives on these objects.  Up to an equivariant weak
equivalence `q` there is a map `Φ` from `A` to the ∞-groupoid `Brd` that respects the rotations and
takes an object `x` to the rigid braided category of the 2-endomorphisms of `x` over the identity of
`π x`.  The graphical calculi come from one functor `H` on the boxes with families of objects, and
on cells it is equivalent to that of these 2-endomorphisms.

In the source (Lurie, Example 4.4.14, for the group `SO(3)`) `π` forgets the base objects of pointed
(∞,3)-categories with adjoints, and every rigid braided category is that of the 2-endomorphisms of a
base object. -/
theorem exists_map_brd_of_isFullyDualizableAction {E D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {hE : IsSymmetricMonoidalComplete E} (hD : IsSymmetricMonoidalComplete D)
    (hdE : HasDuals E) (hdD : HasDuals D) (π : E ⟶ D)
    {A : Mod SSet.{0} (liftSSet.{0}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ)))}
    [SSet.KanComplex A.X] {e : A.X ⟶ (fullyDualizableCore E hE : SSet.{0})}
    (h : IsFullyDualizableAction E hE A e) :
    ∃ (P : Mod SSet.{0} smallRotations) (q : P ⟶ (Mod.comap rotationsToLifted).obj A)
      (Φ : liftSSet.{1} P.X ⟶ Brd) (H : (pictureSimplices P.X).Elements ⥤ SSet.{0}),
      IsEquivariantWeakEquivalence q ∧
      (∀ {n : SimplexCategoryᵒᵖ} (g : rotations.obj n) (x : (liftSSet.{1} P.X).obj n),
        Φ.app n (smulApp rotations _ g x) = Brd.rotationAction.smul.app n (g, Φ.app n x)) ∧
      (∀ {p : SimplexCategory} (x : P.X.obj (op p)), (Φ.app (op p) (ULift.up x)).1 =
        CategoryOfElements.map (pictureSimplices.ofSimplex x) ⋙ H) ∧
      AreEquivalent (Functor.Elements.precomp BoxCell.toPicture.op _ ⋙ H)
        (endomorphismCellsOf (q.hom ≫ e ≫ (fullyDualizableCore E hE).ι) π) := by
  obtain ⟨P, q, f, hq, ⟨h⟩⟩ := exists_map_framedTheories h
  obtain ⟨Φ, H, hΦ, hH, hW⟩ := exists_isModHom_framedTheories hE hD hdE hdD π
  refine ⟨P, q, liftSSet.map f.hom ≫ Φ, CategoryOfElements.map (pictureSimplices.map f.hom) ⋙ H, hq,
    fun {n} g x => ?_, fun x => ?_, ?_⟩
  · exact (congrArg (Φ.app n) ((isModHom_iff_smulApp rotations _ _ (liftSSet.map.{1} f.hom)).1
      (liftSSet.isModHom_map f.hom) n g x)).trans (hΦ g _)
  · refine (hH (f.hom.app _ x)).trans ?_
    rw [← pictureSimplices.ofSimplex_comp_map]
    rfl
  · have hW' := hW.restrict (CategoryOfElements.map
      (Functor.whiskerLeft BoxCell.toPicture.op (pictureSimplices.map f.hom)))
    have hH := areEquivalent_endomorphismCellsOf (fun k => (hE.2 _).2.1 k.unop)
      (fun k => (hD.2 _).2.1 k.unop) h.h π
    rw [h.h₀, h.h₁] at hH
    exact hW'.trans hH.symm

end Supplements

end
