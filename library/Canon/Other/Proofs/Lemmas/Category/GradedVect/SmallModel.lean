import Canon.Other.Proofs.Lemmas.Category.GradedVect
import Canon.Other.Proofs.Category.Fusion.VecG
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Algebra.Module.ULift

/-!
# A small model of finite-dimensional graded spaces

Finite-dimensional spaces graded by a finite type are determined up to isomorphism by their
dimensions in each degree. The category on these dimension vectors, with objects in any
universe and morphisms in any universe at least that of the field, is equivalent to that of
graded spaces.
-/

open CategoryTheory Limits

namespace Canon.GradedVect

universe u v w

set_option linter.checkUnivs false in -- the universe of the objects is free
/-- An object of the small model: a dimension in each degree. -/
structure SmallModel (k : Type w) (L : Type) : Type u where
  /-- The dimension in each degree. -/
  mult : L → ℕ

namespace SmallModel

variable {k : Type w} [Field k] {L : Type} [Fintype L]

/-- The graded space with the given dimensions. -/
abbrev space (n : SmallModel.{u} k L) : GradedVect k L :=
  ⟨Σ x, Fin (n.mult x), Sigma.fst⟩

noncomputable instance category : Category.{max v w} (SmallModel.{u} k L) where
  Hom X Y := ULift.{v} (X.space ⟶ Y.space)
  id X := ⟨𝟙 X.space⟩
  comp f g := ⟨f.down ≫ g.down⟩

noncomputable instance preadditive : Preadditive.{max v w} (SmallModel.{u} k L) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ULift.{v} (X.space ⟶ Y.space)))
  add_comp _ _ _ f f' g := ULift.ext _ _ (Preadditive.add_comp _ _ _ f.down f'.down g.down)
  comp_add _ _ _ f g g' := ULift.ext _ _ (Preadditive.comp_add _ _ _ f.down g.down g'.down)

noncomputable instance linear : Linear k (SmallModel.{u} k L) where
  homModule X Y := inferInstanceAs (Module k (ULift.{v} (X.space ⟶ Y.space)))
  smul_comp _ _ _ r f g := ULift.ext _ _ (Linear.smul_comp _ _ _ r f.down g.down)
  comp_smul _ _ _ f r g := ULift.ext _ _ (Linear.comp_smul _ _ _ f.down r g.down)

variable (k L) in
/-- The graded spaces of the dimension vectors. -/
@[simps]
noncomputable def toGradedVect : SmallModel.{u} k L ⥤ GradedVect k L where
  obj := space
  map f := f.down

instance : (toGradedVect.{u, w, v} k L).Additive where

instance : (toGradedVect.{u, w, v} k L).Linear k where

instance : (toGradedVect.{u, w, v} k L).Faithful where
  map_injective h := ULift.ext _ _ h

instance : (toGradedVect.{u, w, v} k L).Full where
  map_surjective f := ⟨⟨f⟩, rfl⟩

/-- The dimension vector of a graded space. -/
noncomputable def ofSpace (X : GradedVect k L) : SmallModel.{u} k L :=
  open scoped Classical in
  ⟨fun x => Fintype.card {s : X.Index // X.degree s = x}⟩

open scoped Classical in
/-- The reindexing of the graded space of the dimension vector of `X` by the basis of `X`. -/
noncomputable def ofSpaceIndex (X : GradedVect k L) : (ofSpace.{u} X).space.Index ≃ X.Index :=
  (Equiv.sigmaCongrRight fun x => (Fintype.equivFin {s : X.Index // X.degree s = x}).symm).trans
    (Equiv.sigmaFiberEquiv X.degree)

open scoped Classical in
/-- A graded space is isomorphic to the one of its dimension vector by a permutation of bases. -/
noncomputable def spaceIso (X : GradedVect k L) : (ofSpace.{u} X).space ≅ X :=
  VecG.monomialIso (ofSpaceIndex.{u} X) (fun a => ((Fintype.equivFin _).symm a.2).2) fun _ => 1

instance : (toGradedVect.{u, w, v} k L).EssSurj where
  mem_essImage X := ⟨ofSpace X, ⟨spaceIso.{u} X⟩⟩

/-- The dimension vectors of graded spaces, functorially by the permutations of bases. -/
noncomputable def ofGradedVect : GradedVect k L ⥤ SmallModel.{u} k L where
  obj X := ofSpace X
  map {X Y} f := ⟨(spaceIso X).hom ≫ f ≫ (spaceIso Y).inv⟩
  map_id X := ULift.ext _ _ (by rw [Category.id_comp, Iso.hom_inv_id]; rfl)
  map_comp f g := ULift.ext _ _ (by
    show _ = (_ ≫ _ ≫ _) ≫ _ ≫ _ ≫ _
    simp only [Category.assoc, Iso.inv_hom_id_assoc])

variable (k L) in
/-- The small model is equivalent to graded spaces, with permutations of bases as unit and
counit. -/
noncomputable def equivalence : GradedVect k L ≌ SmallModel.{u} k L where
  functor := ofGradedVect.{u, w, v}
  inverse := toGradedVect.{u, w, v} k L
  unitIso := NatIso.ofComponents (fun X => (spaceIso.{u} X).symm) fun {X Y} f => by
    show f ≫ (spaceIso.{u} Y).inv =
      (spaceIso.{u} X).inv ≫ (spaceIso.{u} X).hom ≫ f ≫ (spaceIso.{u} Y).inv
    exact (Iso.inv_hom_id_assoc (spaceIso.{u} X) _).symm
  counitIso := NatIso.ofComponents
    (fun n =>
      { hom := ⟨(spaceIso.{u} n.space).hom⟩
        inv := ⟨(spaceIso.{u} n.space).inv⟩
        hom_inv_id := ULift.ext _ _ (spaceIso.{u} n.space).hom_inv_id
        inv_hom_id := ULift.ext _ _ (spaceIso.{u} n.space).inv_hom_id })
    fun {m n} f => ULift.ext _ _ <| by
    show ((spaceIso.{u} m.space).hom ≫ f.down ≫ (spaceIso.{u} n.space).inv) ≫
      (spaceIso.{u} n.space).hom =
      (spaceIso.{u} m.space).hom ≫ f.down
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  functor_unitIso_comp X := ULift.ext _ _ <| by
    show ((spaceIso.{u} X).hom ≫ (spaceIso.{u} X).inv ≫
      (spaceIso.{u} (ofSpace.{u} X).space).inv) ≫
      (spaceIso.{u} (ofSpace.{u} X).space).hom = 𝟙 _
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id]

instance : (toGradedVect.{u, w, v} k L).IsEquivalence where

noncomputable instance abelian : Abelian.{max v w} (SmallModel.{u} k L) :=
  have : HasFiniteProducts (SmallModel.{u} k L) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (toGradedVect.{u, w, v} k L)⟩
  abelianOfEquivalence (toGradedVect.{u, w, v} k L)

end SmallModel

end Canon.GradedVect
