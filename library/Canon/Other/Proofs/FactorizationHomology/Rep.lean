import Canon.Other.Proofs.Category.Bicolimit
import Canon.Other.Proofs.Category.PresentableLinearCategory
import Canon.Other.Proofs.AlgebraicGroup.Representation
import Canon.Other.Proofs.FactorizationHomology.DiscOpens
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat

/-!
# Factorization homology with coefficients in a category of representations

The factorization homology of a space with coefficients in `Rep G` is the bicolimit, among
presentable linear categories and cocontinuous linear functors, of the disc algebra over the unions
of discs in the space. For this symmetric monoidal coefficient category the algebra sends a union
of discs `U` to the representations of `G^{π₀ U}`.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Canon

universe u

variable {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (n : ℕ) (M : Type u)
  [TopologicalSpace M]

variable {n M} in
/-- The components of a union of discs, one for each of its discs. -/
abbrev DiscOpens.components (U : DiscOpens n M) : Type u :=
  ConnectedComponents (U.toOpens : Set M)

/-- The diagram of the disc algebra `Rep G` on the unions of discs in `M`: `U` goes to the
representations of the power of `G` indexed by the components of `U`, which stand for the tensor
power of `Rep G`, and an inclusion to restriction along the map of powers given by the map of
components, which is the tensor product of the factors that land in one disc. -/
def repDiscDiagram :
    DiscOpens n M ⥤ Cat.{u, u + 1} where
  obj U := Cat.of (AlgebraicRep (groupFunctorPi k G U.components))
  map h := (AlgebraicRep.restrict
    (groupFunctorPiMap G (DiscOpens.componentsMap (leOfHom h)))).toCatHom
  map_id U := by
    rw [DiscOpens.componentsMap_id]
    rfl
  map_comp {U V W} h h' := by
    rw [DiscOpens.componentsMap_comp (leOfHom h) (leOfHom h')]
    rfl

/-- Restriction along an inclusion of unions of discs, as a functor of representations. -/
def discRestrict {U V : DiscOpens n M} (h : U ≤ V) :
    AlgebraicRep (groupFunctorPi k G U.components) ⥤
      AlgebraicRep (groupFunctorPi k G V.components) :=
  ((repDiscDiagram G n M).map (homOfLE h)).toFunctor

instance {U V : DiscOpens n M} (h : U ≤ V) : (discRestrict G n M h).Additive :=
  inferInstanceAs (AlgebraicRep.restrict _).Additive

instance {U V : DiscOpens n M} (h : U ≤ V) : (discRestrict G n M h).Linear k :=
  inferInstanceAs ((AlgebraicRep.restrict _).Linear k)

theorem discRestrict_refl (U : DiscOpens n M) : discRestrict G n M (le_refl U) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor ((repDiscDiagram G n M).map_id U)

theorem discRestrict_trans {U V W : DiscOpens n M} (h : U ≤ V) (h' : V ≤ W) :
    discRestrict G n M (h.trans h') = discRestrict G n M h ⋙ discRestrict G n M h' :=
  congrArg Cat.Hom.toFunctor ((repDiscDiagram G n M).map_comp (homOfLE h) (homOfLE h'))

namespace PresentableLinearCategory

variable {C D E E' : PresentableLinearCategory.{u, u, u + 1} k}

theorem whiskerLeft_iso_app (F : C ⟶ D) {H H' : D ⟶ E} (η : H ⟶ H') (X : C) :
    (F ◁ η).iso.hom.app X = η.iso.hom.app (F.functor.obj X) := rfl

theorem whiskerRight_iso_app {F F' : C ⟶ D} (η : F ⟶ F') (H : D ⟶ E) (X : C) :
    (η ▷ H).iso.hom.app X = H.functor.map (η.iso.hom.app X) := rfl

theorem associator_iso_app (F : C ⟶ D) (H : D ⟶ E) (K : E ⟶ E') (X : C) :
    (α_ F H K).hom.iso.hom.app X = 𝟙 _ := rfl

theorem leftUnitor_iso_app (F : C ⟶ D) (X : C) : (λ_ F).hom.iso.hom.app X = 𝟙 _ := rfl

theorem rightUnitor_iso_app (F : C ⟶ D) (X : C) : (ρ_ F).hom.iso.hom.app X = 𝟙 _ := rfl

end PresentableLinearCategory

open PresentableLinearCategory in
/-- The disc algebra `Rep G` on the unions of discs of `M` as a pseudofunctor into presentable
linear categories, given that the categories of representations are presentable and that the
restrictions preserve colimits. -/
def repDiscPseudofunctor
    (hobj : ∀ U : DiscOpens n M,
      IsLocallyPresentable.{u} (AlgebraicRep (groupFunctorPi k G U.components)))
    (hmap : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{u, u} (discRestrict G n M h)) :
    LocallyDiscrete (DiscOpens n M) ⥤ᵖ PresentableLinearCategory.{u, u, u + 1} k :=
  pseudofunctorOfIsLocallyDiscrete
    (fun U ↦
      { carrier := AlgebraicRep (groupFunctorPi k G U.as.components)
        isLocallyPresentable := hobj U.as })
    (fun f ↦
      { functor := discRestrict G n M (leOfHom f.as)
        preservesColimits := hmap (leOfHom f.as) })
    (fun U ↦ PresentableLinearCategory.isoMk (eqToIso (discRestrict_refl G n M U.as)))
    (fun f g ↦ PresentableLinearCategory.isoMk
      (eqToIso (discRestrict_trans G n M (leOfHom f.as) (leOfHom g.as))))
    (fun f g h ↦ hom₂_ext fun X ↦ by
      simp [whiskerLeft_iso_app, whiskerRight_iso_app, associator_iso_app,
        eqToHom_map])
    (fun f ↦ hom₂_ext fun X ↦ by
      simp [whiskerRight_iso_app, leftUnitor_iso_app, eqToHom_map])
    (fun f ↦ hom₂_ext fun X ↦ by
      simp [whiskerLeft_iso_app, rightUnitor_iso_app])

/-- A presentable linear category is the factorization homology `∫_M Rep G` of `M` with
coefficients in `Rep G`, for an affine group `G = Spec O` over a field, when it is a bicolimit of
the disc algebra `Rep G` over the unions of discs in `M`, in the 2-category of presentable linear
categories and cocontinuous linear functors: the value at `M` of the left Kan extension of that
disc algebra. The coefficients are these categories only, not an arbitrary disc algebra: a balanced
braided coefficient category has its notion in `Canon.FactorizationHomology.Balanced`.


-/
def IsRepFactorizationHomology (k : Type u) [Field k] (O : Type u) [CommRing O] [HopfAlgebra k O]
    (n : ℕ) (M : Type u) [TopologicalSpace M] (D : PresentableLinearCategory.{u, u, u + 1} k) :
    Prop :=
  ∃ (hobj : ∀ U : DiscOpens n M, IsLocallyPresentable.{u}
      (AlgebraicRep (groupFunctorPi k (affineGroupPoints k O) U.components)))
    (hmap : ∀ ⦃U V : DiscOpens n M⦄ (h : U ≤ V),
      PreservesColimitsOfSize.{u, u} (discRestrict (affineGroupPoints k O) n M h))
    (σ : repDiscPseudofunctor (affineGroupPoints k O) n M hobj hmap ⟶ constPseudofunctor _ D),
    IsBicolimit σ

end Canon
