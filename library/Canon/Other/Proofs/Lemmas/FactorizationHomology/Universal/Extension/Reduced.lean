import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.BridgesDistinguished
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.LoopKilled
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Universal
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# The closed surface as reduced objects

Let a universal cocone on a connected surface without a point `x` have a looped action whose loops
are those of the marked disc at values. Followed by the reflection into the reduced objects it
extends to a universal cocone on the surface.

## Main results

* `Canon.LoopedAction.exists_isUniversal_reduced`.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u uE uS

attribute [local instance] endofunctorMonoidalCategory

namespace LoopedAction

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  [IsLocallyFinitelyPresentable.{v} A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}
  {E : Type uE} [Category.{v} E] [Abelian E] [Linear k E] [HasColimitsOfSize.{v, v} E]
  [IsLocallyPresentable.{v} E]

/-- The universal cocone off a point followed by the reflection into reduced objects extends to a
universal cocone on the surface, with distinguished object the reflection of that of the former. -/
theorem exists_isUniversal_reduced (hS : manifoldInterior 2 S = Set.univ)
    (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X))
    {σ : DiscCocone k A ({ carrier := E } : PresentableLinearCategory.{w, v, uE} k).carrier
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
    (hσ : σ.IsUniversal) {act : A ⥤ E ⥤ E} [act.Monoidal]
    [∀ a : A, PreservesColimitsOfSize.{v, v} (act.obj a)]
    (hact : IsCocontinuousBilinear k act) (L : LoopedAction act)
    (T : MarkedInterval.JoinCoconeIso d.punctureInterval σ act)
    (hL : ∀ {r : ℕ} (e : DiscEmbeddings
        (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r) (a : A)
        (X : Fin r → A), (L.loop a).hom.app (σ.value.obj e X) = (T.loopIso e a X).hom)
    (F : RightDualFamily A) :
    ∃ σ' : DiscCocone k A (L.reducedCategory F k).carrier o, σ'.IsUniversal ∧
      Nonempty (σ'.distinguished ≅ (L.reflection F).obj σ.distinguished) := by
  have := fun r => DiscEmbeddings.essSurj_openFunctor hS d r
  have := fun r => DiscEmbeddings.full_openFunctor d r
  have : (ObjectProperty.ι (L.IsReduced : ObjectProperty E)).Additive := inferInstance
  have : (L.reflection F).Additive := (L.reflectionAdjunction F).left_adjoint_additive
  have : (L.reflection F).Linear k :=
    { map_smul := fun {P Q} f c => by
        apply ((L.reflectionAdjunction F).homEquiv _ _).injective
        rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
          (ObjectProperty.ι (L.IsReduced : ObjectProperty E)).map_smul, Linear.comp_smul]
        exact (((L.reflectionAdjunction F).unit.naturality (c • f)).symm.trans
          (Linear.smul_comp _ _ _ c f _)).trans
            (congrArg (c • ·) ((L.reflectionAdjunction F).unit.naturality f)) }
  have : PreservesColimitsOfSize.{v, v} (L.reflection F) :=
    (L.reflectionAdjunction F).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{v, v} (ObjectProperty.ι (L.IsReduced : ObjectProperty E)) :=
    ⟨fun {J} _ =>
      have := L.isClosedUnderColimitsOfShape_isReduced J
      inferInstance⟩
  have hkill : ∀ (a : A) (P : E), (L.reflection F).map ((L.loop a).hom.app P) = 𝟙 _ := fun a P =>
    L.map_loop_eq_id (L.reflectionAdjunction F) (fun Q => Q.property) fun {Q} f f' h =>
      haveI := (hact.cocontinuousLinear_right P).preservesColimits
      LoopedAction.hom_ext_of_hasRightDual hrigid P f f' h
  let D : PresentableLinearCategory.{w, v, uE} k := L.reducedCategory F k
  let R : ({ carrier := E } : PresentableLinearCategory.{w, v, uE} k).carrier ⥤ D.carrier :=
    L.reflection F
  have : R.Additive := ‹(L.reflection F).Additive›
  have : R.Linear k := ‹(L.reflection F).Linear k›
  have : PreservesColimitsOfSize.{v, v} R := ‹PreservesColimitsOfSize.{v, v} (L.reflection F)›
  have hR : (σ.postcomp R).RespectsInclusion isClosed_singleton.isOpen_compl :=
    DiscCocone.respectsInclusion_iff_loopsTrivial.2
      (L.loopsTrivial_postcomp T R hL hkill)
  let ι' : D.carrier ⥤ ({ carrier := E } : PresentableLinearCategory.{w, v, uE} k).carrier :=
    ObjectProperty.ι L.IsReduced
  have : ι'.Additive := ‹(ObjectProperty.ι (L.IsReduced : ObjectProperty E)).Additive›
  have : ι'.Linear k := ⟨fun _ _ => rfl⟩
  have : PreservesColimitsOfSize.{v, v} ι' :=
    ‹PreservesColimitsOfSize.{v, v} (ObjectProperty.ι (L.IsReduced : ObjectProperty E))›
  have : ι'.Full := inferInstanceAs (ObjectProperty.ι (L.IsReduced : ObjectProperty E)).Full
  have : ι'.Faithful := inferInstanceAs (ObjectProperty.ι (L.IsReduced : ObjectProperty E)).Faithful
  refine ⟨DiscCocone.extend hR, DiscCocone.isUniversal_extend hσ R ι'
    (L.reflectionAdjunction F) hR fun E' Φ _ _ _ hΦ P => ?_,
    ⟨DiscCocone.extendDistinguishedIso hR⟩⟩
  rw [L.reflectionAdjunction_unit_app F P]
  exact L.isIso_map_toReducedQuotient F Φ (L.map_loop_of_loopsTrivial T Φ hσ hact hL
    (DiscCocone.LoopsTrivial.of_respectsInclusion hΦ)) P

end LoopedAction

end Canon

end
