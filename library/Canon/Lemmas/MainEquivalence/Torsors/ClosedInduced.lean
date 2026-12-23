/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicGeometry/Morphisms/FlatDescent.lean
  Copyright (c) 2025 Christian Merten. Authors: Christian Merten
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiWhisker
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack

/-!
# Torsors for closed subgroups

Being a closed immersion descends along faithfully flat maps. So a torsor for a closed subgroup of
an affine group is closed in the torsor for the group that it induces.

## Main results

* `AlgebraicGeometry.descendsAlong_isClosedImmersion_surjective_inf_flat_inf_quasicompact`
* `MainEquivalence.isClosedImmersion_toInducedAlong`: torsors for closed subgroups.
* `MainEquivalence.faithful_inducedFunctor`: maps of bundles for closed subgroups.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Limits

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false in
/-- **Being a closed immersion descends** along quasi-compact faithfully flat morphisms. -/
instance descendsAlong_isClosedImmersion_surjective_inf_flat_inf_quasicompact :
    DescendsAlong @IsClosedImmersion.{u} (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u}) := by
  apply IsZariskiLocalAtTarget.descendsAlong_inf_quasiCompact
  · rw [inf_comm]
    exact inf_le_inf le_rfl (IsLocalIso.le_of_isZariskiLocalAtSource _)
  intro R S Y φ g h (hfst : IsClosedImmersion (pullback.fst (Spec.map φ) g))
  have : IsAffineHom g := of_pullback_fst_of_descendsAlong (P := @IsAffineHom) (f := Spec.map φ)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨h, inferInstance⟩ inferInstance
  have : IsAffine Y := isAffine_of_isAffineHom g
  rw [← cancel_left_of_respectsIso @IsClosedImmersion Y.isoSpec.inv]
  have heq : pullback.fst (Spec.map φ) (Y.isoSpec.inv ≫ g) =
      pullback.map _ _ _ _ (𝟙 _) Y.isoSpec.inv (𝟙 _) (by simp) (by simp) ≫
        pullback.fst (Spec.map φ) g := (pullback.lift_fst _ _ _).symm
  refine of_pullback_fst_Spec_of_codescendsAlong (P := @IsClosedImmersion)
      (Q' := RingHom.FaithfullyFlat) (Q := fun f ↦ Function.Surjective f)
      (P' := @Surjective ⊓ @Flat) RingHom.FaithfullyFlat.codescendsAlong_surjective ?_ ?_ h ?_
  · intro _ _ f hf
    rwa [← flat_and_surjective_SpecMap_iff, and_comm]
  · intro _ _ f
    refine ⟨fun h y => ?_, IsClosedImmersion.spec_of_surjective f⟩
    obtain ⟨x, hx⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2
      ((Scheme.ΓSpecIso _).inv y)
    refine ⟨(Scheme.ΓSpecIso _).hom x, ?_⟩
    have e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx] at e
    exact e.symm.trans (by simp)
  · rw [heq, cancel_left_of_respectsIso @IsClosedImmersion]
    exact hfst

end AlgebraicGeometry

namespace MainEquivalence

open AlgebraicGeometry LanglandsTheory.BunPicard

variable {B : Scheme.{u}} {P G Y : Over B} [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (E : SchemeTorsor P Y)

/-- The map to the induced torsor, after a base change to the torsor. -/
theorem isPullback_act_toInducedAlong : IsPullback E.act (E.tot ◁ j) (toInducedAlong j E)
    (lift (fst _ _ ≫ toInducedAlong j E) (snd _ _) ≫ (inducedAlong j E).act) := by
  have h := (isPullback_map_fst (toInducedAlong j E) G).paste_horiz (inducedAlong j E).isPullback
  rw [toInducedAlong_proj] at h
  refine .of_bot ?_ ?_ h
  · rw [toInducedAlong_proj, whiskerLeft_fst]
    exact E.isPullback
  · rw [act_toInducedAlong, ← Category.assoc]
    congr 1
    ext <;> simp

set_option backward.isDefEq.respectTransparency.types false in
/-- **A torsor for a closed subgroup is closed in the induced torsor.** -/
theorem isClosedImmersion_toInducedAlong [IsClosedImmersion j.left] :
    IsClosedImmersion (toInducedAlong j E).left := by
  have h := (isPullback_act_toInducedAlong j E).map (Over.forget B)
  have h' := ((isPullback_map_fst (toInducedAlong j E) G).paste_horiz
    (inducedAlong j E).isPullback).map (Over.forget B)
  rw [toInducedAlong_proj] at h'
  have hb : (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      (lift (fst _ _ ≫ toInducedAlong j E) (snd _ _) ≫ (inducedAlong j E).act).left :=
    MorphismProperty.of_isPullback h'.flip
      ⟨⟨E.surjective, E.flat⟩, E.locallyOfFinitePresentation⟩
  refine MorphismProperty.of_isPullback_of_descendsAlong (P := @IsClosedImmersion) h.flip hb ?_
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_whiskerLeft_left E.tot j).flip inferInstance

/-- **Maps of bundles for a closed subgroup** are determined by the maps of the induced bundles. -/
theorem faithful_inducedFunctor {k : CommRingCat.{u}} (X : Over (Spec k)) {P G : Over (Spec k)}
    [GrpObj P] [GrpObj G] (j : P ⟶ G) [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] [IsClosedImmersion j.left] :
    (inducedFunctor X j).Faithful where
  map_injective {A B m n} h := by
    obtain ⟨f, e⟩ := m
    obtain ⟨f', e'⟩ := n
    obtain rfl : f = f' := congrArg ClassicalLanglands.BunPoint.Hom.map h
    have := isClosedImmersion_toInducedAlong j A.torsor
    have : Mono (toInducedAlong j A.torsor) := Over.mono_of_mono_left _
    have h' : (inducedMapOver j e).hom = (inducedMapOver j e').hom :=
      congrArg (fun n => n.torsor.hom) h
    refine ClassicalLanglands.BunPoint.Hom.ext rfl ((cancel_mono (toInducedAlong j A.torsor)).1 ?_)
    exact (toInducedAlong_inducedMapOver e).symm.trans
      ((congrArg (_ ≫ ·) h').trans (toInducedAlong_inducedMapOver e'))

end MainEquivalence

end
