/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.AffineSectionsColimits
import Canon.Lemmas.ClassicalLanglands.Mukai.AffineDerivedPushforward
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.MainEquivalence.Crystals.NoetherianHomology
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ExtendSums

/-!
# Compact complexes of quasi-coherent modules

Inverse images along flat affine morphisms preserve compact complexes of quasi-coherent modules.
So on a separated noetherian scheme the sections of such a complex over an affine open form a
compact complex of modules, and the complex is bounded, with coherent homology.

## Main results

* `AlgebraicGeometry.Scheme.Modules.factorsFiniteSums_qcPullback`: inverse images.
* `AlgebraicGeometry.Scheme.Modules.boundedHomologyIn_coherent_of_factorsFiniteSums`: homology.
-/

universe w w' u

open CategoryTheory Limits DerivedCategory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- The direct image along an affine morphism preserves colimits of quasi-coherent modules. -/
theorem preservesColimitsOfShape_qcPushforward (J : Type u) [Category.{u} J] :
    PreservesColimitsOfShape J (qcPushforward f) :=
  preservesColimitsOfShape_of_affineSections _ J fun W hW =>
    have := preservesColimits_affineSections (hW.preimage f)
    inferInstanceAs (PreservesColimitsOfShape J (affineSections (f ⁻¹ᵁ W)))

variable [Flat f] [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]

/-- **Inverse images along flat affine morphisms preserve compact complexes.** -/
theorem factorsFiniteSums_qcPullback {K : DerivedCategory (qcProp Y).FullSubcategory}
    (hK : factorsFiniteSums.{u} _ K) :
    factorsFiniteSums.{u} _ ((qcPullback f).mapDerivedCategory.obj K) := by
  have := preservesFiniteLimits_qcPushforward_of_isAffineHom f
  have := preservesFiniteColimits_qcPushforward_of_isAffineHom f
  have (J : Type u) := preservesColimitsOfShape_qcPushforward f (Discrete J)
  have (J : Type u) := SatakeTheory.preservesColimitsOfShape_mapDerivedCategory (qcPushforward f) J
  exact Triangulated.factorsFiniteSums_obj (qcPullbackPushforwardAdjunction f).mapDerived hK

end Pullback

variable {X : Scheme.{u}} {W : X.Opens} (hW : IsAffineOpen W)

/-- Sections over an affine open are global sections on its chart. -/
def sectionsEquivOfIsAffineOpen (M : X.Modules) :
    Γ(M, W) ≃ₗ[Γ(X, W)] moduleSpecΓFunctor.obj ((pullback hW.fromSpec).obj M) :=
  have h : ⊤ ≤ hW.fromSpec ⁻¹ᵁ W := hW.fromSpec_preimage_self.ge
  .ofBijective { pullbackSectionHom hW.fromSpec M h with
      map_smul' := pullbackSection_fromSpec_smul hW M h }
    (bijective_pullbackSection_of_isOpenImmersion hW.fromSpec M h (by simp))

variable [X.IsSeparated] [IsNoetherian X] [HasDerivedCategory.{w} (qcProp X).FullSubcategory]

include hW in
/-- **The homology of a compact complex of quasi-coherent modules has finite sections** over affine
opens, and these vanish in all but finitely many degrees. -/
theorem finite_sections_of_factorsFiniteSums {K : DerivedCategory (qcProp X).FullSubcategory}
    (hK : factorsFiniteSums.{u} _ K) :
    (∀ n, Module.Finite Γ(X, W) Γ(((homologyFunctor _ n).obj K).obj, W)) ∧
      ∃ N : ℤ, ∀ n, N < |n| → Subsingleton Γ(((homologyFunctor _ n).obj K).obj, W) := by
  have : IsAffineHom hW.fromSpec := .of_comp _ (terminal.from X)
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let := HasDerivedCategory.standard (qcProp (Spec Γ(X, W))).FullSubcategory
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W))
  let G : (qcProp (Spec Γ(X, W))).FullSubcategory ⥤ ModuleCat.{u} Γ(X, W) := tildeEquiv.inverse
  have : G.IsEquivalence := tildeEquiv.isEquivalence_inverse
  have : G.Additive := Functor.additive_of_preserves_binary_products _
  have : G.mapDerivedCategory.asEquivalence.inverse.Additive :=
    Functor.additive_of_preserves_binary_products _
  obtain ⟨h₁, N, h₂⟩ := noetherianHomology_of_factorsFiniteSums
    (Triangulated.factorsFiniteSums_obj G.mapDerivedCategory.asEquivalence.toAdjunction
      (factorsFiniteSums_qcPullback hW.fromSpec hK))
  let e (n : ℤ) := (G.mapDerivedHomologyIso n).app _ ≪≫
    G.mapIso (((qcPullback hW.fromSpec).mapDerivedHomologyIso n).app K)
  let e' (n : ℤ) := sectionsEquivOfIsAffineOpen hW ((homologyFunctor _ n).obj K).obj
  refine ⟨fun n => ?_, N, fun n hn => ?_⟩
  · exact @Module.Finite.equiv _ _ _ _ _ _ _ _ (@Module.IsNoetherian.finite _ _ _ _ _ (h₁ n))
      ((e n).toLinearEquiv.trans (e' n).symm)
  · exact @Equiv.subsingleton _ _ (e' n).toEquiv
      (ModuleCat.subsingleton_of_isZero ((h₂ n hn).of_iso (e n).symm))

/-- **Compact complexes of quasi-coherent modules** on a separated noetherian scheme are bounded,
with coherent homology. -/
theorem boundedHomologyIn_coherent_of_factorsFiniteSums
    {K : DerivedCategory (qcProp X).FullSubcategory} (hK : factorsFiniteSums.{u} _ K) :
    boundedHomologyIn (coherent.inverseImage (qcProp X).ι) K := by
  have h {W : X.Opens} (hW : IsAffineOpen W) := finite_sections_of_factorsFiniteSums hW hK
  obtain ⟨n, U, hU, hcov⟩ := exists_finite_affine_cover X
  choose N hN using fun i => (h (hU i)).2
  obtain ⟨B, hB⟩ := (Set.finite_range N).bddAbove
  have hz (m : ℤ) (hm : B < |m|) : IsZero ((homologyFunctor _ m).obj K) := by
    refine IsZero.of_full_of_faithful_of_isZero (qcProp X).ι _
      (isZero_of_forall_isZeroAt fun x => ?_)
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov.ge (TopologicalSpace.Opens.mem_top x))
    have := hN i m ((hB ⟨i, rfl⟩).trans_lt hm)
    refine (isZeroAt_iff_notMem_support (M := ((homologyFunctor _ m).obj K).obj) (hU i) hi).2 ?_
    rw [Module.support_eq_empty]
    exact Set.notMem_empty _
  exact ⟨⟨⟨-B, (isGE_iff _ _).2 fun i hi => hz i (lt_abs.2 (.inr (by lia)))⟩, B,
    (isLE_iff _ _).2 fun i hi => hz i (lt_abs.2 (.inl hi))⟩,
      fun i => ⟨ObjectProperty.FullSubcategory.property _, fun W hW => (h hW).1 i⟩⟩

end AlgebraicGeometry.Scheme.Modules

end
