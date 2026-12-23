import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SchemePresentable
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.StructureMaps
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PointValue
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.TwistedCohomology

/-!
# Twisted cohomology on a common atlas

Let two prestacks over a third have free atlases over isomorphic algebras, with isomorphic images in
the third.  If the values at the atlases of two functions agree, then de Rham cohomology of inverse
images, twisted by the exponential crystals of the functions, is the same for both.

## Main result

* `MainEquivalence.VacuumUnique.areNaturallyEquivalent_of_atlases`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat DerivedGeometry
  LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [CharZero k]

/-- Crystals on a smooth affine scheme have small mapping spaces. -/
theorem hasSmallFillers_pointSpec {N : ClassicalPrestack k} (a : N.obj)
    [Algebra.Smooth k (N.p.obj a)] :
    HasSmallFillers.{u} (QCoh (schemeDeRham (pointSpec a)) : SSet.{u + 1}) := by
  have := locallyOfFiniteType_algSpec (N.p.obj a)
  have := isSeparated_algSpec (N.p.obj a)
  exact LanglandsStatement.RankOne.hasSmallFillers_qcoh_deRham_schemePrestack (pointSpec a)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {N₁ N₂ G : ClassicalPrestack k} {a₁ : N₁.obj} {a₂ : N₂.obj}
  [Algebra.Smooth k (N₁.p.obj a₁)] [Algebra.Smooth k (N₂.p.obj a₂)]

/-- **Twisted cohomology agrees on prestacks with a common free atlas.** -/
theorem areNaturallyEquivalent_of_atlases
    (h₁ : HasSmallFillers.{u} (QCoh N₁.deRham : SSet.{u + 1}))
    (h₂ : HasSmallFillers.{u} (QCoh N₂.deRham : SSet.{u + 1}))
    (ha₁ : IsFreeAtlas N₁.p a₁) (ha₂ : IsFreeAtlas N₂.p a₂)
    {n : ℕ} (c : CoordinateSystem k (N₂.p.obj a₂) (Fin n))
    (Ψ₁ : N₁.toBasedCategory ⥤ᵇ G.toBasedCategory) (Ψ₂ : N₂.toBasedCategory ⥤ᵇ G.toBasedCategory)
    (χ₁ : N₁.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    (χ₂ : N₂.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    (φ : N₁.p.obj a₁ ⟶ N₂.p.obj a₂) [IsIso φ] (m : Ψ₁.obj a₁ ⟶ Ψ₂.obj a₂)
    (hm : G.p.map m = eqToHom (Ψ₁.w_obj a₁) ≫ φ ≫ eqToHom (Ψ₂.w_obj a₂).symm)
    (hχ : φ.hom (lineValue χ₁ a₁) = lineValue χ₂ a₂)
    {e₁ e₂ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he₁ : IsExponentialCrystal e₁) (he₂ : IsExponentialCrystal e₂) {Y : SSet.{u + 1}}
    {Q : Y ⟶ QCoh G.deRham} {d : ℤ} {c₁ c₂ : Y ⟶ QCoh (Prestack.point k)}
    (hc₁ : IsTwistedCohomology (Q ≫ underlyingPullback (deRhamMap Ψ₁))
      ((underlyingPullback (deRhamMap χ₁)).app _ e₁) d c₁)
    (hc₂ : IsTwistedCohomology (Q ≫ underlyingPullback (deRhamMap Ψ₂))
      ((underlyingPullback (deRhamMap χ₂)).app _ e₂) d c₂) :
    AreNaturallyEquivalent c₁ c₂ := by
  have := (Prestack.isStableCategory_qcoh (schemeDeRham (pointSpec a₁))).quasicategory
  have := (Prestack.isStableCategory_qcoh (schemeDeRham (pointSpec a₂))).quasicategory
  have : Quasicategory (QCoh (schemePointsPrestack (pointSpec a₂)).deRham : SSet.{u + 1}) :=
    (Prestack.isStableCategory_qcoh _).quasicategory
  let S := algSpec (CommRingCat.of k)
  let f : pointSpec a₂ ⟶ pointSpec a₁ := S.map φ.op
  have hf : IsIso f := inferInstance
  -- the cohomology on the atlases
  have hc₁' := isTwistedCohomology_pullback h₁ (hasSmallFillers_pointSpec a₁)
    (deRhamMap (pointFunctor N₁ (𝟙 (pointSpec a₁))))
    (Joint.isHomotopyEquivalence_pointRestriction_structureSheaf ha₁) hc₁
  have hc₂' := isTwistedCohomology_pullback h₂ (hasSmallFillers_pointSpec a₂)
    (deRhamMap (pointFunctor N₂ (𝟙 (pointSpec a₂))))
    (Joint.isHomotopyEquivalence_pointRestriction_structureSheaf ha₂) hc₂
  have hi : IsIso (underlyingPullback (schemeDeRhamPrestackMap f)) := by
    refine ⟨underlyingPullback (schemeDeRhamPrestackMap (inv f)), ?_, ?_⟩
    · rw [← Prestack.underlyingPullback_comp, ← ReductionPoint.schemeDeRhamPrestackMap_comp,
        IsIso.inv_hom_id, ReductionPoint.schemeDeRhamPrestackMap_id,
        Prestack.underlyingPullback_id]
    · rw [← Prestack.underlyingPullback_comp, ← ReductionPoint.schemeDeRhamPrestackMap_comp,
        IsIso.hom_inv_id, ReductionPoint.schemeDeRhamPrestackMap_id,
        Prestack.underlyingPullback_id]
  have hc₁'' := isTwistedCohomology_pullback (hasSmallFillers_pointSpec a₁)
    (hasSmallFillers_pointSpec a₂) (schemeDeRhamPrestackMap f)
    (fun _ => InfinityCat.isFullyFaithful_iff.1
      (InfinityCat.isEquivalence_of_isIso _).isFullyFaithful_mapSpace _ _) hc₁'
  refine areNaturallyEquivalent_of_isTwistedCohomology (hasSmallFillers_pointSpec a₂) hc₁'' hc₂'
    ?_ ?_
  · -- the points of the third prestack
    let g₁ := S.map (eqToHom (Ψ₁.w_obj a₁).symm).op
    let g₂ := S.map (eqToHom (Ψ₂.w_obj a₂).symm).op
    have k₁ := areNaturallyEquivalent_pointFunctor_comp Ψ₁ (𝟙 (pointSpec a₁)) g₁ (by
      rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id])
    have k₂ := areNaturallyEquivalent_pointFunctor_comp Ψ₂ (𝟙 (pointSpec a₂)) g₂ (by
      rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id])
    have k₃ := areNaturallyEquivalent_pointFunctor m g₁ g₂ f (by
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hm]
      simp [S])
    have k := ((k₁.comp_right (underlyingPullback (schemeDeRhamPrestackMap f))).trans
      k₃).trans k₂.symm
    rw [Category.assoc, Category.assoc, Category.assoc]
    exact (congrArg (fun t => AreNaturallyEquivalent (Q ≫ t) _) (Category.assoc _ _ _)).mp
      (k.comp_left Q)
  · -- the exponential crystals
    let V := (Scheme.schemePoints (CommRingCat.of k)).map f
    let Γ := BasedFunctor.comp (pointFunctor N₁ (𝟙 (pointSpec a₁))) χ₁
    have hv : lineValue (BasedFunctor.comp (ofFunctorMap V) Γ)
        (specPoint (𝟙 ((algSpec (CommRingCat.of k)).obj
          (op (CommAlgCat.of k (N₂.p.obj a₂)))))) = lineValue χ₂ a₂ := by
      let g : specPoint (𝟙 (pointSpec a₁)) ⟶
          (ofFunctorMap V).obj (specPoint (𝟙 (pointSpec a₂))) :=
        CategoryOfElements.homMk _ _ φ (show f ≫ 𝟙 (pointSpec a₁) = 𝟙 (pointSpec a₂) ≫ f from
          (Category.comp_id f).trans (Category.id_comp f).symm)
      have h := map_lineValue Γ g
      rw [lineValue_pointFunctor] at h
      exact h.symm.trans hχ
    obtain ⟨θ₁⟩ := he₁.nonempty_moduleCrystal_iso c (BasedFunctor.comp (ofFunctorMap V) Γ)
    obtain ⟨θ₂⟩ := he₂.nonempty_moduleCrystal_iso c
      (BasedFunctor.comp (pointFunctor N₂ (𝟙 (pointSpec a₂))) χ₂)
    rw [hv, ← pullback_twist, ← pullback_twist] at θ₁
    rw [lineValue_pointFunctor, ← pullback_twist] at θ₂
    exact ⟨θ₁.symm ≪≫ θ₂⟩

end MainEquivalence.VacuumUnique

end
