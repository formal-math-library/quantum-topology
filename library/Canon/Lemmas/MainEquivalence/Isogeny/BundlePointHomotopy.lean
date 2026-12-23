import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.IdentityPointDescent
import Canon.Lemmas.MainEquivalence.Isogeny.GlobalPullback
import Canon.Lemmas.MainEquivalence.Isogeny.SectionHomotopy

/-!
# Bundles of chains over the module without labels

A functor to the chains of Hecke actions of a group takes some chains, such as those of another
group, to chains over the module without labels.  Let the bundles with roots that it gives be, up to
isomorphisms over the identities of algebras, the images of points of a prestack.  Then sheaves on
bundles, in the fibre over the module without labels, pull back to those on the prestack.

## Main definitions

* `MainEquivalence.bunLevelFunctor`: the functor of chains over the module without labels of a
  functor from the chains of one group to those of another.

## Main results

* `MainEquivalence.areNaturallyEquivalent_identitySections`: the statement for a space of chains.
* `MainEquivalence.areNaturallyEquivalent_bunSections`: the statement for the chains of two groups.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement InfinityCat Simplicial DerivedGeometry SSet
open DerivedGeometry.ClassicalPrestack (classicalPoints isPullback_classicalPoints
  dgPointsMap_classicalPoints)
open LanglandsTheory.IdentityPoints (levelChains nerveHomotopy_comp)
open LanglandsSpectral (sectionsPullback sectionsPullback_proj)

namespace MainEquivalence

/-- A homotopy of nerves that is constant after a functor. -/
theorem whiskerRight_nerveHomotopy_comp {K : SSet.{u + 1}} {J D E : Type (u + 1)} [Category.{u} J]
    [Category.{u} D] [Category.{u} E] {F F' : J ⥤ D} (α : F ⟶ F') (q : D ⥤ E)
    (hα : ∀ a, HEq (q.map (α.app a)) (𝟙 (q.obj (F.obj a)))) (hq : F ⋙ q = F' ⋙ q) (t : K ⟶ nerve J)
    {c : K ⟶ nerve E} (h : t ≫ nerveMap (F ⋙ q) = c) :
    (t ▷ Δ[1] ≫ nerveHomotopy α) ≫ nerveMap q = fst _ _ ≫ c := by
  rw [Category.assoc, nerveHomotopy_comp α q hα hq, whiskerRight_fst_assoc, h]

/-- Maps to the nerve of a full subcategory are determined by their composites with the
inclusion. -/
theorem eq_of_comp_nerveMap_ι {K : SSet.{u + 1}} {J : Type (u + 1)} [Category.{u} J]
    {P : ObjectProperty J} {f g : K ⟶ nerve P.FullSubcategory}
    (h : f ≫ nerveMap P.ι = g ≫ nerveMap P.ι) : f = g :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    SSet.eq_of_comp_ι (ConcreteCategory.congr_hom (NatTrans.congr_app h d) x))

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂}

variable (χ₁ hχ₁) in
/-- The bundles of chains lie over the algebras. -/
theorem bunRoots_proj : HeckeChain.bunRoots χ₁ hχ₁ ⋙ (squareRootGerbe L₁).p =
    (HeckeChain.IsBunLevel χ₁ hχ₁).ι ⋙ HeckeChain.toBase χ₁ hχ₁ ⋙ CategoryTheory.Prod.snd _ _ :=
  CategoryTheory.Functor.hext (fun c => HeckeChain.base_rootPoint χ₁ hχ₁ c.obj c.property)
    fun c c' f => HeckeChain.base_rootMap χ₁ hχ₁ f.hom c.property c'.property

section Identity

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve HeckeOperation.{u}} {β : W ⟶ DGAlgebra k}
  {g : W ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ₂ hχ₂)}
  (hω : g ≫ globalOperations χ₂ hχ₂ = ω) (hβ : g ≫ pullback.snd _ _ = β)
  {C : Type (u + 1)} [Category.{u} C] {Φ : C ⥤ (HeckeChain.IsBunLevel χ₂ hχ₂).FullSubcategory}
  {c : pullback (SSet.const (nerveEquiv.symm (Operation.identity (π := HeckeActionOperad.toFinPtd)
    (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)) : Δ[0] ⟶ nerve HeckeOperation.{u}) ω ⟶
      nerve C}
  (hc : pullback.snd _ _ ≫ g ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ₂ hχ₂ =
    c ≫ nerveMap (Φ ⋙ (HeckeChain.IsBunLevel χ₂ hχ₂).ι))
  {Y : ClassicalPrestack k} {l : C ⥤ Y.obj}
  (hl : l ⋙ Y.p = (Φ ⋙ (HeckeChain.IsBunLevel χ₂ hχ₂).ι) ⋙ HeckeChain.toBase χ₂ hχ₂ ⋙
    CategoryTheory.Prod.snd _ _)
  {q : Y.toBasedCategory ⥤ᵇ (squareRootGerbe L₂).toBasedCategory}
  (ν : l ⋙ q.toFunctor ⟶ Φ ⋙ HeckeChain.bunRoots χ₂ hχ₂)
  (hν : ∀ a, HEq ((squareRootGerbe L₂).p.map (ν.app a))
    (𝟙 ((squareRootGerbe L₂).p.obj ((l ⋙ q.toFunctor).obj a))))
  {j : pullback (SSet.const (nerveEquiv.symm (Operation.identity (π := HeckeActionOperad.toFinPtd)
    (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)) : Δ[0] ⟶ nerve HeckeOperation.{u}) ω ⟶
      Prestack.dgPoints Y.deRham}
  (hj : j ≫ Prestack.dgPoints.algebra Y.deRham = pullback.snd _ _ ≫ β)
  (hjl : j ≫ classicalPoints Y = c ≫ nerveMap l)

include hβ hc hl hν hj hjl in
/-- The homotopy of dg points of the gerbe from the images of the points of the prestack to the
bundles with roots of the chains. -/
theorem exists_identityHomotopy : ∃ R : pullback (SSet.const (nerveEquiv.symm (Operation.identity
      (π := HeckeActionOperad.toFinPtd) (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)) :
        Δ[0] ⟶ nerve HeckeOperation.{u}) ω ⊗ Δ[1] ⟶
          (Prestack.dgPoints (squareRootGerbe L₂).deRham : SSet.{u + 1}),
    R ≫ Prestack.dgPoints.algebra (squareRootGerbe L₂).deRham = fst _ _ ≫ pullback.snd _ _ ≫ β ∧
      ι₀ ≫ R = j ≫ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap q) ∧
      ι₁ ≫ R = identityPointsMap _ bunPosition g hω ≫ bunIdentityPoint χ₂ hχ₂ := by
  have hP := isPullback_classicalPoints (squareRootGerbe L₂)
  have hm : identityPointsMap _ bunPosition g hω ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g :=
    pullback.lift_snd _ _ _
  have hc' : identityPointsMap _ bunPosition g hω ≫ levelChains χ₂ hχ₂ = c ≫ nerveMap Φ :=
    eq_of_comp_nerveMap_ι (((congrArg (· ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toChains χ₂ hχ₂) hm).trans (Category.assoc _ _ _)).trans hc)
  have hq : (l ⋙ q.toFunctor) ⋙ (squareRootGerbe L₂).p =
      (Φ ⋙ HeckeChain.bunRoots χ₂ hχ₂) ⋙ (squareRootGerbe L₂).p :=
    (congrArg (l ⋙ ·) q.w).trans (hl.trans (congrArg (Φ ⋙ ·) (bunRoots_proj χ₂ hχ₂)).symm)
  have hj' : c ≫ nerveMap ((l ⋙ q.toFunctor) ⋙ (squareRootGerbe L₂).p) =
      (pullback.snd _ _ ≫ β) ≫ ClosedSupport.dgReducedPiZero k :=
    (congrArg (fun t => c ≫ nerveMap (l ⋙ t)) q.w).trans ((congrArg (· ≫ Y.pointsProjection)
      hjl.symm).trans ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·)
        (isPullback_classicalPoints Y).w).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ ClosedSupport.dgReducedPiZero k) hj)))))
  have hR := (whiskerRight_nerveHomotopy_comp ν (squareRootGerbe L₂).p hν hq c hj').trans
    (Category.assoc _ _ _).symm
  obtain ⟨R, h₁, h₂⟩ : ∃ R, R ≫ classicalPoints (squareRootGerbe L₂) = c ▷ Δ[1] ≫ nerveHomotopy ν ∧
      R ≫ Prestack.dgPoints.algebra (squareRootGerbe L₂).deRham =
        fst _ _ ≫ pullback.snd _ _ ≫ β :=
    ⟨hP.lift _ _ hR, hP.lift_fst _ _ hR, hP.lift_snd _ _ hR⟩
  refine ⟨R, h₂, hP.hom_ext ?_ ?_, hP.hom_ext ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) h₁).trans
      ((ι₀_comp_assoc c (nerveHomotopy ν)).trans
        ((congrArg (c ≫ ·) (ι₀_nerveHomotopy ν)).trans ?_)))
    exact ((congrArg (· ≫ ClassicalPrestack.pointsMap q) hjl).symm.trans
      ((Category.assoc _ _ _).trans
        (congrArg (j ≫ ·) (dgPointsMap_classicalPoints q).symm))).trans (Category.assoc _ _ _).symm
  · rw [Category.assoc, h₂, ι₀_fst_assoc, Category.assoc, Prestack.dgPointsMap_algebra, hj]
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) h₁).trans
      ((ι₁_comp_assoc c (nerveHomotopy ν)).trans ((congrArg (c ≫ ·) (ι₁_nerveHomotopy ν)).trans
        (congrArg (· ≫ nerveMap (HeckeChain.bunRoots χ₂ hχ₂)) hc').symm)))
  · rw [Category.assoc, h₂, ι₁_fst_assoc, Category.assoc, bunIdentityPoint_algebra,
      ← Category.assoc, hm, Category.assoc, hβ]

variable [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

include hc hl ν hν hjl in
/-- **Sheaves on bundles, in the fibre over the module without labels**, pulled back to a space of
chains. -/
theorem areNaturallyEquivalent_identitySections :
    AreNaturallyEquivalent (fibreMap (sectionsPullback (moduleFamilyProj k)
          (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap q)) (Prestack.dgPointsMap_algebra _))
          (sectionsPullback_proj _ _ _) (NFin.pt 1) ≫
        correspondenceFamily.sectionsToFibre eq_bunPosition.{u} ω β (moduleFamilyProj k)
          (Prestack.dgPoints.algebra Y.deRham) j hj)
      (correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalOperations χ₂ hχ₂)
          (pullback.snd _ _) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L₂).deRham) (bunIdentityPoint χ₂ hχ₂)
          (bunIdentityPoint_algebra χ₂ hχ₂) ≫
        fibreMap (correspondenceFamily.pullback (moduleFamilyProj k) g hω hβ)
          (correspondenceFamily.pullback_proj (moduleFamilyProj k) g hω hβ) _) := by
  obtain ⟨R, hR, hR₀, hR₁⟩ := exists_identityHomotopy hω hβ hc hl ν hν hj hjl
  have := quasicategory_dgAlgebra k
  exact areNaturallyEquivalent_sectionsToFibre eq_bunPosition.{u} g hω hβ
    (Prestack.dgPointsMap_algebra _) (bunIdentityPoint_algebra χ₂ hχ₂) hj R hR hR₀ hR₁
    (innerFibration_moduleFamilyProj k)

end Identity

variable {Φ : HeckeChain χ₁ hχ₁ ⥤ HeckeChain χ₂ hχ₂}
  (hΦ : Φ ⋙ HeckeChain.toBase χ₂ hχ₂ = HeckeChain.toBase χ₁ hχ₁)

include hΦ in
/-- Chains over the module without labels alone go to such chains. -/
theorem isBunLevel_obj {c : HeckeChain χ₁ hχ₁} (h : HeckeChain.IsBunLevel χ₁ hχ₁ c) :
    HeckeChain.IsBunLevel χ₂ hχ₂ (Φ.obj c) :=
  have e := Functor.congr_obj hΦ c
  ⟨(congrArg (fun t => t.1.src) e).trans h.1, (congrArg (fun t => t.1.tgt) e).trans h.2⟩

/-- The functor of chains over the module without labels alone. -/
def bunLevelFunctor : (HeckeChain.IsBunLevel χ₁ hχ₁).FullSubcategory ⥤
    (HeckeChain.IsBunLevel χ₂ hχ₂).FullSubcategory :=
  (HeckeChain.IsBunLevel χ₂ hχ₂).lift ((HeckeChain.IsBunLevel χ₁ hχ₁).ι ⋙ Φ)
    fun c => isBunLevel_obj hΦ c.property

variable {G : (squareRootGerbe L₁).toBasedCategory ⥤ᵇ (squareRootGerbe L₂).toBasedCategory}
  (ν : HeckeChain.bunRoots χ₁ hχ₁ ⋙ G.toFunctor ⟶
    bunLevelFunctor hΦ ⋙ HeckeChain.bunRoots χ₂ hχ₂)
  (hν : ∀ c, HEq ((squareRootGerbe L₂).p.map (ν.app c))
    (𝟙 ((squareRootGerbe L₂).p.obj ((HeckeChain.bunRoots χ₁ hχ₁ ⋙ G.toFunctor).obj c))))
  [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

include ν hν in
/-- **Sheaves on bundles, in the fibre over the module without labels**, along a functor of
chains. -/
theorem areNaturallyEquivalent_bunSections :
    AreNaturallyEquivalent (fibreMap (sectionsPullback (moduleFamilyProj k)
          (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap G)) (Prestack.dgPointsMap_algebra _))
          (sectionsPullback_proj _ _ _) (NFin.pt 1) ≫
        correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalOperations χ₁ hχ₁)
          (pullback.snd _ _) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L₁).deRham) (bunIdentityPoint χ₁ hχ₁)
          (bunIdentityPoint_algebra χ₁ hχ₁))
      (correspondenceFamily.sectionsToFibre eq_bunPosition.{u} (globalOperations χ₂ hχ₂)
          (pullback.snd _ _) (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (squareRootGerbe L₂).deRham) (bunIdentityPoint χ₂ hχ₂)
          (bunIdentityPoint_algebra χ₂ hχ₂) ≫
        fibreMap (globalHeckePullback hΦ) (globalHeckePullback_proj hΦ) _) := by
  have h₁ : dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ) ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ globalAutomorphicMap hΦ := pullback.lift_fst _ _ _
  have h₂ : globalAutomorphicMap hΦ ≫ globalAutomorphicPoints.toChains χ₂ hχ₂ =
      globalAutomorphicPoints.toChains χ₁ hχ₁ ≫ nerveMap Φ := pullback.lift_snd _ _ _
  refine areNaturallyEquivalent_identitySections (globalAutomorphicMap_operations hΦ)
    (pullback.lift_snd _ _ _) (c := levelChains χ₁ hχ₁) (Φ := bunLevelFunctor hΦ) ?_
    ((bunRoots_proj χ₁ hχ₁).trans (congrArg (fun t => (HeckeChain.IsBunLevel χ₁ hχ₁).ι ⋙ t ⋙
      CategoryTheory.Prod.snd _ _) hΦ.symm)) ν hν (bunIdentityPoint_algebra χ₁ hχ₁) rfl
  rw [← Category.assoc (dgPointsOverMap _ _), h₁, Category.assoc, h₂]
  rfl

end MainEquivalence
