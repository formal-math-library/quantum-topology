import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceUniversal
import Canon.Lemmas.SatakeTheory.DisjointAction.UniversalSquares

/-!
# Base change of universal arrows out of tuples of sheaves

Let `f` be a universally left adjointable map of prestacks and let a strict base change of it be
given along a map that is a left fibration on points.  An arrow from a tuple of sheaves to the
pullback of one sheaf along `f` that is universal among the arrows out of the tuple stays universal
after pullback to the base change.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.isUniversalOver_dgPointsMap_of_isPullback`
* `SatakeTheory.isUniversalOver_of_isPullback`: the same on spaces isomorphic to the dg points.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory InfinityCat
  InfinityCat.Operators DerivedGeometry LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X U V T : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {a : T ⟶ X} {b : T ⟶ U} (hf : Prestack.IsUniversallyLeftAdjointable f)
  (hg : SSet.leftFibrations g.hom.left)
  (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) {c d : FinPtd.{u + 1}}
  (hd : d = FinPtd.of 1) {φ : c ⟶ d}

include hf hg h hd in
/-- **Base change of universal arrows out of tuples of sheaves** along a universally left
adjointable map. -/
theorem isUniversalOver_dgPointsMap_of_isPullback
    {x : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra X)}
    {y : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra V)}
    {θ : x ⟶ (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap f)
      (Prestack.dgPointsMap_algebra f)).obj y}
    (hθ : (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X)).IsHomLift φ θ)
    (hu : IsUniversalOver (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra X))
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra V))
      (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap f)
        (Prestack.dgPointsMap_algebra f)) φ (𝟙 d) θ)
    {x' : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra T)}
    {y' : SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra U)}
    (hx : x' = (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap a)
      (Prestack.dgPointsMap_algebra a)).obj x)
    (hy : y' = (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap g)
      (Prestack.dgPointsMap_algebra g)).obj y)
    {θ' : x' ⟶ (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap b)
      (Prestack.dgPointsMap_algebra b)).obj y'}
    (hθ' : θ' ≍ (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap a)
      (Prestack.dgPointsMap_algebra a)).map θ)
    ⦃m : FinPtd.{u + 1}⦄ (ψ : d ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra T))
      (sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra U))
      (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap b)
        (Prestack.dgPointsMap_algebra b)) φ ψ θ' := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have w : a ≫ f = b ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  refine isUniversalOver_of_underlying_square (C := sectionsCategory hq _)
    (D := sectionsCategory hq _) (C' := sectionsCategory hq _) (D' := sectionsCategory hq _)
    (isSymMonFunctor_sectionsPullback hq (Prestack.dgPointsMap f) (Prestack.dgPointsMap_algebra f))
    (isSymMonFunctor_sectionsPullback hq (Prestack.dgPointsMap g) (Prestack.dgPointsMap_algebra g))
    (isSymMonFunctor_sectionsPullback hq (Prestack.dgPointsMap a) (Prestack.dgPointsMap_algebra a))
    (isSymMonFunctor_sectionsPullback hq (Prestack.dgPointsMap b) (Prestack.dgPointsMap_algebra b))
    ?_ ?_ hd hθ hu hx hy hθ' ψ hψ
  · refine (sectionsPullback_comp _ _ _ _ _).trans
      (Eq.trans ?_ (sectionsPullback_comp _ _ _ _ _).symm)
    simp only [← Prestack.dgPointsMap_comp, w]
  have key : ∀ {F : sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra V) ⟶
        sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra X)}
      {G : sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra V) ⟶
        sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra U)}
      {A : sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra X) ⟶
        sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra T)}
      {B : sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra U) ⟶
        sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra T)}
      (_ : F = Prestack.pullback f) (_ : G = Prestack.pullback g) (_ : A = Prestack.pullback a)
      (_ : B = Prestack.pullback b)
      (hF : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) F)
      (hG : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) G)
      (hA : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) A)
      (hB : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) B)
      (M N) (η : M ⟶ (HoCat.functor (underlyingFunctor hF)).obj N),
      (HoCat.functor (underlyingFunctor hF)).IsUniversalArrowTo η →
      ∀ h : (HoCat.functor (underlyingFunctor hA)).obj
          ((HoCat.functor (underlyingFunctor hF)).obj N) =
        (HoCat.functor (underlyingFunctor hB)).obj
          ((HoCat.functor (underlyingFunctor hG)).obj N),
      (HoCat.functor (underlyingFunctor hB)).IsUniversalArrowTo
        ((HoCat.functor (underlyingFunctor hA)).map η ≫ eqToHom h) := by
    rintro _ _ _ _ rfl rfl rfl rfl _ _ _ _ M N η hη _
    exact LanglandsTheory.isKeptUniversal_of_isPullback_right hf hg h w hη
  exact key (LanglandsTheory.sectionsPullback_dgPointsMap f)
    (LanglandsTheory.sectionsPullback_dgPointsMap g) (LanglandsTheory.sectionsPullback_dgPointsMap a)
    (LanglandsTheory.sectionsPullback_dgPointsMap b) _ _ _ _

variable {K L K' L' : SSet.{u + 1}} {α : K ⟶ DGAlgebra k} {β : L ⟶ DGAlgebra k}
  {α' : K' ⟶ DGAlgebra k} {β' : L' ⟶ DGAlgebra k}
  {i : (Prestack.dgPoints X : SSet.{u + 1}) ≅ K} (hi : i.hom ≫ α = Prestack.dgPoints.algebra X)
  {j : (Prestack.dgPoints V : SSet.{u + 1}) ≅ L} (hj : j.hom ≫ β = Prestack.dgPoints.algebra V)
  {i' : (Prestack.dgPoints T : SSet.{u + 1}) ≅ K'}
  (hi' : i'.hom ≫ α' = Prestack.dgPoints.algebra T)
  {j' : (Prestack.dgPoints U : SSet.{u + 1}) ≅ L'}
  (hj' : j'.hom ≫ β' = Prestack.dgPoints.algebra U)
  {t : K ⟶ L} (ht : t ≫ β = α) (hft : i.hom ≫ t = Prestack.dgPointsMap f ≫ j.hom)
  {t' : K' ⟶ L'} (ht' : t' ≫ β' = α') (hbt : i'.hom ≫ t' = Prestack.dgPointsMap b ≫ j'.hom)
  {r : K' ⟶ K} (hr : r ≫ α = α') (har : i'.hom ≫ r = Prestack.dgPointsMap a ≫ i.hom)
  {s : L' ⟶ L} (hs : s ≫ β = β') (hgs : j'.hom ≫ s = Prestack.dgPointsMap g ≫ j.hom)

include hf hg h hd hi hj hi' hj' hft hbt har hgs in
/-- **Base change of universal arrows out of tuples of sheaves**, on spaces isomorphic to the dg
points of the square of prestacks. -/
theorem isUniversalOver_of_isPullback {x : SectionsHo (moduleFamilyProj k) α}
    {y : SectionsHo (moduleFamilyProj k) β}
    {θ : x ⟶ (sectionsFunctor (moduleFamilyProj k) t ht).obj y}
    (hθ : (sectionsIndex (moduleFamilyProj k) α).IsHomLift φ θ)
    (hu : IsUniversalOver (sectionsIndex (moduleFamilyProj k) α)
      (sectionsIndex (moduleFamilyProj k) β) (sectionsFunctor (moduleFamilyProj k) t ht) φ (𝟙 d) θ)
    {x' : SectionsHo (moduleFamilyProj k) α'} {y' : SectionsHo (moduleFamilyProj k) β'}
    (hx : x' = (sectionsFunctor (moduleFamilyProj k) r hr).obj x)
    (hy : y' = (sectionsFunctor (moduleFamilyProj k) s hs).obj y)
    {θ' : x' ⟶ (sectionsFunctor (moduleFamilyProj k) t' ht').obj y'}
    (hθ' : θ' ≍ (sectionsFunctor (moduleFamilyProj k) r hr).map θ)
    ⦃m : FinPtd.{u + 1}⦄ (ψ : d ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver (sectionsIndex (moduleFamilyProj k) α') (sectionsIndex (moduleFamilyProj k) β')
      (sectionsFunctor (moduleFamilyProj k) t' ht') φ ψ θ' := by
  have w : a ≫ f = b ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w)
  have := LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k) i hi
  have := LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k) j' hj'
  have hi₁ := LanglandsTheory.Hecke.iso_inv_base i' hi'
  have hj₁ := LanglandsTheory.Hecke.iso_inv_base j hj
  have : (sectionsFunctor (moduleFamilyProj k) i'.inv hi₁).IsEquivalence :=
    LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso _ i'.symm hi₁
  have : (sectionsFunctor (moduleFamilyProj k) j.inv hj₁).IsEquivalence :=
    LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso _ j.symm hj₁
  exact isUniversalOver_of_isomorphic_square (sectionsFunctor_index _ i.hom hi)
    (sectionsFunctor_index _ j.inv hj₁) (LanglandsTheory.Hecke.sectionsFunctor_hom_inv _ j hj)
    (LanglandsTheory.Hecke.sectionsFunctor_inv_hom _ j hj) (sectionsFunctor_index _ i'.inv hi₁)
    (LanglandsTheory.Hecke.sectionsFunctor_hom_inv _ i' hi') (sectionsFunctor_index _ j'.hom hj')
    (LanglandsTheory.Hecke.sectionsFunctor_hom_inv _ j' hj')
    (LanglandsTheory.Hecke.sectionsFunctor_inv_hom _ j' hj')
    (by simp only [sectionsFunctor_comp, hft]) (by simp only [sectionsFunctor_comp, hbt])
    (by simp only [sectionsFunctor_comp, har]) (by simp only [sectionsFunctor_comp, hgs])
    (by simp only [sectionsFunctor_comp, ← Prestack.dgPointsMap_comp, w])
    (fun hθ hu _ hθ' => isUniversalOver_dgPointsMap_of_isPullback hf hg h hd hθ hu rfl rfl hθ' ψ hψ)
    hθ hu hx hy hθ'

end SatakeTheory
