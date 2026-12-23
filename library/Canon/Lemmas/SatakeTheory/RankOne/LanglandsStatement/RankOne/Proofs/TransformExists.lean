import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Unique
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ModuleColimitCones
import Canon.LanglandsStatement.RankOne.Transform.Laws
import Canon.Lemmas.InfinityCat.LeftModuleColimit
import Canon.Lemmas.InfinityCat.LinearAdjoint.Underlying
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonAction
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration
import Canon.Lemmas.InfinityCat.Proofs.EquivalenceOnFreeObjects
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AffineSheaves.DualisablePoint
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.QCohDescentPresentable
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfDualisables
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductPresentable

/-!
# Existence of the transform with a given kernel on a product

Over a field of characteristic zero the sheaves on the point are compactly generated, the compact
ones being dualisable.  So when pushforward of sheaves along the second projection of a product
`Y × D` preserves small colimits, and the sheaves on `D` and on `Y × D` are presentable, every
sheaf on `Y × D` is the kernel of an integral transform from `QCoh(Y)` to `QCoh(D)`, linear over
the sheaves on the point.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 4.1.

## Main results

* `DerivedGeometry.Prestack.isCompactlyGenerated_qcoh_point`.
* `DerivedGeometry.Prestack.exists_isIntegralTransform_prod`.
* `LanglandsStatement.exists_hasPoincareKernel_of_pushforward`.
* `LanglandsStatement.exists_hasPoincareKernel_of_isPerfectArtinStack`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  SatakeTheory.RankOne.InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **The sheaves on the point are compactly generated.** -/
theorem isCompactlyGenerated_qcoh_point :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh (Prestack.point k) : SSet.{u + 1}) := by
  obtain ⟨-, -, e, he, -⟩ := exists_isEquivalence_vect
    (isCoCartesianFibration_moduleFamilyProj k) (Prestack.point k) trivialFibrations_point
  have hQ := quasicategory_moduleCategory (groundSemifree k)
  let G : Set ((moduleCategory (groundSemifree k)) _⦋0⦌) := Set.range fun n : ℤ =>
    moduleObject (groundSemifree k) ((SemifreeModule.unit (groundSemifree k).1.obj).shift n)
  have hsmall : Small.{u} G := inferInstanceAs (Small.{u} (Set.range _))
  have hg := isCompactlyGenerated_of_detecting
    (moduleCategory_exists_isColimitCocone (groundSemifree k))
    (exists_small_homSpace_moduleCategory (groundSemifree k)) G
    (fun g ⟨n, hn⟩ => hn ▸ isCardinalCompact_shift_unit (groundSemifree k) n)
    (detectsInvertible_unitShifts (groundSemifree k))
  have := he.1
  have := he.2.1
  exact ⟨he.1, (he.isPresentableRelativeTo_iff _).2 hg.2⟩

/-- Presentable sheaves are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_qcoh_of_isPresentable [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
    {hZ₀ : Quasicategory (QCoh Z : SSet.{u + 1})}
    (hZ : InfinityCat.IsPresentable.{u} (QCoh Z : SSet.{u + 1})) :
    (qcohMonoidal hq Z).IsPresentablySymmetricMonoidal.{u} := by
  have : Quasicategory (underlying (qcohMonoidal hq Z).proj : SSet.{u + 1}) := hZ₀
  obtain ⟨-, hcol, hdet⟩ := qcoh_stable_cocomplete hq.1 exists_isPresentable_moduleCategory
    (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange Z
  exact (qcohMonoidal hq Z).isPresentablySymmetricMonoidal_of_compatible hZ fun K hK =>
    isCompatibleWithColimitsOfShape_qcohProj hq Z K
      (fun R => isCompatibleWithColimitsOfShape_modProj R K hK)
      (fun R => isSymmetricMonoidal_modProj R) (hasColimitsOfShape_of_isCocomplete hcol hK)
      fun d x hx => hdet K hK d x hx

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {Y D : Prestack k}

/-- **The integral transform on a product.**  When pushforward along the second projection
preserves small colimits and the sheaves on the target and on the product are presentable, the
integral transform from `QCoh(Y)` to `QCoh(D)` over the sheaves on the point exists. -/
theorem exists_isIntegralTransform_prod
    {hD₀ : Quasicategory (QCoh D : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u} (QCoh D : SSet.{u + 1}))
    {hE₀ : Quasicategory (QCoh (Prestack.prod Y D) : SSet.{u + 1})}
    (hE : InfinityCat.IsPresentable.{u} (QCoh (Prestack.prod Y D) : SSet.{u + 1}))
    {G : underlyingQCat (qcohMonoidal hq (Prestack.prod Y D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq D) (D := qcohMonoidal hq (Prestack.prod Y D))
        (isSymMonFunctor_pullback hq (prod.snd Y D))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) :
    ∃ Φ, IsIntegralTransform.{u} (associativeMonoidal (pointMonoidal k))
        (associativeMonoidal (qcohProj Y))
      (monoidalPullback (toPoint Y)) (monoidalPullback (toPoint D))
      (monoidalPullback (prod.fst Y D)) (monoidalPullback (prod.snd Y D))
      (monoidalPullback_proj (prod.snd Y D)) Φ := by
  have := isSymmetricMonoidal_qcohProj hq Y
  have := isSymmetricMonoidal_qcohProj hq D
  have := isSymmetricMonoidal_qcohProj hq (Prestack.prod Y D)
  have hpb : ∀ {U V : Prestack k} (h : U ⟶ V),
      SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap (monoidalPullback h)
        (monoidalPullback_proj h)
        (NDelta.corolla.{u + 1} 1)) := fun h =>
    preservesSmallColimits_fibreMap_monoidalPullback hq h
      (preservesSmallColimits_underlyingPullback_field h)
  have := quasicategory_nDelta_one.{u + 1}
  have := (isDeltaMonoidal_associativeMonoidal (qcohProj D)).isCoCartesianFibration.1
  have := (isDeltaMonoidal_associativeMonoidal
    (qcohProj (Prestack.prod Y D))).isCoCartesianFibration.1
  have hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcohProj D)) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have hT₀ : Quasicategory
      (deltaUnderlying 1 (associativeMonoidal (qcohProj (Prestack.prod Y D))) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying (qcohProj D)
  have := isIso_associativeUnderlying (qcohProj (Prestack.prod Y D))
  let ΦC : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ underlyingQCat (qcohMonoidal hq D) :=
    ObjectProperty.homMk (associativeUnderlying (qcohProj D))
  let ΦT : (⟨_, hT₀⟩ : SSet.QCat.{u + 1}) ⟶ underlyingQCat (qcohMonoidal hq (Prestack.prod Y D)) :=
    ObjectProperty.homMk (associativeUnderlying (qcohProj (Prestack.prod Y D)))
  have hΦC : InfinityCat.IsEquivalence ΦC.hom :=
    isEquivalence_of_isIso (associativeUnderlying (qcohProj D))
  have hΦT : InfinityCat.IsEquivalence ΦT.hom :=
    isEquivalence_of_isIso (associativeUnderlying (qcohProj (Prestack.prod Y D)))
  obtain ⟨G', ⟨adj'⟩, hG'⟩ := exists_rightAdjoint_square (ObjectProperty.homMk
      (InfinityCat.fibreMap (monoidalPullback (prod.snd Y D)) (monoidalPullback_proj (prod.snd Y D))
        (NDelta.corolla 1)) : (⟨_, hC₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hT₀⟩) adj hΦC hΦT
    (fibreMap_monoidalPullback_associativeUnderlying (prod.snd Y D) ▸
      areNaturallyEquivalent_refl _)
  have hG'c : SSet.PreservesSmallColimits.{u} G'.hom :=
    preservesSmallColimits_of_comp_isEquivalence hΦC
      (preservesSmallColimits_of_areNaturallyEquivalent
        (fun K hK => hD.hasColimitsOfShape hK)
        (fun K hK _ _ hc => (hΦT.preservesSmallColimits K hK _ _ hc).comp
          fun _ hc' => hG K hK _ _ hc') hG'.symm)
  exact exists_isIntegralTransform_of_dualisables (A := qcohMonoidal hq (Prestack.point k))
    (C := qcohMonoidal hq D) (E := qcohMonoidal hq (Prestack.prod Y D))
    isCompactlyGenerated_qcoh_point (fun x hx => isDualisable_qcoh_point hx)
    (isPresentablySymmetricMonoidal_qcoh_of_isPresentable hq hD)
    (isPresentablySymmetricMonoidal_qcoh_of_isPresentable hq hE)
    (isDeltaMonoidal_associativeMonoidal (qcohProj Y)) (isMonoidalFunctor_monoidalPullback hq _)
    (isMonoidalFunctor_monoidalPullback hq _) (isMonoidalFunctor_monoidalPullback hq _)
    (isMonoidalFunctor_monoidalPullback hq _)
    (by rw [← monoidalPullback_comp, ← monoidalPullback_comp, comp_toPoint, comp_toPoint])
    (hpb _) (hpb _) adj' hG'c

end SatakeTheory.RankOne.DerivedGeometry.Prestack

namespace SatakeTheory.RankOne.LanglandsStatement

open _root_.LanglandsStatement
open ClassicalLanglands _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {Z : Prestack k}

/-- **The transform of a Poincaré bundle exists** when pushforward from `LS × Pic_dR` to `Pic_dR`
preserves small colimits and the sheaves on both are presentable. -/
theorem exists_hasPoincareKernel_of_pushforward [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
       (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌} (hP : HasPoincareLaws L a m P)
    {hD₀ : Quasicategory (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u}
      (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}))
    {hE₀ : Quasicategory (Prestack.QCoh
      (Prestack.prod (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1})}
    (hE : InfinityCat.IsPresentable.{u} (Prestack.QCoh
      (Prestack.prod (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham) :
      SSet.{u + 1}))
    {G : underlyingQCat (Prestack.qcohMonoidal hq
        (Prestack.prod (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham)) ⟶
      underlyingQCat (Prestack.qcohMonoidal hq (picardPrestack X).deRham)}
    (adj : InfinityCat.Adjunction
      (underlyingFunctor (C := Prestack.qcohMonoidal hq (picardPrestack X).deRham)
        (D := Prestack.qcohMonoidal hq
          (Prestack.prod (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham))
        (Prestack.isSymMonFunctor_pullback hq
          (Prestack.prod.snd (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham))) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) :
    ∃ F, HasPoincareKernel L a m F := by
  obtain ⟨Φ, hΦ⟩ := Prestack.exists_isIntegralTransform_prod hq hD hE adj hG
  have := isIso_associativeUnderlying
    (Prestack.qcohProj (Prestack.prod (LanglandsStatement.localSystems X Z)
      (picardPrestack X).deRham))
  let K := (inv (associativeUnderlying (Prestack.qcohProj
    (Prestack.prod (LanglandsStatement.localSystems X Z) (picardPrestack X).deRham)))).app _ P
  refine ⟨_, Φ, K, hΦ, ?_, rfl⟩
  rwa [← NatTrans.comp_app_apply, IsIso.inv_hom_id]

/-- **The transform of a Poincaré bundle exists** when the stack of local systems is a perfect
Artin stack and the sheaves on the de Rham Picard prestack are presentable. -/
theorem exists_hasPoincareKernel_of_isPerfectArtinStack [Quasicategory (DGAlgebra k)]
    (hLS : Prestack.IsPerfectArtinStack (LanglandsStatement.localSystems X Z))
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {P : (Prestack.QCoh (Prestack.prod (LanglandsStatement.localSystems X Z)
       (picardPrestack X).deRham) :
      SSet.{u + 1}) _⦋0⦌} (hP : HasPoincareLaws L a m P)
    {hD₀ : Quasicategory (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1})}
    (hD : InfinityCat.IsPresentable.{u}
      (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1})) :
    ∃ F, HasPoincareKernel L a m F := by
  obtain ⟨_, hE⟩ := Prestack.exists_isPresentable_qcoh_prod hLS hD
  obtain ⟨G, adj, hG⟩ := Prestack.exists_cocontinuous_pushforward_prodSnd
    (isCoCartesianFamily_moduleFamilyProj k) hLS (picardPrestack X).deRham
  exact exists_hasPoincareKernel_of_pushforward (isCoCartesianFamily_moduleFamilyProj k) hP hD hE
    adj hG

end SatakeTheory.RankOne.LanglandsStatement

end
