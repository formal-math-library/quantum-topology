import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.Hecke.ColoursAlone
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.StableProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledCrystals
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Modules that are zero

The half-twisted crystals on bundles with a tuple of points are stable, so there is one to which
every crystal has exactly one map.  As a module with labels it has exactly one map from every Hecke
colour or representation with a module, over every map of operators.  So there are Hecke colours and
representations without a module.

## Main results

* `SatakeTheory.IsColouring.exists_zeroModules`
* `SatakeTheory.MainEquivalence.exists_zeroModules`
* `SatakeTheory.MainEquivalence.nonempty_coloursAlone`
* `SatakeTheory.MainEquivalence.nonempty_representationsAlone`
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

/-- **Modules with one map from every object** over every map of operators exist when all modules
with given labels have exactly one map to one of them. -/
theorem IsColouring.exists_zeroModules {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴]
    {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {c : 𝒴 ⥤ 𝒳}
    (hc : IsColouring P P' c)
    (h : ∀ s, ∃ o : P'.Fiber (PlainOperator.moduleObject s), Nonempty (IsTerminal o)) :
    ∃ o : ℕ → 𝒴, (∀ s, P'.obj (o s) = PlainOperator.moduleObject s) ∧
      ∀ {s : ℕ} {X : PlainOperator.{w}} (f : X ⟶ PlainOperator.moduleObject s) {W : 𝒴},
        P'.obj W = X → ∃! b : W ⟶ o s, P'.IsHomLift f b := by
  choose o ho using h
  refine ⟨fun s => (o s).1, fun s => (o s).2, fun {s Y} f W hW => ?_⟩
  obtain ⟨b, φ, hφ⟩ := hc.exists_lift f hW
  let b' : P'.Fiber (PlainOperator.moduleObject s) := ⟨b, IsHomLift.codomain_eq P' f φ⟩
  let g : b' ⟶ o s := (ho s).some.from _
  have hg := g.2
  refine ⟨φ ≫ g.1, ?_, fun g' hg' => ?_⟩
  · have h : P'.IsHomLift (f ≫ 𝟙 _) (φ ≫ g.1) := inferInstance
    rwa [Category.comp_id] at h
  · obtain ⟨a, ⟨ha, ha'⟩, -⟩ := Functor.IsCocartesian.universal_property (p := P') (f := f)
      (φ := φ) g'
    rw [← ha']
    exact congrArg (φ ≫ ·) (congrArg Subtype.val ((ho s).some.hom_ext (⟨a, ha⟩ : b' ⟶ o s) g))

namespace MainEquivalence

/-- A stable fibre has an object to which every other one has exactly one map. -/
theorem exists_isTerminal_fiber {D : Type w} [Category.{0} D] {A C : SSet.{w}}
    {p : A ⟶ nerve D} (hp : InnerFibration p) (hC : IsStableCategory C) {s : D}
    {e : C ⟶ fibre p (nerveEquiv.symm s)} (he : IsEquivalence e) :
    ∃ o : (indexFunctor p).Fiber s, Nonempty (IsTerminal o) := by
  have := quasicategory_of_innerFibration p
  have := quasicategory_fibre p (nerveEquiv.symm s)
  have he' : (mapHo e).IsEquivalence := isEquivalence_hoFunctor_map he
  have hF := isEquivalence_fibreToFiber p (nerveEquiv.symm s)
  let E := mapHo e ⋙ fibreToFiber p (nerveEquiv.symm s)
  have hE : E.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ he' hF
  exact ⟨_, ⟨IsTerminal.isTerminalObj E _ (isZero_zero (StableHomotopy hC)).isTerminal⟩⟩

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hG hL hA

/-- **Zero modules**: every object has exactly one map to them over every map of operators. -/
theorem exists_zeroModules :
    ∃ o : ℕ →
        ((truncation 2).obj (plainPart (globalAutomorphicFamily.proj χ hχ))).HomotopyCategory,
      (∀ s, (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ))).obj (o s) =
        PlainOperator.moduleObject s) ∧
      ∀ {s : ℕ} {X : PlainOperator.{u + 1}} (f : X ⟶ PlainOperator.moduleObject s)
        {W : ((truncation 2).obj (plainPart (globalAutomorphicFamily.proj χ hχ))).HomotopyCategory},
        (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ))).obj W = X →
          ∃! b : W ⟶ o s,
            (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ))).IsHomLift f b := by
  have hp : IsCoCartesianFibration (plainProj (globalAutomorphicFamily.proj χ hχ)) :=
    .of_isPullback (.of_hasPullback _ _) hA
  have := hA.1
  refine (isColouring_globalAutomorphicFamily hχ hG hL hA).exists_zeroModules fun s => ?_
  have hi := (plainFibreIso (globalAutomorphicFamily.proj χ hχ)
    (PlainOperator.moduleObject.{u + 1} s)).isIso_inv
  exact exists_isTerminal_fiber hp.1 (CoarseFunctor.isStableCategory_halfTwistedProd L
    (pointsStack X (ULift.{u} (Fin s)))) ((isEquivalence_crystalsToFibre hG s).comp
      (@isEquivalence_of_isIso _ _ _ hi (quasicategory_fibre _ _)))

/-- **Hecke colours alone.** -/
theorem nonempty_coloursAlone : Nonempty (ColoursAlone (indexFunctor (automorphicFamily.proj k H X))
    (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ)))
    (mapHo (pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ hχ))) :=
  have ⟨_, ho, hu⟩ := exists_zeroModules hχ hG hL hA
  (isColouring_globalAutomorphicFamily hχ hG hL hA).exists_coloursAlone ho hu

variable {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hS

/-- **Representations alone.** -/
theorem nonempty_representationsAlone :
    Nonempty (ColoursAlone (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))) := by
  have hp : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_satakeFamily hχ hS hG hL hA)
  have hc := isColouring_satakeFamily hχ hS hG hL hA
  obtain ⟨_, ho, hu⟩ := hc.exists_zeroModules fun s => exists_isTerminal_fiber hp.1
    (CoarseFunctor.isStableCategory_halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))))
    (CoarseFunctor.isEquivalence_labelledCrystals hS hG s)
  exact hc.exists_coloursAlone ho hu

end SatakeTheory.MainEquivalence

end
