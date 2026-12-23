import Canon.Lemmas.MainEquivalence.Hecke.Proofs.InvertibleOnOrbits
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.MainEquivalence.HighestParts.DualParts
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.Rigidity
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.ChartFamilies
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.InvariantForms
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.Comparisons
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence

/-!
# Constructed Satake functors do not depend on the choices

The construction of a Satake functor from the Satake category takes a square root of the canonical
bundle of the curve.  It also takes charts of this root, an invariant form on the Lie algebra, a
realisation of the group by matrices and comparisons of D-modules with crystals.  The values at
irreducible representations depend only on the square root.

## Main results

* `SatakeTheory.exists_stepSheaf_iso`: half-twisted sheaves with isomorphic crystals.
* `SatakeTheory.MainEquivalence.ConstructedSatake.exists_iso_of_simple`: this statement.
-/

universe w u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet LanglandsTheory FactorisationOperad SatakeTheory.OneLabel
  SatakeTheory.LocalHecke SatakeTheory.HeckeSlices
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

section Sheaves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : HopfAlgebra.IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 𝒜' : HalfFormAtlas X}
  {F F' : AdjointForm k H} {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **Half-twisted sheaves over one step** are isomorphic if their crystals are. -/
theorem exists_stepSheaf_iso {N N' : Crystals (loopPrestack k H (Fin 2))}
    (e : (rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N ≅
      (rootedCrystals hH 𝒜' F' hasOneLabel_identity hL startEnd).obj N') :
    ∃ i : (stepSheaf hH 𝒜 F hL).obj N ≅ (stepSheaf hH 𝒜' F' hL).obj N',
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  let G := StableHomotopy.map (Prestack.isStableCategory_qcoh _)
    (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (steps 1))
    (ofColourCrystal hL (Y := steps 1) (r := (0 : Fin 1))
      fun s => Subsingleton.elim (α := Fin 1) s 0)
  exact ⟨(fibreHo _ (steps 1)).mapIso (G.mapIso e), (isFibreModel_fibreHo (steps 1)).isHomLift _⟩

end Sheaves

namespace MainEquivalence.ConstructedSatake

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : HopfAlgebra.IsReductive k H} (hA : HopfAlgebra.IsReductive k A)
  {F F' : AdjointForm k H} {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E E' : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] {V : FDComod.{u, u} k A} (hV : Simple V)

include hA hdual hV in
/-- **The crystal of an irreducible representation** at the pair of `1` and the loop of its highest
weight. -/
theorem pullbackClass_groundPairAt {𝒜 : HalfFormAtlas X}
    (T : ConstructedSatake hH 𝒜 F hL E P.toBorelTorus Pd.toBorelTorus η) (hE : AreComparisons E)
    {l : Module.Dual ℤ Λ} (hl : Pd.IsHighestWeight V l) :
    pullbackClass (deRhamMap (groundPairAt (P.loopPoint l.toAddMonoidHom) 0))
        (sheafClass ((satakeCrystal T.crystals).obj (T.system.obj V)).as.as) =
      sheafClass ((CoarseFunctor.unitObject (ClassicalPrestack.base k).deRham)⟦
        -(l.toAddMonoidHom P.twoRho)⟧ : StableHomotopy _).as.as := by
  obtain ⟨i⟩ := nonempty_groundPairAt_unitObject_iso hH hE.isCrystalComparison hE.isLocalization
    hE.nonempty_pullback hE.nonempty_unit T.isSelfDual T.crystal_eq
    (isDominant_of_isHighestWeight hH hA hdual hl)
    (T.isIntersectionCohomologySystem l V hV hl) (g := P.loopPoint l.toAddMonoidHom) (i := 0)
    (P.grassmannianPoint_mem_arcOrbit l.toAddMonoidHom)
  exact (pullbackClass_sheafClass _ _).trans (sheafClass_eq_iff.2 ⟨i⟩)

variable {θ : CanonicalSquareRoot X.hom} {ι ι' : Type} {C : ι → HalfFormChart θ}
  {hC : ∀ x, ∃ i, x ∈ (C i).domain} {C' : ι' → HalfFormChart θ}
  {hC' : ∀ x, ∃ i, x ∈ (C' i).domain}

include hA hdual hV in
/-- **The values of constructed Satake functors** at irreducible representations depend only on the
square root of the canonical bundle. -/
theorem exists_iso_of_simple [Algebra.FiniteType k A] (hη : IsClassifyingStack k A η)
    (T : ConstructedSatake hH (.ofCharts C hC) F hL E P.toBorelTorus Pd.toBorelTorus η)
    (T' : ConstructedSatake hH (.ofCharts C' hC') F' hL E' P.toBorelTorus Pd.toBorelTorus η)
    (hE : AreComparisons E) (hext : TakesExternalFunctors E) (hE' : AreComparisons E') :
    ∃ i : T.functor.toFunctor.obj V ≅ T'.functor.toFunctor.obj V,
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hA₀ : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := hA₀.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hQ := hasTuples_automorphicFamily hH hA₀
  obtain ⟨R, hRe, _, hRl, hR⟩ := exists_representationLabels X hη
  -- The values differ by an invertible crystal on the curve.
  obtain ⟨l, -, hl⟩ := T.hasLineFactors hA hRe hRl hR hE.nonempty_unit hE.isCrystalComparison
    hE.isLocalization hE.nonempty_pullback hext hη T'.isSatakeMap hA₀ hQ
  obtain ⟨v, hv, -⟩ := hR V
  obtain ⟨i, hi⟩ := T.exists_iso_stepSheaf hA hRe hRl hR V
  obtain ⟨i', hi'⟩ := T'.exists_iso_stepSheaf hA hRe hRl hR V
  let G := imageFunctor hA₀ hQ R T.isSatakeMap.1
  let G' := imageFunctor hA₀ hQ R T'.isSatakeMap.1
  obtain ⟨j⟩ := OpenWindow.nonempty_stepCrystals_iso ⟨_, G.obj_eq V⟩ i hi
  obtain ⟨j'⟩ := OpenWindow.nonempty_stepCrystals_iso ⟨_, G'.obj_eq V⟩ i' hi'
  have hy : (twistedIndex k H X).obj (HomotopyCategory.mk (T'.map.app _ v)) = steps 1 :=
    (congrArg (mapHo T'.map ⋙ twistedIndex k H X).obj hv).symm.trans (G'.obj_eq V)
  have hv' : (⟨_, G'.obj_eq V⟩ : (twistedIndex k H X).Fiber (steps 1)) =
      ⟨HomotopyCategory.mk (T'.map.app _ v), hy⟩ := Subtype.ext (congrArg (mapHo T'.map).obj hv)
  have hl' := (stepClass_eq_mul_iff hL (y := ⟨_, hy⟩) (z := ⟨_, G.obj_eq V⟩)).1 (hl V hV v hv hy)
  rw [← hv'] at hl'
  -- The half-twisted crystals do not depend on the charts and the form.
  obtain ⟨a⟩ := nonempty_rootedCrystals_ofCharts_iso (hE := hC') (hE' := hC) (F := F') hH
    hasOneLabel_identity hL startEnd
  obtain ⟨b⟩ := nonempty_rootedCrystals_form_iso hH (.ofCharts C hC) F' F hasOneLabel_identity hL
    startEnd
  let c := (a ≪≫ b).app ((satakeCrystal T'.crystals).obj (T'.system.obj V))
  have h := (sheafClass_eq_iff.2 ⟨(j' ≪≫ c).symm⟩).trans
    (hl'.trans (congrArg (_ * ·) (sheafClass_eq_iff.2 ⟨j⟩)))
  -- So the crystal on the curve is trivial.
  obtain ⟨μ, hμ⟩ := _root_.MainEquivalence.exists_isHighestWeight hA Pd.toBorelTorus V
  have hμ' := pullbackClass_groundPairAt hA hdual hV T hE hμ
  have h₁ := eq_one_of_rootedCrystals (P.loopPoint μ.toAddMonoidHom)
    ((l V).isUnit.map (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X)).subtype)
    (hμ' ▸ isUnit_toSkeleton_of_iso_shift ⟨Iso.refl _⟩)
    ((pullbackClass_groundPairAt hA hdual hV T' hE' hμ).trans hμ'.symm) h
  obtain ⟨e⟩ := sheafClass_eq_iff.1 (h.trans
    ((congrArg (fun l => pullbackClass _ l * _) h₁).trans
      ((congrArg (· * _) (map_one _)).trans (one_mul _))))
  rw [T.toFunctor_eq, T'.toFunctor_eq]
  exact exists_stepSheaf_iso (e.symm ≪≫ c.symm)

end MainEquivalence.ConstructedSatake

end SatakeTheory

end
