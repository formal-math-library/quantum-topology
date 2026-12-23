import Canon.ClassicalLanglands.Representation.HighestWeight.Proofs
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedMaps
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedOrders
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KernelClasses
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelValues
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LineTransformations
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.PairMaps
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.StepClasses
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.WindowSheaves
import Canon.Lemmas.MainEquivalence.Groups.HighestRoots
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.Isogeny.FieldLabels
import Canon.Lemmas.MainEquivalence.MovingSteps.Proofs.MovingJoins

/-!
# The class of the relative determinants does not commute with representations

The relative determinants of steps at one label are a line on the chains of one step.  A class of
degree two on `B𝔾_m` gives a class of this line, and multiplication with it is a natural map of the
half-twisted sheaves in the image of a Satake functor.  It does not commute with a representation on
which a commutator of the Lie algebra acts: the steps of the highest weight at a fixed and a moving
point are joined in both orders, and the class of the fixed step is zero in one order only.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.MainEquivalence.not_isCommutator`: maps given by the class of a line.
* `SatakeTheory.MainEquivalence.exists_not_isCommutator`: irreducible representations.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.LocalHecke
  HopfAlgebra Simplicial FactorisationOperad LanglandsTheory.Hecke
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open _root_.MainEquivalence (VanishesAt)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours RK1.preadditive_hoSheaves
  RK1.hasShift_hoSheaves

section Joins

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))} {hH : IsReductive k H}
  [InnerFibration (automorphicFamily.proj k H X)]

/-- A join is carried by the chains that carry it before multiplication with the class of a line at
the first colour. -/
theorem CarriesJoin.of_map {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    {c : unitSheaf (linePrestack k).deRham ⟶
      (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj L}
    {x x' : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0)} {o : Equiv.Perm (Fin 2)}
    {u : x ⟶ x'} (h₀ : Nonempty (Arrow.mk ((joinMember hL hH o 0).map u) ≅
      Arrow.mk (((firstLine hL hH o).lineOperator c).app ((joinMember hL hH o 0).obj x))))
    (h₁ : IsIso ((joinMember hL hH o 1).map u)) {w : (localFibre hL (labelledJoin.{u + 1} o)).obj}
    (h : CarriesJoin hL hH o x w) : CarriesJoin hL hH o x' w := by
  refine fun e hz => h e (Fin.forall_fin_two.2 ⟨fun ha => hz 0 ?_, fun ha => hz 1 ?_⟩)
  · obtain ⟨i⟩ := h₀
    let A : sheafColours _ :=
      (constantColour (localFibre hL (labelledJoin o)).deRham).obj ((toColours (point k)).obj L)
    let j : (joinMember hL hH o 0).obj x' ≅ (joinMember hL hH o 0).obj x ⊗ A :=
      Arrow.rightFunc.mapIso i
    rw [congr_toSkeleton_of_iso j]
    exact ((Skeleton.toSkeleton_tensorObj _ _).trans (Fin.prod_univ_two ![_, toSkeleton A]).symm) ▸
      VanishesAt.prod (i := 0) ha
  · exact congr_toSkeleton_of_iso (asIso ((joinMember hL hH o 1).map u)) ▸ ha

end Joins

section Steps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  [InnerFibration (automorphicFamily.proj k H X)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  (hl : ∃ χ, FDComod.weightSpace T.torus (adjointComodule k H) χ ≠ ⊥ ∧ l χ ≠ 0)
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} 1))]

attribute [local instance] DivisionRing.toRatAlgebra

include hS hl in
/-- **Multiplication with the class of the relative determinants** does not commute with sheaves
that vanish at large poles and are invertible at the joins of two steps of a position that is not
zero at a root. -/
theorem not_isCommutator {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧) {c : unitSheaf (linePrestack k).deRham ⟶
      (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj L} (hc : c ≠ 0)
    {A A' V : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    (hA : HasSmallPolesOn hL hH T l ((colourImage (spreadReading X BG) hΦ 0).obj A))
    (hA' : HasUnitsOn hL hH T l ((colourImage (spreadReading X BG) hΦ 0).obj A))
    (hV : HasSmallPolesOn hL hH T l ((colourImage (spreadReading X BG) hΦ 0).obj V))
    (hV' : HasUnitsOn hL hH T l ((colourImage (spreadReading X BG) hΦ 0).obj V))
    {κ : (colourImage (spreadReading X BG) hΦ 0).obj A ⟶
      (colourImage (spreadReading X BG) hΦ 0).obj A'}
    (hκ : Nonempty (Arrow.mk ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).map κ) ≅
      Arrow.mk (((stepLine hL hH).lineOperator c).app ((colourCrystals hL hH (wholeObj.{u} 0)
        (0 : Fin 1)).obj ((colourImage (spreadReading X BG) hΦ 0).obj A)))))
    (h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1) :
    ¬ IsCommutator hΦ V h κ 0 := by
  intro hcomm
  have := additive_colourImage (n := 1) hH hS hΦ
  have hQ := hasTuples_automorphicFamily (X := X) hH (isCoCartesianFibration_automorphicFamily X hH)
  obtain ⟨x, x', z, z', θ, θ', u, v, m₀, m₀', m₁, m₁', hθ, hθ', e, hm₀, hm₀', hm₁, hm₁', e₀, e₁⟩ :=
    hcomm.exists_joinedMaps hQ (Functor.map_zero _ _ _)
  obtain ⟨Z, F, α, hc₀, hc₁, hZ⟩ := exists_movingJoins hL hH T l hl i hc
  have h₀ := fun o => nonempty_joinMember_iso hH c o hm₀ hm₀' e₀ hκ
  have h₁ := fun o => isIso_joinMember_map (hL := hL) hH o hm₁ hm₁' e₁
  refine false_of_joinedMaps hH hθ hθ' e h₀ h₁ α hc₀ hc₁ (fun z => ?_) ?_
  · obtain ⟨K, R, _, _, p, τ, hτ, y, m, hy⟩ := hZ z
    refine ⟨y, m, fun o => ?_⟩
    obtain ⟨i⟩ := hy o
    have hx : CarriesJoin hL hH o x ((F o).obj y) :=
      carriesJoin_of_iso hL hH hm₀ hm₁ hA hV hτ i
    let j' : ((F o).obj y).1.chain.algebra ≅ R :=
      (Functor.Fiber.fiberInclusion ⋙ ChainPoint.toAlgebra).mapIso i
    let j := CommAlgCat.algEquivOfIso j'
    exact ⟨.equiv (inferInstanceAs (Algebra.FiniteType k R)) j.symm,
      isReduced_of_injective j.toRingHom j.injective, hx, hx.of_map (h₀ o) (h₁ o)⟩
  · rw [Tori.toSkeleton_colourPullback, Skeleton.toSkeleton_tensorObj, map_mul,
      ← Tori.toSkeleton_colourPullback, ← Tori.toSkeleton_colourPullback]
    refine (hA' hm₀ _ fun z => ?_).mul (hV' hm₁ _ fun z => ?_)
    all_goals
      obtain ⟨K, R, h, h', p, τ, hτ, y, m, hy⟩ := hZ z
      exact ⟨K, R, h, h', p, τ, hτ, y, m, hy _⟩

end Steps

section Satake

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [InnerFibration (automorphicFamily.proj k H X)]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : IsReductive k H) (hGd : IsReductive k Hd) (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
  (hV : ∀ U, IsRepresentationClass η (degreeZero U) (toSkeleton (V.obj U)))

include hGd hdual hη hS hV

/-- The half-twisted sheaf of an irreducible representation vanishes at large poles and is
invertible at the joins of two steps of its highest weight. -/
theorem hasSmallPolesOn_and_hasUnitsOn_colourImage [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] {U : FDComod.{u, u} k Hd} [Simple U]
    {μ : Module.Dual ℤ Λ} (hμ : Pd.toBorelTorus.IsHighestWeight U μ) :
    HasSmallPolesOn hL hG P.toBorelTorus μ.toAddMonoidHom
        ((colourImage (spreadReading X BG) hΦ 0).obj ((labelValues X V).obj U)) ∧
      HasUnitsOn hL hG P.toBorelTorus μ.toAddMonoidHom
        ((colourImage (spreadReading X BG) hΦ 0).obj ((labelValues X V).obj U)) := by
  have : Algebra.Smooth k H := hG.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨θ⟩ := _root_.MainEquivalence.nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hG
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨σ, hσ, J, hJ, hJS⟩ := exists_constantKernel hG 𝒜 F₀ hL hGd hE hloc hpull hEc hE₀ hext
    hdual hη
  obtain ⟨c, hc, h⟩ := exists_isUnit_toSkeleton_colourCrystals hL hG hS.1 hΦ
    (hJS S hS U inferInstance) (hV U) (Tori.toSkeleton_colourPullback _ _)
  have hκ := isDominant_of_isHighestWeight hG hGd hdual hμ
  exact ⟨hasSmallPolesOn_of_hasWeightWindows hL hG 𝒜 F₀ hσ hE h hκ (hJ inferInstance hμ),
    hasUnitsOn_of_hasWeightWindows hL hG 𝒜 F₀ hσ hE h hκ (hJ inferInstance hμ) hc hloc hpull hE₀⟩

variable [Algebra.FiniteType k Hd]
  [Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} 1))]
  {ℓ : sheafColours (point k)}
  (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
    StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
  (h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1)

include hℓ in
/-- **The class of the relative determinants does not commute with representations**: it gives a
natural map of the sheaves in the image of a Satake functor, and this map does not commute with an
irreducible representation on which a commutator of the Lie algebra acts. -/
theorem exists_not_isCommutator :
    ∃ ρ : colourImage (spreadReading X BG) hΦ 0 ⟶
        tensorRight ((constantColour _).obj ℓ) ⋙ colourImage (spreadReading X BG) hΦ 0,
      (∀ A, IsStepClassMap hL hG hΦ (ρ.app A)) ∧
      ∀ (U : FDComod.{u, u} k Hd) [Simple U],
        (∃ ξ ξ' : PointDerivation k Hd, U.lieAction ⁅ξ, ξ'⁆ ≠ 0) →
          ¬ IsCommutator hΦ ((labelValues X V).obj U) h (ρ.app ((labelValues X V).obj U)) 0 := by
  let L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1}) := (unitSheaf (point k))⟦(2 : ℤ)⟧
  obtain ⟨c, hc, -⟩ := StackLine.exists_lineClass (Iso.refl L)
  obtain ⟨ρ, hρ⟩ := exists_lineTransformation hG hS.1 hΦ hℓ (Iso.refl L) c (stepLine hL hG)
  refine ⟨ρ, fun A => ⟨L, Iso.refl L, c, hρ A⟩, fun U hU hU' => ?_⟩
  obtain ⟨μ, hμ, -⟩ :=
    ((representationsOfReductiveGroups_proved k Hd _ hGd Pd.toBorelTorus).2.1 U hU).2.1
  have := hG.1
  have hl := MainEquivalence.exists_root_apply_ne_zero hGd hdual hμ hU'
  have hA := hasSmallPolesOn_and_hasUnitsOn_colourImage hL hG hGd hdual hη hS hΦ hV hμ
  exact not_isCommutator hL hG hl hS.1 hΦ (Iso.refl L) hc hA.1 hA.2 hA.1 hA.2 (hρ _) h

end Satake

end SatakeTheory.MainEquivalence

end
