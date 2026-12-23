import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitModification
import Canon.Lemmas.LanglandsTheory.UnitSection.Locus
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.DeltaCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TrivialRoots
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitRestriction
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.StepRestriction
import Canon.Lemmas.SatakeTheory.Existence.Values.Rational.Proofs.DeltaPoints

/-!
# The delta crystal at the unit

A sheaf on the local Hecke space of one point whose crystal on the Grassmannian vanishes off the
unit locus and is the structure sheaf along the unit section is the delta crystal at the unit over
every rational point.  This holds for the half-twisted sheaf of the delta module of the Satake
category.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.

## Main definitions and results

* `SatakeTheory.unitAt`: the unit of the affine Grassmannian at a rational point.
* `SatakeTheory.isDeltaAtUnit_of_unitSection`: delta crystals at the unit.
* `SatakeTheory.isDeltaAtUnit_satake`: the sheaf of the delta module.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.OneLabel

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ)

section Unit

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- **The unit of the affine Grassmannian at a rational point.** -/
def unitAt : (grassmannianGerbeAt (H := H) x).obj :=
  ⟨(UnitSection.unitSection hH (n := 0)).obj ⟨CommAlgCat.of k k, fun _ => x⟩, fun _ => by
    change x = testHom (CommAlgCat.ofHom (Algebra.ofId k k)) ≫ x
    rw [show CommAlgCat.ofHom (Algebra.ofId k k) = 𝟙 (CommAlgCat.of k k) from
      CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _), PuncturedDiscData.testHom_id]
    exact (Category.id_comp _).symm⟩

/-- It has position zero. -/
theorem unitAt_mem_orbitPoints : unitAt hH x ∈ pointsOver x (orbitPoints P x 0) :=
  (Grassmannian.mem_orbitPoints_zero_iff hH P ⟨Iso.refl _⟩).2
    (UnitSection.unitSection_mem_unitLocus hH ⟨CommAlgCat.of k k, fun _ => x⟩)

variable {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- **The delta crystal at the unit**: it is enough that the crystal on the Grassmannian vanishes
off the unit locus and is the structure sheaf along the unit section. -/
theorem isDeltaAtUnit_of_unitSection
    (h₁ : grassmannianRestriction M hM ∈
      Kashiwara.zeroCrystals _ (Kashiwara.avoiding _ (UnitLocus.unitLocus k H X 0)))
    (h₂ : Nonempty ((hoPullback (UnitSection.unitSection hH (n := 0))).obj
      (hoObj (grassmannianRestriction M hM)) ≅
        hoObj (Prestack.structureSheaf (pointsStack X (ULift.{u} (Fin 1))).deRham))) :
    IsDeltaAtUnit P M hM x := by
  have hb := unitAt_mem_orbitPoints hH P x
  refine ⟨unitAt hH x, hb, ⟨Iso.refl _⟩, isSupportedIn_pullback_of_cutOut
    (grassmannianGerbeAt.inclusion x) (UnitLocus.cutOut_unitLocus k H X 0) h₁ fun c hc hk => ?_,
    fun y hy ⟨i⟩ => ?_⟩
  · have hc' : c ∈ pointsOver x (orbitPoints P x 0) :=
      (Grassmannian.mem_orbitPoints_zero_iff hH P hk).2 hc
    exact Grassmannian.nonempty_iso_of_mem_orbitPoints_zero hH P hb hc'
  · exact valueIsLine_of_section (grassmannianGerbeAt.inclusion x) (UnitSection.unitSection hH) h₂
      rfl hy i.inv

end Unit

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {M : (localHeckeSheaves k H X) _⦋0⦌} (hM) (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- **The half-twisted sheaf of the unit** is the delta crystal at the unit. -/
theorem isDeltaAtUnit_of_isUnitCrystal {σ : MatrixRealisation k H}
    {N : Crystals (loopPrestack k H (Fin 2))} (hN : IsUnitCrystal σ 0 1 N)
    (h : (stepSheaf hH 𝒜 F hL).obj N = HomotopyCategory.mk M) : IsDeltaAtUnit P M hM x := by
  have e := eqToIso (grassmannianRestriction_stepSheaf hH 𝒜 F hL h hM)
  have : Subsingleton (RootSet (FactorisationOperation.identity (heckeColour.{u} 0))) :=
    ⟨UnitSection.rootSet_eq⟩
  have : Nonempty (RootSet (FactorisationOperation.identity (heckeColour.{u} 0))) :=
    ⟨inputRun (x := (0 : Fin 1)) ⟨rfl, rfl⟩⟩
  have h₁ := hN.zeroOver_rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd
  have h₂ := hN.nonempty_pullback_iso hH 𝒜 F hasOneLabel_identity hL startEnd
    (K := trivialFibre hL hH (FactorisationOperation.identity (heckeColour.{u} 0)))
    (fun _ _ _ => cutsExtend_trivialChain _ _ _ _) (trivialIdleRoots hH hL _)
  obtain ⟨α⟩ := LocalHecke.nonempty_unitSection_chains (X := X) (n := 0) hL hH
  refine isDeltaAtUnit_of_unitSection hH P x (mem_zeroCrystals_of_hoPullback_iso e
    (fun φ hφ => mem_agreeing_of_hom hL φ hφ) (fun A hA => ?_)
      (mem_zeroCrystals_iff.2 h₁)) (nonempty_structureSheaf_iso_of_square e α h₂)
  have hn := LoopFamilies.nodeAt_endNodes A.obj.operation_eq.symm rfl A.obj.isHecke
  have h := hA (startEnd 0, startEnd 1) rfl
  exact UnitLocus.isTrivialModification_of_cutsExtend (hn.1 ▸ hn.2 ▸ h)

/-- **The half-twisted sheaf of the delta module** is the delta crystal at the unit. -/
theorem isDeltaAtUnit_satake {ρ : MatrixRealisation k H}
    [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
    {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1})}
    (hE₀ : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Z).obj
      ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Z.obj)) ≅
        hoObj (Prestack.structureSheaf (schemePrestack Z.obj).deRham)))
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
    (hLE : L.crystal = levelCrystal ρ P E) {A : ρ.SatakeCategory P}
    (hA : LanglandsSatake.IsDeltaAtBasePoint ρ P A)
    (h : (stepSheaf hH 𝒜 F hL).obj ((L.toCrystals (BasedFunctor.id
      (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj A) = HomotopyCategory.mk M) :
    IsDeltaAtUnit P M hM x :=
  isDeltaAtUnit_of_isUnitCrystal hH P 𝒜 F hL hM x
    (isUnitCrystal_toCrystals hE₀ hH L hLE hA 0 1) h

end SatakeTheory

end
