import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.StepRestriction
import Canon.Lemmas.SatakeTheory.Existence.Values.Rational.Proofs.SimpleValues

/-!
# The half-twisted sheaf of an intersection cohomology module

The half-twisted sheaf over one step of the system of the intersection cohomology modules of a
dominant cocharacter is the simple crystal of this weight at every rational point.

## Main results

* `SatakeTheory.isSimpleOfWeightAt_satake`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {M : (localHeckeSheaves k H X) _⦋0⦌} (hM) (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- **The half-twisted sheaf of an intersection cohomology module** is the simple crystal of its
weight at every rational point. -/
theorem isSimpleOfWeightAt_satake {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
    [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
    {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (CrystalPoint.schemePrestack Z.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Z, IsCrystalComparison Z (E Z))
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
    (hLE : L.crystal = levelCrystal ρ P E) {A : ρ.SatakeCategory P} {μ : Λ →+ ℤ}
    (hμ : P.IsDominant μ) (hA : ρ.IsIntersectionCohomologySystem P μ A)
    (h : (stepSheaf hH 𝒜 F hL).obj ((L.toCrystals (BasedFunctor.id
      (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj A) = HomotopyCategory.mk M) :
    IsSimpleOfWeightAt P M hM x μ := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have e : hoObj (fibreRestriction M hM x) = (hoPullback (grassmannianGerbeAt.inclusion x)).obj
      (hoObj (grassmannianRestriction M hM)) := rfl
  rw [grassmannianRestriction_stepSheaf hH 𝒜 F hL h hM] at e
  obtain ⟨hs, hc, hn⟩ := isSimplePerverse_of_iso_systemCrystal hH 𝒜 F hL P hμ hρ hLE hE hA (eqToIso
    (e.trans (Functor.congr_obj (crystalPullback_comp (grassmannianGerbeAt.inclusion x)
      (grassmannianRooted hL 0)) _).symm))
  have hT : halfTwisted k H X (HomotopyCategory.mk M) := h ▸ halfTwisted_stepSheaf hH 𝒜 F hL _
  exact ⟨hμ, hs, hc, hn, hT⟩

end SatakeTheory

end
