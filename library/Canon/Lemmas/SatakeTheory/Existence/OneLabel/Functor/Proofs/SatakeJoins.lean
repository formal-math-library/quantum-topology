import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TrivialValues

/-!
# Joins of half-twisted sheaves of Satake modules over separate labels

Let the values of a functor of one label be half-twisted sheaves of objects of the Satake category.
Then joins of its values over separate labels have the bound at the trivial chains.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.OneLabelFunctor.valueJoins_le_trivialCoaisle`
-/

noncomputable section

universe u v₁ u₁ w

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat
  LanglandsTheory LanglandsTheory.Hecke SSet LanglandsSpectral
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.OneLabel

namespace SatakeTheory.OneLabelFunctor

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F₀ : AdjointForm k H} {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
  {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Z, IsCrystalComparison Z (E Z)) {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {S : C ⥤ ρ.SatakeCategory P}
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  (hF : F.toFunctor = S ⋙ L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory)
    0 1 k ⋙ stepSheaf hH 𝒜 F₀ hL)
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

include hE hLE hF

/-- **Joins of half-twisted sheaves of Satake modules over separate labels** have the bound at the
trivial chains. -/
theorem valueJoins_le_trivialCoaisle {Z : FactorisationOperad.{u + 1}} (hZ : IsSeparate Z) :
    F.valueJoins (hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).realisation Z ≤
      trivialCoaisle hL hH Z := by
  refine valueJoins_le_trivialCoaisle_of_values hq (fun V => ?_) (fun V => ?_) hZ
  · rw [hF]
    exact halfTwisted_stepSheaf hH 𝒜 F₀ hL _
  · refine ⟨(loopSheaf hH 𝒜 F₀ hL (Y := steps 1) (r := (0 : Fin 1))
      (fun s => Subsingleton.elim (α := Fin 1) s 0) rfl).obj ((L.toCrystals (BasedFunctor.id
        (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj (S.obj V)), ?_, fun w hw n hn => ?_⟩
    · rw [hF]
      rfl
    · let _ : Field w.alg := hw.toField
      exact homologyVanishes_trivialCrystalHo_satake hH 𝒜 F₀ hL _ _ L hLE hE _ hn

end SatakeTheory.OneLabelFunctor
