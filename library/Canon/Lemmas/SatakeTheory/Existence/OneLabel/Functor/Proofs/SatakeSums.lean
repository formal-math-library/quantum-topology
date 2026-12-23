import Canon.Lemmas.SatakeTheory.Existence.FiniteFiberSums
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveModules
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Finite sums in the half-twisted sheaves of Satake modules

Monoidal functors to the objects over one label keep finite sums when they are given by half-twisted
sheaves of crystals on loops, or of Satake modules.

## Main results

* `SatakeTheory.OneLabelFunctor.preservesFiniteCoproducts_of_crystals`
* `SatakeTheory.OneLabelFunctor.preservesFiniteCoproducts_of_satake`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Limits HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.OneLabelFunctor

attribute [local instance] additiveCrystals smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F₀ : AdjointForm k H} {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] {C : Type*} [Category* C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}

/-- **Functors given by half-twisted sheaves of crystals on loops** keep finite sums when the
crystals do. -/
theorem preservesFiniteCoproducts_of_crystals {T : C ⥤ Crystals (loopPrestack k H (Fin 2))}
    (hT : PreservesFiniteCoproducts T) (hF : F.toFunctor = T ⋙ stepSheaf hH 𝒜 F₀ hL) :
    PreservesFiniteCoproducts F.toFiber := by
  let p := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  let G := loopSheaf hH 𝒜 F₀ hL (Y := steps 1) (r := (0 : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) rfl
  have : G.Additive := additive_loopSheaf hH 𝒜 F₀ hL _ _
  have := quasicategory_of_innerFibration p
  let J : StableHomotopy (isStableCategory_fibreQCat _ _ (steps.{u + 1} 1)) ⥤
    (indexFunctor p).Fiber (steps 1) := fibreToFiber p (nerveEquiv.symm (steps 1))
  have : J.IsEquivalence := isEquivalence_fibreToFiber p (nerveEquiv.symm (steps 1))
  have : PreservesFiniteCoproducts (T ⋙ G ⋙ J) := ⟨fun n => inferInstance⟩
  refine preservesFiniteCoproducts_of_isFiberSum fun {Λ : Type} _ {V W} i hi => ?_
  change IsFiberSum _ _ fun l => F.toFunctor.map (i l)
  have e : T ⋙ G ⋙ fibreHo p (steps 1) = (T ⋙ G ⋙ J) ⋙ Functor.Fiber.fiberInclusion := rfl
  rw [hF.trans e]
  exact isFiberSum_of_preservesFiniteCoproducts (F := T ⋙ G ⋙ J) i hi.some

/-- **Functors through the Satake category** keep finite sums. -/
theorem preservesFiniteCoproducts_of_satake {ρ : MatrixRealisation k H} {Λ : Type u}
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {B : HopfAlgebra.BorelTorus k H Λ}
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Y, (E Y).IsEquivalence)
    {hP : ∀ N M, ρ.IsSatakeModule B N M → ρ.IsSatakeModule B (N + 1)
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    {L : LatticeCrystals ρ (P := ρ.IsSatakeModule B)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
    (hL' : L.crystal = levelCrystal ρ B E) {S : C ⥤ ρ.SatakeCategory B}
    (hS : PreservesFiniteCoproducts S)
    (hF : F.toFunctor = S ⋙ L.toCrystals (BasedFunctor.id (loopPrestack k H _).toBasedCategory)
      0 1 k ⋙ stepSheaf hH 𝒜 F₀ hL) : PreservesFiniteCoproducts F.toFiber := by
  let T : ρ.SatakeCategory B ⥤ Crystals (loopPrestack k H (Fin 2)) :=
    L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k
  have : T.Additive := L.additive_toCrystals (fun N => hL' ▸ additive_levelCrystal ρ B hE N) _ _ _ _
  exact preservesFiniteCoproducts_of_crystals (T := S ⋙ T) ⟨fun n => inferInstance⟩ hF

end SatakeTheory.OneLabelFunctor
