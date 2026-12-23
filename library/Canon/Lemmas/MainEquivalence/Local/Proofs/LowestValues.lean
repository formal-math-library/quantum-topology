import Canon.Lemmas.MainEquivalence.Local.Proofs.StrictProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeJoins

/-!
# Values at the trivial chains in the lowest degree

Let the values of a functor of one label be half-twisted sheaves of objects of the Satake category.
At the trivial chains, the value at an object without maps from the unit has nothing in the lowest
degree.

## Main results

* `SatakeTheory.OneLabelFunctor.triviallyCoconnective_shift_of_subsingleton`
-/

noncomputable section

universe u v₁ u₁ w

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsStatement
  DerivedGeometry InfinityCat LanglandsTheory LanglandsTheory.Hecke SSet LanglandsSpectral
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (dgPoint schemePrestack smooth_of_fullSubcategory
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
  (hE₀ : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Z).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Z.obj)) ≅
      SSet.hoObj (Prestack.structureSheaf (schemePrestack Z.obj).deRham)))
  (hE : ∀ Z, IsCrystalComparison Z (E Z)) {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {S : C ⥤ ρ.SatakeCategory P}
  (hS : LanglandsSatake.IsDeltaAtBasePoint ρ P (S.obj (𝟙_ _)))
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  (hF : F.toFunctor = S ⋙ L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory)
    0 1 k ⋙ stepSheaf hH 𝒜 F₀ hL)
  (hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))

include hE₀ hE hLE hF hS

/-- **Values at objects without maps from the unit** have nothing in the lowest degree at the
trivial chains. -/
theorem triviallyCoconnective_shift_of_subsingleton {V : C}
    (hV : Subsingleton (S.obj (𝟙_ C) ⟶ S.obj V))
    {A : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) (steps 1))}
    (i : F.toFunctor.obj V ≅ ((hasColourStrata_sheafTransport
      (localLabelledSpace hL hH) hq).realisation.incl _).obj A)
    (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
    triviallyCoconnective hL hH (steps 1) (0 : Fin 1) (A⟦(1 : ℤ)⟧) := by
  let M := (hasColourStrata_sheafTransport (localLabelledSpace hL hH) hq).realisation
  let ℓ := BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory
  let T := trivialCrystalHo hL hH (steps 1) (0 : Fin 1)
  have hs (s : Fin 1) : s = 0 := Subsingleton.elim s 0
  let B := (loopSheaf hH 𝒜 F₀ hL (Y := steps 1) (r := (0 : Fin 1)) hs rfl).obj
    ((L.toCrystals ℓ 0 1 k).obj (S.obj V))
  obtain ⟨e⟩ : Nonempty (B ≅ A) := by
    have key {x} (hx : (M.incl (steps 1)).obj B = x) (i : x ≅ (M.incl _).obj A)
        (hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) :
        Nonempty (B ≅ A) := by
      subst hx
      have := M.isHomLift (𝟙 B)
      exact ⟨(M.exists_iso_of_isStronglyCocartesian (f := 𝟙 (steps 1)) (A := B)
        ((M.incl (steps 1)).map (𝟙 B)) (.of_isIso _ _ _) i.hom (.of_isIso _ _ _)).choose⟩
    exact key (by rw [hF]; rfl) i hi
  refine MainEquivalence.triviallyCoconnective_shift_iff.2 fun w hw n hn => ?_
  let _ : Field w.alg := hw.toField
  exact (forall_homologyVanishes_iff_of_hoObj_iso (T.mapIso e) (dgPoint w) n).1
    (homologyVanishes_trivialCrystalHo_loopSheaf hH 𝒜 F₀ hL (Y := steps 1) (r := (0 : Fin 1)) hs rfl
      ρ (N := (L.toCrystals ℓ 0 1 k).obj (S.obj V)) (m := -1) (fun w hw n hn => by
        rcases (by lia : n = 0 ∨ 0 < n) with rfl | hn
        · exact homologyVanishes_satakeCrystal_zero L hLE hE (ℓ := ℓ) (i := 0) (j := 1) hw hH hE₀ hS
        · exact homologyVanishes_satakeCrystal L hLE hE (ℓ := ℓ) (i := 0) (j := 1) hw _ hn)
      (z := w) (n := n) hn)

end SatakeTheory.OneLabelFunctor
