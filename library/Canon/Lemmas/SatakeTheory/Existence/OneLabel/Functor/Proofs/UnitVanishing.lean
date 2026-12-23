import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.DeltaCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitChains
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitJoins

/-!
# Maps from joins of units of the functor of the Satake category

Let `F` be a monoidal functor of one label whose values are the half-twisted sheaves of objects of
the Satake category, and whose value at the unit is that of the delta module at the base point.
Joins of units of `F` have no maps to inverse shifts of sheaves with a bound at the trivial chains,
and none to such sheaves on a diagonal.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.hom_shift_eq_zero_of_isValueJoin_unit`: inverse shifts.
* `SatakeTheory.hom_eq_zero_of_isSupportedOnDiagonal`: sheaves on a diagonal.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral SSet InfinityCat MonoidalCategory Pretriangulated
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (colourCrystal)

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F₀ : AdjointForm k H} {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}
  [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
  {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1})}
  (hE₀ : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Z).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Z.obj)) ≅
      SSet.hoObj (Prestack.structureSheaf (schemePrestack Z.obj).deRham)))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {S : C ⥤ ρ.SatakeCategory P}
  (hS : LanglandsSatake.IsDeltaAtBasePoint ρ P (S.obj (𝟙_ _)))
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}
  (hF : F.toFunctor = S ⋙ L.toCrystals (BasedFunctor.id
    (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙ stepSheaf hH 𝒜 F₀ hL)

include hE₀ hLE hS hF

/-- **The value at the unit** is the unit on the chains with one step. -/
theorem exists_isChainUnit_value : ∃ (U : StableHomotopy (isStableCategory_fibreQCat
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) (steps 1)))
    (i : F.toFunctor.obj (𝟙_ C) ≅ (hasColourStrata_sheafTransport
      (localLabelledSpace hL hH) hq).realisation.incl (steps 1) |>.obj U),
    (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom ∧
    IsChainUnit hL hH ((colourCrystal hL hH (steps 1) (0 : Fin 1)).app _ U.as.as) := by
  have h := isUnitCrystal_toCrystals hE₀ hH L hLE hS (I := Fin 2) 0 1
  have e := congrArg (fun T => T.obj (𝟙_ C)) hF
  exact ⟨_, eqToIso e, IsHomLift.eqToHom_codomain_lift_id e rfl,
    h.isChainUnit_loopSheaf 𝒜 F₀ (fun s => Subsingleton.elim (α := Fin 1) s 0) rfl⟩

variable {m : ℕ} {W : FactorisationOperad.{u + 1}} {f : steps m ⟶ W}
  {J : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)}
  (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f (((hasColourStrata_sheafTransport
    (localLabelledSpace hL hH) hq).realisation.incl W).obj J))
  {s : Fin W.index.card} (hs : ∀ s', s' = s)
  {N : StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) W)} (hN : trivialCoaisle hL hH W N)

include hJ hs hN

/-- **Maps from joins of units to inverse shifts** of sheaves with a bound at the trivial chains are
zero. -/
theorem hom_shift_eq_zero_of_isValueJoin_unit (φ : J ⟶ N⟦(-1 : ℤ)⟧) : φ = 0 := by
  obtain ⟨U, i, hi, hU⟩ := exists_isChainUnit_value (hq := hq) hE₀ hLE hS hF
  exact OneLabelFunctor.hom_shift_eq_zero_of_isValueJoin i hi hU hJ hs hN φ

/-- **Maps from joins of units to sheaves on a diagonal** with a bound at the trivial chains are
zero. -/
theorem hom_eq_zero_of_isSupportedOnDiagonal {a b : (W.colour s).Label} (hab : a ≠ b)
    (hN' : IsSupportedOnDiagonal (fun {Y Z} => sheafTransport hq (Y := Y) (Z := Z)) a b N)
    (φ : J ⟶ N) : φ = 0 := by
  obtain ⟨U, i, hi, hU⟩ := exists_isChainUnit_value (hq := hq) hE₀ hLE hS hF
  exact OneLabelFunctor.hom_eq_zero_of_isValueJoin i hi hU hJ hs hN hab hN' φ

end SatakeTheory

end
