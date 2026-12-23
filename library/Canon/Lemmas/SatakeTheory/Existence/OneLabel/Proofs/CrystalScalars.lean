import Canon.Lemmas.SatakeTheory.Existence.OneLabel.CentralMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.RestrictedScalars
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Crystals of multiples of Satake modules

The crystals of Satake modules on prestacks with loops take the multiples of a module by scalars to
the multiplications of its crystal.

## Main definitions and results

* `SatakeTheory.OneLabel.crystalScalar`: multiplication of all crystals by a scalar.
* `SatakeTheory.OneLabel.LatticeCrystals.toCrystals_map_smul`: crystals of stable systems.
* `SatakeTheory.OneLabel.levelCrystal_map_smul`: crystals of Satake modules.
-/

noncomputable section

universe u v w x v'

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory DerivedGeometry
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.OneLabel

/-- Multiplication of all crystals by a scalar. -/
def crystalScalar {k : Type u} [Field k] [CharZero k] (T : ClassicalPrestack k) (c : k) :
    CatCenter (Crystals T) where
  app M := sectionScalar M c
  naturality _ _ f := (sectionScalar_comp f c).symm

/-- Pullback of crystals keeps multiplication by scalars. -/
theorem crystalPullback_map_crystalScalar {k : Type u} [Field k] [CharZero k]
    {T T' : ClassicalPrestack k} (F : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) (c : k)
    (M : Crystals T) : (crystalPullback F).map ((crystalScalar T c).app M) =
      (crystalScalar T' c).app ((crystalPullback F).obj M) :=
  map_underlyingPullback_sectionScalar _ M c

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {C : ℕ → Type w} [∀ n, Category.{x} (C n)] [∀ n, Preadditive (C n)]
  [∀ n, Linear k (C n)] {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear k]
  {P : ∀ n, ObjectProperty (C n)} {hP : ∀ n M, P n M → P (n + 1) ((F n).obj M)}
  (L : LatticeCrystals ρ hP) {I : Type v} {T : ClassicalPrestack k}
  (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I)

/-- **Crystals of stable systems** keep multiplication by scalars when those on the levels do. -/
theorem LatticeCrystals.toCrystals_map_smul {c : k}
    (hL : ∀ n (M : (P n).FullSubcategory), (L.crystal n).map (c • 𝟙 M) = sectionScalar _ c)
    (A : (eventually k F P).FullSubcategory) :
    (L.toCrystals ℓ i j k).map (c • 𝟙 A) = sectionScalar _ c :=
  (L.levelFunctors ℓ i j).onSystems_map_smul (z := crystalScalar T c) (fun n M =>
    have := L.isClosedUnderIsomorphisms n
    (L.spread ℓ i j n).map_eq_app (isEquivalenceOnto_ofLevel ρ ℓ i j)
      (L.isEquivalenceOnto n le_rfl) (L.invariant_obj n) (zA := crystalScalar _ c)
      (zB := crystalScalar _ c) (zQ := crystalScalar _ c) (zW := crystalScalar _ c)
      (crystalPullback_map_crystalScalar _ c) (crystalPullback_map_crystalScalar _ c)
      (crystalPullback_map_crystalScalar _ c) (hL n M)) A

end

/-- Scalars under a composite functor. -/
theorem map_smul_of_eq_comp {R 𝒜 ℬ 𝒞 𝒟 : Type*} [Semiring R] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒜] [Linear R 𝒜] [Preadditive ℬ] [Linear R ℬ]
    [Preadditive 𝒞] [Linear R 𝒞] {K : 𝒜 ⥤ 𝒟} {F : 𝒜 ⥤ ℬ} {S : ℬ ⥤ 𝒞} [S.Additive] [S.Linear R]
    {G : 𝒞 ⥤ 𝒟} (h : K = F ⋙ S ⋙ G) {c : R} {z : ∀ N : 𝒟, N ⟶ N}
    (hG : ∀ N, G.map (c • 𝟙 N) = z (G.obj N)) {M : 𝒜} (hF : F.map (c • 𝟙 M) = c • 𝟙 (F.obj M)) :
    K.map (c • 𝟙 M) = z (K.obj M) := by
  subst h
  refine (congrArg (fun f => G.map (S.map f)) hF).trans ((congrArg G.map ?_).trans (hG _))
  rw [S.map_smul, S.map_id]

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **Crystals of Satake modules** keep multiplication by scalars. -/
theorem levelCrystal_map_smul {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : ∀ Y K (c : k), (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c) (N : ℕ)
    (M : (ρ.IsSatakeModule P N).FullSubcategory) (c : k) :
    (levelCrystal ρ P E N).map (c • 𝟙 M) = sectionScalar _ c :=
  map_smul_of_eq_comp (levelCrystal_eq ρ P E N) (z := fun K => sectionScalar K c)
    (fun K => hE (ambientSmooth ρ N) K c) rfl

end SatakeTheory.OneLabel
