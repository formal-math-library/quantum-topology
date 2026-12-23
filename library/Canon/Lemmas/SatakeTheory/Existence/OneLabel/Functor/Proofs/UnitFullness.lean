import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitEndomorphisms
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.AdditiveModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CrystalScalars
import Canon.Lemmas.SatakeTheory.Existence.Representations.SimpleMaps

/-!
# Maps from the value at the trivial representation

The functor from representations to half-twisted sheaves over one step is fully faithful on the maps
from the trivial representation: the half-twisted sheaf of the unit has only scalar endomorphisms
and no maps to those of the other simple representations.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.bijective_loopSheaf_map_unit`: sheaves over one colour.
* `SatakeTheory.existsUnique_stepSheaf_map_unit`: maps over the identity of one step.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral SSet InfinityCat MonoidalCategory
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  additiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hY : ∀ s, s = r)
  (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label]
  {ρ : MatrixRealisation k H} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}
  [∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Z.obj)]
  {E : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Z.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Z.obj).deRham : SSet.{u + 1})}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
  (hLE : L.crystal = levelCrystal ρ P E) (hE : ∀ Z, IsCrystalComparison Z (E Z))
  (hEc : ∀ Z K (c : k), (E Z).map (c • 𝟙 K) = sectionScalar ((E Z).obj K) c)
  (hE₀ : ∀ Z : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Z).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Z.obj)) ≅
      SSet.hoObj (Prestack.structureSheaf (schemePrestack Z.obj).deRham)))
  {A : Type u} [CommRing A] [HopfAlgebra k A] [TensorCat.IsSemisimple (FDComod.{u, u} k A)]
  (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P) [S.IsEquivalence] [S.Additive] [S.Linear k]
  (hS : LanglandsSatake.IsDeltaAtBasePoint ρ P (S.obj (𝟙_ _)))

include hLE hE hEc hE₀ hS

/-- **Maps from the half-twisted sheaf of the trivial representation.** -/
theorem bijective_loopSheaf_map_unit (W : FDComod.{u, u} k A) :
    Function.Bijective ((S ⋙ L.toCrystals (BasedFunctor.id
      (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙ loopSheaf hH 𝒜 F hL hY hr).map :
        (𝟙_ _ ⟶ W) → _) := by
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have (M N : FDComod.{u, u} k A) : Module.Finite k (M ⟶ N) :=
    TensorCat.IsLocallyFinite.finite_hom M N
  let C : ρ.SatakeCategory P ⥤ Crystals (loopPrestack k H (Fin 2)) :=
    L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k
  have : C.Additive := L.additive_toCrystals
    (fun n => hLE ▸ additive_levelCrystal ρ P (fun Z => (hE Z).isEquivalence) n) _ _ _ _
  have := additive_loopSheaf hH 𝒜 F hL hY hr
  have h₁ := isUnitCrystal_toCrystals hE₀ hH L hLE hS (I := Fin 2) 0 1
  have : (S ⋙ C ⋙ loopSheaf hH 𝒜 F hL hY hr).Additive := inferInstance
  refine bijective_map_of_simple (S ⋙ C ⋙ loopSheaf hH 𝒜 F hL hY hr) k (fun f => ?_)
    (h₁.not_isZero_loopSheaf hH 𝒜 F hL ρ hY hr) (fun g => ?_) (fun {V} _ h => ?_) W
  · exact (endomorphism_simple_eq_smul_id k f).imp fun c hc => hc.symm
  · obtain ⟨c, rfl⟩ := h₁.exists_eq_loopSheaf_map hH 𝒜 F hL ρ hY hr g
    refine ⟨c, congrArg (loopSheaf hH 𝒜 F hL hY hr).map (Eq.symm ?_)⟩
    refine (congrArg C.map ((S.map_smul c _).trans (congrArg (c • ·) (S.map_id _)))).trans ?_
    exact L.toCrystals_map_smul _ _ _ (fun n M => hLE ▸ levelCrystal_map_smul ρ P hEc n M c) _
  · have : Subsingleton (S.obj (𝟙_ _) ⟶ S.obj V) := ⟨fun f g => by
      obtain ⟨f, rfl⟩ := S.map_surjective f
      obtain ⟨g, rfl⟩ := S.map_surjective g
      exact congrArg S.map ((subsingleton_hom_of_simple h).elim _ _)⟩
    refine h₁.subsingleton_hom_loopSheaf hH 𝒜 F hL ρ hY hr fun w hw n hn => ?_
    rcases hn.eq_or_lt with rfl | hn
    · exact homologyVanishes_satakeCrystal_zero L hLE hE
        (ℓ := BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) (i := 0) (j := 1) hw hH
          hE₀ hS
    · exact homologyVanishes_satakeCrystal L hLE hE
        (ℓ := BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) (i := 0) (j := 1) hw _ hn

/-- **Maps from the value at the trivial representation** over the identity are those of
representations. -/
theorem existsUnique_stepSheaf_map_unit {W : FDComod.{u, u} k A}
    (g : (S ⋙ L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
      stepSheaf hH 𝒜 F hL).obj (𝟙_ _) ⟶ (S ⋙ L.toCrystals (BasedFunctor.id
        (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙ stepSheaf hH 𝒜 F hL).obj W)
    (hg : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) g) :
    ∃! f : 𝟙_ _ ⟶ W, (S ⋙ L.toCrystals (BasedFunctor.id
      (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙ stepSheaf hH 𝒜 F hL).map f = g := by
  have h := isFibreModel_fibreHo (p := sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (steps 1)
  have hb := bijective_loopSheaf_map_unit hH 𝒜 F hL (Y := steps 1) (r := (0 : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) rfl L hLE hE hEc hE₀ S hS W
  obtain ⟨g, rfl⟩ := h.exists_map_eq g hg
  obtain ⟨f, rfl⟩ := hb.2 g
  exact ⟨f, rfl, fun f' h' => hb.1 (h.map_injective h')⟩

end SatakeTheory
