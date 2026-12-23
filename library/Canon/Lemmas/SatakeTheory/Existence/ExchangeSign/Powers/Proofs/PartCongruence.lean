import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.Proofs.ExchangedValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PartValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PowerArrows

/-!
# Arrows with the same values at parts

Arrows of sheaves on the local Hecke space from an object over some steps are related if they take
given classes at the steps to the same classes at all parts of their operators.  Composition with
arrows keeps this relation, and pairs are related if their members are.

## Main results

* `SatakeTheory.isPairCongruence_hasValuesOf`
-/

noncomputable section

universe u v w u₁ v₁ u₂ v₂

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits Simplicial Opposite ClassicalLanglands
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement
  LanglandsStatement.FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.StepsPart (step toStep)
open SSet (Quasicategory)

namespace SatakeTheory

section Steps

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {Z B : 𝒳} {φ : Z ⟶ B}

/-- The operator between steps under an arrow is determined. -/
theorem exists_eq_of_isHomLift {l m m' : ℕ} {f : steps l ⟶ steps m} {f' : steps l ⟶ steps m'}
    (h : P.IsHomLift f φ) (h' : P.IsHomLift f' φ) :
    ∃ e : m = m', f ≫ eqToHom (congrArg steps e) = f' := by
  obtain rfl : m = m' := congrArg (fun S : FactorisationOperad.{w} => S.index.card)
    ((IsHomLift.codomain_eq P f φ).symm.trans (IsHomLift.codomain_eq P f' φ))
  refine ⟨rfl, (Category.comp_id f).trans ?_⟩
  rw [IsHomLift.fac P f φ, IsHomLift.fac P f' φ]

end Steps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝒦 : StepsPart.{u + 1} ⥤ RootedChainPoint.{u, u + 1} k H X}
  (h𝒦 : ∀ {x y : StepsPart.{u + 1}} (e : x ⟶ y), (RootedChainPoint.toBase k H X).IsHomLift
    (Prod.mkHom e.operation (𝟙 R)) (𝒦.map e))
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _)) {l : ℕ}
  {Z : SheafHo (localOperations k H X) (LocalHecke.localAlgebras k H X)}

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- An arrow with values at parts of an operator lies over the operator. -/
theorem PartValue.isHomLift {m : ℕ} {f : steps l ⟶ steps m} {b : Fin m}
    {ξ : Fin l → ClassTuple k} {y : ClassTuple k}
    {B : SheafHo (localOperations k H X) (LocalHecke.localAlgebras k H X)} {φ : Z ⟶ B}
    (h : PartValue h𝒦 hG f φ b ξ y) :
    (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift f φ := by
  obtain ⟨_, _, ⟨_, _, ⟨e, he, rfl⟩, -⟩, -⟩ := h
  exact isHomLift_homMk _ e f (congrArg Sigma.fst he)

/-- All values of an arrow at classes are values of another one. -/
def HasValuesOf (ξ : Fin l → ClassTuple k)
    {B : SheafHo (localOperations k H X) (LocalHecke.localAlgebras k H X)} (φ φ' : Z ⟶ B) : Prop :=
  ∀ {m : ℕ} {f : steps l ⟶ steps m} {b : Fin m} {y : ClassTuple k},
    PartValue h𝒦 hG f φ b ξ y → PartValue h𝒦 hG f φ' b ξ y

variable {hG} {A : Type v} [Semiring A] [Bialgebra k A]
  (F : OneLabelFunctor (FDComod k A) (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))))

/-- **Having the same values is kept by arrows and pairs.** -/
theorem isPairCongruence_hasValuesOf (hH : HopfAlgebra.IsReductive k H)
    (hα : G ≫ LocalHecke.localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
      ReducedTest.algebras (RootedChainPoint.toBase k H X))
    {ξ : Fin l → ClassTuple k} {N : ℤ} (hN : ∀ a q, ((ξ a).cls q).1 = N)
    (hξ : ∀ a : Fin l, IsClassAt hG Z (R := steps l) (partMark h𝒦 (step a)) (ξ a)) :
    Powers.IsPairCongruence F l fun φ φ' => HasValuesOf h𝒦 hG (Z := Z) ξ φ φ' := by
  have : Quasicategory (correspondenceFamily (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  let Q := indexFunctor (correspondenceFamily.proj (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k))
  refine ⟨fun φ _ _ _ _ h => h, fun h h' _ _ _ _ h₀ => h' (h h₀), ?_, ?_⟩
  · intro B E m n f g φ φ' ψ hφ hφ' hψ h m' f' b y hy
    have : Q.IsHomLift f φ := hφ
    have : Q.IsHomLift f φ' := hφ'
    have : Q.IsHomLift g ψ := hψ
    obtain ⟨rfl, w⟩ := exists_eq_of_isHomLift (isHomLift_comp hφ hψ rfl) hy.isHomLift
    exact hy.comp_of_forall h𝒦 hα hN hξ (fun _ _ => h) ((Category.comp_id _).symm.trans w)
  · intro U W f φ φ' hφ hφ' h₀ h₁ m' f' b y hy
    have : Q.IsHomLift f φ := hφ
    have : Q.IsHomLift f φ' := hφ'
    obtain ⟨rfl, w⟩ := exists_eq_of_isHomLift hφ hy.isHomLift
    obtain rfl := (Category.comp_id _).symm.trans w
    have key (i : Fin 2) {V} (ψ : F.pair U W ⟶ V) (hψ : Q.IsStronglyCocartesian (singleStep i) ψ)
        (h : HasValuesOf h𝒦 hG ξ (φ ≫ ψ) (φ' ≫ ψ)) (hy : PartValue h𝒦 hG f φ i ξ y) :
        PartValue h𝒦 hG f φ' i ξ y := by
      have := hψ.toIsHomLift
      have hi (j : Fin 2) : (singleStep.{u + 1} i).index j = some (0 : Fin 1) ↔ j = i :=
        output_selectSteps.trans eq_comm
      exact hy.of_comp h𝒦 hα hN hξ rfl hi (SpanValue.input_eq_of_isStronglyCocartesian hH hα hψ
        (a := i) (b := (0 : Fin 1)) hi (keepsAlgebra_id _ _)) (fun _ => h)
    match b with
    | 0 => exact key 0 _ (firstSteps_one ▸ F.isStronglyCocartesian_fst U W) h₀ hy
    | 1 => exact key 1 _ (lastSteps_one ▸ F.isStronglyCocartesian_snd U W) h₁ hy

end SatakeTheory
