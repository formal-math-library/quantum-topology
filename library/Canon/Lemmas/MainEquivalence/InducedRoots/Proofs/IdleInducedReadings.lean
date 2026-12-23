import Canon.Lemmas.MainEquivalence.Families.Proofs.ForgottenOutputs
import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CorrespondingPairs

/-!
# Arrows by which no colour acts, read at induced chains

Over an operation by which no Hecke colour acts, cocartesian arrows of the automorphic family are
read as strongly cocartesian arrows.  At induced chains inverse images to such an operation from the
operations before it are equivalences.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_pullImaged_toFirst`: the inverse images.
* `SatakeTheory.MainEquivalence.isStronglyCocartesian_ofFamily`: the arrows.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat
  InfinityCat.Operators LanglandsTheory LanglandsTheory.Hecke LanglandsStatement SSet DerivedGeometry
  SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The image of an arrow under equal functors. -/
theorem isStronglyCocartesian_map_of_eq {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {F : A ⥤ B} {E : B ⥤ C} {T : A ⥤ C} (e : F ⋙ E = T) {P : C ⥤ D} {m n : D}
    {f : m ⟶ n} {a b : A} {g : a ⟶ b} (h : P.IsStronglyCocartesian f (E.map (F.map g))) :
    P.IsStronglyCocartesian f (T.map g) := by
  subst e
  exact h

/-- Inverse images of tuples of values keep strongly cocartesian arrows. -/
theorem isStronglyCocartesian_map_pullValues {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    (f : Y ⟶ Z) {m n : FinPtd.{u + 1}} {φ : m ⟶ n}
    {x y : ((truncation 2).obj (valueTensor Z).total).HomotopyCategory} {a : x ⟶ y}
    (ha : (homotopyIndex (valueTensor Z).proj).IsStronglyCocartesian φ a) :
    (homotopyIndex (valueTensor Y).proj).IsStronglyCocartesian φ ((mapHo (pullValues f)).map a) :=
  ((homotopyMap (isSymmetricMonoidalFunctor_pullValues f)).preservesUniversal a
    (isUniversalArrow_of_isStronglyCocartesian ha)).isStronglyCocartesian
      (isHomLift_map (SegalFibration.mapHo_comp_indexFunctor _ _) ha.toIsHomLift)

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (Tori.bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))

omit [IsAlgClosed k] in
/-- **Inverse images from the first of two operations** to their composite are an equivalence if no
colour acts in the second one and the labels of the modules correspond. -/
theorem isEquivalence_pullImaged_toFirst {S X' Y : HeckeActionOperad.{u + 1}} {f : S ⟶ X'}
    {t : X' ⟶ Y} {g : S ⟶ Y} (w : f ≫ t = g) (ht : ∀ x, t.act x = none)
    (hl : Function.Bijective t.label) (h) : (pullImaged
      (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
      (toFirst w h : operationAt g (ModuleOperation.modulePosition Y) ⟶
        operationAt f (ModuleOperation.modulePosition X'))).IsEquivalence :=
  isEquivalence_pullImaged_of_isNodeBijective hG hM (ρ := mapOperation g) (σ := mapOperation f) _
    (isNodeBijective_of_pre_eq _ rfl ht hl)

variable {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (hH : IsReductive k H)
  [ConnectedSpace (PrimeSpectrum H)]

include hG hH in
/-- **Cocartesian arrows** over an operation by which no Hecke colour acts are read as strongly
cocartesian arrows, at objects that a functor carries to chains. -/
theorem isStronglyCocartesian_ofFamily {Y Y' : HeckeActionOperad.{u + 1}} {f : Y ⟶ Y'}
    (hf : IsIdle (mapOperation f))
    {x z : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
    {φ : x ⟶ z}
    (hφ : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian f φ)
    (hx hz h) :
    let ρ : HeckeOperation.{u} := operationAt f (ModuleOperation.modulePosition Y')
    (imagedIndex hlift hfac ρ).IsStronglyCocartesian
      ((RootTuple.part ρ).map (RootTuple.operation ρ))
        (((ImagedReadings.ofFamily (isPullback_globalChains χ hχ) hF hA
          (globalAutomorphicFamily χ hχ).ι rfl).read ρ).map (⟨RootTuple.operation ρ, φ, h⟩ :
            (⟨_, x, hx⟩ : BaseChange _ _) ⟶ ⟨_, z, hz⟩)) := by
  intro ρ
  have h₁ := isStronglyCocartesian_map_pullValues (ClassicalPrestack.deRhamMap (imagedMap
    (hlift := hlift) (hfac := hfac) (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) hF ρ))
      (isStronglyCocartesian_ownReadings hG hA hH hf hφ hx hz h)
  exact isStronglyCocartesian_map_of_eq (homotopyReading_imagedMap (isPullback_globalChains χ hχ)
    hF ρ hA (globalAutomorphicFamily χ hχ).ι rfl) h₁

end SatakeTheory.MainEquivalence

end
