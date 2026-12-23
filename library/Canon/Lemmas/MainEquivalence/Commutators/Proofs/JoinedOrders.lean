import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinArrows
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.PulledIsomorphisms
import Canon.Lemmas.MainEquivalence.Commutators.ZeroProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairKernels
import Canon.Lemmas.MainEquivalence.Lines.Proofs.ZeroClasses

/-!
# Maps of pairs that are joined in two orders

Let a map of pairs of half-twisted sheaves be multiplication with the class of a line at the first
colour and an isomorphism at the second.  The two orders of joining them at different labels give
values over the same chains.  So on a prestack that maps to the chains over both joins, with one
image at the output, the inverse images of the line for the two orders have class zero together.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_joinValue_iso`: values at the output.
* `SatakeTheory.MainEquivalence.false_of_joinedMaps`: the classes are zero together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.LocalHecke
  FactorisationOperad FactorisationOperation
open LanglandsTheory.RanTuples (wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]

/-- The values of two joins are isomorphic where the chains at the output are. -/
theorem nonempty_joinValue_iso {Z : ClassicalPrestack k} {o o' : Equiv.Perm (Fin 2)}
    {F : Z.toBasedCategory ⥤ᵇ (localFibre hL (labelledJoin.{u + 1} o)).toBasedCategory}
    {F' : Z.toBasedCategory ⥤ᵇ (localFibre hL (labelledJoin.{u + 1} o')).toBasedCategory}
    (α : F.comp (localTransport hL (joinOutput o)) ⟶ F'.comp (localTransport hL (joinOutput o'))) :
    Nonempty (joinValue hL hH o ⋙ colourPullback (ClassicalPrestack.deRhamMap F) ≅
      joinValue hL hH o' ⋙ colourPullback (ClassicalPrestack.deRhamMap F')) := by
  obtain ⟨j⟩ := nonempty_colourPullback_iso_of_hom α
  exact ⟨Functor.isoWhiskerLeft (colourCrystals hL hH (wholeObj.{u} 1) (0 : Fin 1)) j⟩

attribute [local instance] RK1.preadditive_hoSheaves additiveColours monoidalPreadditive_colours
  additive_colourPullback

/-- **Maps of pairs that are joined in two orders**: if the inverse images of the chains over both
orders have one image at the output, the class of the line of the first colour cannot be zero for
one order only. -/
theorem false_of_joinedMaps {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
    {c : unitSheaf (linePrestack k).deRham ⟶
      (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj L}
    {x x' : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0)}
    {z z' : (twistedIndex k H X).Fiber (wholeObj.{u} 1)}
    {θ : Equiv.Perm (Fin 2) → (x.1 ⟶ z.1)} {θ' : Equiv.Perm (Fin 2) → (x'.1 ⟶ z'.1)}
    (hθ : ∀ o, (twistedIndex k H X).IsStronglyCocartesian
      (joinPair areJointlySurjective_pair o) (θ o))
    (hθ' : ∀ o, (twistedIndex k H X).IsStronglyCocartesian
      (joinPair areJointlySurjective_pair o) (θ' o))
    {u : x ⟶ x'} {v : z ⟶ z'} (e : ∀ o, u.1 ≫ θ' o = θ o ≫ v.1)
    (h₀ : ∀ o, Nonempty (Arrow.mk ((joinMember hL hH o 0).map u) ≅
      Arrow.mk (((firstLine hL hH o).lineOperator c).app ((joinMember hL hH o 0).obj x))))
    (h₁ : ∀ o, IsIso ((joinMember hL hH o 1).map u)) {Z : ClassicalPrestack k}
    {F : ∀ o, Z.toBasedCategory ⥤ᵇ (localFibre hL (labelledJoin.{u + 1} o)).toBasedCategory}
    (α : (F (Equiv.refl _)).comp (localTransport hL (joinOutput _)) ⟶
      (F (Equiv.swap 0 1)).comp (localTransport hL (joinOutput _)))
    (hc : ((firstLine hL hH _).pullback (F (Equiv.refl _))).lineClass c = 0)
    (hc' : ((firstLine hL hH _).pullback (F (Equiv.swap 0 1))).lineClass c ≠ 0)
    (hF : ∀ z : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ z), ∀ o,
      Algebra.FiniteType k ((F o).obj y).1.chain.algebra ∧
        _root_.IsReduced ((F o).obj y).1.chain.algebra ∧
          CarriesJoin hL hH o x ((F o).obj y) ∧ CarriesJoin hL hH o x' ((F o).obj y))
    (hu : IsUnit (toSkeleton ((colourPullback (ClassicalPrestack.deRhamMap
      (F (Equiv.swap 0 1)))).obj ((joinMember hL hH _ 0).obj x ⊗ (joinMember hL hH _ 1).obj x)))) :
    False := by
  let G o := colourPullback (ClassicalPrestack.deRhamMap (F o))
  have ⟨j⟩ := nonempty_joinValue_iso hH α
  choose η η' hη hη' using fun o => exists_joinArrows hH o (hθ o) (hθ' o) (e o)
  have hi o : IsIso ((G o).map (η o)) :=
    isIso_colourPullback_of_elementsProj (η o) (F o) fun z => by
      obtain ⟨y, t, h⟩ := hF z
      exact ⟨y, t, (hη' o (h o).1 (h o).2.1).1 (h o).2.2.1⟩
  have hi' o : IsIso ((G o).map (η' o)) :=
    isIso_colourPullback_of_elementsProj (η' o) (F o) fun z => by
      obtain ⟨y, t, h⟩ := hF z
      exact ⟨y, t, (hη' o (h o).1 (h o).2.1).2 (h o).2.2.2⟩
  have h₂ o : (G o).map ((joinMember hL hH o 0).map u) = 0 ↔
      (G o).obj ((joinMember hL hH o 0).obj x) ◁
        ((firstLine hL hH o).pullback (F o)).lineArrow c = 0 := by
    rw [← StackLine.map_lineOperator_eq_zero_iff]
    exact (G o).map_eq_zero_iff_of_arrowIso (h₀ o).some
  have hv : (G (Equiv.refl _)).map ((joinValue hL hH (Equiv.refl _)).map v) = 0 :=
    (G _).map_eq_zero_of_product (hη _) ((h₂ _).2 (by
      rw [(StackLine.lineArrow_eq_zero_iff _).2 hc, MonoidalPreadditive.whiskerLeft_zero]))
  have hv' : (G (Equiv.swap 0 1)).map ((joinValue hL hH (Equiv.swap 0 1)).map v) = 0 :=
    Functor.map_eq_zero_of_iso j hv
  have hu' := (congrArg IsUnit (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    ⟨(Functor.Monoidal.μIso (G (Equiv.swap 0 1)) _ _).symm⟩)).mp hu
  rw [Skeleton.toSkeleton_tensorObj] at hu'
  exact hc' ((StackLine.lineArrow_eq_zero_iff _).1 (eq_zero_of_whiskerLeft_eq_zero
    (isUnit_of_mul_isUnit_left hu') ((h₂ _).1 ((G _).map_eq_zero_of_isUnit (hη _)
      (isUnit_of_mul_isUnit_right hu') hv'))))

end SatakeTheory.MainEquivalence

end
