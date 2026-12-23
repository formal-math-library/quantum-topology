import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedUnits
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.JoinConnectivity
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.TwistedFunctors
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitRestriction

/-!
# Joins of half-twisted values are perverse

The restrictions of joins of half-twisted values of a functor of one label to the
Beilinson–Drinfeld Grassmannians are perverse up to shift, when they are pure along the diagonals
and perverse where the labels are disjoint.

## Main results

* `SatakeTheory.LocalHecke.nonempty_iso_grassmannianRestriction`: isomorphic sheaves.
* `SatakeTheory.LocalHecke.isShiftedPerverse_of_isDiagonallyPure`: joins of values.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperad (single)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

include hL hH

/-- **Isomorphic sheaves over one colour** have isomorphic restrictions to the Grassmannian. -/
theorem nonempty_iso_grassmannianRestriction {n : ℕ} {M N : (localHeckeSheaves k H X) _⦋0⦌}
    (e : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) M ≅
      HomotopyCategory.mk N)
    (he : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (single (heckeColour.{u} n))) e.hom)
    (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n)))
    (hN : N.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))) :
    Nonempty (hoObj (grassmannianRestriction M hM) ≅ hoObj (grassmannianRestriction N hN)) := by
  let p := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  let x : (fibre p (nerveEquiv.symm (single (heckeColour.{u} n))) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨M, (vertex_mem_fibre_iff _ _ _).2 hM⟩
  let y : (fibre p (nerveEquiv.symm (single (heckeColour.{u} n))) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨N, (vertex_mem_fibre_iff _ _ _).2 hN⟩
  obtain ⟨i⟩ := (isFibreModel_fibreHo (p := p) _).nonempty_iso (x := hoObj x) (y := hoObj y) e he
  obtain ⟨a⟩ := nonempty_grassmannianRestriction_iso hL hH x hM
  obtain ⟨b⟩ := nonempty_grassmannianRestriction_iso hL hH y hN
  exact ⟨a ≪≫ (hoPullback (grassmannianChains hL n)).mapIso ((colourCrystalHo hL hH
    (single (heckeColour.{u} n)) (0 : Fin 1)).mapIso i) ≪≫ b.symm⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))} (hF : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
  (hpure : ∀ {n p : ℕ} {V : Fin p → C} {f : steps p ⟶ single (heckeColour.{u} n)}
    {M : (localHeckeSheaves k H X) _⦋0⦌} (_ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))),
      IsDiagonallyPure k H X n (hoObj (grassmannianRestriction M hM)))
  (h : ∀ {l : ℕ} (W : Fin (l + 1) → C),
    ∃ (o : Equiv.Perm (Fin (l + 1))) (N : (localHeckeSheaves k H X) _⦋0⦌)
      (hN : N.1 = ComposableArrows.mk₀ (single (heckeColour.{u} l))),
      F.IsValueJoin W (joinSteps l o) (HomotopyCategory.mk N) ∧
        ∃ T, IsShift _ (perverseShift l) ((ClassicalPrestack.dmodPullback
          (disjointGrassmannianι k H X l)).app _ (grassmannianRestriction N hN)) T ∧
            IsPerverse (disjointGrassmannian k H X l) T)

include hF hpure h

/-- **Joins of half-twisted values are perverse** on the Grassmannians when they are pure along the
diagonals and perverse where the labels are disjoint. -/
theorem isShiftedPerverse_of_isDiagonallyPure {n p : ℕ} {V : Fin p → C}
    {f : steps p ⟶ single (heckeColour.{u} n)} {M : (localHeckeSheaves k H X) _⦋0⦌}
    (hJ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))) :
    IsShiftedPerverse M hM := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := hA.1
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  obtain ⟨F', hF'⟩ := exists_functor_twistedIndex hH F hF
  have hmem {p : ℕ} {V : Fin p → C} {Z} {f : steps p ⟶ Z} {N : (localHeckeSheaves k H X) _⦋0⦌}
      (hN : F.IsValueJoin V f (HomotopyCategory.mk N)) :
      ∃ N' : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌, N'.1 = N :=
    ⟨⟨N, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      (hN.mem (isTupleClass_halfTwisted hH) hF)⟩, rfl⟩
  obtain ⟨M, rfl⟩ := hmem hJ
  refine isShiftedPerverse_of_isValueJoin hL hH hA (F := F') (fun M hM => ?_)
    (fun {n p V f M} hJ hM i j hij => ?_) (fun W => ?_) (hF' hJ) hM
  · exact negatedCrystals_grassmannianRestriction hL hH
      (x := ⟨M.1, (vertex_mem_fibre_iff _ _ _).2 hM⟩) hM
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 M.2)
  · obtain ⟨U, hU⟩ := OneLabelFunctor.exists_isValueTuple (F := F) hP V
    obtain ⟨N, a, ha⟩ := hP.hasImages f U hU.1
    obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective N
    have hN : F.IsValueJoin V f (HomotopyCategory.mk N) := ⟨U, a, hU, ha⟩
    obtain ⟨N, rfl⟩ := hmem hN
    obtain ⟨e, he⟩ := (hF' hN).nonempty_iso (hasTuples_automorphicFamily hH hA) hJ
    have hN' : N.1.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n)) :=
      ComposableArrows.ext₀ hN.obj_eq
    let I := SegalFibration.mapHo (automorphicFamily k H X).ι
    have hI : I ⋙ indexFunctor (sheafFamily.proj _ _) =
      indexFunctor (automorphicFamily.proj k H X) := mapHomotopyCategory_comp_indexFunctor _ _
    have : (I ⋙ indexFunctor (sheafFamily.proj _ _)).IsHomLift (𝟙 _) e.hom := hI.symm ▸ he
    obtain ⟨i⟩ := nonempty_iso_grassmannianRestriction hL hH (I.mapIso e)
      (isHomLift_map_of_comp I _ _ e.hom) hN' hM
    exact (hpure hN hN' hij).of_iso i
  · obtain ⟨o, N, hN, hW, hT⟩ := h W
    obtain ⟨N, rfl⟩ := hmem hW
    exact ⟨o, N, hN, hF' hW, hT⟩

end SatakeTheory.LocalHecke

end
