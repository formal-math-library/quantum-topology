import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptChains
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSections
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CrystalColour

/-!
# Crystals on a power of the curve as sections over the local Hecke spaces

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main results

* `SatakeTheory.exists_baseColourSections`: the sections over a base colour.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry SSet
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement LanglandsTheory.Hecke
open LanglandsTheory.Sections (toParts)
open LanglandsSpectral (vertexSections toFamily toFibre)
open SatakeTheory.LocalHecke (localAlgebras)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] (n : ℕ)

variable (k H) in
/-- The tuples of points of the local Hecke spaces over the base colour. -/
abbrev localTuples :=
  pulledTuples X n false (automorphicPoints.toTuples k H X)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fst _ _) (automorphicPoints.toTuples_hom k H X)))
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ snd _ _) (automorphicPoints.toTuples_hom k H X)))

/-- They have the dg algebras of the points. -/
theorem localTuples_algebra : localTuples k H X n ≫
    Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) =
      pullback.snd _ _ ≫ pullback.snd _ _ := by
  rw [localTuples, Category.assoc, colourTuplePoints.toDGPoints_algebra, pullback.lift_snd_assoc,
    Category.assoc, dgPointsOverMap, pullback.lift_snd]

/-- They are the tuples of the points. -/
theorem localTuples_points : (localTuples k H X n ≫ (Prestack.dgPoints _).ι ≫ fst _ _) ≫
    oneColourTuples X n false =
      (pullback.snd _ _ ≫ pullback.fst _ _) ≫ automorphicPoints.toTuples k H X := by
  have h : colourTuplePoints.toDGPoints X n false ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
    colourTuplePoints.toTuples X n false := dgPointFamily_points _ _ _
  refine (congrArg (· ≫ oneColourTuples X n false) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h))).trans ?_
  rw [Category.assoc, colourTuplePoints.toTuples_oneColourTuples, pullback.lift_snd_assoc,
    Category.assoc, dgPointsOverMap, pullback.lift_fst, Category.assoc]

variable [CharZero k]

/-- **Crystals on a power of the curve as sections over the base colour.** -/
theorem exists_baseColourSections :
    ∃ R : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) ⟶
        vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
          (ComposableArrows.mk₀ (oneColour.{u} n false)),
      R ≫ toFamily _ _ _ _ = crystalTuples X n ≫ automorphicPullback H X ∧
      R ≫ valueAt _ _ _ (ComposableArrows.mk₀ (oneColour.{u} n false)) (0 : Fin 1) =
        positionSections (ω := localOperations k H X) (β := localAlgebras k H X)
          (σ₀ := ComposableArrows.mk₀ (oneColour.{u} n false)) (r := (0 : Fin 1))
          (moduleFamilyProj k) (localTuples k H X n) (localTuples_algebra X n) := by
  have hr : ∀ s : Fin 1, s = 0 := fun _ => Subsingleton.elim _ _
  obtain ⟨R, hR, hR'⟩ := exists_vertexSections_of_one (π := FactorisationOperad.toFinPtd)
    (X := oneColour.{u} n false) (r := (0 : Fin 1)) hr (localOperations k H X)
    (localAlgebras k H X) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1))))) (localTuples k H X n)
    (localTuples_algebra X n) (localTuples_algebra X n) (by
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ localTuples k H X n) ?_)).trans
        (Category.id_comp _)
      refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      exact (Category.assoc _ _ _).trans ((congrArg (toParts _ _ _ ≫ ·)
        (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans
          (Category.id_comp _).symm)))
  refine ⟨R, ?_, hR'⟩
  refine ((Category.assoc _ _ _).trans (congrArg (R ≫ ·) (Subcomplex.lift_ι _ _))).symm.trans
    ((congrArg (· ≫ (fibre _ _).ι) hR).trans ((Subcomplex.lift_ι _ _).trans ?_))
  refine (crystalObjects_pullback X n false (automorphicPoints.toTuples k H X) _ _
    (localTuples_algebra X n)).symm.trans ?_
  exact (congrArg (· ≫ _) (crystalTuples_ι X n)).symm.trans (Category.assoc _ _ _)

end SatakeTheory

end
