import Canon.Bridge.Proofs.DerivedGeometry.ModuleExactSquares
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyGenerators
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.UnitHomologyAt
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.ModuleHomologyShift

/-!
# Inputs for the generation of quasi-coherent by coherent sheaves

Over an algebra coherent over itself, such as one with homology in degree zero alone, the algebra
is a coherent compact generator of the modules.  And if connectivity and coconnectivity of
quasi-coherent sheaves are detected on a finite family of affine opens, so are bounds on the
degrees of their homology that hold on every affine open.  These are the hypotheses of
`CoherentGeneration` on points and on boundedness.

## Main results

* `DerivedGeometry.isZero_of_forall_hom_unit_eq_zero`;
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityFoundations
  InfinityCat
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A module to which all maps from the shifts of the algebra vanish is zero. -/
theorem isZero_of_forall_hom_unit_eq_zero {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [HasShift (hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
      (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) n).Additive]
    (φ : SuspensionIso (underlying (modProj (algebraVertex R)) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj
        (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) (1 : ℤ)))
    (b : hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}))
    (hb : ∀ (n : ℤ) (f : (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :
      hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}))⟦n⟧ ⟶ b), f = 0) :
    IsZero b := by
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := ‹_›
  have := quasicategory_moduleCategory R
  have := (isStableCategory_underlying_modProj (v := algebraVertex R)).quasicategory
  let U := (SemifreeModule.unit R.1.obj).shift 0
  obtain ⟨x, rfl⟩ : ∃ x, b = hoObj x := ⟨b.as.as, rfl⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  have hM : ∀ n, M.toDGModule.HomologyVanishes n := fun n => by
    let X : hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) :=
      hoObj (moduleObject R M)
    let Y := X⟦-n⟧
    let E : hoFunctor.obj (underlying (modProj (algebraVertex R)) : SSet.{u + 1}) :=
      hoObj (moduleObject R U)
    let adj := (shiftEquiv (hoFunctor.obj
      (underlying (modProj (algebraVertex R)) : SSet.{u + 1})) n).toAdjunction
    have hzero : ∀ g : E ⟶ Y, g = 0 := fun g => (adj.homEquiv E X).symm.injective
      ((hb n ((adj.homEquiv E X).symm g)).trans
        ((adj.homEquiv_counit E X 0).trans (by rw [Functor.map_zero, zero_comp]; rfl)).symm)
    obtain ⟨N, hN⟩ := exists_eq_moduleObject (R := R) Y.as.as
    have h0 : N.toDGModule.HomologyVanishes 0 :=
      (forall_hom_shift_unit_eq_zero_iff R 0 N).1 fun f => by
        let e : hoObj (moduleObject R N) ≅ Y := eqToIso (congrArg hoObj hN.symm)
        exact (cancel_mono e.hom).1 ((hzero (f ≫ e.hom)).trans zero_comp.symm)
    have h1 := (homologyVanishes_iff_of_shift_iso φ (x := moduleObject R M) (y := Y.as.as)
      (m := -n) (Iso.refl _) 0).1 ((forall_tupleOf_iff_of_iso (R := R) (x := Y.as.as)
        (eqToIso (congrArg hoObj hN)) (fun M => M.HomologyVanishes 0)
        (fun g h hgh hN => hN.of_maps g h hgh)).2 h0)
    have h2 := (forall_tupleOf_iff_of_iso (R := R) (x := moduleObject R M) (M := M) (Iso.refl _)
      (fun M => M.HomologyVanishes (0 - -n)) (fun g h hgh hN => hN.of_maps g h hgh)).1 h1
    rwa [zero_sub, neg_neg] at h2
  exact isZero_hoObj_of_isZeroVertex (toModuleCategory_vertexOf M ▸
    isZeroVertex_app_iso (moduleNerveIso R)
      (isZeroVertex_of_acyclic (W := (M : (semifreeModules R).Obj)) hM))

end SatakeTheory.RankOne.DerivedGeometry

end
