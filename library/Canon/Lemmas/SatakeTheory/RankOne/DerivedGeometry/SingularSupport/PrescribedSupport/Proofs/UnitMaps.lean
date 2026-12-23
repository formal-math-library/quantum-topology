import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.InfinityCat.FilteredExtension
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.DerivedGeometry.DGModule.ConeFactor
import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.IndCompletionRetract
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Stable.OrthogonalClosure
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs

/-!
# Maps out of the unit in an Ind-completion of coherent modules

Let `j` be an Ind-completion of the coherent modules and `Ψ` an extension of the inclusion that
preserves small colimits, with `a` the image of the unit.  Then `Ψ` is bijective on maps out of
the shifts of `a`, the images of these detect zero modules, and an object without maps from the
shifts of `a` has none from coherent modules with singular support in the zero section.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, Section 4.4.

## Main results

* `DerivedGeometry.isZero_of_forall_unitShift_hom_eq_zero`: the shifts of the unit detect zero.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated Triangulated SSet InfinityCat
  InfinityFoundations
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open DerivedGeometry.DGModule (homClass homCycleOfHom)
open DerivedGeometry.SemifreeModule (exists_hom_unitShift homClass_eq_iff_unitShift)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]

omit [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
    [HasZeroObject (hoFunctor.obj (moduleCategory R))] [∀ n : ℤ,
    (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
    [Pretriangulated (hoFunctor.obj (moduleCategory R))] in
/-- A module without nonzero maps from the shifts of the unit is zero. -/
theorem isZero_of_forall_unitShift_hom_eq_zero {Y : hoFunctor.obj (moduleCategory R)}
    (h : ∀ (n : ℤ) (f : (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
      hoFunctor.obj (moduleCategory R)) ⟶ Y), f = 0) : IsZero Y := by
  have := quasicategory_moduleCategory R
  obtain ⟨y, rfl⟩ : ∃ y, hoObj y = Y := ⟨Y.as.as, rfl⟩
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject y
  have hQ : ∀ n, Q.toDGModule.HomologyVanishes n := fun n z hz => by
    obtain ⟨f, hf⟩ := exists_hom_unitShift hz
    have := (homClass_eq_iff_unitShift f 0 PUnit.unit).1 (homMk_chainMapEdge_eq_iff.1
      ((h n (Truncated.HomotopyCategory.homMk
        (chainMapEdge (R := R) (homCycleOfHom f)).toTruncated)).trans
          (h n (Truncated.HomotopyCategory.homMk
            (chainMapEdge (R := R) (homCycleOfHom 0)).toTruncated)).symm))
    rwa [hf PUnit.unit, DGModule.zero_apply, sub_zero] at this
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hZ : ∀ x : Z.toDGModule.carrier, x = 0 := fun x =>
    Finsupp.ext fun b => isEmptyElim (α := Z.basis) b
  exact isZero_hoObj_of_isZeroVertex (isZeroVertex_moduleObject_of_quasiIso (Z := Z)
    (r := (0 : Q.toDGModule ⟶ Z.toDGModule)) fun n =>
      ⟨fun y _ => ⟨0, zero_mem _, by rw [hZ (_ - y)]; exact zero_mem _⟩, fun x hx _ => hQ n hx⟩)

end SatakeTheory.RankOne.DerivedGeometry

end
