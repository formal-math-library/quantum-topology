import Canon.Lemmas.MainEquivalence.Atlas.Proofs.StructureComplex
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.StructureMaps
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CoefficientMaps

/-!
# Cohomology on a free atlas

The de Rham cohomology of a crystal on a prestack is that of its complex on a free atlas, an affine
scheme.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.bijective_chartComplex_map`: maps out of the structure sheaf.
* `SatakeTheory.CoarseFunctor.Joint.isZero_directImage_chartComplex_iff`: vanishing of cohomology.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry InfinityCat
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {a₀ : X.obj} [Algebra.Smooth k (X.p.obj a₀)]
  (ha : MainEquivalence.IsFreeAtlas X.p a₀)

include ha in
/-- Maps out of the structure sheaf are maps of complexes on a free atlas. -/
theorem bijective_chartComplex_map (M : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    Function.Bijective ((chartComplex a₀).map : (unitObject X.deRham ⟶ M) → _) := by
  have := (isStableCategory_qcoh X.deRham).quasicategory
  have := (isStableCategory_qcoh
    (LanglandsStatement.schemeDeRham (ClassicalPrestack.pointSpec a₀))).quasicategory
  obtain ⟨G, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective M
  have h := MappingClass.bijective_map_of_isHomotopyEquivalence _
    (isHomotopyEquivalence_pointRestriction_structureSheaf ha G)
  exact ((Functor.FullyFaithful.ofFullyFaithful (toComplex a₀)).map_bijective _ _).comp h

include ha in
/-- **Cohomology is computed on a free atlas.** -/
theorem isZero_directImage_chartComplex_iff
    (M : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    IsZero ((directImage (Algebra.ofId k (X.p.obj a₀))).obj ((chartComplex a₀).obj M)) ↔
      ∀ n : ℤ, Subsingleton (unitObject X.deRham ⟶ M⟦n⟧) := by
  refine (isZero_obj_iff_subsingleton (directImageAdjunction _) _).trans
    (forall_congr' fun n => ?_)
  obtain ⟨i⟩ := nonempty_chartComplex_structureSheaf_iso a₀
  obtain ⟨j⟩ := nonempty_chartComplex_shift_iso a₀ M n
  exact (i.symm.homCongr j.symm).subsingleton_congr.trans
    (Equiv.ofBijective _ (bijective_chartComplex_map ha (M⟦n⟧))).subsingleton_congr.symm

end SatakeTheory.CoarseFunctor.Joint

end
