/-
The dimensions of the simple objects of a braided spherical fusion category are real cyclotomic
numbers.
-/
import Canon.FieldTheory.MaxCyclotomicReal
import Canon.Lemmas.FieldTheory.RealCyclotomic
import Canon.Lemmas.TensorCat.Cyclotomic

/-!
# Dimensions are real cyclotomic numbers

Over an algebraically closed field `k` of characteristic zero, the dimension of a simple object
of a pre-modular category lies in the maximal cyclotomic subfield of `k` and is fixed by its
complex conjugation (`Canon.Lemmas.TensorCat.Cyclotomic`): it lies in `maxCyclotomicReal k`.

* `TensorCat.IsPremodular.ribbonScalarDim_mem_maxCyclotomicReal`: the dimensions of the simple
  objects of a pre-modular category lie in `maxCyclotomicReal k`.
* `TensorCat.scalarDim_mem_maxCyclotomicReal`: so do the dimensions of the simple objects of a
  braided fusion category for a spherical structure.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a pre-modular category over an algebraically closed field of characteristic zero, the
dimension of every simple object is a real cyclotomic number. -/
theorem IsPremodular.ribbonScalarDim_mem_maxCyclotomicReal {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) (X : C) [Simple X] : ribbonScalarDim k θ X ∈ maxCyclotomicReal k := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have hmem := h.ribbonScalarDim_mem_maxCyclotomic k (SimpleClass.mk X).out
  rw [← ribbonScalarDim_eq_of_iso k θ e]
  exact RealCyclotomic.mem_iff.2 ⟨hmem, h.cyclotomicConj_ribbonScalarDim k (SimpleClass.mk X) rfl⟩

/-- In a braided fusion category over a field that is algebraically closed and of characteristic zero, the
dimension of every simple object for a spherical structure is a real cyclotomic number. -/
theorem scalarDim_mem_maxCyclotomicReal [PivotalCategoryB C] [IsSpherical C]
    (hC : IsFusion k C) (X : C) [Simple X] :
    PivotalCategoryB.scalarDim k X ∈ maxCyclotomicReal k := by
  have hpre : IsPremodular k (pivotalTwist C pivotalIso pivotalIso_naturality) :=
    ⟨hC, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X _ =>
      exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end k X).2⟩
  rw [← ribbonScalarDim_pivotalTwist]
  exact hpre.ribbonScalarDim_mem_maxCyclotomicReal k X

end TensorCat
