/-
The factors of a monoidal category with simple unit object: there is exactly one, and its
Gauss sums, S-matrix and modularity are those of the category.
-/
import Canon.Lemmas.Matrix.KroneckerNondegenerate
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.SplittingFamily
import Canon.Lemmas.TensorCat.UnitFactor.Basic

/-!
# Factors of a category with simple unit object

When the unit object of a monoidal category is simple it is its only factor.  This factor
preserves every simple object, the scalar of an endomorphism of the unit object on it is
`TensorCat.endScalar`, its Gauss sums are the Gauss sums `TensorCat.gaussSum` of the category,
and the category is modular in the sense of `TensorCat.IsMultimodular` exactly when it is
modular in the sense of `TensorCat.IsModular`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace UnitFactor

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- The inclusion of a factor into a simple unit object is an isomorphism. -/
theorem isIso_arrow [Simple (𝟙_ C)] (s : UnitFactor C) : IsIso s.subobject.arrow :=
  have := s.simple
  subobject_isIso_arrow s.subobject

variable (C) in
/-- A simple unit object as a factor. -/
noncomputable def unit [Simple (𝟙_ C)] : UnitFactor C :=
  ofMono (𝟙 (𝟙_ C))

/-- A simple unit object is the only factor. -/
theorem eq_unit [Simple (𝟙_ C)] (s : UnitFactor C) : s = unit C := by
  have := s.isIso_arrow
  exact s.eq_ofMono (𝟙 (𝟙_ C)) (asIso s.subobject.arrow) (by simp)

/-- A monoidal category with simple unit object has exactly one factor. -/
@[reducible]
noncomputable def uniqueOfSimpleUnit [Simple (𝟙_ C)] : Unique (UnitFactor C) where
  default := unit C
  uniq := eq_unit

/-- If some factor is the whole unit object, that is, its inclusion is an isomorphism, then
the unit object is simple. -/
theorem simple_unit_of_isIso_arrow (s : UnitFactor C) [IsIso s.subobject.arrow] :
    Simple (𝟙_ C) :=
  have := s.simple
  Simple.of_iso (asIso s.subobject.arrow).symm

/-- A factor whose inclusion into the unit object is an isomorphism preserves every simple
object. -/
theorem simples_eq_univ_of_isIso (s : UnitFactor C) [IsIso s.subobject.arrow] :
    s.simples = Set.univ :=
  Set.eq_univ_of_forall fun i => unitSubobject_nonempty_tensor_iso s.subobject i.out

/-- The factor of a category with simple unit object preserves every simple object. -/
theorem simples_eq_univ [Simple (𝟙_ C)] (s : UnitFactor C) : s.simples = Set.univ :=
  have := s.isIso_arrow
  s.simples_eq_univ_of_isIso

end ZeroMorphisms

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- With a simple unit object, the scalar of an endomorphism of the unit object on the factor
is its scalar `TensorCat.endScalar`. -/
theorem scalar_eq_endScalar [Simple (𝟙_ C)] (s : UnitFactor C) (f : End (𝟙_ C)) :
    s.scalar k f = endScalar k f :=
  have := s.simple
  unitSubobject_dite_choose_eq_endScalar k s.subobject f

variable [BraidedCategory C] [RightRigidCategory C]

/-- With a simple unit object, a sum over the classes of simple objects preserved by the factor
of a function `F` of the twist and of the dimension read on the factor is the sum over all
classes of `F` of the twist and the dimension. -/
theorem finsum_mem_simples_eq [Simple (𝟙_ C)] {M : Type*} [AddCommMonoid M] (θ : 𝟭 C ≅ 𝟭 C)
    (s : UnitFactor C) (F : k → k → M) :
    ∑ᶠ i ∈ s.simples, F (twistScalar k θ i.out) (s.scalar k (ribbonDim θ i.out)) =
      ∑ᶠ i : SimpleClass C, F (twistScalar k θ i.out) (ribbonScalarDim k θ i.out) := by
  rw [s.simples_eq_univ, finsum_mem_univ]
  refine finsum_congr fun i => ?_
  rw [s.scalar_eq_endScalar k]
  rfl

/-- With a simple unit object, the Gauss sum of the factor is the sum
`∑ θ_X^ε · dim(X)^2` over all classes of simple objects. -/
theorem gaussSum_eq_gaussSumAux [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) (ε : ℤˣ) :
    s.gaussSum k θ ε = gaussSumAux k θ ε :=
  s.finsum_mem_simples_eq k θ fun t d => t ^ (ε : ℤ) * d ^ 2

/-- In a pre-modular category, whose unit object is simple, the Gauss sums of the factor are
the Gauss sums of the category. -/
theorem gaussSum_eq_gaussSum {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (s : UnitFactor C)
    (ε : ℤˣ) : s.gaussSum k θ ε = TensorCat.gaussSum k θ ε := by
  have := h.1
  have := IsFusion.simple_unit k C
  rw [s.gaussSum_eq_gaussSumAux k θ ε, h.gaussSum_eq]

/-- With a simple unit object, the S-matrix of the factor is the S-matrix of the category,
reindexed along the identification of the preserved classes with all classes. -/
theorem sMatrix_apply [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C)
    (i j : s.simples) : s.sMatrix k θ i j = TensorCat.sMatrix k θ i.1 j.1 :=
  s.scalar_eq_endScalar k _

/-- With a simple unit object, the S-matrix of the factor is non-degenerate exactly when the
S-matrix of the category is, the finiteness of the index sets included. -/
theorem nondegenerate_sMatrix_iff [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) :
    (∃ _ : Finite s.simples, (s.sMatrix k θ).Nondegenerate) ↔
      ∃ _ : Finite (SimpleClass C), (TensorCat.sMatrix k θ).Nondegenerate := by
  have hu : s.simples = Set.univ := s.simples_eq_univ
  let e : s.simples ≃ SimpleClass C :=
    (Equiv.setCongr hu).trans (Equiv.Set.univ (SimpleClass C))
  have he : ∀ i : s.simples, e i = i.1 := fun i => rfl
  have hM : s.sMatrix k θ = (TensorCat.sMatrix k θ).submatrix e e := by
    ext i j
    rw [Matrix.submatrix_apply, he, he]
    exact s.sMatrix_apply k θ i j
  constructor
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite (SimpleClass C) := Finite.of_equiv _ e
    refine ⟨hfin', ?_⟩
    rw [hM] at hnd
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).1 hnd
  · rintro ⟨hfin, hnd⟩
    have hfin' : Finite s.simples := Finite.of_equiv _ e.symm
    refine ⟨hfin', ?_⟩
    rw [hM]
    exact (Matrix.nondegenerate_submatrix_equiv_iff e _).2 hnd

end Linear

end UnitFactor

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- With a simple unit object, a category is modular in the sense that allows a unit object
that is not simple exactly when it is a modular category. -/
theorem isMultimodular_iff_isModular [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C) :
    IsMultimodular k θ ↔ IsModular k θ := by
  constructor
  · rintro ⟨hmf, hr, hs⟩
    obtain ⟨hb, hnd⟩ := hs (UnitFactor.unit C)
    have := (UnitFactor.unit C).isIso_arrow
    have hfus : IsFusion k C :=
      { hmf with
        unit_end := bijective_algebraMap_end_of_iso hb (asIso (UnitFactor.unit C).subobject.arrow) }
    exact ⟨⟨hfus, hr⟩, ((UnitFactor.unit C).nondegenerate_sMatrix_iff k θ).1 hnd⟩
  · rintro ⟨⟨hfus, hr⟩, hnd⟩
    refine ⟨hfus.toIsMultifusion, hr, fun s => ⟨?_, (s.nondegenerate_sMatrix_iff k θ).2 hnd⟩⟩
    have := s.isIso_arrow
    exact bijective_algebraMap_end_of_iso hfus.unit_end (asIso s.subobject.arrow).symm

/-- A modular category is modular in the sense that allows a unit object that is not
simple. -/
theorem IsModular.isMultimodular {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) : IsMultimodular k θ := by
  have := h.1.1
  have := IsFusion.simple_unit k C
  exact (isMultimodular_iff_isModular k θ).2 h

/-- With a simple unit object, a category is anomaly-free exactly when it is modular and its
two Gauss sums are equal. -/
theorem isAnomalyFree_iff_isModular_and_gaussSum_eq [Simple (𝟙_ C)] (θ : 𝟭 C ≅ 𝟭 C) :
    IsAnomalyFree k θ ↔ IsModular k θ ∧ gaussSum k θ 1 = gaussSum k θ (-1) := by
  unfold IsAnomalyFree
  rw [isMultimodular_iff_isModular]
  refine and_congr_right fun h => ?_
  constructor
  · intro hs
    have h2 := hs (UnitFactor.unit C)
    rwa [UnitFactor.gaussSum_eq_gaussSum k h.1, UnitFactor.gaussSum_eq_gaussSum k h.1] at h2
  · intro hg s
    rw [UnitFactor.gaussSum_eq_gaussSum k h.1, UnitFactor.gaussSum_eq_gaussSum k h.1, hg]

end Modular

end TensorCat
