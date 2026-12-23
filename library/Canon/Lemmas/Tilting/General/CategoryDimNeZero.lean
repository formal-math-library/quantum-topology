/-
The dimension of the quotient of the tilting modules by the negligible morphisms is not zero.
-/
import Canon.Tilting.Category
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.Tilting.AdditiveSpherical
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.Tilting.General.QuotientSemisimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The dimension of the quotient of the tilting modules is not zero

The quotient functor of an additive spherical category by its negligible morphisms preserves
dimensions.  For the tilting modules of the restricted quantum group at a complex root of unity
the dimensions are real, and the dimension of an indecomposable tilting module whose identity is
not negligible is not zero.  The dimension of the quotient by the negligible morphisms is the
sum of the squares of these dimensions over the surviving highest weights; the trivial
representation survives, with highest weight `0`, so when the surviving weights are finitely
many the dimension of the quotient is a sum of positive real numbers, and it is not zero.

## Main results

* `CategoryTheory.IsAdditiveSpherical.scalarDim_quotientFunctor_obj`: the dimension of the
  image of an object in the quotient by the negligible morphisms is the dimension of the
  object.
* `Tilting.isIndecomposableTilting_zero_tensorUnit`: the trivial representation is an
  indecomposable tilting module of highest weight `0`.
* `Tilting.scalarDim_quotientFunctor_obj`: the dimension of the image of a tilting module in
  the quotient is the dimension of the module.
* `Tilting.zero_mem_survivingWeights`: the weight `0` survives in the quotient.
* `Tilting.categoryDim_quotient_ne_zero`: the dimension of the quotient is not zero.
-/

universe u

namespace CategoryTheory.IsAdditiveSpherical

open MonoidalCategory PivotalCategoryB

variable (k : Type*) [Field k] (C : Type*) [Category C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The dimension of an object of an additive spherical category is the multiple of the
identity of the unit object by its scalar dimension. -/
theorem dim_eq_scalarDim_smul (X : C) : dim X = scalarDim k X • 𝟙 (𝟙_ C) :=
  (TensorCat.endScalar_smul_id_eq (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C))
    (dim X)).symm

/-- The dimension of the image of an object of an additive spherical category in the quotient
by the negligible morphisms is the dimension of the object. -/
theorem scalarDim_quotientFunctor_obj (X : C) :
    scalarDim k ((TensorIdeal.negligible k C).quotientFunctor.obj X) = scalarDim k X := by
  have h : dim ((TensorIdeal.negligible k C).quotientFunctor.obj X) =
      scalarDim k X • 𝟙 (𝟙_ (TensorIdeal.negligible k C).Quotient) := by
    rw [dim, ← Functor.map_id, ← TensorIdeal.quotientFunctor_map_leftTrace, ← dim,
      dim_eq_scalarDim_smul k C X, Functor.map_smul, Functor.map_id]
    rfl
  rw [scalarDim, h]
  exact TensorCat.endScalar_smul_id k
    (TensorCat.id_ne_zero_of_bijective_algebraMap (negligible_quotient_algebraMap_bijective k C)) _

end CategoryTheory.IsAdditiveSpherical

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

section Unit

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- The trivial representation of the restricted quantum group is an indecomposable tilting
module of highest weight `0`: its endomorphisms are the scalars and `0` is its only weight. -/
theorem isIndecomposableTilting_zero_tensorUnit :
    IsIndecomposableTilting C ζ 0
      (𝟙_ (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))) := by
  refine ⟨⟨isTypeOne_trivialRep C k ζ, isTilting_trivialRep C k ζ⟩,
    ⟨inferInstanceAs (Nontrivial k), fun e he => ?_⟩,
    fun h => top_ne_bot ((weightSpace_trivialRep_zero C k ζ).symm.trans h), fun y hy => ?_⟩
  · obtain ⟨c, rfl⟩ : ∃ c : k, e = c • 𝟙 _ := ⟨_, Hopf.FDRep.unit_end_val e⟩
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at he
    rcases IsIdempotentElem.iff_eq_zero_or_one.1
      (TensorCat.smul_id_injective k Hopf.FDRep.id_unit_ne_zero he) with h | h
    · exact Or.inl (by rw [h, zero_smul])
    · exact Or.inr (by rw [h, one_smul])
  · rw [eq_zero_of_weightSpace_trivialRep_ne_bot C ζ hy, sub_zero]
    exact zero_mem _

end Unit

variable {I : Type*} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ) [Fact C.IsFiniteType]
  [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]
  [IsSpherical (isTilting C ζ).FullSubcategory]

/-- The dimension of the image of a tilting module in the quotient by the negligible morphisms
is the dimension of the module. -/
theorem scalarDim_quotientFunctor_obj (T : (isTilting C ζ).FullSubcategory) :
    PivotalCategoryB.scalarDim ℂ
        ((TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).quotientFunctor.obj T) =
      PivotalCategoryB.scalarDim ℂ T :=
  have := isAdditiveSpherical_isTilting C ζ
  IsAdditiveSpherical.scalarDim_quotientFunctor_obj ℂ _ T

/-- The weight `0` survives in the quotient: the trivial module is an indecomposable tilting
module of highest weight `0`, and its identity is not negligible. -/
theorem zero_mem_survivingWeights : (0 : I → ℤ) ∈ survivingWeights C ζ := by
  have := isAdditiveSpherical_isTilting C ζ
  exact ⟨𝟙_ (isTilting C ζ).FullSubcategory, isIndecomposableTilting_zero_tensorUnit C ζ,
    fun h => IsAdditiveSpherical.id_tensorUnit_ne_zero ℂ (isTilting C ζ).FullSubcategory
      (IsAdditiveSpherical.eq_zero_of_mem_negligible_tensorUnit ℂ _ h)⟩

/-- At a complex root of unity, the dimension of the image in the quotient of a surviving
indecomposable tilting module is a nonzero real number. -/
theorem exists_scalarDim_quotientSimple_eq_ofReal (hζ : IsOfFinOrder ζ)
    (x : survivingWeights C ζ) :
    ∃ r : ℝ, r ≠ 0 ∧ PivotalCategoryB.scalarDim ℂ (quotientSimple C ζ x) = (r : ℂ) := by
  have := isAdditiveSpherical_isTilting C ζ
  obtain ⟨hT, hne⟩ := x.2.choose_spec
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (star_scalarDim C ζ hζ x.2.choose)
  refine ⟨r, fun h0 => hne ((id_mem_negligible_iff_dim_eq_zero C ζ hT).2 ?_),
    (scalarDim_quotientFunctor_obj C ζ _).trans hr⟩
  rw [IsAdditiveSpherical.dim_eq_scalarDim_smul ℂ, hr, h0, Complex.ofReal_zero, zero_smul]

/-- At a complex root of unity, the dimension of the quotient of the tilting modules by the
negligible morphisms is not zero, if finitely many highest weights survive: it is the sum of
the squares of nonzero real numbers, one for each surviving weight, and the weight `0`
survives. -/
theorem categoryDim_quotient_ne_zero
    [IsAdditiveSpherical ℂ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient]
    (hζ : IsOfFinOrder ζ) (hfin : (survivingWeights C ζ).Finite) :
    IsAdditiveSpherical.categoryDim ℂ
      (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ≠ 0 := by
  have := hfin.fintype
  choose r hr0 hr using exists_scalarDim_quotientSimple_eq_ofReal C ζ hζ
  rw [categoryDim_quotient_eq_finsum, finsum_eq_sum_of_fintype]
  simp_rw [hr, ← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  exact (Finset.sum_pos (fun x _ => sq_pos_of_ne_zero (hr0 x))
    ⟨⟨0, zero_mem_survivingWeights C ζ⟩, Finset.mem_univ _⟩).ne'

end Tilting
