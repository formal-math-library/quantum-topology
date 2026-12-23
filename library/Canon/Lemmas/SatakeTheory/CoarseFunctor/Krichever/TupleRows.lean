import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TupleSpan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Row-finite matrices on products of expansions

A function without zero at a point acts on expansions by a row-finite matrix.  On expansions in
several variables it acts in each variable, and products of families go to products.  So sections
over the complement of the zeros of a function, as fractions, have expansions that are known as soon
as the coefficients of the numerators are known.

## Main definitions

* `SatakeTheory.CoarseFunctor.rowMap`: the action of a row-finite matrix on families.
* `SatakeTheory.CoarseFunctor.tupleRow`: the product of row-finite matrices.

## Main results

* `SatakeTheory.CoarseFunctor.rowMap_tupleRow_rowMap`: products of inverse matrices.
* `SatakeTheory.CoarseFunctor.map_tupleSpan`: images of products.
* `SatakeTheory.CoarseFunctor.injective_and_range_of_stages`: expansions of fractions.
-/

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {R P Q M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The action of a row-finite matrix on families. -/
def rowMap (M : Type*) [AddCommGroup M] [Module R M] (a : P → Q →₀ R) : (Q → M) →ₗ[R] P → M where
  toFun f p := Finsupp.linearCombination R f (a p)
  map_add' f g := funext fun p => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r f := funext fun p => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The product of row-finite matrices. -/
def tupleRow (a : ι → P → Q →₀ R) (p : ι → P) : (ι → Q) →₀ R :=
  Finsupp.onFinset (Fintype.piFinset fun i => (a i (p i)).support)
    (fun q => ∏ i, a i (p i) (q i)) fun _ hq => Fintype.mem_piFinset.2 fun i =>
      Finsupp.mem_support_iff.2 fun h => hq (Finset.prod_eq_zero (Finset.mem_univ i) h)

/-- **A product of matrices acts on a product of families factor by factor.** -/
theorem rowMap_tupleRow (a : ι → P → Q →₀ R) (e : ι → Q → R) (m : M) :
    rowMap M (tupleRow a) (fun q => (∏ i, e i (q i)) • m) =
      fun p => (∏ i, rowMap R (a i) (e i) (p i)) • m := by
  classical
  funext p
  have h : (tupleRow a p).support ⊆ Fintype.piFinset fun i => (a i (p i)).support := fun q hq => by
    convert Finsupp.support_onFinset_subset hq
  show Finsupp.linearCombination R _ (tupleRow a p) = _
  rw [Finsupp.linearCombination_apply_of_mem_supported R
    ((Finsupp.mem_supported R _).2 (Finset.coe_subset.2 h))]
  simp only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.prod_univ_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul]
  exact congrArg (· • m) Finset.prod_mul_distrib.symm

/-- **Products of inverse matrices** are inverse. -/
theorem rowMap_tupleRow_rowMap {a : ι → P → Q →₀ R} {a' : ι → Q → P →₀ R}
    (h : ∀ i q, Finsupp.linearCombination R (a i) (a' i q) = Finsupp.single q 1)
    (f : (ι → Q) → M) : rowMap M (tupleRow a') (rowMap M (tupleRow a) f) = f := by
  classical
  have h' (q : ι → Q) : Finsupp.linearCombination R (tupleRow a) (tupleRow a' q) =
      Finsupp.single q 1 := by
    ext q'
    have e := congrFun (rowMap_tupleRow a' (fun i p => a i p (q' i)) (1 : R)) q
    have h₁ i : rowMap R (a' i) (fun p => a i p (q' i)) (q i) = Finsupp.single (q i) 1 (q' i) := by
      rw [← h]
      exact ((Finsupp.lapply (R := R) (q' i)).map_finsupp_linearCombination (a' i (q i))).symm
    simp only [smul_eq_mul, mul_one, h₁] at e
    refine ((Finsupp.lapply (R := R) q').map_finsupp_linearCombination _).trans (e.trans ?_)
    by_cases hq : q = q'
    · subst hq
      simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      rw [Finsupp.single_eq_of_ne (Ne.symm hq)]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Finsupp.single_eq_of_ne (Ne.symm hi))
  funext q
  refine ((Finsupp.linearCombination R f).map_finsupp_linearCombination _).symm.trans ?_
  rw [h', Finsupp.linearCombination_single, one_smul]

/-- The products of the images of families. -/
theorem map_tupleSpan (a : ι → P → Q →₀ R) (F : ι → Submodule R (Q → R)) :
    (tupleSpan M F).map (rowMap M (tupleRow a)) =
      tupleSpan M fun i => (F i).map (rowMap R (a i)) := by
  rw [tupleSpan, Submodule.map_span]
  refine congrArg _ (Set.ext fun f => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨e, he, m, rfl⟩, rfl⟩
    exact ⟨fun i => rowMap R (a i) (e i), fun i => ⟨e i, he i, rfl⟩, m, rowMap_tupleRow a e m⟩
  · rintro ⟨e, he, m, rfl⟩
    choose e' he' h using he
    refine ⟨_, ⟨e', he', m, rfl⟩, (rowMap_tupleRow a e' m).trans ?_⟩
    simp only [h]

/-- **Sections as fractions**: if every element of `X` comes from one of the stages `G j`, whose
coefficients are the products of given families, then the expansion of the elements of `X` is
injective, and its image is the space of products of the unions. -/
theorem injective_and_range_of_stages {X : Type*} [AddGroup X] {G : ℕ → Type*}
    [∀ j, AddGroup (G j)] {x : X →+ (ι → P) → M} {l : ∀ j, G j →+ X} (hl : ∀ y, ∃ j g, l j g = y)
    {c : ∀ j, G j → (ι → Q) → M} (hc : ∀ j, Function.Injective (c j))
    {F : ℕ → ι → Submodule R (Q → R)} (hcF : ∀ j, Set.range (c j) = tupleSpan M (F j))
    {a : ℕ → ι → P → Q →₀ R} {a' : ℕ → ι → Q → P →₀ R}
    (ha : ∀ j i q, Finsupp.linearCombination R (a j i) (a' j i q) = Finsupp.single q 1)
    (hx : ∀ j g, x (l j g) = rowMap M (tupleRow (a j)) (c j g))
    (hE : Monotone fun j i => (F j i).map (rowMap R (a j i))) :
    Function.Injective x ∧
      Set.range x = tupleSpan M fun i => ⨆ j, (F j i).map (rowMap R (a j i)) := by
  refine ⟨(injective_iff_map_eq_zero x).2 fun y hy => ?_, ?_⟩
  · obtain ⟨j, g, rfl⟩ := hl y
    rw [← map_zero x, ← map_zero (l j), hx, hx] at hy
    rw [hc j (Function.LeftInverse.injective (rowMap_tupleRow_rowMap (ha j)) hy), map_zero]
  · rw [tupleSpan_iSup hE, Submodule.coe_iSup_of_directed _
      (Monotone.directed_le fun _ _ h => tupleSpan_mono (hE h))]
    simp only [← map_tupleSpan, Submodule.map_coe, ← hcF]
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun j => ?_)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨j, g, rfl⟩ := hl y
      exact Set.mem_iUnion_of_mem j ⟨c j g, ⟨g, rfl⟩, (hx j g).symm⟩
    · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨l j g, hx j g⟩

end SatakeTheory.CoarseFunctor
