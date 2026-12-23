/-
Sums of line bundles on a curve and the degree of a bundle with a reduced basis.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Degree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.ReducedBasis
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Sums of line bundles

The degree of a sum of line bundles is the sum of their degrees.  A bundle with a reduced basis lies
between two sums of line bundles, so its degree is the sum of the degrees of the lines up to a
bounded error.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.lineSum`

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.bundleDegree_lineSum`
* `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.sum_deg_le`,
  `SatakeTheory.CoarseFunctor.Lambda.ReducedBasis.bundleDegree_le`
-/

open AlgebraicSet Module CurveField

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] {ι : Type*}

/-- A family of lattices of bases indexed by any finite set. -/
theorem isLatticeFamily_of_exists_basis [Fintype ι] {L : Place k K → Submodule k V}
    (h : ∀ x, ∃ b : Basis ι K V, L x = basisLattice b x) {b : Basis ι K V}
    (hb : {x | L x ≠ basisLattice b x}.Finite) : IsLatticeFamily L := by
  let e : ι ≃ Fin (finrank K V) :=
    (Fintype.equivFin ι).trans (finCongr (finrank_eq_card_basis b).symm)
  have he : ∀ (b : Basis ι K V) (x : Place k K), basisLattice b x = basisLattice (b.reindex e) x :=
    fun b x => by
      ext v
      simp only [mem_basisLattice, Basis.repr_reindex_apply]
      exact ⟨fun h i => h _, fun h i => by simpa using h (e i)⟩
  refine ⟨fun x => ?_, b.reindex e, by simpa only [← he] using hb⟩
  obtain ⟨b', hb'⟩ := h x
  exact ⟨b'.reindex e, hb'.trans (he b' x)⟩

/-- The sum of the line bundles of the divisors `D i`, spanned by the members of a basis. -/
def lineSum (b : Basis ι K V) (D : ι → Place k K →₀ ℤ) (x : Place k K) : Submodule k V where
  carrier := {v | ∀ i, b.repr v i ∈ divisorLattice (D i) x}
  add_mem' hv hw i := by rw [map_add]; exact add_mem (hv i) (hw i)
  zero_mem' i := by rw [map_zero]; exact zero_mem _
  smul_mem' c v hv i := by
    rw [← algebraMap_smul K c v, map_smul, Finsupp.smul_apply, algebraMap_smul]
    exact Submodule.smul_mem _ c (hv i)

variable (b : Basis ι K V) (D : ι → Place k K →₀ ℤ)

/-- At a place a sum of line bundles is the lattice of multiples of the members of the basis. -/
theorem lineSum_eq_basisLattice {x : Place k K} {π : K} (hπ0 : π ≠ 0) (hπ : ord x π = 1) :
    lineSum b D x = basisLattice (b.unitsSMul fun i => Units.mk0 π hπ0 ^ (-D i x)) x := by
  have h1 : ∀ n : ℤ, π ^ n ∈ ordGE x n := fun n => Or.inr (by rw [ord_zpow, hπ, mul_one])
  ext v
  rw [mem_basisLattice]
  refine forall_congr' fun i => ?_
  rw [Basis.repr_unitsSMul, ← zpow_neg, neg_neg, Units.smul_def, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, smul_eq_mul, ← mem_regular, ← ordGE_zero]
  constructor
  · intro h
    have h2 := mul_mem_ordGE (h1 (D i x)) h
    rwa [add_neg_cancel] at h2
  · intro h
    have h2 := mul_mem_ordGE (h1 (-D i x)) h
    rwa [← mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, one_mul, add_zero] at h2

variable [Fintype ι]

/-- Almost everywhere a sum of line bundles is the lattice of the basis. -/
theorem finite_setOf_lineSum_ne : {x | lineSum b D x ≠ basisLattice b x}.Finite := by
  refine (Set.finite_iUnion fun i => (D i).hasFiniteSupport).subset fun x hx => ?_
  by_contra hn
  simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hn
  refine hx (Submodule.ext fun v => forall_congr' fun i => ?_)
  rw [divisorLattice, hn i, neg_zero, ordGE_zero, mem_regular]

theorem isLatticeFamily_lineSum : IsLatticeFamily (lineSum b D) :=
  isLatticeFamily_of_exists_basis (fun x => by
    obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    exact ⟨_, lineSum_eq_basisLattice b D hπ0 hπ⟩) (finite_setOf_lineSum_ne b D)

/-- The order of a product. -/
theorem ord_prod {x : Place k K} {f : ι → K} (hf : ∀ i, f i ≠ 0) :
    ord x (∏ i, f i) = ∑ i, ord x (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ord_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      ord_mul x (hf i) (Finset.prod_ne_zero_iff.2 fun j _ => hf j), ih]

variable [IsAlgClosed k] [IsCurveField k K]

/-- **The degree of a sum of line bundles.** -/
theorem bundleDegree_lineSum : bundleDegree (lineSum b D) = ∑ i, degree (D i) := by
  classical
  choose π hπ0 hπ using fun x : Place k K => exists_ord_eq_one x
  obtain ⟨-, -, h⟩ := chi_eq b _ (fun x => lineSum_eq_basisLattice b D (hπ0 x) (hπ x))
    (finite_setOf_lineSum_ne b D)
  have h1 : ∀ x, -ord x (b.det (b.unitsSMul fun i => Units.mk0 (π x) (hπ0 x) ^ (-D i x))) =
      (∑ i, D i) x := fun x => by
    rw [Basis.det_unitsSMul_self, ord_prod fun i => Units.ne_zero _, ← Finset.sum_neg_distrib,
      Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ord_zpow, hπ, mul_one, neg_neg]
  rw [bundleDegree, h, finrank_eq_card_basis b, sub_sub_cancel_left, ← finsum_neg_distrib,
    finsum_congr h1, ← degree_sum]
  exact finsum_eq_sum_of_support_subset _ fun x hx => Finsupp.mem_support_iff.2 hx

namespace ReducedBasis

variable {L : Place k K → Submodule k V} (R : ReducedBasis L ι)

theorem sum_deg_le (hL : IsLatticeFamily L) : ∑ i, R.deg i ≤ bundleDegree L := by
  have := R.basis.finiteDimensional_of_finite
  refine (bundleDegree_lineSum R.basis R.divisor).ge.trans ?_
  refine sub_le_sub_right (chi_mono (isLatticeFamily_lineSum _ _) hL fun x v hv => ?_) _
  rw [← R.basis.sum_repr v]
  exact sum_mem fun i _ => R.smul_mem i x _ (hv i)

theorem bundleDegree_le (hL : IsLatticeFamily L) :
    bundleDegree L ≤ ∑ i, (R.deg i + degree R.defect) := by
  have := R.basis.finiteDimensional_of_finite
  refine le_trans ?_ ((bundleDegree_lineSum R.basis fun i => R.divisor i + R.defect).trans
    (Finset.sum_congr rfl fun i _ => degree_add _ _)).le
  exact sub_le_sub_right (chi_mono hL (isLatticeFamily_lineSum _ _) fun x v hv i =>
    R.repr_mem x v hv i) _

end ReducedBasis

end SatakeTheory.CoarseFunctor.Lambda
