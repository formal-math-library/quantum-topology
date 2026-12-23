/-
A finite flat quotient of a Boolean ring that is no complete intersection.
-/
import Canon.RingTheory.CompleteIntersection.NumericalCriterion
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Finiteness.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# A finite flat quotient of a Boolean ring that is no complete intersection

Every quotient of a ring of idempotents is flat.  In the ring `ℕ → ZMod 2` a maximal ideal that
contains all delta functions is not finitely generated, so the quotient field is a finite flat
object that cannot be cut out of a power series ring by as many relations as variables.

## Main results

* `Module.Flat.quotient_of_forall_mul_self`: quotients of a ring of idempotents are flat.
* `Algebra.exists_isFiniteFlat_not_isCompleteIntersection`: finite flatness does not imply
  complete intersection.
-/

open IsLocalRing

/-- Quotients of a ring all of whose elements are idempotent are flat. -/
theorem Module.Flat.quotient_of_forall_mul_self {R : Type*} [CommRing R]
    (h : ∀ r : R, r * r = r) (I : Ideal R) : Module.Flat R (R ⧸ I) := by
  refine of_forall_isTrivialRelation fun {l f x} hx => ?_
  choose y hy using fun i => Ideal.Quotient.mk_surjective (I := I) (x i)
  have hr : Ideal.Quotient.mk I (∑ i, f i * y i) = 0 := by
    rw [map_sum]; simpa [Algebra.smul_def, ← hy] using hx
  refine Module.isTrivialRelation_iff_vanishesTrivially.2 ?_
  refine ⟨1, fun i _ => (1 - ∑ j, f j * y j) * y i, fun _ => 1, fun i => ?_, fun _ => ?_⟩
  · simp [Algebra.smul_def, ← hy, hr]
  · simp only [smul_eq_mul]
    calc ∑ i, (1 - ∑ j, f j * y j) * y i * f i
        = (1 - ∑ j, f j * y j) * ∑ i, f i * y i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [sub_mul, one_mul, h, sub_self]

namespace Algebra

/-- A finite flat object need not be a complete intersection: the quotient of `ℕ → ZMod 2` by a
maximal ideal containing all delta functions is none. -/
theorem exists_isFiniteFlat_not_isCompleteIntersection :
    ∃ (O A : Type) (_ : CommRing O) (_ : CommRing A) (_ : Algebra O A),
      IsFiniteFlat O A ∧ ¬ IsCompleteIntersection O A := by
  have hidem : ∀ r : ℕ → ZMod 2, r * r = r := fun r => funext fun n => by
    simp only [Pi.mul_apply]; generalize r n = a; revert a; decide
  have hne : Ideal.span (Set.range fun j : ℕ => (Pi.single j 1 : ℕ → ZMod 2)) ≠ ⊤ := by
    intro htop
    obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1
      ((Ideal.eq_top_iff_one _).1 htop)
    obtain ⟨N, hN⟩ := c.support.finite_toSet.exists_notMem
    have := congrFun hc N
    simp only [Finsupp.sum, Finset.sum_apply, Pi.mul_apply, Pi.one_apply] at this
    rw [Finset.sum_eq_zero fun j hj => by
      rw [Pi.single_eq_of_ne (fun e : N = j => hN (e ▸ hj)), mul_zero]] at this
    exact zero_ne_one this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field ((ℕ → ZMod 2) ⧸ m) := Ideal.Quotient.field m
  refine ⟨ℕ → ZMod 2, (ℕ → ZMod 2) ⧸ m, inferInstance, inferInstance, inferInstance,
    { isLocalRing := inferInstance
      isNoetherianRing := inferInstance
      isAdicComplete := by rw [maximalIdeal_eq_bot]; infer_instance
      surjective_residue := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      finite := inferInstance
      flat := Module.Flat.quotient_of_forall_mul_self hidem m }, ?_⟩
  rintro ⟨-, n, f, ⟨φ⟩⟩
  let P := MvPowerSeries (Fin n) (ℕ → ZMod 2)
  have : Nontrivial (P ⧸ Ideal.span (Set.range f)) := φ.symm.toEquiv.nontrivial
  let J := Ideal.span (Set.range fun i => MvPowerSeries.constantCoeff (f i))
  have hJ : ∀ g ∈ Ideal.span (Set.range f), MvPowerSeries.constantCoeff g ∈ J := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Ideal.subset_span ⟨i, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact J.add_mem hx hy
    | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hx
  have halg : ∀ a, φ (Ideal.Quotient.mk m a) = Ideal.Quotient.mk _ (MvPowerSeries.C a) :=
    fun a => φ.commutes a
  -- the kernel of `O → A` is inside the ideal of constant coefficients of the relations
  have hmJ : m ≤ J := fun a ha => by
    simpa using hJ (MvPowerSeries.C a) (Ideal.Quotient.eq_zero_iff_mem.1
      (by rw [← halg, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]))
  -- that ideal is proper, so it is `m`, and its elements vanish together at some point
  have hJm : J = m := ((hm.eq_of_le ?_ hmJ)).symm
  swap
  · intro htop
    obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun ..).1 ((Ideal.eq_top_iff_one _).1 htop)
    have hu : IsUnit (∑ i, MvPowerSeries.C (r i) * f i : P) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sum]
      simp [hr]
    exact Ideal.Quotient.nontrivial_iff.1 this (Ideal.eq_top_of_isUnit_mem _
      (sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) hu)
  have hmem : ∀ i, Ideal.Quotient.mk m (MvPowerSeries.constantCoeff (f i)) = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.2 (hJm ▸ Ideal.subset_span ⟨i, rfl⟩)
  let u : ℕ → ZMod 2 := ∏ i, (1 - MvPowerSeries.constantCoeff (f i))
  have hu : Ideal.Quotient.mk m u = 1 := by simp [u, map_prod, hmem]
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    rw [show u = 0 from funext h, map_zero] at hu
    exact zero_ne_one hu
  have hker : J ≤ RingHom.ker (Pi.evalRingHom (fun _ : ℕ => ZMod 2) j) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, Pi.evalRingHom_apply]
    by_contra hc
    refine hj ?_
    simp only [u, Finset.prod_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have key : ∀ a : ZMod 2, a ≠ 0 → 1 - a = 0 := by decide
    exact key _ hc
  exact absurd (hker (hJm ▸ hle (Ideal.subset_span ⟨j, rfl⟩))) (by simp)

end Algebra
