import Canon.Other.Proofs.Lemmas.FiniteType.BraidUniversal.BlockRelations
import Canon.Other.Proofs.Lemmas.FiniteType.Series.GroupLike
import Mathlib.Algebra.Algebra.Opposite

/-!
# The antipode on series of horizontal chord diagrams

The antipode reads a horizontal chord diagram from the bottom and changes the sign of every chord.
On an associator of blocks of a Drinfeld series it gives the reversed associator, since the series
is group-like, and on a half-twist the opposite half-twist.

## Main definitions

* `Canon.HorizontalChordAlgebra.antipode`
* `Canon.HorizontalChordAlgebra.antipodeSeries`
-/

noncomputable section

namespace Canon

open Finset GradedCompletion

namespace HorizontalChordAlgebra

variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Negated chords of the opposite algebra satisfy the infinitesimal braid relations. -/
theorem isInfinitesimalBraidFamily_opNegChord :
    IsInfinitesimalBraidFamily fun i j : Fin m =>
      MulOpposite.op (-(chord i j : HorizontalChordAlgebra R m)) where
  symm i j := by rw [chord_comm]
  diag i := by simp
  disjoint _ _ hik hil hjk hjl := (commute_chord hik hil hjk hjl).neg_left.neg_right.op
  fourTerm _ hik hjk := by
    simpa [add_comm] using (commute_chord_add (R := R) hik hjk).neg_left.neg_right.op

/-- The antipode as an algebra map into the opposite algebra. -/
def antipodeHom : HorizontalChordAlgebra R m →ₐ[R] (HorizontalChordAlgebra R m)ᵐᵒᵖ :=
  lift _ isInfinitesimalBraidFamily_opNegChord

/-- The antipode: a word of chords is read backwards and each chord changes its sign. -/
def antipode : HorizontalChordAlgebra R m →ₗ[R] HorizontalChordAlgebra R m :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ antipodeHom.toLinearMap

/-- The antipode read off the map into the opposite algebra. -/
theorem antipode_eq_unop (x : HorizontalChordAlgebra R m) :
    antipode x = (antipodeHom x).unop :=
  rfl

/-- The antipode reverses products. -/
theorem antipode_mul (x y : HorizontalChordAlgebra R m) :
    antipode (x * y) = antipode y * antipode x := by
  simp [antipode_eq_unop]

/-- The antipode fixes the empty word. -/
@[simp]
theorem antipode_one : antipode (1 : HorizontalChordAlgebra R m) = 1 := by
  simp [antipode_eq_unop]

/-- The antipode negates a chord. -/
@[simp]
theorem antipode_chord (i j : Fin m) :
    antipode (chord i j : HorizontalChordAlgebra R m) = -chord i j := by
  simp [antipode_eq_unop, antipodeHom]

/-- The antipode preserves the number of chords. -/
theorem antipode_mem_degree {k : ℕ} {x : HorizontalChordAlgebra R m}
    (hx : x ∈ degree R m k) : antipode x ∈ degree R m k := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simpa [antipode_eq_unop] using SetLike.algebraMap_mem_graded (degree R m) r
  | add x y i _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | mem_mul z hz i x _ ih =>
    rw [antipode_mul, Nat.succ_eq_add_one]
    refine SetLike.mul_mem_graded ih ?_
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨u, v⟩, rfl⟩ := ha
      rw [antipode_chord]
      exact Submodule.neg_mem _ (chord_mem_degree_one u v)
    | zero => simp
    | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ _ iha

/-- The antipode on series, degree by degree. -/
def antipodeSeries : gradedCompletion (degree R m) →ₗ[R] gradedCompletion (degree R m) where
  toFun x := GradedCompletion.mk (fun k => antipode (component k x))
    fun k => antipode_mem_degree (component_mem k x)
  map_add' x y := GradedCompletion.ext fun k => by simp
  map_smul' r x := GradedCompletion.ext fun k => by simp

/-- The parts of the antipode of a series. -/
@[simp]
theorem component_antipodeSeries (x : gradedCompletion (degree R m)) (k : ℕ) :
    component k (antipodeSeries x) = antipode (component k x) := by
  simp [antipodeSeries]

/-- The antipode reverses products. -/
theorem antipodeSeries_mul (x y : gradedCompletion (degree R m)) :
    antipodeSeries (x * y) = antipodeSeries y * antipodeSeries x := by
  refine GradedCompletion.ext fun k => ?_
  simp only [component_antipodeSeries, component_mul, map_sum, antipode_mul]
  exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun p => by simp [add_comm]) fun p _ => rfl

/-- The antipode fixes the series one. -/
@[simp]
theorem antipodeSeries_one :
    antipodeSeries (1 : gradedCompletion (degree R m)) = 1 := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_antipodeSeries, component_one]
  split_ifs <;> simp

/-- The antipode commutes with powers. -/
theorem antipodeSeries_pow (x : gradedCompletion (degree R m)) (k : ℕ) :
    antipodeSeries (x ^ k) = antipodeSeries x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, antipodeSeries_mul, ih, ← pow_succ']

/-- The antipode commutes with strand maps. -/
theorem antipodeSeries_strandMapSeries (f : Fin n → Option (Fin m))
    (x : gradedCompletion (degree R m)) :
    antipodeSeries (strandMapSeries f x) = strandMapSeries f (antipodeSeries x) := by
  refine GradedCompletion.ext fun k => ?_
  simp only [component_antipodeSeries, component_strandMapSeries']
  refine congrArg MulOpposite.unop (AlgHom.congr_fun (algHom_ext
    (f := antipodeHom.comp (strandMap f)) (g := (strandMap f).op.comp antipodeHom) fun i j => ?_) _)
  apply MulOpposite.unop_injective
  simp only [AlgHom.comp_apply, strandMap_chord, blockChord]
  split_ifs with h
  · subst h; simp [antipodeHom]
  · simp [Finset.unop_sum, blockChord, h, ← antipode_eq_unop]

/-- The antipode of an evaluation of a power series is the evaluation at the antipode. -/
theorem antipodeSeries_evalSeries (x : gradedCompletion (degree R m)) (hx : component 0 x = 0)
    (f : PowerSeries R) :
    antipodeSeries (evalSeries x hx f) =
      evalSeries (antipodeSeries x) (by simp [hx]) f := by
  refine GradedCompletion.ext fun k => ?_
  simp [component_evalSeries, ← antipodeSeries_pow]

/-- The antipode negates the series of a chord. -/
@[simp]
theorem antipodeSeries_chordSeries (i j : Fin m) :
    antipodeSeries (chordSeries (R := R) i j) = (-1 : R) • chordSeries i j := by
  refine GradedCompletion.ext fun k => ?_
  rw [component_antipodeSeries, map_smul, chordSeries, component_of]
  split_ifs with h
  · rw [antipode_chord]; exact (neg_one_smul R (chord i j)).symm
  · simp

end HorizontalChordAlgebra

namespace FiniteType.StrandBlocks

open HorizontalChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ} {A B C : Finset (Fin m)}
  {Φ : FreeSeries R (Fin 2)}

omit [Algebra ℚ R] in
/-- A group-like series is inverse to its antipode, also after evaluation at chords. -/
theorem mul_antipodeSeries_onThreeStrands (hΦ : FreeSeries.IsGroupLike Φ) :
    onThreeStrands Φ * antipodeSeries (onThreeStrands Φ) = 1 := by
  let φ : FreeAlgebra R (Fin 2) →ₐ[R] HorizontalChordAlgebra R 3 :=
    FreeAlgebra.lift R ![chord 0 1, chord 1 2]
  have hS : ∀ a, antipode (φ a) = φ (FreeSeries.antipode a).unop := fun a =>
    congrArg MulOpposite.unop <| AlgHom.congr_fun (FreeAlgebra.hom_ext
      (f := antipodeHom.comp φ) (g := φ.op.comp FreeSeries.antipode) (funext fun i => by
        apply MulOpposite.unop_injective
        fin_cases i <;> simp [φ, FreeSeries.antipode, antipodeHom])) a
  have h1 : ∀ k, component k (1 : FreeSeries R (Fin 2)) =
      algebraMap R _ (FreeAlgebra.algebraMapInv (component k Φ)) := fun k => by
    rw [component_one]
    rcases k with _ | k
    · simp [hΦ.1]
    · rw [if_neg (Nat.succ_ne_zero k), FreeSeries.component_eq_sum, map_sum,
        Finset.sum_eq_zero fun f _ => ?_, map_zero]
      simp [List.ofFn_succ, FreeSeries.wordProd, FreeAlgebra.algebraMapInv]
  refine GradedCompletion.ext fun k => ?_
  rw [component_mul]
  calc ∑ p ∈ antidiagonal k,
      component p.1 (onThreeStrands Φ) * component p.2 (antipodeSeries (onThreeStrands Φ))
      = φ (∑ p ∈ antidiagonal k,
          component p.1 Φ * (FreeSeries.antipode (component p.2 Φ)).unop) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun p _ => by
          simp [component_onThreeStrands, map_mul, ← hS, φ]
    _ = φ (FreeSeries.convAntipode LinearMap.id (component k Φ)) := by
        rw [FreeSeries.convAntipode, LinearMap.comp_apply]
        simp [hΦ.2 k, map_sum]
    _ = component k 1 := by
        rw [(FreeSeries.convAntipode_spec _).1, ← h1, component_one, component_one]
        split_ifs <;> simp

variable (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- The antipode reverses an associator of blocks. -/
theorem antipodeSeries_assoc (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    antipodeSeries (assoc A B C Φ) = assoc C B A Φ := by
  have h := congrArg (strandMapSeries (blockMap A B C))
    (mul_antipodeSeries_onThreeStrands hΦ.isGroupLike)
  rw [map_mul, map_one, ← antipodeSeries_strandMapSeries] at h
  exact (left_inv_eq_right_inv (assoc_mul_rev hΦ hBC.symm hAC.symm hAB.symm) h).symm

omit hΦ

/-- The antipode negates the exponent of a half-twist. -/
theorem antipodeSeries_halfBraid (A B : Finset (Fin m)) (c : ℤ) :
    antipodeSeries (halfBraid (R := R) A B c) = halfBraid A B (-c) := by
  rw [halfBraid, expHalf, exp, antipodeSeries_evalSeries, halfBraid, expHalf, exp]
  refine evalSeries_congr ?_ _ _
  simp only [map_smul, pairChord, map_sum, antipodeSeries_chordSeries, ← Finset.smul_sum,
    smul_smul]
  simp

end FiniteType.StrandBlocks

end Canon

end
