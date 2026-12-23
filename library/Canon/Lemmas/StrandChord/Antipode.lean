/-
The antipode of the bialgebra of chord diagrams on strands.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Canon.Lemmas.StrandChord.Comul
import Canon.Lemmas.StrandChord.Lines

/-!
# The Hopf algebra of chord diagrams on strands

The bialgebra of chord diagrams is graded by the number of chords and its part of degree `0`
consists of the scalars, so it has an antipode.  In the convolution ring of its linear
endomorphisms the identity map is `1 - ν`, where `ν` kills the unit and the `k`-th power of `ν`
kills the classes of the diagrams with fewer than `k` chords; the antipode is the sum of the
powers of `ν`, a finite sum on the class of each diagram.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram TensorProduct WithConv

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The unit of the convolution ring of the linear endomorphisms of the bialgebra of chord
diagrams minus the identity map: it kills the unit and sends the class of a diagram with a
chord to its negative. -/
noncomputable def convDefect : WithConv (ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι) :=
  1 - toConv LinearMap.id

/-- The unit of the convolution ring minus the identity map kills the class of the diagram
without chords. -/
theorem convDefect_of_one : (convDefect R ι).ofConv (of R ι 1) = 0 := by
  show algebraMap R (ChordAlgebra R ι) (counit R ι (of R ι 1)) - of R ι 1 = 0
  rw [map_one, map_one, map_one, sub_self]

/-- The `k`-th convolution power of the unit minus the identity map kills the class of every
diagram with fewer than `k` chords. -/
theorem convDefect_pow_of (k : ℕ) :
    ∀ D : Diagram ι, D.degree < k → (convDefect R ι ^ k).ofConv (of R ι D) = 0 := by
  induction k with
  | zero => exact fun D h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro D hD
    rw [pow_succ']
    show LinearMap.mul' R (ChordAlgebra R ι) (TensorProduct.map (convDefect R ι).ofConv
      (convDefect R ι ^ k).ofConv (comul R ι (of R ι D))) = 0
    rw [comul_of, map_sum, map_sum]
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Finset.mem_powerset] at hC
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    by_cases hC0 : C = ∅
    · subst hC0
      rw [show ofRaw (∅ : Finset (Sym2 (ι × ℕ))) = 1 from rfl, convDefect_of_one, zero_mul]
    · have h1 : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC0)
      have h2 := Finset.card_sdiff_add_card_eq_card hC
      have h3 : (ofRaw (D.chords \ C)).degree < k := by
        rw [degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset)]
        unfold degree at hD
        omega
      rw [ih _ h3, mul_zero]

/-- The antipode of the bialgebra of chord diagrams: on the class of a diagram with `n` chords
it is the sum of the first `n + 1` convolution powers of the unit minus the identity map. -/
noncomputable def antipode : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι :=
  liftLinear R
    (fun D => (∑ i ∈ Finset.range (D.degree + 1), convDefect R ι ^ i).ofConv (of R ι D))
    fun T hT => by
      obtain ⟨D, p, q, r, hpq, rfl⟩ := hT.exists_eq_fourTerm
      simp only [degree_fourTerm]
      rw [← LinearMap.map_add, ← LinearMap.map_add, of_fourTerm R hpq r]

variable {ι}

/-- The antipode on the class of a diagram. -/
theorem antipode_of (D : Diagram ι) :
    antipode R ι (of R ι D) =
      (∑ i ∈ Finset.range (D.degree + 1), convDefect R ι ^ i).ofConv (of R ι D) :=
  liftLinear_of R _ _ D

/-- On the class of a diagram with fewer than `n` chords the antipode is the sum of the first
`n` convolution powers of the unit minus the identity map. -/
theorem sum_convDefect_pow_of {D : Diagram ι} {n : ℕ} (h : D.degree < n) :
    (∑ i ∈ Finset.range n, convDefect R ι ^ i).ofConv (of R ι D) = antipode R ι (of R ι D) := by
  rw [antipode_of, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt h), ofConv_add,
    LinearMap.add_apply, add_eq_left, ofConv_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi => convDefect_pow_of R ι i D ?_
  have := (Finset.mem_Ico.mp hi).1
  omega

variable (ι)

/-- The antipode is a left inverse of the identity map for the convolution product. -/
theorem mul_antipode_rTensor_comul :
    LinearMap.mul' R (ChordAlgebra R ι) ∘ₗ (antipode R ι).rTensor (ChordAlgebra R ι) ∘ₗ
        comul R ι =
      Algebra.linearMap R (ChordAlgebra R ι) ∘ₗ (counit R ι).toLinearMap := by
  refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
  have hid : toConv (LinearMap.id : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι) =
      1 - convDefect R ι := by
    unfold convDefect
    rw [sub_sub_cancel]
  have key : ((∑ i ∈ Finset.range (D.degree + 1), convDefect R ι ^ i) *
      toConv LinearMap.id).ofConv (of R ι D) =
        algebraMap R (ChordAlgebra R ι) (counit R ι (of R ι D)) := by
    rw [hid, geom_sum_mul_neg, ofConv_sub, LinearMap.sub_apply,
      convDefect_pow_of R ι _ D (Nat.lt_succ_self _), sub_zero]
    rfl
  show LinearMap.mul' R (ChordAlgebra R ι) ((antipode R ι).rTensor (ChordAlgebra R ι)
      (comul R ι (of R ι D))) = algebraMap R (ChordAlgebra R ι) (counit R ι (of R ι D))
  rw [← key]
  show _ = LinearMap.mul' R (ChordAlgebra R ι) (TensorProduct.map
    (∑ i ∈ Finset.range (D.degree + 1), convDefect R ι ^ i).ofConv LinearMap.id
    (comul R ι (of R ι D)))
  rw [comul_of, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have h1 : (ofRaw C).degree < D.degree + 1 := by
    rw [degree_ofRaw (D.isValid_chords.subset (Finset.mem_powerset.mp hC))]
    exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hC))
  rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    sum_convDefect_pow_of R h1]

/-- The antipode is a right inverse of the identity map for the convolution product. -/
theorem mul_antipode_lTensor_comul :
    LinearMap.mul' R (ChordAlgebra R ι) ∘ₗ (antipode R ι).lTensor (ChordAlgebra R ι) ∘ₗ
        comul R ι =
      Algebra.linearMap R (ChordAlgebra R ι) ∘ₗ (counit R ι).toLinearMap := by
  refine LinearMap.ext_on_range (span_range_of R) fun D => ?_
  have hid : toConv (LinearMap.id : ChordAlgebra R ι →ₗ[R] ChordAlgebra R ι) =
      1 - convDefect R ι := by
    unfold convDefect
    rw [sub_sub_cancel]
  have key : (toConv LinearMap.id *
      ∑ i ∈ Finset.range (D.degree + 1), convDefect R ι ^ i).ofConv (of R ι D) =
        algebraMap R (ChordAlgebra R ι) (counit R ι (of R ι D)) := by
    rw [hid, mul_neg_geom_sum, ofConv_sub, LinearMap.sub_apply,
      convDefect_pow_of R ι _ D (Nat.lt_succ_self _), sub_zero]
    rfl
  show LinearMap.mul' R (ChordAlgebra R ι) ((antipode R ι).lTensor (ChordAlgebra R ι)
      (comul R ι (of R ι D))) = algebraMap R (ChordAlgebra R ι) (counit R ι (of R ι D))
  rw [← key]
  show _ = LinearMap.mul' R (ChordAlgebra R ι) (TensorProduct.map LinearMap.id
    (∑ i ∈ Finset.range (D.degree + 1), convDefect R ι ^ i).ofConv
    (comul R ι (of R ι D)))
  rw [comul_of, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have h1 : (ofRaw (D.chords \ C)).degree < D.degree + 1 := by
    rw [degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset)]
    exact Nat.lt_succ_of_le (Finset.card_le_card Finset.sdiff_subset)
  rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    sum_convDefect_pow_of R h1]

/-- The algebra of chord diagrams is a Hopf algebra. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (ChordAlgebra R ι) where
  antipode := antipode R ι
  mul_antipode_rTensor_comul := mul_antipode_rTensor_comul R ι
  mul_antipode_lTensor_comul := mul_antipode_lTensor_comul R ι

/-- The antipode fixes the unit. -/
theorem antipode_one : antipode R ι 1 = 1 :=
  HopfAlgebra.antipode_one (R := R) (A := ChordAlgebra R ι)

variable {ι}

/-- The antipode sends the class of a diagram with one chord to its negative. -/
theorem antipode_of_of_degree_eq_one {D : Diagram ι} (h : D.degree = 1) :
    antipode R ι (of R ι D) = -of R ι D := by
  have h1 := LinearMap.congr_fun (mul_antipode_rTensor_comul R ι) (of R ι D)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    comul_of_of_degree_eq_one R h, map_add, map_add, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.mul'_apply, antipode_one, mul_one,
    one_mul, AlgHom.toLinearMap_apply, counit_of, if_neg (by rw [h]; exact one_ne_zero),
    map_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

end ChordAlgebra

end StrandChord
