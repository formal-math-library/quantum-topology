/-
Sums of power series in the h-adic topology, in two forms.
-/
import Canon.Hadic.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.HAdicRMatrix
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Sums in the h-adic topology

The coefficients of a formal series with values in an algebra over `ℂ⟦X⟧` can be summed in the
completion of the algebra in two ways: along the partial sums of the series, or without order,
over larger and larger finite sets of indices.  The terms of a convergent series tend to zero in
the h-adic topology, so both give the same sums.

## Main results

* `SharedLemmasB.HadicSums.isHAdicSum_iff`: the two kinds of sums agree.
-/

namespace SharedLemmasB.HadicSums

open PowerSeries QuantumGroup

variable {V : Type*} [Ring V] [Algebra ℂ⟦X⟧ V]

/-- An element of the completion is a multiple of the `n`-th power of the variable exactly when its
image at level `n` is zero. -/
theorem exists_eq_smul_iff (n : ℕ) (w : AdicCompletion (Ideal.span {(X : ℂ⟦X⟧)}) V) :
    (∃ z, w = (X ^ n : ℂ⟦X⟧) • z) ↔ AdicCompletion.eval (Ideal.span {(X : ℂ⟦X⟧)}) V n w = 0 := by
  rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval ⟨{X}, by simp⟩,
    Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]

/-- An element of the completion is the sum of the coefficients of a formal series along its
partial sums exactly when it is their sum without order. -/
theorem isHAdicSum_iff (f : PowerSeries V)
    (y : AdicCompletion (Ideal.span {(X : ℂ⟦X⟧)}) V) :
    IsHAdicSum f y ↔
      Hadic.HasSum ℂ (fun m => AdicCompletion.of (Ideal.span {(X : ℂ⟦X⟧)}) V (coeff m f)) y := by
  have key (n : ℕ) (G : Finset ℕ) :
      (∃ z, y - ∑ m ∈ G, AdicCompletion.of (Ideal.span {(X : ℂ⟦X⟧)}) V (coeff m f) =
        (X ^ n : ℂ⟦X⟧) • z) ↔ AdicCompletion.eval (Ideal.span {(X : ℂ⟦X⟧)}) V n y =
          ∑ m ∈ G, (Ideal.span {(X : ℂ⟦X⟧)} ^ n • ⊤ : Submodule ℂ⟦X⟧ V).mkQ (coeff m f) := by
    rw [exists_eq_smul_iff, map_sub, sub_eq_zero, map_sum]
    rfl
  simp only [IsHAdicSum, Hadic.HasSum, key, map_sum]
  refine forall_congr' fun n => ⟨?_, ?_⟩
  · rintro ⟨N, hN⟩
    refine ⟨Finset.range N, fun G hG => ?_⟩
    rw [hN N le_rfl]
    refine Finset.sum_subset hG fun m _ hm => ?_
    have hm' : N ≤ m := by simpa using hm
    have h := (hN m hm').symm.trans (hN (m + 1) (hm'.trans (Nat.le_succ m)))
    rw [Finset.sum_range_succ] at h
    exact left_eq_add.1 h
  · rintro ⟨F, hF⟩
    refine ⟨F.sup id + 1, fun M hM => hF _ fun m hm => ?_⟩
    exact Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)).trans_le hM)

end SharedLemmasB.HadicSums
