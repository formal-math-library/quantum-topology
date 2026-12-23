import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.IntegralRoots
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The trace of an operator with integral roots

An endomorphism of a finite-dimensional vector space over an algebraically closed field whose roots
are natural numbers has a natural number as its trace.

## Main results

* `SatakeTheory.CoarseFunctor.Point.exists_trace_eq_natCast`
-/

namespace SatakeTheory.CoarseFunctor.Point

/-- The operators `T - a` on an eigenvector. -/
theorem applyRoots_of_apply_eq_smul {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} {μ : K} {v : V} (h : T v = μ • v) (l : List ℤ) :
    applyRoots (T : V →+ V) l v = (l.map fun a : ℤ => μ - (a : K)).prod • v := by
  induction l generalizing v with
  | nil => simp [applyRoots]
  | cons a l ih =>
    have h' : T v - a • v = (μ - (a : K)) • v := by
      rw [h, sub_smul, Int.cast_smul_eq_zsmul]
    have := ih (v := (μ - (a : K)) • v) (by rw [map_smul, h, smul_comm])
    rw [List.map_cons, List.prod_cons, mul_comm, mul_smul, ← this, ← h']
    rfl

/-- **The trace of an operator whose roots are natural numbers** is a natural number. -/
theorem exists_trace_eq_natCast {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : Module.End K V) {l : List ℤ} (hl : ∀ a ∈ l, 0 ≤ a)
    (h : ∀ v, applyRoots (T : V →+ V) l v = 0) : ∃ n : ℕ, LinearMap.trace K V T = n := by
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine Multiset.sum_induction (fun x : K => ∃ n : ℕ, x = n) _ ?_ ⟨0, by simp⟩ fun μ hμ => ?_
  · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by simp⟩
  · obtain ⟨v, hv, hv0⟩ := ((T.hasEigenvalue_iff_isRoot_charpoly μ).2
      (Polynomial.isRoot_of_mem_roots hμ)).exists_hasEigenvector
    have := (applyRoots_of_apply_eq_smul (Module.End.mem_eigenspace_iff.1 hv) l).symm.trans (h v)
    obtain ⟨a, ha, h0⟩ := List.mem_map.1
      (List.prod_eq_zero_iff.1 ((smul_eq_zero.1 this).resolve_right hv0))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hl a ha)
    exact ⟨n, by simpa [sub_eq_zero] using h0⟩

end SatakeTheory.CoarseFunctor.Point
