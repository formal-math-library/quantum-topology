/-
Operators on a vector space over a field with a valuation that keep one of two lattices.
-/
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Operators that are nilpotent modulo the maximal ideal

A basis of a vector space over the fraction field of a valuation ring spans a lattice.  If an
operator keeps one lattice, then its characteristic polynomial has coefficients in the valuation
ring, so a small multiple that keeps another lattice is nilpotent there modulo the maximal ideal.

## Main result

* `ValuationSubring.exists_valuation_pow_lt_one`: the small multiple of the operator.
-/

open Module Polynomial Set Submodule

namespace ValuationSubring

variable {F : Type*} [Field F] {𝒱 : ValuationSubring F} {M : Type*} [AddCommGroup M] [Module F M]
  {n : ℕ} {b e₀ e : Basis (Fin n) F M} {z : F}

/-- The lattice of a basis consists of the vectors with coordinates in the valuation ring. -/
theorem mem_span_range_iff {x : M} : x ∈ span 𝒱 (range b) ↔ ∀ j, b.repr x j ∈ 𝒱 := by
  simp [Basis.mem_span_iff_repr_mem]

theorem smul_mem_of_mem {Λ : Submodule 𝒱 M} {f : F} (hf : f ∈ 𝒱) {x : M} (hx : x ∈ Λ) : f • x ∈ Λ :=
  Λ.smul_mem ⟨f, hf⟩ hx

/-- Small multiples of the vectors of a lattice have small coordinates. -/
theorem valuation_repr_smul_lt_one (hz : 𝒱.valuation z < 1) {x : M} (hx : x ∈ span 𝒱 (range b))
    (j : Fin n) : 𝒱.valuation (b.repr (z • x) j) < 1 := by
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  exact mul_lt_one_of_lt_of_le hz ((𝒱.valuation_le_one_iff _).2 (mem_span_range_iff.1 hx j))

/-- Linear maps that carry a basis into a lattice carry the lattice of the basis into it. -/
theorem apply_mem_span (T : End F M) {Λ : Submodule 𝒱 M} (hT : ∀ i, T (b i) ∈ Λ) {x : M}
    (hx : x ∈ span 𝒱 (range b)) : T x ∈ Λ :=
  (span_le (p := Λ.comap (T.restrictScalars 𝒱))).2 (range_subset_iff.2 hT) hx

/-- A small multiple of an operator that keeps a lattice is nilpotent on another one, modulo the
maximal ideal. -/
theorem exists_valuation_pow_lt_one {A : End F M} (hA : ∀ i j, e.repr (A (e i)) j ∈ 𝒱)
    (hz : 𝒱.valuation z < 1) (h : ∀ i j, z * e₀.repr (A (e₀ i)) j ∈ 𝒱) :
    ∃ N : ℕ, ∀ i j, 𝒱.valuation (e₀.repr (((z • A) ^ N) (e₀ i)) j) < 1 := by
  have := Module.Finite.of_basis e
  have hc (k : ℕ) : A.charpoly.coeff k ∈ 𝒱 := by
    let B : Matrix (Fin n) (Fin n) 𝒱 := fun j i => ⟨e.repr (A (e i)) j, hA i j⟩
    have hB : B.map 𝒱.subtype = LinearMap.toMatrix e e A := by
      ext j i
      exact (LinearMap.toMatrix_apply e e A j i).symm
    rw [← LinearMap.charpoly_toMatrix A e, ← hB, Matrix.charpoly_map, coeff_map]
    exact (B.charpoly.coeff k).2
  have hT : MapsTo (z • A) (span 𝒱 (range e₀)) (span 𝒱 (range e₀)) := fun x hx =>
    apply_mem_span _ (fun i => mem_span_range_iff.2 fun j => by simpa using h i j) hx
  have hn : A ^ n = -∑ k ∈ Finset.range n, A.charpoly.coeff k • A ^ k := by
    have h1 := A.aeval_self_charpoly
    have h2 : A.charpoly.natDegree = n := by
      rw [A.charpoly_natDegree, finrank_eq_card_basis e, Fintype.card_fin]
    rw [aeval_eq_sum_range, Finset.sum_range_succ, A.charpoly_monic.coeff_natDegree, one_smul,
      h2] at h1
    exact eq_neg_of_add_eq_zero_right h1
  refine ⟨n, fun i => ?_⟩
  have h1 : ((z • A) ^ n) (e₀ i) = z • -∑ k ∈ Finset.range n,
      (z ^ (n - 1 - k) * A.charpoly.coeff k) • ((z • A) ^ k) (e₀ i) := by
    rw [smul_pow, hn]
    simp only [smul_neg, Finset.smul_sum, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_pow, smul_smul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k hk => congrArg (· • _) ?_)
    have h2 : n = n - 1 - k + k + 1 := by
      have := Finset.mem_range.1 hk
      omega
    nth_rw 1 [h2]
    ring
  rw [h1]
  have hz' : z ∈ 𝒱 := (𝒱.valuation_le_one_iff z).1 hz.le
  refine valuation_repr_smul_lt_one hz (Submodule.neg_mem _ (sum_mem fun k _ => ?_))
  exact smul_mem_of_mem (𝒱.mul_mem _ _ (pow_mem hz' _) (hc k))
    (End.pow_apply (z • A) k _ ▸ hT.iterate k (subset_span (mem_range_self i)))

end ValuationSubring
