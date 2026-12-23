import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Independence
import Mathlib.Algebra.FreeAlgebra

/-!
# The product-to-sum formula of Chebyshev polynomials in skew-commuting triples

For a skew-commuting triple at a unit `A` whose fourth power is a primitive `N`-th root of unity,
`T_N(a) T_N(b) = A^(N²) T_N(c) + A^(-N²) T_N(A ab - A² c)`, with `T_N` normalised by `T_0 = 2`.
-/

namespace Canon.IsSkewCommTriple

open Polynomial SkewCommModel

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- The defect of the product-to-sum formula. -/
noncomputable def defect (A : ℂˣ) (N : ℕ) (a b c : B) : B :=
  aeval a (Chebyshev.C ℂ (N : ℤ)) * aeval b (Chebyshev.C ℂ (N : ℤ)) -
    ((A : ℂ) ^ (N ^ 2) • aeval c (Chebyshev.C ℂ (N : ℤ)) +
      ((A⁻¹ : ℂˣ) : ℂ) ^ (N ^ 2) •
        aeval ((A : ℂ) • (a * b) - (A : ℂ) ^ 2 • c) (Chebyshev.C ℂ (N : ℤ)))

/-- The defect commutes with algebra homomorphisms. -/
lemma map_defect {B' : Type*} [Ring B'] [Algebra ℂ B'] (φ : B →ₐ[ℂ] B') (A : ℂˣ) (N : ℕ)
    (a b c : B) : φ (defect A N a b c) = defect A N (φ a) (φ b) (φ c) := by
  simp only [defect, map_sub, map_add, map_smul, map_mul, ← aeval_algHom_apply]

/-- A polynomial in three elements that vanishes in a family of triples with independent ordered
monomials vanishes in every triple. -/
theorem lift_eq_zero_of_family {ι G : Type*} [Ring G] [Algebra ℂ G] {A : ℂˣ}
    {α β γ : ι → G} (hG : ∀ p, IsSkewCommTriple A (α p) (β p) (γ p))
    (hind : LinearIndependent ℂ fun (e : ℕ × ℕ × ℕ) (p : ι) =>
      α p ^ e.1 * β p ^ e.2.1 * γ p ^ e.2.2) {w : FreeAlgebra ℂ (Fin 3)}
    (hzero : ∀ p, FreeAlgebra.lift ℂ ![α p, β p, γ p] w = 0) {a b c : B}
    (h : IsSkewCommTriple A a b c) : FreeAlgebra.lift ℂ ![a, b, c] w = 0 := by
  have h' : IsSkewCommTriple A (a, α) (b, β) (c, γ) := h.prod (pi hG)
  set Ψ := FreeAlgebra.lift ℂ ![(a, α), (b, β), (c, γ)]
  have hmem : Ψ w ∈ Algebra.adjoin ℂ ({(a, α), (b, β), (c, γ)} : Set (B × (ι → G))) := by
    clear hzero
    induction w using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | grade1 i => fin_cases i <;> exact Algebra.subset_adjoin (by simp [Ψ])
    | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  have hfst : (AlgHom.fst ℂ B (ι → G)).comp Ψ = FreeAlgebra.lift ℂ ![a, b, c] :=
    FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [Ψ])
  have hsnd : ∀ p, ((Pi.evalAlgHom ℂ (fun _ : ι => G) p).comp (AlgHom.snd ℂ B (ι → G))).comp Ψ =
      FreeAlgebra.lift ℂ ![α p, β p, γ p] := fun p =>
    FreeAlgebra.hom_ext (funext fun i => by fin_cases i <;> simp [Ψ])
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (h'.adjoin_subset_span_monomials hmem)
  have hl0 : l = 0 := by
    refine linearIndependent_iff.1 hind l (funext fun p => ?_)
    have hp := congrArg ((Pi.evalAlgHom ℂ (fun _ : ι => G) p).comp (AlgHom.snd ℂ B (ι → G))) hl
    rw [← AlgHom.comp_apply _ Ψ, hsnd, Finsupp.sum, map_sum] at hp
    simp only [map_smul, map_mul, map_pow] at hp
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    exact hp.trans (hzero p)
  rw [← hfst, AlgHom.comp_apply, ← hl, hl0, Finsupp.sum_zero_index, map_zero]

/-- The defect vanishes in every algebra once it vanishes in a family of triples in which the
ordered monomials are independent. -/
lemma defect_eq_zero_of_family {ι G : Type*} [Ring G] [Algebra ℂ G] {A : ℂˣ} {N : ℕ}
    {α β γ : ι → G} (hG : ∀ p, IsSkewCommTriple A (α p) (β p) (γ p))
    (hind : LinearIndependent ℂ fun (e : ℕ × ℕ × ℕ) (p : ι) =>
      α p ^ e.1 * β p ^ e.2.1 * γ p ^ e.2.2)
    (hzero : ∀ p, defect A N (α p) (β p) (γ p) = 0) {a b c : B}
    (h : IsSkewCommTriple A a b c) : defect A N a b c = 0 := by
  simpa [map_defect] using lift_eq_zero_of_family hG hind
    (w := defect A N (FreeAlgebra.ι ℂ (0 : Fin 3)) (FreeAlgebra.ι ℂ 1) (FreeAlgebra.ι ℂ 2))
    (fun p => by simpa [map_defect] using hzero p) h

/-- The product-to-sum formula for the Chebyshev polynomials of a skew-commuting triple: at a
primitive `N`-th root of unity `A⁴`, `T(a) T(b) = A^(N²) T(c) + A^(-N²) T(A ab - A² c)`. -/
theorem aeval_chebyshev_mul_aeval_chebyshev {A : ℂˣ} {a b c : B}
    (h : IsSkewCommTriple A a b c) {N : ℕ} (hN : 0 < N)
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    aeval a (Chebyshev.C ℂ (N : ℤ)) * aeval b (Chebyshev.C ℂ (N : ℤ)) =
      (A : ℂ) ^ (N ^ 2) • aeval c (Chebyshev.C ℂ (N : ℤ)) +
        ((A⁻¹ : ℂˣ) : ℂ) ^ (N ^ 2) •
          aeval ((A : ℂ) • (a * b) - (A : ℂ) ^ 2 • c) (Chebyshev.C ℂ (N : ℤ)) := by
  have hnorm : ‖(A : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := 4 * N) (by rw [pow_mul]; exact hA.pow_eq_one) (by omega)
  have ht : ∀ p : Param, 1 < ‖((p.1.1 : ℝ) : ℂ)‖ := fun p => by
    simpa [abs_of_pos (one_pos.trans p.1.2)] using p.1.2
  have hmodel : ∀ p : Param, IsSkewCommTriple A (paramA A p) (paramB A p) (paramC A p) := fun p =>
    isSkewCommTriple_model hnorm (ht p) (inv_mul_cancel₀ p.2.2)
  exact sub_eq_zero.1 (defect_eq_zero_of_family hmodel (linearIndependent_monomials hnorm)
    (fun p => sub_eq_zero.2 (model_identity hN hA hnorm (ht p) (hmodel p))) h)

end Canon.IsSkewCommTriple
