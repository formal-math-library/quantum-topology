import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Coefficient
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Words
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Weight pieces against Bott–Samelson modules

Over a field a weight piece of the algebra on divided powers is no larger than the piece of the
same content of the Bott–Samelson module of a long word in the weight `ν` itself: the matrix
coefficients of the functionals on it separate them.

## Main statements

* `Canon.DividedPresentation.exists_finrank_weightPiece_le`: the bound.
-/

noncomputable section

namespace Canon

open Finset MvPolynomial BottSamelson

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k]

namespace DividedPresentation

/-- The piece of a content of a submodule of the coordinate ring is finite dimensional. -/
instance finite_comap_weightedHomogeneous {n : ℕ} (w : Fin n → I) (ν : I →₀ ℕ)
    (N : Submodule k (MvPolynomial (Fin n) k)) :
    Module.Finite k ((weightedHomogeneousSubmodule k (letterWeight w) ν).comap N.subtype) := by
  let S := Submodule.span k ((fun m => monomial m (1 : k)) ''
    (contentExponents w ν : Set (Fin n →₀ ℕ)))
  have : Module.Finite k S :=
    Module.Finite.span_of_finite k ((contentExponents w ν).finite_toSet.image _)
  have hle : ∀ P : (weightedHomogeneousSubmodule k (letterWeight w) ν).comap N.subtype,
      (P.1.1 : MvPolynomial (Fin n) k) ∈ S := fun P => by
    rw [P.1.1.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [← mul_one (coeff m P.1.1), ← smul_eq_mul, ← smul_monomial]
    exact S.smul_mem _ (Submodule.subset_span
      ⟨m, mem_contentExponents.2 (P.2 (mem_support_iff.1 hm)), rfl⟩)
  exact Module.Finite.of_injective
    ((N.subtype ∘ₗ Submodule.subtype _).codRestrict S hle)
    fun P Q h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))

/-- A weight piece is no larger than that of a Bott–Samelson module. -/
theorem exists_finrank_weightPiece_le (C : GeneralizedCartanMatrix I) (ν : I →₀ ℕ) :
    ∃ (n : ℕ) (w : Fin n → I),
      Module.finrank k (weightPiece C k ν) ≤ Module.finrank k
        ((weightedHomogeneousSubmodule k (letterWeight w) ν).comap
          (bottSamelson (R := k) C (fun i => (ν i : ℤ)) w).subtype) := by
  obtain ⟨n, w, hw⟩ := exists_word_weightPiece_le (C := C) (R := k) ν
  refine ⟨n, w, ?_⟩
  let P : DividedPresentation C k →ₗ[k] weightPiece C k ν :=
    (weightProj C k ν).codRestrict _ (weightProj_mem ν)
  let g : Module.Dual k (weightPiece C k ν) →ₗ[k] MvPolynomial (Fin n) k :=
    coefficientMap w ν ∘ₗ LinearMap.lcomp k k P
  have hP : ∀ ξ : Module.Dual k (weightPiece C k ν),
      ∀ u ∈ integrableKernel C k (fun i => ν i), LinearMap.lcomp k k P ξ u = 0 := fun ξ u hu => by
    rw [LinearMap.lcomp_apply, show P u = 0 from
      Subtype.ext (weightProj_eq_zero_of_mem_integrableKernel (fun _ => le_rfl) hu), map_zero]
  let f : Module.Dual k (weightPiece C k ν) →ₗ[k]
      (weightedHomogeneousSubmodule k (letterWeight w) ν).comap
        (bottSamelson (R := k) C (fun i => (ν i : ℤ)) w).subtype :=
    (g.codRestrict _ fun ξ =>
      coefficientMap_mem_bottSamelson (fun i => ν i) w ν (hP ξ)).codRestrict _
        fun ξ => isWeightedHomogeneous_coefficientMap w ν _
  have hf : Function.Injective f := fun ξ η h => by
    have h' : g ξ = g η := congrArg (fun z => (z.1.1 : MvPolynomial (Fin n) k)) h
    refine LinearMap.ext fun u => ?_
    have key : Submodule.span k ((fun b : Fin n →₀ ℕ => (List.ofFn fun j =>
        (x (w j) (b j) : DividedPresentation C k)).prod) ''
          {b | ∑ j, Finsupp.single (w j) (b j) = ν}) ≤
        LinearMap.eqLocus (ξ ∘ₗ P) (η ∘ₗ P) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      have h2 := congrArg (coeff b) h'
      have hb' : Finsupp.weight (letterWeight w) b = ν := by
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
        simpa [letterWeight] using hb
      simpa [g, coeff_coefficientMap, hb', wordProd] using h2
    have hPu : P u.1 = u := Subtype.ext (weightProj_of_mem u.2)
    simpa [hPu] using key (hw u.2)
  rw [← Subspace.dual_finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective hf

end DividedPresentation

end Canon

end
