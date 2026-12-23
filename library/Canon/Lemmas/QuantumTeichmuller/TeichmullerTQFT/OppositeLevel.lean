import Canon.Lemmas.QuantumTeichmuller.Admissible.Operations
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.DisjointUnion
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate
import Canon.QuantumTeichmuller.TeichmullerTQFT

/-!
# The level of the opposite triangulation

Andersen and Kashaev multiply the partition function of a leveled shaped triangulation `(X, ℓ)` by
the phase `exp (iπℓ / (4ℏ))`.  The opposite orientation conjugates the partition function, and so
this phase too: the opposite of `(X, ℓ)` has the level `-ℓ`.  If it kept the level `ℓ`, then no
assignment with the tetrahedral value would take opposites to adjoints.

## Main results

* `QuantumTeichmuller.leveledPartitionFunction_reverse_eq_conj_iff`
* `QuantumTeichmuller.not_forall_reverse_eq_conj_of_sameLevel`
-/

open QuantumTeichmuller.OrderedTriangulation
open scoped SchwartzMap ComplexConjugate

namespace QuantumTeichmuller

variable {b : ℂ} {Q : ℝ}

/-- Let `ℏ = Q ^ (-2)` with `Q = b + b⁻¹ > 0`.  For tetrahedra without gluings the value of the
opposite, with the *same* level `ℓ`, is the adjoint value only if `ℓ` is an integral multiple
of `4ℏ`. -/
theorem leveledPartitionFunction_reverse_eq_conj_iff (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {X : OrderedTriangulation} (hX : ∀ s, X.partner s = s) (α : X.Shape) (ℓ : ℝ) :
    (∀ (φ : 𝓢(X.reverse.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)),
      (∀ x, ψ x = conj (φ x)) →
      leveledPartitionFunction b α.reverse ℓ φ = conj (leveledPartitionFunction b α ℓ ψ)) ↔
      ∃ n : ℤ, ℓ = 4 * (Q ^ 2)⁻¹ * n := by
  have hQ' : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hQ.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  set θ : ℂ := Real.pi * Complex.I * ℓ * (b + b⁻¹) ^ 2 / 4 with hθ
  have hconj : conj (Complex.exp θ) = Complex.exp (-θ) := by
    rw [← Complex.exp_conj, hθ, hb]
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring_nf
  have hphase : Complex.exp θ = Complex.exp (-θ) ↔ ∃ n : ℤ, ℓ = 4 * (Q ^ 2)⁻¹ * n := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun n => ?_
    rw [hθ, hb, ← Complex.ofReal_inj]
    push_cast
    constructor <;> intro h
    · field_simp
      have h' : (Real.pi * Complex.I) * (ℓ * Q ^ 2) = (Real.pi * Complex.I) * (4 * n) := by
        linear_combination 2 * h
      exact mul_left_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero) h'
    · rw [h]
      field_simp
      ring
  have hrev := fun φ ψ => α.partitionFunction_reverse_of_isNondegenerate hQ hb
    (isAdmissible_of_partner_eq hX).isNondegenerate φ ψ
  rw [← hphase]
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := Shape.exists_partitionFunction_ne_zero (X := X.reverse) hX hQ hb α.reverse
    set ψ : 𝓢(X.BoundaryFace → ℝ, ℂ) :=
      SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ
    have e := h φ ψ fun _ => rfl
    rw [leveledPartitionFunction, leveledPartitionFunction, map_mul, hconj,
      ← hrev φ ψ fun _ => rfl] at e
    exact mul_right_cancel₀ hφ e
  · intro h φ ψ hψ
    rw [leveledPartitionFunction, leveledPartitionFunction, map_mul, hconj, hrev φ ψ hψ, ← h]

/-- **The opposite of level `ℓ` does not have the level `ℓ`.**  An assignment with the value
`exp (iπℓ / (4ℏ)) Z` at one tetrahedron of level `ℓ` does not take the opposite of an admissible
leveled shaped triangulation, with the same level, to the adjoint. -/
theorem not_forall_reverse_eq_conj_of_sameLevel (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ)
    (hG : ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), Fintype.card X.Tet = 1 →
      (∀ s, X.partner s = s) → ∀ φ, G X α ℓ φ = leveledPartitionFunction b α ℓ φ) :
    ¬ ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ), X.IsAdmissible →
      ∀ (φ : 𝓢(X.reverse.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)),
        (∀ x, ψ x = conj (φ x)) → G X.reverse α.reverse ℓ φ = conj (G X α ℓ ψ) := by
  intro h
  let X : OrderedTriangulation :=
    { Tet := Fin 1
      sign := fun _ => 1
      partner := id
      partner_involutive := fun _ => rfl
      sign_partner := fun _ h => absurd rfl h }
  let α : X.Shape := ⟨fun _ _ => Real.pi / 3, fun _ _ => by positivity, fun _ => by simp; ring⟩
  obtain ⟨n, hn⟩ := (leveledPartitionFunction_reverse_eq_conj_iff hQ hb (X := X) (fun _ => rfl) α
    (2 * (Q ^ 2)⁻¹)).1 fun φ ψ hψ => by
      rw [← hG X.reverse α.reverse _ (Fintype.card_fin 1) fun _ => rfl,
        ← hG X α _ (Fintype.card_fin 1) fun _ => rfl]
      exact h X α _ (isAdmissible_of_partner_eq fun _ => rfl) φ ψ hψ
  have h2 : (2 : ℝ) * n = 1 := by
    have := inv_pos.2 (pow_pos hQ 2)
    refine mul_left_cancel₀ this.ne' ?_
    linarith
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

end QuantumTeichmuller
