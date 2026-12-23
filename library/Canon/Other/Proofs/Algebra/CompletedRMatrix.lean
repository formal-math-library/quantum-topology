import Canon.Other.Proofs.Algebra.CompletedTensorPower

/-!
# Universal R-matrices in completed tensor powers

A universal R-matrix of a topologically presented bialgebra: the algebra is a quotient of `A[[ℏ]]`,
its completed tensor powers are quotients of `A^{⊗n}[[ℏ]]` by ideals `J n`, and the axioms are
congruences modulo these ideals.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.HAdic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The exchange of the two factors of `A^{⊗2}[[ℏ]]`. -/
def flip : PowerSeries (⨂[k] _ : Fin 2, A) →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A) :=
  PowerSeries.mapAlgHom (placeLegs ⟨![1, 0], by decide⟩)

/-- The series `u₁₂` in three legs. -/
def leg12 : PowerSeries (⨂[k] _ : Fin 2, A) →ₐ[k] PowerSeries (⨂[k] _ : Fin 3, A) :=
  PowerSeries.mapAlgHom (placeLegs ⟨![0, 1], by decide⟩)

/-- The series `u₁₃` in three legs. -/
def leg13 : PowerSeries (⨂[k] _ : Fin 2, A) →ₐ[k] PowerSeries (⨂[k] _ : Fin 3, A) :=
  PowerSeries.mapAlgHom (placeLegs ⟨![0, 2], by decide⟩)

/-- The series `u₂₃` in three legs. -/
def leg23 : PowerSeries (⨂[k] _ : Fin 2, A) →ₐ[k] PowerSeries (⨂[k] _ : Fin 3, A) :=
  PowerSeries.mapAlgHom (placeLegs ⟨![1, 2], by decide⟩)

/-- The relations of a universal R-matrix for a comultiplication `Δ` given on `A`, read modulo
the ideals `J n` of the completed tensor powers `A^{⊗n}[[ℏ]]`: `R` is invertible,
`Δᵒᵖ(x) R = R Δ(x)`, `(Δ ⊗ id) R = R₁₃ R₂₃` and `(id ⊗ Δ) R = R₁₃ R₁₂`. Only these relations:
the laws of a Hopf algebra belong to `IsQuasitriangularHopf`, where `J n = ⊥`, and to the
presentations dividing by their relations. -/
def IsUniversalRMatrix (J : ∀ n, TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, A)))
    (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (R : PowerSeries (⨂[k] _ : Fin 2, A)) : Prop :=
  (∃ R', R * R' - 1 ∈ J 2 ∧ R' * R - 1 ∈ J 2) ∧
    (∀ x, flip (Δ x) * R - R * Δ x ∈ J 2) ∧
    extend (comulFirst Δ) R - leg13 R * leg23 R ∈ J 3 ∧
    extend (comulSecond Δ) R - leg13 R * leg12 R ∈ J 3

namespace IsUniversalRMatrix

variable {J : ∀ n, TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, A))}
  {Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)} {R : PowerSeries (⨂[k] _ : Fin 2, A)}

theorem isUnit (h : IsUniversalRMatrix J Δ R) : ∃ R', R * R' - 1 ∈ J 2 ∧ R' * R - 1 ∈ J 2 := h.1

theorem flip_comul_mul (h : IsUniversalRMatrix J Δ R) : ∀ x, flip (Δ x) * R - R * Δ x ∈ J 2 := h.2.1

theorem comul_first (h : IsUniversalRMatrix J Δ R) :
    extend (comulFirst Δ) R - leg13 R * leg23 R ∈ J 3 :=
  h.2.2.1

theorem comul_second (h : IsUniversalRMatrix J Δ R) :
    extend (comulSecond Δ) R - leg13 R * leg12 R ∈ J 3 :=
  h.2.2.2

end IsUniversalRMatrix

end Canon.HAdic

end
