/-
Matrix representations of Lusztig's quantum group with the binomials of the whole torus.
-/
import Canon.Lemmas.QuantumGroup.FullForm.Coproduct
import Canon.Lemmas.QuantumGroup.FullForm.Weights
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionCoeff

/-!
# Matrix representations of Lusztig's quantum group

* `QuantumGroup.LusztigUq.exists_matrixRep`: a matrix representation of the restricted quantum
  group whose basis vectors have integral weights extends to Lusztig's quantum group.
* `QuantumGroup.LusztigUq.kronRep_binom`: the binomials of the torus on a tensor product.
-/

noncomputable section

open Matrix
open scoped Kronecker TensorProduct

namespace QuantumGroup.LusztigUq

open QuiverFrobenius Uq

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
  {m : Type*} [Fintype m] [DecidableEq m] {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix representation of the restricted quantum group whose basis vectors have integral
weights `x` extends to Lusztig's quantum group, with diagonal binomials of the torus. -/
theorem exists_matrixRep (ρ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Matrix m m ℂ) (x : m → Λ)
    (hK : ∀ μ, ρ (RestrictedUq.K G.latticeDatum ℂ q μ) =
      diagonal fun a => ((q ^ μ (x a) : ℂˣ) : ℂ))
    (hk : ∀ i c t, ρ (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) =
      diagonal fun a => qBinomialInt (q ^ G.cartan.d i) (G.coroot i (x a) + c) t)
    (hE : ∀ i r a b, ρ (RestrictedUq.E G.latticeDatum ℂ q i r) a b ≠ 0 →
      x a = x b + r • G.root i)
    (hF : ∀ i r a b, ρ (RestrictedUq.F G.latticeDatum ℂ q i r) a b ≠ 0 →
      x a = x b - r • G.root i) :
    ∃ Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] Matrix m m ℂ,
      (∀ u, Φ (ofRestricted G.latticeDatum q u) = ρ u) ∧
        ∀ μ t, Φ (binom G.latticeDatum q μ t) = diagonal fun a => qBinomialInt q (μ (x a)) t := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  let := laurentAlgebra q (Matrix m m ℂ)
  have : IsScalarTower (genericLaurent ℚ) ℂ (Matrix m m ℂ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose χ χK χb χr using exists_value G q
  let f₀ : torusForm (genericLaurent ℚ) (genericParameter ℚ) G.latticeDatum →ₐ[genericLaurent ℚ]
      Matrix m m ℂ := ((diagonalAlgHom ℂ).restrictScalars (genericLaurent ℚ)).comp
        (AlgHom.pi fun a => χ (x a))
  have hf₀ : ∀ t, f₀ t = diagonal fun a => χ (x a) t := fun t => rfl
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_algHom ρ f₀
    (fun μ => by rw [hK, hf₀]; simp only [χK])
    (fun i c t => by rw [hk, hf₀]; simp only [χr])
    (fun i r μ c t => by
      ext a b
      rw [hf₀, hf₀, diagonal_mul, mul_diagonal, mul_comm]
      by_cases h : ρ (RestrictedUq.E G.latticeDatum ℂ q i r) a b = 0
      · rw [h, zero_mul, zero_mul]
      · rw [χb, χb, hE i r a b h, ReductiveDatum.latticeDatum_pairing, map_add, map_nsmul,
          nsmul_eq_mul, mul_comm (r : ℤ), add_right_comm, add_assoc (μ (x b))])
    (fun i r μ c t => by
      ext a b
      rw [hf₀, hf₀, diagonal_mul, mul_diagonal, mul_comm]
      by_cases h : ρ (RestrictedUq.F G.latticeDatum ℂ q i r) a b = 0
      · rw [h, zero_mul, zero_mul]
      · rw [χb, χb, hF i r a b h, ReductiveDatum.latticeDatum_pairing, map_sub, map_nsmul,
          nsmul_eq_mul, mul_comm (r : ℤ), sub_eq_add_neg, add_right_comm, add_assoc (μ (x b))])
  exact ⟨Φ, hΦ, fun μ t => by rw [hΦ', hf₀]; simp only [χb, add_zero]⟩

/-- The binomials of the torus act on a tensor product by the sums of the weights. -/
theorem kronRep_binom {Φ : LusztigUq G.latticeDatum q →ₐ[ℂ] Matrix m m ℂ}
    {Ψ : LusztigUq G.latticeDatum q →ₐ[ℂ] Matrix n n ℂ} {x : m → ℤ} {y : n → ℤ} {μ : Λ →+ ℤ}
    (hΦ : Φ (K G.latticeDatum q μ) = diagonal fun a => ((q ^ x a : ℂˣ) : ℂ))
    (hΨ : Ψ (K G.latticeDatum q (-μ)) = diagonal fun a => ((q ^ (-y a) : ℂˣ) : ℂ))
    (hΦ' : ∀ t, Φ (binom G.latticeDatum q μ t) = diagonal fun a => qBinomialInt q (x a) t)
    (hΨ' : ∀ t, Ψ (binom G.latticeDatum q μ t) = diagonal fun a => qBinomialInt q (y a) t)
    (t : ℕ) : kronRep Φ Ψ (binom G.latticeDatum q μ t) =
      diagonal fun a => qBinomialInt q (x a.1 + y a.2) t := by
  rw [kronRep_of_comul _ _ _ _ _ (comul_binom G.latticeDatum q μ t)]
  simp only [map_mul, map_pow, hΦ, hΨ, hΦ', hΨ', diagonal_pow, diagonal_mul_diagonal,
    diagonal_kronecker_diagonal]
  ext a b
  rw [Matrix.sum_apply]
  rcases eq_or_ne a b with rfl | h
  · simp only [diagonal_apply_eq, Pi.pow_apply]
    rw [qBinomialInt_add]
    simp only [_root_.zpow_neg]
  · simp [diagonal_apply_ne _ h]

end QuantumGroup.LusztigUq

end
