/-
Adams' operations on the characters of type A through Schur functions.
-/
import Canon.Lemmas.RootSystem.TypeASchur
import Canon.Lemmas.SymmetricFunction.CompleteFunctions

/-!
# Plethysms of power sums and Adams' operations of type `A`

* `CartanDatum.mapDomain_nsmul_weylCharacter_eq_sum_of_adams_schur`: the coefficients of
  `ψ_m s_λ` in the Schur functions, restricted to the diagrams with at most `n + 1` rows, are
  coefficients of `ψ_m` of the character of `λ` in the characters of type `A_n`.
-/

namespace QuantumGroup

namespace CartanDatum

open JacobiTrudi Finset SymmetricFunction

variable {n : ℕ}

/-- The row lengths of a diagram decrease. -/
theorem antitone_rowLen (μ : YoungDiagram) : Antitone fun i : Fin (n + 1) => μ.rowLen i :=
  fun _ _ h => μ.rowLen_anti _ _ h

/-- The group ring has characteristic zero. -/
theorem charZero_weightGroupRing : CharZero (AddMonoidAlgebra ℤ (Fin n → ℤ)) :=
  ⟨fun a b h => by simpa using congrArg (AddMonoidAlgebra.lift ℤ ℤ (Fin n → ℤ) 1) h⟩

/-- The Schur function of a diagram in the `e^(ε_j)` is the character of its weight, and zero
beyond `n + 1` rows. -/
theorem map_schur_typeAExp (φ : MvPolynomial ℕ ℤ →+* AddMonoidAlgebra ℤ (Fin n → ℤ))
    (hφ : ∀ j, φ (MvPolynomial.X j) = completeHom (typeAExp n) (j + 1)) (μ : YoungDiagram) :
    φ (schur ℤ μ) = if μ.colLen 0 ≤ n + 1 then
      (typeA n).weylCharacter (typeAWeight n fun i => (μ.rowLen i : ℤ)) else 0 := by
  split_ifs with h
  · rw [map_schur φ (completeHom_zero _) hφ μ h,
      weylCharacter_typeAWeight_eq_jtDet (antitone_rowLen μ)]
  · exact map_schur_completeHom_eq_zero φ _ hφ μ (not_le.1 h)

/-- **Plethysm by a power sum gives Adams' operation.** -/
theorem mapDomain_nsmul_weylCharacter_eq_sum_of_adams_schur {m : ℕ} (hm : 0 < m)
    (P : ℕ → MvPolynomial ℕ ℤ)
    (hP : ∀ k : ℕ, ((k + 1 : ℕ) : MvPolynomial ℕ ℤ) * complete ℤ (k + 1 : ℕ) =
      ∑ i ∈ range (k + 1), P (i + 1) * complete ℤ (k - i : ℕ))
    (ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ) (hψ : ∀ k, ψ (P (k + 1)) = P (m * (k + 1)))
    {l : YoungDiagram} (hl : l.colLen 0 ≤ n + 1) (S : Finset YoungDiagram) (c : YoungDiagram → ℤ)
    (hc : ψ (schur ℤ l) = ∑ μ ∈ S, c μ • schur ℤ μ) :
    AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom m)
        ((typeA n).weylCharacter (typeAWeight n fun i => (l.rowLen i : ℤ))) =
      ∑ μ ∈ S with μ.colLen 0 ≤ n + 1,
        c μ • (typeA n).weylCharacter (typeAWeight n fun i => (μ.rowLen i : ℤ)) := by
  have := charZero_weightGroupRing (n := n)
  let φ : MvPolynomial ℕ ℤ →+* AddMonoidAlgebra ℤ (Fin n → ℤ) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun j => completeHom (typeAExp n) (j + 1)
  have hφ : ∀ j, φ (MvPolynomial.X j) = completeHom (typeAExp n) (j + 1) := fun j =>
    MvPolynomial.eval₂Hom_X' _ _ j
  have hψφ : ∀ j, (φ.comp ψ) (MvPolynomial.X j) =
      completeHom (fun a => typeAExp n a ^ m) (j + 1) := by
    intro j
    rw [RingHom.comp_apply, ← map_adams_eq_completeHom hm P hP ψ hψ φ _ hφ (j + 1),
      complete, if_neg (by omega), if_neg (by omega)]
    simp
  rw [mapDomain_nsmul_weylCharacter_typeAWeight m (antitone_rowLen l),
    ← map_schur (φ.comp ψ) (completeHom_zero _) hψφ l hl, RingHom.comp_apply, hc, map_sum,
    sum_filter]
  refine sum_congr rfl fun μ _ => ?_
  rw [map_zsmul, map_schur_typeAExp φ hφ]
  split_ifs <;> simp

end CartanDatum

end QuantumGroup
