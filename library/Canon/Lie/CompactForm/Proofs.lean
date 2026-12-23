/-
Adams operations in the representation ring of a semisimple Lie algebra: proof.
-/
import Canon.Lie.CompactForm.Statements
import Canon.Lemmas.FurtherTheory.CompactFormDifferential
import Canon.Lemmas.Lie.MatrixGroup.CompactForm
import Canon.Lemmas.Lie.TraceExp.AdamsIff
import Canon.Lemmas.Lie.HighestWeightCharacter.Expansion
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Canon.Lemmas.Lie.MatrixGroup.CompactFormExists

/-!
# Adams operations in the representation ring: proof

* `LieAlgebra.IsKilling.adamsOperation_highestWeightCharacter_proved`
-/

open LieModule Module
open scoped Matrix.Norms.L2Operator

namespace LieAlgebra.IsKilling

/-- Proof of `LieAlgebra.IsKilling.adamsOperation_highestWeightCharacter`.

Route: the source gives no proof; the standard one is followed. The characters are invariant under
the Weyl group (`LieAlgebra.IsKilling.coeff_highestWeightCharacter_reflection`), span the invariants
(`LieAlgebra.IsKilling.exists_eq_sum_smul_highestWeightCharacter`) and are independent
(`LieAlgebra.IsKilling.eq_of_sum_smul_highestWeightCharacter_eq`), hence the unique expansion
(`LieAlgebra.IsKilling.existsUnique_adamsOperation_highestWeightCharacter`); the irreducible modules
of dominant highest weight are finite-dimensional
(`LieAlgebra.IsKilling.exists_irreducible_highest_matrix`); the simply connected compact group
exists (`LieAlgebra.IsKilling.exists_isSimplyConnectedCompactForm`); Lie's second theorem integrates
them to the simply connected group
(`LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.exists_isHighestWeightRepresentation`), and the
character of a representation on the Cartan subalgebra is
`LieAlgebra.IsKilling.trace_exp_of_highest`. Departures: instead of the maximal torus of the compact
group and the conjugacy of its elements into it, the identity of traces passes from the Cartan
subalgebra to the algebra as an analytic identity invariant under inner automorphisms
(`LieAlgebra.IsKilling.adamsOperation_eq_sum_iff_trace_exp`) and from the exponentials to the group
by analytic continuation (`LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.forall_trace_pow_iff`).
-/
theorem adamsOperation_highestWeightCharacter_proved {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [IsKilling ℂ L] [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    [IsTriangularizable ℂ H L] (b : (rootSystem H).Base) (m : ℕ)
    (μ₀ : Dual ℂ H) (hμ₀ : IsDominantWeight H b μ₀) :
    (∃! c : Dual ℂ H →₀ ℤ, (∀ μ ∈ c.support, IsDominantWeight H b μ) ∧
        AddMonoidAlgebra.adamsOperation m (highestWeightCharacter H b μ₀) =
          c.sum fun μ a => a • highestWeightCharacter H b μ) ∧
      (∃ (N : ℕ) (G : Submonoid (Matrix (Fin N) (Fin N) ℂ))
        (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ), IsSimplyConnectedCompactForm G φ) ∧
      ∀ (N : ℕ) (G : Submonoid (Matrix (Fin N) (Fin N) ℂ))
        (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ), IsSimplyConnectedCompactForm G φ →
        (∀ μ : Dual ℂ H, IsDominantWeight H b μ →
          ∃ (k : ℕ) (π : G →* Matrix (Fin k) (Fin k) ℂ)
            (ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ),
            FurtherTheory.IsDifferentialRepresentation G φ π ρ ∧
              Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp π) ∧
              IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) ∧
        ∀ (k : Dual ℂ H → ℕ) (π : ∀ μ, G →* Matrix (Fin (k μ)) (Fin (k μ)) ℂ),
          (∀ μ, IsDominantWeight H b μ → ∃ ρ : L →ₗ[ℂ] Matrix (Fin (k μ)) (Fin (k μ)) ℂ,
            FurtherTheory.IsDifferentialRepresentation G φ (π μ) ρ ∧
              Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toMonoidHom.comp (π μ)) ∧
              IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) →
          ∀ c : Dual ℂ H →₀ ℤ, (∀ μ ∈ c.support, IsDominantWeight H b μ) →
            (AddMonoidAlgebra.adamsOperation m (highestWeightCharacter H b μ₀) =
                (c.sum fun μ a => a • highestWeightCharacter H b μ) ↔
              ∀ x : G, (π μ₀ (x ^ m)).trace = c.sum fun μ a => (a : ℂ) * (π μ x).trace) := by
  classical
  refine ⟨existsUnique_adamsOperation_highestWeightCharacter m hμ₀,
    exists_isSimplyConnectedCompactForm L, fun N G φ hG => ⟨fun μ hμ => ?_, fun k π hπ c hc => ?_⟩⟩
  · obtain ⟨k, ρ, hk, hρ, hirr, v, hv, hpos, hwt⟩ := exists_irreducible_highest_matrix H hμ
    obtain ⟨π, hπ⟩ := hG.exists_isHighestWeightRepresentation hk ρ hρ hirr hv hpos hwt
    exact ⟨k, π, FurtherTheory.exists_differential_of_highest hG hπ⟩
  have hdiff : ∀ μ, IsDominantWeight H b μ → ∃ ρ : L →ₗ[ℂ] Matrix (Fin (k μ)) (Fin (k μ)) ℂ,
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
        π μ ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ x)) ∧
      ∀ h : H, (NormedSpace.exp (ρ (h : L))).trace =
        (highestWeightCharacter H b μ).coeff.sum fun ν a => (a : ℂ) * Complex.exp (ν h) := by
    intro μ hμ
    obtain ⟨ρ, hdiff, -, hm⟩ := hπ μ hμ
    have hd := hdiff.map_exp
    obtain ⟨hρ, v, hv, hpos, hwt⟩ := hm.exists_matrix
    exact ⟨ρ, hρ, hd, fun h =>
      trace_exp_of_highest ρ hρ (fun _ hW => hm.eq_bot_or_eq_top hW) hv hpos hwt h⟩
  choose ρ hρ hd htr using hdiff
  let ρ' : ∀ μ, L →ₗ[ℂ] Matrix (Fin (k μ)) (Fin (k μ)) ℂ := fun μ =>
    if hμ : IsDominantWeight H b μ then ρ μ hμ else 0
  have hρ' : ∀ μ (hμ : IsDominantWeight H b μ), ρ' μ = ρ μ hμ := fun μ hμ => dif_pos hμ
  obtain ⟨K, hK, hspan⟩ := hG.exists_realForm
  rw [adamsOperation_eq_sum_iff_trace_exp H m (ρ μ₀ hμ₀) (hρ μ₀ hμ₀) _ (htr μ₀ hμ₀) c
      (highestWeightCharacter H b) k ρ' (fun μ hμ => by rw [hρ' μ (hc μ hμ)]; exact hρ μ _)
      (fun μ hμ => by rw [hρ' μ (hc μ hμ)]; exact htr μ _) K hspan]
  exact (hG.forall_trace_pow_iff c.support (fun μ => (c μ : ℂ)) m (π μ₀) (ρ μ₀ hμ₀)
    (hd μ₀ hμ₀) k π ρ' (fun μ hμ => by rw [hρ' μ (hc μ hμ)]; exact hd μ _) hK).symm

end LieAlgebra.IsKilling
