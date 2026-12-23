/-
The averages of endomorphisms of a representation with scalar endomorphisms.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Average
import Canon.Lemmas.StatementNotions.SmallHopf.PointFunctional
import Canon.Lemmas.StatementNotions.SmallHopf.RadicalAverage

/-!
# Averages are quantum traces

Let only the scalars commute with a representation of a unimodular Hopf algebra, whose antipode has
an inner square.  Then the average of an endomorphism under an integral is its quantum trace, up to
a constant.

* `StatementNotions.SmallHopf.exists_conjMap_eq_trace`: for Hopf algebras.
* `StatementNotions.SmallHopf.exists_conjMap_eq_quantumTrace`: for the small quantum group.
-/

open Coalgebra TensorProduct ChainFactorization QuantumGroup

noncomputable section

namespace StatementNotions.SmallHopf

section Hopf

variable {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]

open HopfAlgebra (antipode)

/-- **Averages are quantum traces**: if only the scalars commute with `ρ` and `S²` is conjugation by
`u`, then the average of `y` under an integral is a multiple of the trace of `u⁻¹ y`. -/
theorem exists_conjMap_eq_trace [CharZero k] [Module.Finite k H] [Module.Finite k V]
    (ρ : H →ₐ[k] Module.End k V) {t : H} (hl : Hopf.IsLeftIntegral k t)
    (hr : Hopf.IsRightIntegral k t) {u u' : H} (hu : u * u' = 1) (hu' : u' * u = 1)
    (hS : ∀ h : H, antipode k (antipode k h) = u * h * u')
    (hρ : ∀ f : Module.End k V, (∀ h, Commute f (ρ h)) → ∃ c : k, f = c • 1)
    (h1 : ∃ f, conjMap ρ t f = 1) :
    ∃ c : k, c ≠ 0 ∧ ∀ y, conjMap ρ t y = (c * LinearMap.trace k V (ρ u' * y)) • 1 := by
  cases subsingleton_or_nontrivial V
  · exact ⟨1, one_ne_zero, fun y => Subsingleton.elim _ _⟩
  have hd : (Module.finrank k V : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  obtain ⟨b, hb, hb'⟩ := exists_transpose ρ hl 1
  obtain ⟨c, hc⟩ := hρ (b * ρ u) fun h => by
    have h2 : b * ρ u * ρ h * ρ u' = ρ h * b := by
      rw [← hb', hS, map_mul, map_mul, mul_assoc, mul_assoc, mul_assoc]
    calc b * ρ u * ρ h = b * ρ u * ρ h * (ρ u' * ρ u) := by rw [← map_mul, hu', map_one, mul_one]
      _ = ρ h * (b * ρ u) := by rw [← mul_assoc, h2, mul_assoc]
  have hbc : b = c • ρ u' := by
    rw [← mul_one b, ← map_one ρ, ← hu, map_mul, ← mul_assoc, hc, smul_mul_assoc, one_mul]
  have hy (y : Module.End k V) : conjMap ρ t y =
      ((Module.finrank k V : k)⁻¹ * c * LinearMap.trace k V (ρ u' * y)) • 1 := by
    obtain ⟨s, hs⟩ := hρ _ fun h => commute_conjMap ρ hr y h
    have h3 := hb y
    rw [mul_one, hs, map_smul, LinearMap.trace_one, hbc, mul_smul_comm, map_smul, smul_eq_mul,
      smul_eq_mul, LinearMap.trace_mul_comm] at h3
    rw [hs, mul_assoc, ← h3, mul_left_comm, inv_mul_cancel₀ hd, mul_one]
  refine ⟨_, fun h0 => ?_, hy⟩
  obtain ⟨f, hf⟩ := h1
  rw [hy, h0, zero_mul, zero_smul] at hf
  exact zero_ne_one hf

end Hopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- The averages on an object on which only the scalars commute with the small quantum group are
quantum traces. -/
theorem exists_conjMap_eq_quantumTrace {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    {t : SmallHopf G q} (hl : Hopf.IsLeftIntegral ℂ t) (hr : Hopf.IsRightIntegral ℂ t)
    {L : FreeLusztigRep G ℂ q}
    (hL : ∀ f : Module.End ℂ L.obj.V, (∀ h, Commute f (rep L h)) → ∃ c : ℂ, f = c • 1)
    (h1 : ∃ f, conjMap (rep L) t f = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, conjMap (rep L) t y = (c * quantumTrace μ L y) • 1 :=
  exists_conjMap_eq_trace (rep L) hl hr (K_mul_K_neg μ)
    (by simpa using K_mul_K_neg (G := G) (q := q) (-μ)) hμ hL h1

end StatementNotions.SmallHopf
