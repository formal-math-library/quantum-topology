import Canon.Lemmas.SatakeTheory.PinningPart2.CofinalBorel

/-!
# Induction along the cofinal family of cocharacters

A property of dominant cocharacters that holds of the minimal ones and survives adding a
quasi-minuscule one holds of some cocharacter dominating any finite set in one class modulo the
coroots.

## Main results

* `SatakeTheory.exists_dominanceLE_of_induction`
-/

noncomputable section

universe u

open HopfAlgebra

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)

include hG in
/-- **Induction along the cofinal family.** -/
theorem exists_dominanceLE_of_induction (p : (X →+ ℤ) → Prop)
    (hbase : ∀ μ₀, P.IsDominant μ₀ →
      (∀ l, P.IsDominant l → P.DominanceLE l μ₀ → l = μ₀) → p μ₀)
    (hstep : ∀ θ μ, θ ≠ 0 → P.IsDominant θ → P.DominanceLE 0 θ →
      (∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant μ → p μ → p (θ + μ))
    {m : X →+ ℤ} (hm : P.IsDominant m) (F : Finset (X →+ ℤ))
    (hF : ∀ y ∈ F, y - m ∈ AddSubgroup.closure P.positiveCoroots) :
    ∃ μ, P.IsDominant μ ∧ p μ ∧ P.DominanceLE m μ ∧ ∀ y ∈ F, P.DominanceLE y μ := by
  obtain ⟨μ₀, L, hμ₀, hmin, hL, hmμ, hFμ⟩ := P.exists_minimal_add_sum_dominanceLE hG hm F hF
  have key : ∀ L : List (X →+ ℤ),
      (∀ θ ∈ L, θ ≠ 0 ∧ P.IsDominant θ ∧ P.DominanceLE 0 θ ∧
        ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) →
      P.IsDominant (μ₀ + L.sum) ∧ p (μ₀ + L.sum) := fun L => by
    induction L with
    | nil => simpa using ⟨hμ₀, hbase μ₀ hμ₀ hmin⟩
    | cons θ L ih =>
      intro h
      obtain ⟨hd, hp⟩ := ih fun θ' hθ' => h θ' (List.mem_cons_of_mem _ hθ')
      obtain ⟨h0, hθ, hle, hq⟩ := h θ List.mem_cons_self
      rw [List.sum_cons, add_left_comm]
      exact ⟨fun α hα => by simpa using add_nonneg (hθ α hα) (hd α hα),
        hstep θ _ h0 hθ hle hq hd hp⟩
  exact ⟨μ₀ + L.sum, (key L hL).1, (key L hL).2, hmμ, hFμ⟩

end SatakeTheory

end
