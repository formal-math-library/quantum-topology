import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Representative
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.StepSheet

/-!
# Step sheets exist

If the Euler characteristic of representatives grows at most linearly in the number of copies of
`R₊`, with slope `χ R₊`, then beyond any number of copies some representative is beaten by those
with one more copy by at most `χ R₊`. In a taut piece the growth is so bounded; then a
representative whose closed components are dropped is a step sheet.

## Main results

* `Canon.Sutured.Piece.exists_le_add_of_bound`
* `Canon.Sutured.Piece.exists_isStepSheet`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ : N → ℂ} {δ : ℝ} {o : N → ℝ}

/-- A sequence bounded by a linear one somewhere grows at most by the slope. -/
private theorem exists_succ_le_add (f : ℕ → ℤ) (R C : ℤ) (hf : ∀ n : ℕ, f n ≤ n * R + C) :
    ∃ n, f (n + 1) ≤ f n + R := by
  by_contra! h
  have key : ∀ n : ℕ, f 0 + n * (R + 1) ≤ f n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := h n
      push_cast
      linarith
  have h₁ := key ((C - f 0).toNat + 1)
  have h₂ := hf ((C - f 0).toNat + 1)
  have h₃ := Int.self_le_toNat (C - f 0)
  push_cast at h₁ h₂
  linarith

/-- With a linear bound, beyond `k₀` copies some representative is of greatest Euler characteristic
and none with one more copy beats it by more than `χ R₊`. -/
theorem exists_le_add_of_bound (hne : ∀ k, ∃ φ, P.IsRepresentative φ₀ δ o k φ) {C : ℤ}
    (hC : ∀ k φ, P.IsRepresentative φ₀ δ o k φ →
      eulerCharacteristic ↥(P.sheet φ) ≤ k * eulerCharacteristic P.rPlus + C) (k₀ : ℕ) :
    ∃ k φ, k₀ ≤ k ∧ P.IsRepresentative φ₀ δ o k φ ∧
      (∀ φ', P.IsRepresentative φ₀ δ o k φ' →
        eulerCharacteristic ↥(P.sheet φ') ≤ eulerCharacteristic ↥(P.sheet φ)) ∧
      ∀ φ', P.IsRepresentative φ₀ δ o (k + 1) φ' → eulerCharacteristic ↥(P.sheet φ') ≤
        eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ) := by
  classical
  have hmax : ∀ n : ℕ, ∃ φ, P.IsRepresentative φ₀ δ o (k₀ + n) φ ∧ ∀ φ',
      P.IsRepresentative φ₀ δ o (k₀ + n) φ' →
        eulerCharacteristic ↥(P.sheet φ') ≤ eulerCharacteristic ↥(P.sheet φ) := fun n => by
    obtain ⟨φ₁, hφ₁⟩ := hne (k₀ + n)
    obtain ⟨z, ⟨φ, hφ, rfl⟩, hz⟩ := Int.exists_greatest_of_bdd
      (P := fun z => ∃ φ, P.IsRepresentative φ₀ δ o (k₀ + n) φ ∧
        eulerCharacteristic ↥(P.sheet φ) = z)
      ⟨(k₀ + n : ℕ) * eulerCharacteristic P.rPlus + C,
        fun z ⟨φ, hφ, h⟩ => h ▸ hC _ φ hφ⟩ ⟨_, φ₁, hφ₁, rfl⟩
    exact ⟨φ, hφ, fun φ' h' => hz _ ⟨φ', h', rfl⟩⟩
  choose ψ hψ hψmax using hmax
  obtain ⟨n, hn⟩ := exists_succ_le_add (fun n => eulerCharacteristic ↥(P.sheet (ψ n)))
    (eulerCharacteristic P.rPlus) (k₀ * eulerCharacteristic P.rPlus + C) fun n => by
      have := hC _ _ (hψ n)
      push_cast at this
      linarith
  refine ⟨k₀ + n, ψ n, Nat.le_add_right _ _, hψ n, hψmax n, fun φ' hφ' => ?_⟩
  have := hψmax (n + 1) φ' hφ'
  linarith

/-- In a taut piece with connected edge a step sheet exists beyond any number `k₀` of copies of
`R₊`, if from there on no shifted sheet has a trivial rim circle. -/
theorem exists_isStepSheet [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    [SimplyConnectedSpace N] (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hE : IsPreconnected P.edge) (h₀ : P.IsSheet φ₀) (hs : P.IsStraight φ₀ δ)
    (ho : P.IsSideChoice δ o) (k₀ : ℕ)
    (hnt : ∀ k, k₀ ≤ k → ∀ φ, P.IsSheet φ → P.IsShifted φ₀ δ o k φ →
      ¬ P.HasTrivialCircle (P.rim φ)) :
    ∃ k φ, k₀ ≤ k ∧ P.IsRepresentative φ₀ δ o k φ ∧ P.IsStepSheet φ := by
  obtain ⟨C, hC⟩ := exists_chi_le hN hP hE h₀ hs ho
  obtain ⟨k, ψ, hk, hψ, -, hnext⟩ :=
    exists_le_add_of_bound (exists_isRepresentative hE h₀ hs.1 ho) hC k₀
  obtain ⟨φ, hφ, hm, hle⟩ := hψ.exists_meetsEdge hN hE
  refine ⟨k, φ, hk, hφ, hm, hnt k hk φ hφ.isSheet hφ.isShifted, φ₀, δ, o, k, hs, ho, hφ,
    fun φ' hφ' => ?_⟩
  have := hnext φ' hφ'
  linarith

end Canon.Sutured.Piece

end
