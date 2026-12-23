import Canon.Lemmas.StatementNotions.CommutingPairs.Core
import Canon.Lemmas.StatementNotions.CommutingPairs.Invariants
import Canon.Lemmas.StatementNotions.CommutingPairs.RootVectors
import Canon.Lemmas.StatementNotions.CommutingPairs.Universal
import Canon.Lemmas.StatementNotions.CommutingPairs.Weights
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Invariant functions of commuting pairs

An invariant function of pairs of elements of a reductive complex Lie algebra, given by the traces
of products in two commuting representations, vanishes at all commuting pairs with coefficients in
commutative rings if it vanishes on the pairs in a Cartan subalgebra.

## Main definitions and results

* `StatementNotions.CommutingPairs.twistedDerivation`: a derivation of a ring with coefficients.
* `StatementNotions.CommutingPairs.trace_eq_zero_of_lie_eq_zero`: the theorem.
-/

open TensorProduct

noncomputable section

namespace StatementNotions.CommutingPairs

section Derivation

variable {K Q U : Type*} [Field K] [CommRing Q] [Algebra K Q] [Ring U] [Algebra K U]

/-- A derivation of the coefficients plus the commutator with `w`. -/
def twistedDerivation (δ : Derivation K Q Q) (w : U) : Q ⊗[K] U →ₗ[K] Q ⊗[K] U :=
  (δ : Q →ₗ[K] Q).rTensor U + (LinearMap.mulLeft K w - LinearMap.mulRight K w).lTensor Q

/-- It is a derivation. -/
theorem twistedDerivation_mul (δ : Derivation K Q Q) (w : U) (x y : Q ⊗[K] U) :
    twistedDerivation δ w (x * y) =
      twistedDerivation δ w x * y + x * twistedDerivation δ w y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' h h' => simp only [add_mul, map_add, h, h']; abel
  | tmul q u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' h h' => simp only [mul_add, map_add, h, h']; abel
    | tmul r v =>
      have h (q : Q) (u : U) : twistedDerivation δ w (q ⊗ₜ u) =
          δ q ⊗ₜ u + q ⊗ₜ (w * u - u * w) := rfl
      rw [Algebra.TensorProduct.tmul_mul_tmul, h, h, h, δ.leibniz, add_mul, mul_add,
        show w * (u * v) - u * v * w = (w * u - u * w) * v + u * (w * v - v * w) by noncomm_ring]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, tmul_add, add_tmul, smul_eq_mul, mul_comm r]
      abel

theorem twistedDerivation_pow {δ : Derivation K Q Q} {w : U} {x : Q ⊗[K] U}
    (h : twistedDerivation δ w x = 0) (k : ℕ) : twistedDerivation δ w (x ^ k) = 0 := by
  induction k with
  | zero =>
    have := twistedDerivation_mul δ w (1 : Q ⊗[K] U) 1
    simpa using this
  | succ k ih => rw [pow_succ, twistedDerivation_mul, h, ih, zero_mul, mul_zero, add_zero]

/-- Invariant linear forms take it to the derivation of the coefficients. -/
theorem derivation_rid {δ : Derivation K Q Q} {w : U} {φ : U →ₗ[K] K}
    (hφ : ∀ u, φ (w * u) = φ (u * w)) (x : Q ⊗[K] U) :
    δ (TensorProduct.rid K Q (φ.lTensor Q x)) =
      TensorProduct.rid K Q (φ.lTensor Q (twistedDerivation δ w x)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' h h' => simp only [map_add, h, h']
  | tmul q u => simp [twistedDerivation, hφ]

/-- Its values on images of elements of a Lie algebra. -/
theorem twistedDerivation_lTensor {L : Type*} [LieRing L] [LieAlgebra K L] {δ : Derivation K Q Q}
    {w : U} {ρ : L →ₗ[K] U} {x : L} (hρ : ∀ y, w * ρ y - ρ y * w = ρ ⁅x, y⁆) (a : Q ⊗[K] L) :
    twistedDerivation δ w (ρ.lTensor Q a) =
      ρ.lTensor Q ((δ : Q →ₗ[K] Q).rTensor L a + (LieAlgebra.ad K L x).lTensor Q a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x x' h h' => simp only [map_add, h, h']; abel
  | tmul q u => simp [twistedDerivation, ← hρ, tmul_sub]

end Derivation

/-- **Invariant functions of commuting pairs** that vanish on a Cartan subalgebra vanish. -/
theorem trace_eq_zero_of_lie_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (hL : LieAlgebra.radical ℂ L = LieAlgebra.center ℂ L)
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] {U : Type*} [Ring U] [Algebra ℂ U]
    (ρ σ : L →ₗ[ℂ] U) (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hσ : ∀ x y, σ ⁅x, y⁆ = σ x * σ y - σ y * σ x) (hρσ : ∀ x y, ρ x * σ y = σ y * ρ x)
    (φ : U →ₗ[ℂ] ℂ) (hφ : ∀ x u, φ ((ρ x + σ x) * u) = φ (u * (ρ x + σ x)))
    (h0 : ∀ x ∈ H, ∀ y ∈ H, ∀ k l : ℕ, φ (ρ x ^ k * σ y ^ l) = 0)
    {R : Type*} [CommRing R] [Algebra ℂ R] (a b : R ⊗[ℂ] L) (hab : ⁅a, b⁆ = 0) (k l : ℕ) :
    φ.lTensor R (ρ.lTensor R a ^ k * σ.lTensor R b ^ l) = 0 := by
  obtain ⟨n, T, m, hm, ⟨h, hh, hf⟩, hB⟩ := exists_triangularBasis hL H
  obtain ⟨Q, _, _, _, _, d, a₀, b₀, hd, ha₀, hb₀, hab₀, hfin, huniv⟩ := exists_universalPair ℂ L
  let W := ρ.lTensor Q a₀ ^ k * σ.lTensor Q b₀ ^ l
  have h7 := mem_iSup_range_derivation T (d := fun i => d (T.f i)) (fun i => ha₀ _)
    (fun i => hb₀ _) hab₀ hρ hσ hρσ (fun i => hφ _) (k := k) (l := l) fun x y hx hy =>
      map_prod_eq_zero_of_mem_sup (fun x hx y hy =>
        FurtherTheory.Reductive.lie_eq_zero hL H ⟨x, hx⟩ ⟨y, hy⟩) hh hm hf hρ hσ hρσ (hφ h) h0
          (fun i => hB _ fun j => hx j i) fun i => hB _ fun j => hy j i
  have hW : φ.lTensor Q W = 0 := by
    refine (TensorProduct.rid ℂ Q).map_eq_zero_iff.1
      (eq_zero_of_mem_iSup_range hL hfin (fun x => ?_) ?_)
    · have h₁ : twistedDerivation (d x) (ρ x + σ x) (ρ.lTensor Q a₀) = 0 := by
        rw [twistedDerivation_lTensor (x := x) fun y => by
          rw [hρ, add_mul, mul_add, hρσ y x]; abel, ha₀, map_zero]
      have h₂ : twistedDerivation (d x) (ρ x + σ x) (σ.lTensor Q b₀) = 0 := by
        rw [twistedDerivation_lTensor (x := x) fun y => by
          rw [hσ, add_mul, mul_add, hρσ x y]; abel, hb₀, map_zero]
      rw [hd, derivation_rid (hφ x), twistedDerivation_mul, twistedDerivation_pow h₁,
        twistedDerivation_pow h₂]
      simp
    · have hi (i) : T.f i ∈ LieAlgebra.derivedSeries ℂ L 1 := by
        rw [show T.f i = (-(m i : ℂ))⁻¹ • ⁅h, T.f i⁆ by
          rw [hf, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 (Nat.cast_ne_zero.2 (hm i).ne')),
            one_smul]]
        exact SMulMemClass.smul_mem _
          (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top h) (LieSubmodule.mem_top _))
      have hle : ⨆ i, LinearMap.range (d (T.f i) : Q →ₗ[ℂ] Q) ≤
          ⨆ x : LieAlgebra.derivedSeries ℂ L 1, LinearMap.range (LieModule.toEnd ℂ L Q (x : L)) :=
        iSup_le fun i => le_iSup_of_le ⟨T.f i, hi i⟩ fun _ ⟨q, hq⟩ => ⟨q, (hd _ _).trans hq⟩
      exact hle h7
  obtain ⟨g, rfl, rfl⟩ := huniv R a b hab
  let G := Algebra.TensorProduct.map g (AlgHom.id ℂ U)
  have hG (τ : L →ₗ[ℂ] U) (c : Q ⊗[ℂ] L) :
      τ.lTensor R (g.toLinearMap.rTensor L c) = G (τ.lTensor Q c) := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x x' h h' => simp only [map_add, h, h']
    | tmul q u => simp [G]
  have hG' (c : Q ⊗[ℂ] U) : φ.lTensor R (G c) = g.toLinearMap.rTensor ℂ (φ.lTensor Q c) := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x x' h h' => simp only [map_add, h, h']
    | tmul q u => simp [G]
  rw [hG, hG, ← map_pow G, ← map_pow G, ← map_mul G, hG', hW, map_zero]

end StatementNotions.CommutingPairs
end
