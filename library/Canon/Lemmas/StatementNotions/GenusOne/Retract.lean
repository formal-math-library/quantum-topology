/-
A twisted cocentre as a direct summand of another one.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Transfer

/-!
# Retracts of twisted cocentres

Lemmas only: a complex of bimodules whose endomorphisms contract to a free module makes the twisted
cocentre of one ring a direct summand of the twisted cocentre of the other, up to a factor.

## Main results

* `StatementNotions.GenusOne.exists_transfer_retract`: **the retract.**
-/

namespace StatementNotions.GenusOne

open MulOpposite

variable (S : Type*) {A B : Type*} [CommRing S] [Ring A] [Algebra S A] [Ring B] [Algebra S B]
  {P : Type*} [AddCommGroup P] [Module B P] [Module Aᵐᵒᵖ P] [SMulCommClass B Aᵐᵒᵖ P]

/-- The differential on the endomorphisms of a complex `P` with differential `d` and grading
operator `γ`. -/
def homDifferential (γ d : P →ₗ[B] P) (hγ : ∀ (a : A) p, γ (op a • p) = op a • γ p)
    (hd : ∀ (a : A) p, d (op a • p) = op a • d p) : HomLeft A B P P →ₗ[A] HomLeft A B P P :=
  HomLeft.compLeft d - HomLeft.compRight (γ.comp d) (fun a p => by simp [hγ, hd]) ∘ₗ
    HomLeft.compLeft γ

theorem homDifferential_apply (γ d : P →ₗ[B] P) (hγ : ∀ (a : A) p, γ (op a • p) = op a • γ p)
    (hd : ∀ (a : A) p, d (op a • p) = op a • d p) (X : HomLeft A B P P) (p : P) :
    homDifferential γ d hγ hd X p = d (X p) - γ (X (γ (d p))) := rfl

variable (θ : A →+* A) {η : B →+* B} [Module S P]
  [IsScalarTower S B P] [IsScalarTower S Aᵐᵒᵖ P] [Module.Finite B P] [Module.Projective B P]
  [Module.Finite A (HomLeft A B P B)] [Module.Projective A (HomLeft A B P B)]

/-- **The retract of twisted cocentres.** The complex of bimodules is one module `P` with a grading
operator `γ` and a differential `d`, with semilinear maps `σ` and `τ` that are inverse to each other
up to homotopy; its endomorphisms contract to a free module with basis `u`, on which `σ` acts by the
matrix `w`. -/
theorem exists_transfer_retract (hη : Function.Surjective η) (γ d : P →ₗ[B] P)
    (hγ : ∀ (a : A) p, γ (op a • p) = op a • γ p) (hd : ∀ (a : A) p, d (op a • p) = op a • d p)
    (hγγ : ∀ p, γ (γ p) = p) (hγd : ∀ p, γ (d p) = -d (γ p)) (σ : P →ₛₗ[η] P)
    (hσ : ∀ a p, σ (op a • p) = op (θ a) • σ p) (hσγ : ∀ p, σ (γ p) = γ (σ p))
    (hσd : ∀ p, σ (d p) = d (σ p)) (τ : P →+ P) (hτη : ∀ b p, τ (η b • p) = b • τ p)
    (hτA : ∀ (a : A) p, τ (op (θ a) • p) = op a • τ p) (hτγ : ∀ p, τ (γ p) = γ (τ p))
    (hτd : ∀ p, τ (d p) = d (τ p)) {n : ℕ} (u : Fin n → HomLeft A B P P)
    (r : HomLeft A B P P →ₗ[A] Fin n → A) (h : HomLeft A B P P →ₗ[A] HomLeft A B P P)
    (hh : ∀ X, X = ∑ j, r X j • u j + homDifferential γ d hγ hd (h X) +
      h (homDifferential γ d hγ hd X))
    (hrd : ∀ X, r (homDifferential γ d hγ hd X) = 0) (hru : ∀ j, r (u j) = Pi.single j 1)
    (hu : ∀ j (a : A) p, u j (op a • p) = op a • u j p)
    (w : Fin n → Fin n → S) (huσ : ∀ j, ∃ X, ∀ p,
      γ (σ (u j (τ (γ p)))) = ∑ k, w j k • u k p + homDifferential γ d hγ hd X p) :
    ∃ (i : A ⧸ twistedCommutators S θ →ₗ[S] B ⧸ twistedCommutators S η)
      (t : B ⧸ twistedCommutators S η →ₗ[S] A ⧸ twistedCommutators S θ),
      ∀ m, t (i m) = (∑ j, w j j) • m := by
  obtain ⟨_, _⟩ : Module.Finite A (HomLeft A B P P) ∧ Module.Projective A (HomLeft A B P P) := by
    obtain ⟨n, x, f, hx⟩ := exists_dualBasis B P
    obtain ⟨m, y, g, hy⟩ := exists_dualBasis A (HomLeft A B P B)
    exact finite_projective_of_dualBasis (HomLeft.sum_smulRight hx hy)
  have hB : ∀ b p, (τ.comp (γ : P →+ P)) (η b • p) = b • (τ.comp (γ : P →+ P)) p := fun b p => by
    simp [hτη]
  have hA : ∀ (a : A) p, (τ.comp (γ : P →+ P)) (op (θ a) • p) = op a • (τ.comp (γ : P →+ P)) p :=
    fun a p => by simp [hγ, hτA]
  refine ⟨transfer S θ η (γ.comp σ) fun a p => by simp [hσ, hγ],
    transfer S η θ (HomLeft.conj θ hη η.toSemilinearMap _ hB hA)
      fun b f => HomLeft.ext fun p => map_mul η _ b, fun m => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ m
  rw [transfer_transfer_mkQ, twistedTrace_eq_of_homotopy S θ _ (homDifferential γ d hγ hd) h ?_
    (Fintype.linearCombination A u) r (by simpa [Fintype.linearCombination_apply] using hh),
    twistedTrace_eq S θ (x := fun j => Pi.single j 1) (f := fun j => LinearMap.proj j)
      fun c => by simpa [← Pi.single_smul] using LinearMap.sum_single_apply _ c]
  · have h₁ : ∀ j, r (rightMul A (HomLeft A B P P) a (HomLeft.conj θ hη (γ.comp σ) _ hB hA (u j))) =
        fun k => w j k • a := fun j => by
      obtain ⟨X, hX⟩ := huσ j
      have h₂ : rightMul A (HomLeft A B P P) a (HomLeft.conj θ hη (γ.comp σ) _ hB hA (u j)) =
          ∑ k, (w j k • a) • u k + homDifferential γ d hγ hd (op a • X) :=
        HomLeft.ext fun p => by
          have h₃ : ∀ k, op a • w j k • u k p = ((w j k • a) • u k) p := fun k => by
            rw [smul_assoc, HomLeft.smul_apply_right, HomLeft.smul_apply, hu, smul_comm]
          simpa [homDifferential_apply, hd, hγ, smul_sub, Finset.smul_sum, h₃] using
            congrArg (op a • ·) (hX p)
      rw [h₂, map_add, hrd, add_zero, map_sum]
      simp_rw [map_smul, hru, ← Pi.single_smul, smul_eq_mul, mul_one]
      exact LinearMap.sum_single_apply _ _
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, h₁,
      LinearMap.proj_apply, ← Finset.sum_smul, map_smul]
  · refine LinearMap.ext fun X => HomLeft.ext fun p => ?_
    simp [homDifferential_apply, hτd, hτγ, hσd, hσγ, hγd, hγγ, hγ, hd, neg_add_eq_sub, smul_sub]

end StatementNotions.GenusOne
