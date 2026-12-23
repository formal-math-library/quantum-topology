/-
The rank of an associated bundle on a divisor.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.EvaluationBaseChange
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The rank of an associated bundle on a divisor

The bundle of a comatrix of size `n` has rank `n`, so its sections over a constant finite closed
subscheme of a chart have `n` times the degree of the subscheme as rank over the parameters.

* `Module.rankAtStalk_restrictScalars`: ranks over a smaller ring.
* `SatakeTheory.CoarseFunctor.EvalModule.rankAtStalk_eq`: the rank on a closed subscheme.
-/

noncomputable section

open TensorProduct

namespace Module

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **The rank over a smaller ring** of a projective module of constant rank over a finite flat
algebra. -/
theorem rankAtStalk_restrictScalars {R B Q : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.Flat R B] [AddCommGroup Q] [Module R Q] [Module B Q]
    [IsScalarTower R B Q] [Module.Finite B Q] [Module.Flat B Q] {n : ℕ}
    (h : ∀ q : PrimeSpectrum B, rankAtStalk Q q = n) (p : PrimeSpectrum R) :
    rankAtStalk Q p = n * rankAtStalk B p := by
  have : Module.Finite R Q := Module.Finite.trans B Q
  have : Module.Flat R Q := Module.Flat.trans R B Q
  let K := p.asIdeal.ResidueField
  let B' := K ⊗[R] B
  have : IsArtinianRing B' := .of_finite K B'
  have h1 (P : MaximalSpectrum B') : finrank (B' ⧸ P.1) ((B' ⧸ P.1) ⊗[B'] (B' ⊗[B] Q)) = n := by
    let := Ideal.Quotient.field P.1
    have h2 : rankAtStalk ((B' ⧸ P.1) ⊗[B'] (B' ⊗[B] Q)) (⊥ : PrimeSpectrum (B' ⧸ P.1)) = n := by
      rw [rankAtStalk_baseChange, rankAtStalk_baseChange, h]
    rwa [rankAtStalk_eq_finrank_of_free] at h2
  obtain ⟨b⟩ := nonempty_basis_of_flat_of_finrank_eq B' (B' ⊗[B] Q) n h1
  have e := (Algebra.IsPushout.cancelBaseChange R K B B' Q).symm ≪≫ₗ b.equivFun.restrictScalars K
  rw [rankAtStalk_eq, rankAtStalk_eq]
  refine e.finrank_eq.trans ?_
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Module

open HopfAlgebra (AffineTorsor)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n : ℕ} {c : Fin n → Fin n → H}

/-- The bundle of a comatrix of size `n` has rank `n`. -/
theorem rankAtStalk_rows (P : AffineTorsor k H B) (hc : FDComod.IsComatrix (k := k) c)
    (q : PrimeSpectrum B) : Module.rankAtStalk (P.rows c) q = n := by
  have := P.isTorsor.faithfullyFlat
  have : Module.Finite B (P.rows c) := P.isTorsor.finite_equivariantRows hc
  have : Module.Projective B (P.rows c) := P.isTorsor.projective_equivariantRows hc
  obtain ⟨p, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := B) (B := P.A) q
  have := p.nontrivial
  let e : P.A ⊗[B] P.rows c ≃ₗ[P.A] Fin n → P.A := .ofBijective _ (P.isTorsor.bijective_rowsMap hc)
  rw [← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_of_equiv e]
  simp

end HopfAlgebra.AffineTorsor

namespace SatakeTheory.CoarseFunctor.EvalModule

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] {n : ℕ} {c : Fin n → Fin n → H}

/-- **The rank of the sections over a constant finite closed subscheme.** -/
theorem rankAtStalk_eq (P : AffineTorsor k H (R ⊗[k] A)) (hc : FDComod.IsComatrix (k := k) c)
    (I : Ideal A) [Module.Finite k (A ⧸ I)] (p : PrimeSpectrum R) :
    Module.rankAtStalk (EvalModule P c I) p = n * Module.finrank k (A ⧸ I) := by
  have : Module.Finite (R ⊗[k] A) (P.rows c) := P.isTorsor.finite_equivariantRows hc
  have : Module.Projective (R ⊗[k] A) (P.rows c) := P.isTorsor.projective_equivariantRows hc
  let B := (R ⊗[k] A) ⧸ constIdeal k R I
  obtain ⟨_, _⟩ := finite_free_quotient_constIdeal (k := k) (R := R) I
  let e : B ⊗[R ⊗[k] A] P.rows c ≃ₗ[R ⊗[k] A] EvalModule P c I :=
    quotTensorEquivQuotSMul (P.rows c) (constIdeal k R I)
  rw [← Module.rankAtStalk_eq_of_equiv (e.restrictScalars R),
    Module.rankAtStalk_restrictScalars (B := B) (n := n) fun q ↦ by
      rw [Module.rankAtStalk_baseChange, P.rankAtStalk_rows hc],
    ← Module.rankAtStalk_eq_of_equiv
      (Algebra.TensorProduct.tensorQuotientEquiv (R := k) R A R I).toLinearEquiv,
    Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free]
  rfl

end SatakeTheory.CoarseFunctor.EvalModule
