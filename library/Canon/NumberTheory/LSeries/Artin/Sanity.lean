import Canon.NumberTheory.LSeries.Artin
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

noncomputable section

open Polynomial NumberField IsDedekindDomain

namespace Ideal

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- If `p` is unramified in `L`, the inertia group `I(P)` of every prime `P | p` of `L`
is trivial.
Catalogue: nt-def-inertia-group-2. -/
theorem inertia_eq_bot_of_ramificationIdxIn_eq_one (p : HeightOneSpectrum (𝓞 K))
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver p.asIdeal]
    (hp : p.asIdeal.ramificationIdxIn (𝓞 L) = 1) : P.inertia Gal(L/K) = ⊥ := by
  have : Finite (𝓞 K ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have : Finite p.asIdeal.ResidueField :=
    Finite.of_surjective _ p.asIdeal.bijective_algebraMap_quotient_residueField.surjective
  apply Subgroup.eq_bot_of_card_eq
  rw [Ideal.card_inertia_eq_ramificationIdxIn p.asIdeal P, hp]

end Ideal

namespace Representation

section charpolyRev

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- Agreement with the trace (Mathlib's character): the coefficient of `T` in `P_σ(T)` is
`-tr ρ(σ)`.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
theorem coeff_one_charpolyRev (ρ : Representation k G V) (σ : G) :
    (ρ.charpolyRev σ).coeff 1 = -ρ.character σ := by
  rw [charpolyRev, Matrix.coeff_charpolyRev_eq_neg_trace, character,
    LinearMap.trace_eq_matrix_trace k (Module.Free.chooseBasis k V)]

/-- `P_σ(0) = 1`: the constant term of `det(1 - ρ(σ)T)` is `1`.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
theorem eval_zero_charpolyRev (ρ : Representation k G V) (σ : G) :
    (ρ.charpolyRev σ).eval 0 = 1 := by
  rw [charpolyRev]
  exact Matrix.eval_charpolyRev

/-- For the trivial representation on `V`, `P_σ(T) = (1 - T)^{dim V}` for every `σ`.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
theorem charpolyRev_trivial (σ : G) :
    (trivial k G V).charpolyRev σ = (1 - X) ^ Module.finrank k V := by
  have h : LinearMap.toMatrix (Module.Free.chooseBasis k V) (Module.Free.chooseBasis k V)
      (trivial k G V σ) = 1 := LinearMap.toMatrix_id _
  rw [charpolyRev, h, Matrix.charpolyRev, Matrix.map_one _ (map_zero C) (map_one C),
    show (1 : Matrix (Module.Free.ChooseBasisIndex k V) (Module.Free.ChooseBasisIndex k V) k[X]) -
      (X : k[X]) • 1 = ((1 : k[X]) - X) • 1 by rw [sub_smul, one_smul],
    Matrix.det_smul, Matrix.det_one, mul_one, Module.finrank_eq_card_chooseBasisIndex]

/-- Dimension zero: on the zero space `P_σ(T) = 1`.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
theorem charpolyRev_of_subsingleton [Subsingleton V] (ρ : Representation k G V) (σ : G) :
    ρ.charpolyRev σ = 1 := by
  have : IsEmpty (Module.Free.ChooseBasisIndex k V) := Fintype.card_eq_zero_iff.mp (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_zero_of_subsingleton])
  rw [charpolyRev, Matrix.charpolyRev]
  exact Matrix.det_isEmpty

end charpolyRev

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

section frobenius

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- `P_p(T) = det(1 - ρ(σ)T)` for an arithmetic Frobenius element `σ` at some prime `P` of `L`
above `p` (`σ x ≡ x^{Np} mod P`); in particular such `σ` and `P` exist at every `p`.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
theorem exists_frobeniusCharpolyRev_eq (ρ : Representation k Gal(L/K) V)
    (p : HeightOneSpectrum (𝓞 K)) :
    ∃ (P : Ideal (𝓞 L)) (σ : Gal(L/K)), P.IsPrime ∧ P.LiesOver p.asIdeal ∧
      IsArithFrobAt (𝓞 K) σ P ∧ ρ.frobeniusCharpolyRev p = ρ.charpolyRev σ := by
  obtain ⟨⟨P, hP, hPp⟩⟩ := p.asIdeal.nonempty_primesOver (S := 𝓞 L)
  have : Finite (𝓞 L ⧸ P) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P)
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) P
  obtain ⟨Q, hQ, hQp, hQσ⟩ := Classical.epsilon_spec (p := fun σ : Gal(L/K) =>
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver p.asIdeal ∧ IsArithFrobAt (𝓞 K) σ P)
    ⟨σ, P, hP, hPp, hσ⟩
  exact ⟨Q, _, hQ, hQp, hQσ, rfl⟩

/-- For the trivial representation on `V`, `P_p(T) = (1 - T)^{dim V}` at every prime `p`.
Catalogue: nt-con-characteristic-polynomial-p-p-t-of-a-representation-at-an-un. -/
theorem frobeniusCharpolyRev_trivial (p : HeightOneSpectrum (𝓞 K)) :
    (trivial k Gal(L/K) V).frobeniusCharpolyRev p = (1 - X) ^ Module.finrank k V :=
  charpolyRev_trivial _

end frobenius

/-- For the trivial one-dimensional representation, `L(s, 1)` is the Dedekind zeta function of
`K` with the Euler factors at the primes ramified in `L` removed:
`∏_{p unramified} (1 - Np^{-s})^{-1}`.
Catalogue: nt-con-artin-l-function. -/
theorem artinLSeries_trivial (s : ℂ) :
    (trivial ℂ Gal(L/K) ℂ).artinLSeries s =
      partialDedekindZeta {p : HeightOneSpectrum (𝓞 K) | p.asIdeal.ramificationIdxIn (𝓞 L) = 1}
        s := by
  rw [artinLSeries, partialDedekindZeta]
  exact tprod_congr fun p => by
    rw [frobeniusCharpolyRev_trivial, Module.finrank_self, pow_one, eval_sub, eval_one, eval_X]

/-- Dimension zero: the Artin L-series of a representation on the zero space is `1`.
Catalogue: nt-con-artin-l-function. -/
theorem artinLSeries_of_subsingleton {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Subsingleton W] (ρ : Representation ℂ Gal(L/K) W) (s : ℂ) :
    ρ.artinLSeries s = 1 := by
  simp only [artinLSeries, frobeniusCharpolyRev, charpolyRev_of_subsingleton, eval_one, inv_one,
    tprod_one]

end Representation

end
