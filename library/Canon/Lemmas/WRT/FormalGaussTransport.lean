/-
Formal Gaussian moments and changes of variables.
-/
import Canon.Lemmas.WRT.FormalGauss
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Formal Gaussian moments under renaming, change of field and constant factors

Renaming the variables permutes the variances; a change of the field and a factor without
variables keep the moments finite.

## Main results

* `FormalGauss.moments_rename`
* `FormalGauss.IsSummable.map_C_mul`
-/

noncomputable section

open Finset MvPolynomial

namespace FormalGauss

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {K : Type*} [Field K]

/-- The moment of a renamed monomial. -/
theorem pairing_mapDomain (c : τ → K) (f : σ ≃ τ) (e : σ →₀ ℕ) :
    pairing c (e.mapDomain f) = pairing (c ∘ f) e :=
  (Fintype.prod_equiv f _ _ fun i => by
    simp only [Function.comp_apply, Finsupp.mapDomain_apply f.injective]).symm

/-- Renaming the variables permutes the variances. -/
theorem moments_rename (c : τ → K) (f : σ ≃ τ) (R : PowerSeries (MvPolynomial σ K)) :
    moments c (PowerSeries.map (rename f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K).toRingHom R) =
      moments (c ∘ f) R := by
  ext N
  simp only [moments, PowerSeries.coeff_mk, PowerSeries.coeff_map]
  refine (finsum_eq_of_bijective (fun e : σ →₀ ℕ => e.mapDomain f) ?_ fun e => ?_).symm
  · convert (Finsupp.equivCongrLeft f).bijective using 1
    funext e
    exact (Finsupp.equivMapDomain_eq_mapDomain f e).symm
  show _ = pairing c (e.mapDomain f) * (rename f
    (PowerSeries.coeff (N + (e.mapDomain f).degree / 2) R)).coeff (e.mapDomain f)
  rw [pairing_mapDomain, Finsupp.degree_mapDomain, coeff_rename_mapDomain _ f.injective]

omit [Fintype σ] [Fintype τ] in
/-- Renaming the variables keeps the moments finite. -/
theorem IsSummable.rename {R : PowerSeries (MvPolynomial σ K)} (h : IsSummable R) (f : σ ≃ τ) :
    IsSummable (PowerSeries.map
      (MvPolynomial.rename f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K).toRingHom R) := by
  have key : ∀ d (e : τ →₀ ℕ), (PowerSeries.coeff d (PowerSeries.map
      (MvPolynomial.rename f : MvPolynomial σ K →ₐ[K] MvPolynomial τ K).toRingHom R)).coeff e ≠ 0 →
      ∃ e', (PowerSeries.coeff d R).coeff e' ≠ 0 ∧ e'.degree = e.degree := fun d e he => by
    rw [PowerSeries.coeff_map] at he
    obtain ⟨e', rfl, he'⟩ := coeff_rename_ne_zero _ _ _ he
    exact ⟨e', he', (Finsupp.degree_mapDomain f e').symm⟩
  refine ⟨fun d e he => ?_, fun N => ?_⟩
  · obtain ⟨e', he', hd⟩ := key d e he
    exact hd ▸ h.1 d e' he'
  · obtain ⟨D, hD⟩ := h.2 N
    refine ⟨D, fun e he => ?_⟩
    obtain ⟨e', he', hd⟩ := key _ e he
    rw [← hd] at he' ⊢
    exact hD e' he'

omit [Fintype σ] in
/-- A change of the field keeps the moments finite. -/
theorem IsSummable.map {L : Type*} [Field L] {R : PowerSeries (MvPolynomial σ K)}
    (h : IsSummable R) (φ : K →+* L) :
    IsSummable (PowerSeries.map (MvPolynomial.map φ) R) := by
  have key : ∀ d (e : σ →₀ ℕ), (PowerSeries.coeff d
      (PowerSeries.map (MvPolynomial.map φ) R)).coeff e ≠ 0 →
      (PowerSeries.coeff d R).coeff e ≠ 0 := fun d e he hz => he (by
    rw [PowerSeries.coeff_map, MvPolynomial.coeff_map, hz, map_zero])
  exact ⟨fun d e he => h.1 d e (key d e he), fun N => (h.2 N).imp fun D hD e he =>
    hD e (key _ e he)⟩

omit [Fintype σ] in
/-- A factor without variables keeps the moments finite. -/
theorem IsSummable.map_C_mul {R : PowerSeries (MvPolynomial σ K)} (h : IsSummable R)
    (s : PowerSeries K) : IsSummable (PowerSeries.map MvPolynomial.C s * R) := by
  have key : ∀ d (e : σ →₀ ℕ),
      (PowerSeries.coeff d (PowerSeries.map MvPolynomial.C s * R)).coeff e ≠ 0 →
        ∃ b ≤ d, (PowerSeries.coeff b R).coeff e ≠ 0 := fun d e he => by
    rw [PowerSeries.coeff_mul, MvPolynomial.coeff_sum] at he
    obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero he
    rw [PowerSeries.coeff_map, MvPolynomial.coeff_C_mul] at hne
    have := mem_antidiagonal.1 hab
    exact ⟨b, by simp only at this; omega, right_ne_zero_of_mul hne⟩
  choose D hD using h.2
  refine ⟨fun d e he => ?_, fun N => ⟨∑ k ∈ range (N + 1), D k, fun e he => ?_⟩⟩
  · obtain ⟨b, hb, hne⟩ := key d e he
    have := h.1 b e hne
    omega
  · obtain ⟨b, hb, hne⟩ := key _ e he
    have h2 := h.1 b e hne
    refine (hD (b - e.degree / 2) e ?_).trans (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega)))
    rwa [show b - e.degree / 2 + e.degree / 2 = b by omega]

end FormalGauss

end
