import Canon.Lemmas.SharedLemmas.Switch.HallConductance.Assembly
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.Estimates
import Canon.Lemmas.SharedLemmas.Switch.HallConductance.Transport
import Canon.Lemmas.Quantum.HallConductance.Kubo
import Canon.Quantum.FockSpace

/-!
# Quantisation of the Hall conductance, on the official notions of a charged lattice system

The first proof in the library works with systems of local terms of its own.  Here the terms are
interactions in the official sense on the local algebras of the torus, their Hamiltonian is
`Quantum.Lattice.volumeHamiltonian`, the charges act by `Quantum.Lattice.IsChargeAction`, and the
currents across a cut are `Quantum.Lattice.boundaryCurrent`.  Local algebras are tensor products of
matrix algebras over the sites, and a local operator of fermions is in general not an element of
the algebra of its sites; so each term is an operator of all the sites, and a net of subalgebras
records where it is supported.

On a large torus the conductance is the average over the pairs of cuts of the expectation of the
commutator of their averaged currents; these expectations are nearly equal, and one of them is
nearly an integer over `2 π`, up to every inverse power of the linear size.  On the finitely many
remaining sizes the conductance is bounded.
-/

open MeasureTheory LatticeDynamics Quantum
open scoped ContDiff

namespace SharedLemmas.HallTorus

open Quantum.HallTorus

/-- The common core of both results: smoothness, reality and nearness to an integer. -/
theorem exists_hallConductance_bound (m R : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (k : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], ∀ h : Finset (Fin 2 → ZMod L) → Observable L m,
      (∀ X, IsChargeConservingTerm X (h X)) → (∀ X, ‖h X‖ ≤ J) →
      (∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) →
      HasGappedUniqueGround (∑ X, h X) Δ →
      (∀ X, h X ≠ 0 → ∃ lift, IsShortLift X lift) →
        let H := spreadTwistedHamiltonian h
        (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
            ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
          (hallConductance H).im = 0 ∧
          ∃ n : ℤ, ‖2 * Real.pi * hallConductance H - (n : ℂ)‖ ≤ C / (L : ℝ) ^ k := by
  obtain ⟨W, hW, -, -, hmom, hF⟩ := exists_odd_filter_fourier_eq_neg_I_div (half_pos hΔ)
  obtain ⟨C₁, hC₁, hest⟩ := exists_isHallEstimate_torusTerms m R hJ hΔ hW hmom hF (k + 6)
  set L₀ : ℕ := 256 * (R + 1)
  set T₀ : ℝ := 2 * ((∫ t, |W t|) * (2 ^ L₀ ^ 2 * (2 * J * (L₀ ^ 2 * (R * m))))) ^ 2
  set K : ℝ := 4000 * (1 + 2 / Δ) ^ 2 * C₁ ^ 4 + 16 * Real.pi * C₁ ^ 2
  have hK : 0 ≤ K := by positivity
  have hT₀ : 0 ≤ T₀ := by positivity
  refine ⟨K + 2 * Real.pi * T₀ * (L₀ : ℝ) ^ k, fun L _ h hh hJh hsupp hgap hex => ?_⟩
  have : ∀ X, ∃ f, h X ≠ 0 → IsShortLift X f := fun X => by
    by_cases hX : h X = 0
    · exact ⟨fun _ _ => 0, fun hX' => absurd hX hX'⟩
    · exact (hex X hX).imp fun f hf _ => hf
  choose lift hlift using this
  have h0 : spreadTwistedHamiltonian h 0 = ∑ X, h X :=
      spreadTwistedHamiltonian_zero h
  obtain ⟨hnear, him, ψ, hψ, hσ⟩ := hallConductance_eq_expectation
    (contDiff_spreadTwistedHamiltonian h)
    (isSelfAdjoint_spreadTwistedHamiltonian h fun X => (hh X).1) hΔ (by rwa [h0]) hW hF
  simp only [h0] at hψ hσ
  refine ⟨hnear, him, ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  by_cases hL : L₀ ≤ L
  · have hd := hest L hL h hh hJh ψ (groundEnergy (∑ X, h X))
      (by rwa [hamiltonian_torusTerms h hh hsupp])
    obtain ⟨n, hn⟩ := hd.exists_int_norm_currentPair_sub_le
      (isCut_torusCut 1 0) (isCut_torusCut 0 0)
      ((div_le_self (by linarith) (one_le_pow₀ hL1)).trans
        (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL1)))
    refine ⟨n, (norm_two_pi_hallConductance_sub_le hsupp hlift hW hσ (by omega) hd (0, 0) hn).trans
      (le_trans ?_ (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (by positivity)))⟩
    calc 2000 * (1 + 2 / Δ) ^ 2 * (C₁ * (L : ℝ) ^ 2) ^ 3 *
          (C₁ / (L : ℝ) ^ (k + 6) + C₁ / (L : ℝ) ^ (k + 6)) +
          16 * Real.pi * L * (C₁ / (L : ℝ) ^ (k + 6)) * (C₁ * (L : ℝ) ^ 2)
        = (4000 * (1 + 2 / Δ) ^ 2 * C₁ ^ 4 + 16 * Real.pi * C₁ ^ 2 / (L : ℝ) ^ 3) /
            (L : ℝ) ^ k := by
          rw [pow_add]
          field_simp
          ring
      _ ≤ K / (L : ℝ) ^ k := by
          gcongr
          exact add_le_add le_rfl (div_le_self (by positivity) (one_le_pow₀ hL1))
  · refine ⟨0, ?_⟩
    rw [Int.cast_zero, sub_zero, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (le_add_of_nonneg_left hK)
    rw [norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    gcongr
    · exact norm_hallConductance_le hsupp hlift hW hσ hψ.norm_eq_one hJ hh hJh (le_of_not_ge hL)
    · exact le_of_not_ge hL

end SharedLemmas.HallTorus

namespace Quantum

open HallTorus SharedLemmas.HallTorus

/-- **Quantisation of the Hall conductance** (Hastings, Michalakis).

Route: the published proof uses quasi-adiabatic continuation around closed loops in flux space
with Lieb–Robinson bounds.  Departure: the charge transport index of Bachmann, Bols, De Roeck and
Fraas on localised currents, in finite volume and without a gap at other fluxes.  The terms are
read as an interaction on the local algebras of the torus by `SharedLemmas.HallTorus.torusTerms`.  The
Kubo formula is `Quantum.hallConductance_eq_expectation`, with the filter function
`exists_odd_filter_fourier_eq_neg_I_div`; the conductance as an average over the pairs of cuts is
`SharedLemmas.HallTorus.hallConductance_eq_sum_pairs`; the Lieb–Robinson estimates of the local
currents and of their evolutions are `SharedLemmas.ChargedTerms.exists_norm_currentPiece_mul_le` and
`SharedLemmas.ChargedTerms.norm_heisenberg_generator_sub_le`, collected in
`SharedLemmas.HallTorus.exists_isHallEstimate_torusTerms`; the boundary unitaries almost fix the
ground vector by `SharedLemmas.ChargedTerms.IsHallEstimate.norm_orthPart_edge_le`; the independence
of the cuts is `SharedLemmas.ChargedTerms.IsHallEstimate.norm_torusCurrentPair_sub_le`; the integer is
`SharedLemmas.ChargedTerms.IsHallEstimate.exists_int_norm_currentPair_sub_le`.  Tori of bounded size
are covered by `SharedLemmas.HallTorus.norm_hallConductance_le`. -/
theorem hallConductance_quantised_switched (m R : ℕ) (_hm : 1 ≤ m) (_hR : 1 ≤ R) (J Δ : ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) (k : ℕ) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], 3 * R < L →
      ∀ h : Finset (Fin 2 → ZMod L) → Fermion.FockSpace (HallTorus.Mode L m) →L[ℂ]
          Fermion.FockSpace (HallTorus.Mode L m),
        (∀ X, HallTorus.IsChargeConservingTerm X (h X) ∧ ‖h X‖ ≤ J ∧ Fermion.IsEven (h X)) →
        (∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ R) →
        HasGappedUniqueGround (∑ X, h X) Δ →
          let H := HallTorus.spreadTwistedHamiltonian h
          (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
            ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
          ∃ n : ℤ,
            ‖hallConductance H - (n : ℂ) / (2 * Real.pi)‖ ≤ C / (L : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := exists_hallConductance_bound m R hJ.le hΔ k
  refine ⟨C, fun L _ hL h hh hsupp hgap => ?_⟩
  obtain ⟨h1, -, n, hn⟩ := hC L h (fun X => (hh X).1) (fun X => (hh X).2.1) hsupp hgap
    fun X hX => exists_isShortLift hL (hsupp X hX)
  refine ⟨h1, n, le_trans ?_ hn⟩
  have h2π : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
    rw [norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    linarith [Real.two_le_pi]
  refine (le_mul_of_one_le_left (norm_nonneg _) h2π).trans (le_of_eq ?_)
  rw [← norm_mul, mul_sub, mul_div_cancel₀ _ (norm_pos_iff.1 (one_pos.trans_le h2π))]

/-- **Superpolynomial bound on the deviation from an integer** (Hastings, Michalakis).

Route: the proof of `Quantum.hallConductance_quantised_switched`, through
`SharedLemmas.HallTorus.exists_hallConductance_bound`, with the integer part of the range; the
conductance is real by `Quantum.hallConductance_eq_expectation`. -/
theorem hallConductance_deviation_le_switched (m : ℕ) (_hm : 1 ≤ m) (R J Δ : ℝ) (_hR : 1 ≤ R)
    (hJ : 0 < J) (hΔ : 0 < Δ) (k : ℕ) (_hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ (L : ℕ) [NeZero L], 2 * R < L →
      ∀ h : Finset (Fin 2 → ZMod L) → Fermion.FockSpace (HallTorus.Mode L m) →L[ℂ]
          Fermion.FockSpace (HallTorus.Mode L m),
        (∀ Z, HallTorus.IsChargeConservingTerm Z (h Z) ∧ ‖h Z‖ ≤ J) →
        (∀ Z, h Z ≠ 0 → ∃ ι, HallTorus.IsShortLift Z ι ∧
          ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, ((|ι x k - ι y k| : ℤ) : ℝ) ≤ R) →
        HasGappedUniqueGround (∑ Z, h Z) Δ →
          let H := HallTorus.spreadTwistedHamiltonian h
          let σ := (2 * Real.pi : ℂ) * hallConductance H
          (∀ᶠ θ in nhds 0, Module.finrank ℂ (groundSpace (H θ)) = 1 ∧
            ContDiffAt ℝ ∞ (fun θ => (groundSpace (H θ)).starProjection) θ) ∧
          σ.im = 0 ∧ ∃ n : ℤ, |σ.re - n| ≤ C / (L : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := exists_hallConductance_bound m ⌊R⌋₊ hJ.le hΔ k
  refine ⟨C, fun L _ _ h hh hloc hgap => ?_⟩
  have hsupp : ∀ X, h X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, torusDist x y ≤ ⌊R⌋₊ := by
    intro X hX x hx y hy
    obtain ⟨ι, hι, hR⟩ := hloc X hX
    refine (LatticeDynamics.torusDist_le_iff x y _).2 fun j => Nat.le_floor ?_
    have h1 := hR x hx y hy j
    rw [shortLift_sub_eq hι hx hy j] at h1
    simpa [Nat.cast_natAbs] using h1
  obtain ⟨h1, him, n, hn⟩ := hC L h (fun X => (hh X).1) (fun X => (hh X).2) hsupp hgap
    fun X hX => (hloc X hX).imp fun _ hι => hι.1
  refine ⟨h1, by simp [him], n, le_trans ?_ hn⟩
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp

end Quantum
