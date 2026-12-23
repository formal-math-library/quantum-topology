import Canon.Other.Proofs.Lemmas.Manifold.Casson.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Reversal
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SphereValue
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SurgeryUnique
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Uniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Casson.UnitFormula

/-!
# The Casson invariant from a function with the surgery formula

Let `c` be unchanged by oriented homeomorphisms, `0` on the sphere, and change by `3 Δ''(1)` under
surgery with coefficient `1` on a knot. As `Δ''(1)` is even and every homology sphere is got from
the sphere by such surgeries and their inverses, `c` is a multiple of six everywhere, so `c / 6`
has Casson's axioms and is their only solution.

## Main results

* `Canon.even_secondDerivAtOne`
* `Canon.six_dvd_of_surgeryFormula`
* `Canon.existsUnique_isCassonInvariant_of_surgeryFormula`
* `Canon.six_mul_eq_of_surgeryFormula`
* `Canon.surgeryFormula_of_pairs`
* `Canon.existsUnique_cassonInvariant_of`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

open OrientedHomologySphere (sphere)

/-- The second derivative at one of an integer Laurent polynomial is even. -/
theorem even_secondDerivAtOne (p : ℤ[T;T⁻¹]) : Even (secondDerivAtOne p) :=
  Finset.even_sum _ fun i _ => ((Int.even_mul_pred_self i).mul_left _)

variable {c : OrientedHomologySphere → ℤ}
  (hi : ∀ M N : OrientedHomologySphere,
    AreOrientedHomeomorphic M.orientation N.orientation → c M = c N)
  (h0 : c sphere = 0)
  (hs : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (Δ : ℤ[T;T⁻¹]),
    IsReciprocalSurgery M.orientation N.orientation K 1 →
      IsNormalizedAlexanderPolynomialIn M.carrier K Δ → c N - c M = 3 * secondDerivAtOne Δ)

include hs in
/-- Modulo six, surgeries with coefficient `±1` change nothing. -/
theorem intCast_eq_of_isReciprocalSurgery {M N : OrientedHomologySphere} {K : Set M.carrier}
    {ε : ℤˣ} (hR : IsReciprocalSurgery M.orientation N.orientation K ε) :
    (c M : ZMod 6) = c N := by
  obtain ⟨τ, σ, ψ, hg⟩ := hR
  obtain ⟨Δ, hΔ⟩ := M.exists_isNormalizedAlexanderPolynomialIn K τ hg.tube
  obtain ⟨k, hk⟩ := even_secondDerivAtOne Δ
  suffices (c N : ℤ) - c M = 6 * k ∨ (c M : ℤ) - c N = 6 * k by
    rw [ZMod.intCast_eq_intCast_iff']
    omega
  rcases Int.units_eq_one_or ε with rfl | rfl
  · left
    rw [hs M N K Δ ⟨τ, σ, ψ, by simpa using hg⟩ hΔ, hk]
    ring
  · right
    obtain ⟨M', σ', ψ', hg'⟩ := M.exists_isReciprocalGluing hg.tube 0
    have e₁ := hs N M' _ Δ (by simpa using hg.isReciprocalSurgery_core hg')
      (hg.isNormalizedAlexanderPolynomialIn_core hΔ)
    obtain ⟨Q, σ₁, ψ₁, hQ⟩ := M.exists_isReciprocalGluing hg.tube 1
    have e₂ := hs M' Q _ Δ (by simpa using hg'.isReciprocalSurgery_core hQ)
      (hg'.isNormalizedAlexanderPolynomialIn_core hΔ)
    have e₃ := hs M Q K Δ ⟨τ, σ₁, ψ₁, hQ⟩ hΔ
    linarith

include hi h0 hs in
/-- The function is a multiple of six. -/
theorem six_dvd_of_surgeryFormula (N : OrientedHomologySphere) : 6 ∣ c N := by
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd (c N) 6).1 ?_
  rw [eq_sphere_of_surgery_invariant (f := fun M => (c M : ZMod 6))
    (fun M N φ hφ => congrArg _ (hi M N ⟨φ, hφ⟩))
    (fun M N K ε τ _ hR => intCast_eq_of_isReciprocalSurgery hs hR) N, h0, Int.cast_zero]

include hi h0 hs in
/-- A sixth of the function has Casson's axioms. -/
theorem isCassonInvariant_ediv_six : IsCassonInvariant fun M => c M / 6 := by
  have hd : ∀ M, 6 * (c M / 6) = c M := fun M =>
    Int.mul_ediv_cancel' (six_dvd_of_surgeryFormula hi h0 hs M)
  refine isCassonInvariant_of_surgery_one
    (fun M N K Δ hR hΔ => by
      have := hs M N K Δ hR hΔ
      rw [← hd M, ← hd N] at this
      linarith)
    (fun M hM => by rw [hi M _ (OrientedHomologySphere.areOrientedHomeomorphic_sphere hM), h0]; rfl)
    fun M N f hf => congrArg (· / 6) (hi M N ⟨f, hf⟩)

include hi h0 hs in
/-- A sixth of the function is the only invariant with Casson's axioms. -/
theorem existsUnique_isCassonInvariant_of_surgeryFormula :
    ∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam :=
  have h := isCassonInvariant_ediv_six hi h0 hs
  ⟨_, h, fun _ hmu => hmu.unique h⟩

include hi h0 hs in
/-- Every invariant with Casson's axioms is a sixth of the function. -/
theorem six_mul_eq_of_surgeryFormula {lam : OrientedHomologySphere → ℤ}
    (hlam : IsCassonInvariant lam) (M : OrientedHomologySphere) : 6 * lam M = c M := by
  rw [congrFun (hlam.unique (isCassonInvariant_ediv_six hi h0 hs)) M]
  exact Int.mul_ediv_cancel' (six_dvd_of_surgeryFormula hi h0 hs M)

omit hs in
include hi in
/-- The formula on pair presentations gives it on every knot, where all knots are presented by
pairs, as surgery with coefficient `1` on a knot is unique. -/
theorem surgeryFormula_of_pairs
    (hpair : ∀ (M : OrientedHomologySphere) (K : Set M.carrier) (τ : Circle × ℂ → M.carrier),
      IsSeifertFramedTube M.orientation K τ → ∃ L k₀ f, IsPairPresentation M K L k₀ f)
    (hP : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (L : Link)
      (k₀ : Fin L.numComponents) (f : Fin L.numComponents → ℤ) (Δ : ℤ[T;T⁻¹]),
      IsPairPresentation M K L k₀ f →
        L.IsIntegralSurgery (Function.update f k₀ 1) N.orientation →
          IsNormalizedAlexanderPolynomialIn M.carrier K Δ → c N - c M = 3 * secondDerivAtOne Δ)
    {M N : OrientedHomologySphere} {K : Set M.carrier} {Δ : ℤ[T;T⁻¹]}
    (hR : IsReciprocalSurgery M.orientation N.orientation K 1)
    (hΔ : IsNormalizedAlexanderPolynomialIn M.carrier K Δ) :
    c N - c M = 3 * secondDerivAtOne Δ := by
  obtain ⟨τ, σ, ψ, hg⟩ := id hR
  obtain ⟨L, k₀, f, h⟩ := hpair M K τ hg.tube
  obtain ⟨N₀, hN₀, hL⟩ := h.exists_isReciprocalSurgery 1
  obtain ⟨φ, hφ⟩ := IsReciprocalSurgery.exists_diffeomorph_of_unit (ε := 1)
    (by simpa using hR : IsReciprocalSurgery M.orientation N.orientation K ((1 : ℤˣ) : ℤ)) hN₀
  rw [hi N N₀ ⟨φ.toHomeomorph, isTopologicallyOrientationPreserving_of_mdifferentiable
    (φ.mdifferentiable (by simp)) hφ⟩]
  exact hP M N₀ K L k₀ f Δ h (by simpa using hL) hΔ

/-- The surgeries on a knot in an oriented homology sphere exist, and that with coefficient `1 / 0`
gives back the manifold; so Casson's theorem follows from the existence and uniqueness of the
invariant. -/
theorem existsUnique_cassonInvariant_of
    (h : ∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam) :
    (∀ (M : OrientedHomologySphere) (K : Set M.carrier) (τ : Circle × ℂ → M.carrier),
      IsSeifertFramedTube M.orientation K τ →
        IsReciprocalSurgery M.orientation M.orientation K 0 ∧
        ∀ m : ℤ, ∃ N : OrientedHomologySphere,
          IsReciprocalSurgery M.orientation N.orientation K m) ∧
    ∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam := by
  refine ⟨fun M K τ hτ => ⟨⟨τ, τ, id, ?_⟩, M.exists_isReciprocalSurgery hτ⟩, h⟩
  obtain ⟨hτ', -⟩ := id hτ
  refine ⟨hτ, hτ'.isOpenEmbedding, hτ'.isLocalDiffeomorph, contMDiffOn_id, Set.injOn_id _, ?_,
    fun p _ => isOrientationPreserving_id _ p, fun z x _ => by rw [reciprocalTwist_zero]; rfl⟩
  rw [Set.image_id, hτ'.range_core]

/-- The invariant changes sign under reversal, once it exists and is unique. -/
theorem cassonInvariant_reverse_of
    (h : ∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam) :
    (∃! lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam) ∧
      ∀ lam : OrientedHomologySphere → ℤ, IsCassonInvariant lam →
        ∀ M : OrientedHomologySphere, lam M.reverse = -lam M :=
  ⟨h, fun _ hlam M => hlam.apply_reverse (fun _ hmu => h.unique hmu hlam) M⟩

end Canon

end
