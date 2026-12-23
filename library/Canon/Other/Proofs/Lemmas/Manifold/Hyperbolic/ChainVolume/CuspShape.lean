import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.NearHolonomy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.PeripheralStabilizer

/-!
# The volume near the complete structure of a cusp

When the member at `0` of a family of representations is the holonomy of cusp data at infinity,
the meridian and the longitude commute and the shape of the parabolic pair is the non-real modulus
of the cusp; so the volume on a peripheral chain vanishes at no parameter near `0`.

## Main results

* `Canon.IsCuspData.eventually_chainVolume_ne_zero`
-/

noncomputable section

open Complex Matrix Filter Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 IdealTetrahedron

namespace IsCuspData

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

variable {G : Type*} [Group G] {μ l : G} {Φ : G ≃* Γ} {h : ℝ} {s : ℂ}

/-- A lift of the longitude of cusp data at infinity is the translation by the modulus, up to
sign. -/
theorem apply_zero_one_div (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => h)
      (fun _ => Φ μ) (fun _ => Φ l) fun _ => s)
    {ρ₀ : G →* SL(2, ℂ)} (hΦ : ∀ x, (Φ x).1 = toIsometryEquiv (ρ₀ x)) {L : ℂ}
    (hl : (ρ₀ l).1 *ᵥ ![1, 0] = L • ![1, 0]) : (ρ₀ l).1 0 1 / L = s := by
  have hiso : toIsometryEquiv (ρ₀ l) = toIsometryEquiv (translationMatrix s) :=
    IsometryEquiv.ext fun p => by
      rw [← hΦ, toIsometryEquiv_apply]
      have := hD.longitude_smul () p
      simp only [one_smul] at this
      exact this
  have h00 : (ρ₀ l).1 0 0 = L := by simpa [mulVec, dotProduct] using congrFun hl 0
  rcases eq_or_eq_neg_of_toIsometryEquiv_eq hiso with e | e <;>
    rw [← h00, e] <;> simp [translationMatrix_coe]

/-- In a family of representations whose member at `0` is the holonomy of cusp data at infinity,
the volume on a peripheral chain of positive multiplicity vanishes at no parameter near `0`. -/
theorem eventually_chainVolume_ne_zero (hD : IsCuspData Γ (fun _ : Unit => (1 : SL(2, ℂ)))
      (fun _ => h) (fun _ => Φ μ) (fun _ => Φ l) fun _ => s)
    {c : (Fin 4 → G) →₀ ℤ} {N : ℕ} (hc : IsPeripheralChain μ l c N) (hN : 0 < N) {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {ρ : ℂ → G →* SL(2, ℂ)} {L : ℂ → ℂ}
    (hΦ : ∀ x, (Φ x).1 = toIsometryEquiv (ρ 0 x))
    (hρ : ∀ g i j, AnalyticOnNhd ℂ (fun u => (ρ u g).1 i j) U) (hL : AnalyticOnNhd ℂ L U)
    (hm : ∀ u ∈ U, (ρ u μ).1 = !![exp (u / 2), 1; 0, exp (-(u / 2))])
    (hl : ∀ u ∈ U, (ρ u l).1 *ᵥ ![1, 0] = L u • ![1, 0])
    (hsep : ∀ g, vecDet ![1, 0] ((ρ 0 g).1 *ᵥ ![1, 0]) = 0 → g ∈ Subgroup.closure {μ, l}) :
    ∀ᶠ u in 𝓝[≠] 0, chainVolume c (ρ u) ![1, 0] ≠ 0 :=
  Canon.eventually_chainVolume_ne_zero hc hN hU h0 hρ hL hm hl
    (Φ.injective (by simpa only [map_mul] using (hD.commute_meridian_longitude ()).eq)) hsep
    (by rw [hD.apply_zero_one_div hΦ (hl 0 h0)]; exact hD.tau_im_ne_zero ())

end IsCuspData

end Canon

end
