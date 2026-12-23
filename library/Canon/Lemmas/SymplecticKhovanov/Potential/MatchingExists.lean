import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Rescaled
import Canon.Lemmas.SymplecticKhovanov.Potential.Collision
import Canon.Lemmas.SymplecticKhovanov.Potential.Extension
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Matching

/-!
# Lagrangians of matchings for a potential exist

Every crossingless matching has a Lagrangian for every potential on the slices, and some Lagrangian
is a compact submanifold of the fibre over the endpoints that is exact for the potential.

## Main result

* `SymplecticKhovanov.IsSlicePotential.exists_isMatchingLagrangian`
* `SymplecticKhovanov.IsSlicePotential.exists_isNestedMatchingLagrangian`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith SeidelSmith.Transport
  FurtherProofs.SeidelSmith
open scoped ContDiff

namespace SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ}

/-- Rescaled transport exists on the fibres of the slice. -/
theorem IsSlicePotential.exists_isRescaledTransport_fibre (h : IsSlicePotential n α φ) (hn : 1 ≤ n)
    {β : ℝ → Fin (2 * n) → ℂ} (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ s ∈ Icc (0 : ℝ) 1, Injective (β s))
    {A : Set (Slice n)} (hA : IsCompact A) :
    ∃ c σ U, KahlerPotential.IsRescaledTransport (slicePotential n φ) (fun s => fibre n (β s)) c σ U
      ∧ ∀ y ∈ A, slicePotential n φ y ≤ c := by
  obtain ⟨C, hC⟩ := h.exists_sq_fderiv_le
  obtain ⟨R, hR⟩ := h.exists_norm_le_fibreEquation hn
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hβ.continuous)
  have h1 := KahlerPotential.exists_isRescaledTransport (isTameFamily_fibreEquation hn)
    h.isKahlerPotential h.isCompact_sublevel hC hβ hβ'
    ⟨R, fun s hs => hR _ (mem_image_of_mem β hs)⟩ hA
  simpa only [level_fibreEquation hn] using h1

/-- Rescaled transport exists on the loci of a matching. -/
theorem IsSlicePotential.exists_isRescaledTransport_lociPath (h : IsSlicePotential (n + 1) α φ)
    {δ : Fin (n + 1) → ℝ → ℂ} (hδ : IsCrossinglessMatching δ) {A : Set (Slice (n + 1))}
    (hA : IsCompact A) :
    ∃ c σ U, KahlerPotential.IsRescaledTransport (slicePotential (n + 1) φ) (lociPath δ) c σ U
      ∧ ∀ y ∈ A, slicePotential (n + 1) φ y ≤ c := by
  obtain ⟨C, hC⟩ := h.exists_sq_fderiv_le
  obtain ⟨R, hR⟩ := h.exists_norm_le_lociPath hδ
  obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hlev⟩ := exists_isTameFamily_lociPath hδ
  rw [← hlev] at hR
  have h1 := KahlerPotential.exists_isRescaledTransport hG h.isKahlerPotential
    h.isCompact_sublevel hC hβ (fun s _ => hO s) ⟨R, fun s hs y hy hc => hR s hs y hy fun w hw =>
      hc w ((hG.mem_tangent_iff (hO s) hy w).1 hw)⟩ hA
  rwa [hlev] at h1

/-- **Matchings have Lagrangians** for every potential on the slices: compact submanifolds of the
fibre over the endpoints that are exact for the potential. -/
theorem IsSlicePotential.exists_isMatchingLagrangian (h : IsSlicePotential n α φ)
    {δ : Fin n → ℝ → ℂ} (hδ : IsCrossinglessMatching δ) :
    ∃ L, KahlerPotential.IsMatchingLagrangian φ n δ L ∧
      IsPotentialPath (2 * n) (fun _ => fibre n (endpoints δ)) (fun _ => slicePotential n φ) L
        fun _ => id := by
  induction n with
  | zero =>
    rw [fibre_zero]
    exact ⟨univ, rfl, isPotentialPath_univ _⟩
  | succ n ih =>
    obtain ⟨L', hL', hL⟩ := ih h.of_succ (isCrossinglessMatching_succ hδ)
    obtain ⟨g, hg, hg'⟩ := exists_isPotentialPath_extendByZero
      (fun _ _ => h.contDiff_slicePotential.differentiable (by simp)) hL
    have hA := hg.member (left_mem_Icc.2 zero_le_one)
    rw [image_image, image_congr fun y hy => hg' 0 y hy, ← lociPath_zero] at hA
    obtain ⟨c, σ, U, hU, hc⟩ := h.exists_isRescaledTransport_lociPath hδ hA.isCompact
    obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hlev⟩ := exists_isTameFamily_lociPath hδ
    obtain ⟨C, hC⟩ := h.exists_sq_fderiv_le
    have hK := KahlerPotential.isPotentialPath_rescaled hG hβ (fun s _ => hO s) h.isCompact_sublevel
      hC (hlev ▸ hU) hc
      (by rwa [congrFun hlev 0])
    rw [congrFun hlev 1] at hK
    obtain ⟨s₀, hs₀, V, hV, hV'⟩ :=
      KahlerPotential.exists_isRelativeVanishingCycle h.isKahlerPotential hδ hK
    have hn := Nat.le_add_left 1 n
    have hT := isTameFamily_fibreEquation hn
    obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
    have hβ' : ContDiff ℝ ∞ fun r : ℝ => collision δ (s₀ * (1 - r)) :=
      (hε.contDiff_collision.comp (contDiff_prodMk_right 0)).comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))
    have hO' : ∀ r ∈ Icc (0 : ℝ) 1, Injective (collision δ (s₀ * (1 - r))) := fun r hr =>
      injective_collision hδ ⟨mul_nonneg hs₀.1 (by linarith [hr.2]),
        (mul_le_of_le_one_right hs₀.1 (by linarith [hr.1])).trans_lt hs₀.2⟩
    obtain ⟨c', σ', U', hU', hc'⟩ := h.exists_isRescaledTransport_fibre hn hβ' hO' hV'.isCompact
    have hL₁ := KahlerPotential.isPotentialPath_rescaled hT hβ' hO' h.isCompact_sublevel hC
      (by simpa only [level_fibreEquation hn]) hc'
      (by simpa only [level_fibreEquation hn, sub_zero, mul_one])
    simp only [level_fibreEquation hn, sub_self, mul_zero, collision_zero] at hL₁
    rw [image_image] at hV
    exact ⟨_, ⟨hδ, L', c, σ, U, s₀, V, c', σ', U', hL', hU,
      fun y hy => hc _ (mem_image_of_mem _ hy), hs₀.1, hV, hU', hc', rfl⟩, hL₁⟩

/-- **Nested matchings have Lagrangians** for every potential on the slices. -/
theorem IsSlicePotential.exists_isNestedMatchingLagrangian (h : IsSlicePotential n α φ)
    {t : Fin (2 * n) → ℝ} (ht : StrictMono t) :
    ∃ L, KahlerPotential.IsNestedMatchingLagrangian φ n t L ∧
      IsPotentialPath (2 * n) (fun _ => fibre n fun k => (t k : ℂ)) (fun _ => slicePotential n φ) L
        fun _ => id := by
  obtain ⟨L, h1, h2⟩ := h.exists_isMatchingLagrangian (isCrossinglessMatching_nestedArcs ht)
  exact ⟨L, ⟨ht, h1⟩, fibre_endpoints_nestedArcs t ▸ h2⟩

end SymplecticKhovanov
