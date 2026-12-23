/-
Equivariant maps averaged from weighted local maps.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Periodize

/-!
# Weighted averages of translated maps

Maps with non-negative weights whose translates are locally finite and cover the space average to
a map that is equivariant for a given cocycle.  Where all translates of positive weight have one
value, the average has that value.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_isEquivariant_of_weights`
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c : Γ → Fin 3 → ℂ}

/-- **Averaging**: weights with locally finite translates that cover the space turn maps into an
equivariant map. -/
theorem exists_isEquivariant_of_weights (hc : ∀ g k, c (g * k) = c g + adjointAct (L g) (c k))
    {κ : Type*} (w : κ → ℂ × ℝ → ℝ) (m : κ → ℂ × ℝ → Fin 3 → ℂ)
    (hw : ∀ k, ContDiffOn ℝ 2 (w k) {y | 0 < y.2}) (hm : ∀ k, ContDiffOn ℝ 2 (m k) {y | 0 < y.2})
    (h0 : ∀ k y, 0 ≤ w k y)
    (hfin : ∀ p : UpperHalfSpace, ∃ s : Finset (κ × Γ), ∀ᶠ q in 𝓝 p, ∀ k ∉ s,
      w k.1 (coords (k.2⁻¹ • q)) = 0)
    (hpos : ∀ p : UpperHalfSpace, ∃ k : κ × Γ, w k.1 (coords (k.2⁻¹ • p)) ≠ 0) :
    ∃ f, IsEquivariant L c f ∧ ∀ (p : UpperHalfSpace) (v : Fin 3 → ℂ),
      (∀ i γ, w i (coords (γ⁻¹ • p)) ≠ 0 →
        adjointAct (L γ) (m i (coords (γ⁻¹ • p))) + c γ = v) → f (coords p) = v := by
  let W : κ × Γ → ℂ × ℝ → ℝ := fun k y =>
    w k.1 (coordinateMap ((k.2⁻¹ : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) y)
  let A : κ × Γ → ℂ × ℝ → Fin 3 → ℂ := fun k y =>
    W k y • (translateMap L k.2 (m k.1) y + c k.2)
  have hW : ∀ (k : κ × Γ) (p : UpperHalfSpace), W k (coords p) = w k.1 (coords (k.2⁻¹ • p)) :=
    fun k p => congrArg (w k.1) (coordinateMap_coords _ p)
  have hA : ∀ (k : κ × Γ) (p : UpperHalfSpace), A k (coords p) = w k.1 (coords (k.2⁻¹ • p)) •
      (adjointAct (L k.2) (m k.1 (coords (k.2⁻¹ • p))) + c k.2) := fun k p => by
    show _ • (adjointActL _ _ + _) = _
    rw [hW, coordinateMap_coords, adjointActL_apply]
    rfl
  have hU : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  choose s hs using hfin
  have hnear : ∀ p, (∀ᶠ y in 𝓝 (coords p), ∑' k, W k y = ∑ k ∈ s p, W k y) ∧
      ∀ᶠ y in 𝓝 (coords p), ∑' k, A k y = ∑ k ∈ s p, A k y := by
    intro p
    rw [← isOpenEmbedding_coords.map_nhds_eq p, eventually_map, eventually_map]
    refine ⟨(hs p).mono fun q hq => tsum_eq_sum fun k hk => (hW k q).trans (hq k hk),
      (hs p).mono fun q hq => tsum_eq_sum fun k hk => ?_⟩
    rw [hA, hq k hk, zero_smul]
  have hsW : ∀ p, Summable fun k => W k (coords p) := fun p =>
    summable_of_ne_finset_zero (s := s p) fun k hk => (hW k p).trans ((hs p).self_of_nhds k hk)
  have hsA : ∀ p, Summable fun k => A k (coords p) := fun p =>
    summable_of_ne_finset_zero (s := s p) fun k hk => by
      rw [hA, (hs p).self_of_nhds k hk, zero_smul]
  have hden : ∀ p, ∑' k, W k (coords p) ≠ 0 := fun p => by
    obtain ⟨k, hk⟩ := hpos p
    exact ((hsW p).tsum_pos (fun k => h0 _ _) k
      (lt_of_le_of_ne (h0 _ _) fun e => hk (((hW k p).symm.trans e.symm)))).ne'
  refine ⟨fun y => (∑' k, W k y)⁻¹ • ∑' k, A k y, ⟨fun y hy => ?_, fun δ p => ?_⟩,
    fun p v hv => ?_⟩
  · obtain ⟨p, rfl⟩ : y ∈ Set.range coords := by rwa [range_coords]
    have hd : ∀ k, ContDiffAt ℝ 2 (W k) (coords p) := fun k =>
      ((hw k.1).contDiffAt (hU.mem_nhds (coordinateMap_pos _ hy))).comp _
        (contDiffAt_coordinateMap _ hy)
    have hn : ∀ k, ContDiffAt ℝ 2 (A k) (coords p) := fun k =>
      (hd k).smul ((contDiffAt_translateMap (hm k.1) k.2 hy).add contDiffAt_const)
    have hD : ContDiffAt ℝ 2 (fun y => ∑' k, W k y) (coords p) :=
      (ContDiffAt.sum fun k _ => hd k).congr_of_eventuallyEq (hnear p).1
    have hN : ContDiffAt ℝ 2 (fun y => ∑' k, A k y) (coords p) :=
      (ContDiffAt.sum fun k _ => hn k).congr_of_eventuallyEq (hnear p).2
    exact ((hD.inv (hden p)).smul hN).contDiffWithinAt
  · let e : κ × Γ ≃ κ × Γ := Equiv.prodCongr (Equiv.refl κ) (Equiv.mulLeft δ)
    have he : ∀ k, (e k).2⁻¹ • (δ • p) = k.2⁻¹ • p := fun k => by
      show (δ * k.2)⁻¹ • (δ • p) = _
      rw [mul_inv_rev, mul_smul, inv_smul_smul]
    have hWe : ∀ k, W (e k) (coords (δ • p)) = W k (coords p) := fun k => by
      rw [hW, hW, he]
      rfl
    have hAe : ∀ k, A (e k) (coords (δ • p)) =
        adjointActL (L δ) (A k (coords p)) + W k (coords p) • c δ := fun k => by
      rw [hA, hA, hW, he, map_smul, adjointActL_apply, adjointAct_add, ← adjointAct_mul,
        ← map_mul L, ← smul_add]
      refine congrArg _ ?_
      rw [add_assoc, add_comm (adjointAct (L δ) _) (c δ), ← hc]
      rfl
    show (∑' k, W k (coords (δ • p)))⁻¹ • ∑' k, A k (coords (δ • p)) =
      adjointAct (L δ) ((∑' k, W k (coords p))⁻¹ • ∑' k, A k (coords p)) + c δ
    rw [← e.tsum_eq (fun k => W k (coords (δ • p))), ← e.tsum_eq (fun k => A k (coords (δ • p))),
      tsum_congr hWe, tsum_congr hAe, ((adjointActL (L δ)).summable (hsA p)).tsum_add
        ((hsW p).smul_const (c δ)), ← (adjointActL (L δ)).map_tsum (hsA p),
      (hsW p).tsum_smul_const, smul_add, inv_smul_smul₀ (hden p), ← adjointActL_apply, map_smul]
  · have : ∀ k, A k (coords p) = W k (coords p) • v := fun k => by
      rw [hA, hW]
      rcases eq_or_ne (w k.1 (coords (k.2⁻¹ • p))) 0 with h | h
      · rw [h, zero_smul, zero_smul]
      · rw [hv _ _ h]
    show (∑' k, W k (coords p))⁻¹ • ∑' k, A k (coords p) = v
    rw [tsum_congr this, (hsW p).tsum_smul_const, inv_smul_smul₀ (hden p)]

end SpineCalculus.InfinitesimalRigidity

end
