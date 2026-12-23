/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsSeamRegion

/-!
# The seam feet beside a boundary lift of a component

Let `L` be a boundary lift of a component `R`, with deck element `N` equal to the dilation by `t`
in the frame `g`, and let `h` be a partner of `N`.  On the side of `R` the seam feet are
`log |b / c| / 2 + t ℤ`, for the matrix of `h` in the frame, on whichever side `R` is.

## Main statements

* `Teichmuller.IsSeamPartner.of_unlinked`: turns moving the axis to an unlinked one give a partner.
* `Teichmuller.IsSeamPartner.isSeamFoot_right_iff`: **the feet**, `R` on the right.
* `Teichmuller.IsSeamPartner.isSeamFoot_left_iff`: **the feet**, `R` on the left.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*} {c : κ → C(Circle, S)} {R L : Set ℍ}
  {g N h : SL(2, ℝ)} {G : κ → SL(2, ℝ)} {t : ℝ}

omit [TopologicalSpace Sbar] in
/-- A partner serves the inverse deck element as well. -/
theorem IsSeamPartner.inv_left (hh : IsSeamPartner Δ p c R L N h) :
    IsSeamPartner Δ p c R L N⁻¹ h where
  keep := hh.keep
  generate γ hγ z hz hγz := by
    obtain ⟨w, hw, e⟩ := hh.generate γ hγ z hz hγz
    refine ⟨w, (Subgroup.closure_le _).2 ?_ hw, e⟩
    rintro x (rfl | rfl)
    · have : x⁻¹ ∈ Subgroup.closure ({x⁻¹, h} : Set SL(2, ℝ)) :=
        Subgroup.subset_closure (mem_insert _ _)
      simpa using inv_mem this
    · exact Subgroup.subset_closure (mem_insert_of_mem _ rfl)
  turn := hh.turn
  turn_mul := by rw [inv_inv]; exact hh.turn_mul.symm
  moves := hh.moves

/-- An element of the group carrying the component into itself keeps it. -/
theorem image_smul_eq_of_mapsTo (hp : IsUniformization Δ p) (hR : IsOpen R)
    (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (hne : R.Nonempty) (hh : h ∈ Δ)
    (hk : ∀ z ∈ R, h • z ∈ R) : (fun z => h • z) '' R = R := by
  obtain ⟨z, hz⟩ := hne
  refine eq_of_inter_nonempty (p := p) (c := c) (isOpenMap_smul h R hR)
    (hconn.image _ (continuous_const_smul h).continuousOn) ?_ ?_ hR hconn hfree hfr
    ⟨h • z, mem_image_of_mem _ hz, hk z hz⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hp.apply_smul hh]
    exact hfree w hw
  · intro w hw
    rw [show (fun z => h • z) '' R = (Homeomorph.smul h : ℍ ≃ₜ ℍ) '' R from rfl,
      ← Homeomorph.image_frontier] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [Homeomorph.smul_apply, hp.apply_smul hh]
    exact hfr v hv

variable [T2Space S] [Finite κ]

omit [TopologicalSpace Sbar] in
/-- An element keeping the component that turns an end, as does its product with `N`, is a
partner if it moves the axis to an unlinked one. -/
theorem IsSeamPartner.of_unlinked (hp : IsUniformization Δ p) (hc : IsPantsSystem c)
    (hL : IsAxisFrame p c L g) (hh : h ∈ Δ) (hk : ∀ z ∈ R, h • z ∈ R)
    (hgen : ∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
      ∃ w ∈ Subgroup.closure {N, h}, ∀ z : ℍ, γ • z = w • z)
    (hT : IsBoundaryTurn Δ p c R h) (hT' : IsBoundaryTurn Δ p c R (N * h))
    (hun : 0 < (g⁻¹ * h * g) 0 0 * (g⁻¹ * h * g) 0 1 * (g⁻¹ * h * g) 1 0 *
      (g⁻¹ * h * g) 1 1) : IsSeamPartner Δ p c R L N h := by
  refine ⟨hk, hgen, hT, Or.inl hT', fun e => ?_⟩
  have hh' := hL.smul hp hh
  rw [e] at hh'
  rcases hL.diagonal_or hp hc hh' with h' | h' <;>
    · rw [← mul_assoc] at h'
      simp [h'.1, h'.2] at hun

variable [T2Space Sbar]

section

variable (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {gg nn : ℕ}
  (hS : Surface.IsPuncturedSurface ι gg nn) (hG : IsFrameSystem p c G)
  (hR : IsOpen R) (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (hne : R.Nonempty) (hLR : L ⊆ frontier R)
  (ht : 0 < t) (hN : N ∈ Δ) (hNg : ∀ w : ℍ, N • g • w = g • dil t • w)

include hp hc hS hG hR hconn hfree hfr hne hLR ht hN hNg

/-- The feet from a pair of turns `h` and `N * h`. -/
theorem isSeamFoot_iff_of_turns (hside : IsRightOf p c R L g) (hT : IsBoundaryTurn Δ p c R h)
    (hT' : IsBoundaryTurn Δ p c R (N * h))
    (hgen : ∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
      ∃ w ∈ Subgroup.closure {N, h}, ∀ z : ℍ, γ • z = w • z)
    (hmoves : (fun z => h • z) '' L ≠ L) (r : {r : ℝ // 0 < r}) :
    IsSeamFoot ι (fun z => p (g • z)) (geodesicUnion p G) 1 r ↔
      ∃ m : ℤ, Real.log r =
        Real.log |(g⁻¹ * h * g) 0 1 / (g⁻¹ * h * g) 1 0| / 2 + m * t := by
  set H := g⁻¹ * h * g with hH
  have hun : 0 < H 0 0 * H 0 1 * H 1 0 * H 1 1 := by
    have := hside.1.unlinked hp hc (hside.1.smul hp hT.1) hmoves.symm
    rwa [← mul_assoc] at this
  obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ : ((H 0 0 ≠ 0 ∧ H 0 1 ≠ 0) ∧ H 1 0 ≠ 0) ∧ H 1 1 ≠ 0 := by
    simpa [mul_eq_zero, not_or] using hun.ne'
  obtain ⟨x₁, x₂, hx, hx1, hx2⟩ :=
    exists_ends_of_turn hp hc hG hconn hfree hside hLR hS hT hC hB
  set K := g⁻¹ * (N * h) * g
  obtain ⟨σ, hσ0, k00, k01, k10, k11⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ K 0 0 = σ * (Real.exp t * H 0 0) ∧
      K 0 1 = σ * (Real.exp t * H 0 1) ∧ K 1 0 = σ * (Real.exp (-t) * H 1 0) ∧
      K 1 1 = σ * (Real.exp (-t) * H 1 1) := by
    rcases eq_or_eq_neg_of_forall_smul (A := K) (B := dil t * H) (fun w => by
      simp only [K, hH, mul_smul]
      rw [inv_smul_eq_iff, ← hNg, smul_inv_smul]) with e | e
    on_goal 1 => refine ⟨1, one_ne_zero, ?_⟩
    on_goal 2 => refine ⟨-1, by norm_num, ?_⟩
    all_goals
      rw [e]
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, dil_apply]
  obtain ⟨y₁, y₂, hy, hy1, hy2⟩ :=
    exists_ends_of_turn hp hc hG hconn hfree hside hLR hS (X := N * h) hT'
      (show K 1 0 ≠ 0 by rw [k10]; exact mul_ne_zero hσ0 (mul_ne_zero (Real.exp_ne_zero _) hC))
      (show K 0 1 ≠ 0 by rw [k01]; exact mul_ne_zero hσ0 (mul_ne_zero (Real.exp_ne_zero _) hB))
  have hsplit : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  change K 1 0 * (y₁ + y₂) = K 0 0 - K 1 1 at hy1
  change K 1 0 * (y₁ * y₂) = -K 0 1 at hy2
  rw [k10, k00, k11, ← hsplit] at hy1
  rw [k10, k01, ← hsplit] at hy2
  have hne' : σ * Real.exp (-t) ≠ 0 := mul_ne_zero hσ0 (Real.exp_ne_zero _)
  have hP : IsSeamPair ι (fun z => p (g • z)) (geodesicUnion p G) t H x₁ x₂ y₁ y₂ :=
    { periodic := fun z => by
        show p (g • (g⁻¹ * h * g) • z) = p (g • z)
        rw [mul_smul, mul_smul, smul_inv_smul, hp.apply_smul hT.1]
      first := hx
      second := hy
      sum₁ := hx1
      prod₁ := hx2
      sum₂ := mul_left_cancel₀ hne' (by linear_combination hy1)
      prod₂ := mul_left_cancel₀ hne' (by linear_combination hy2)
      unlinked := hun }
  exact hP.isSeamFoot_iff (isSeamChart hp hc hS.2.1.continuous hG hside.1 hN ht hNg)
    (hasSeamStabilizer hp hc hG hR hconn hfree hfr hside hLR hne hNg hgen) r

/-- **The feet, with the component on the right.** -/
theorem IsSeamPartner.isSeamFoot_right_iff (hside : IsRightOf p c R L g)
    (hh : IsSeamPartner Δ p c R L N h) (r : {r : ℝ // 0 < r}) :
    IsSeamFoot ι (fun z => p (g • z)) (geodesicUnion p G) 1 r ↔
      ∃ m : ℤ, Real.log r =
        Real.log |(g⁻¹ * h * g) 0 1 / (g⁻¹ * h * g) 1 0| / 2 + m * t := by
  rcases hh.turn_mul with h' | h'
  · exact isSeamFoot_iff_of_turns hp hc hS hG hR hconn hfree hfr hne hLR ht hN hNg hside hh.turn
      h' hh.generate hh.moves r
  have hT : IsBoundaryTurn Δ p c R (N * h⁻¹) := by
    have := h'.inv.conj hp hh.turn.1
      (image_smul_eq_of_mapsTo hp hR hconn hfree hfr hne hh.turn.1 hh.keep)
    rwa [show h * (N⁻¹ * h)⁻¹ * h⁻¹ = N * h⁻¹ by group] at this
  have hgen : ∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
      ∃ w ∈ Subgroup.closure {N, h⁻¹}, ∀ z : ℍ, γ • z = w • z := fun γ hγ z hz hγz => by
    obtain ⟨w, hw, e⟩ := hh.generate γ hγ z hz hγz
    refine ⟨w, (Subgroup.closure_le _).2 ?_ hw, e⟩
    rintro x (rfl | rfl)
    · exact Subgroup.subset_closure (mem_insert _ _)
    · have : x⁻¹ ∈ Subgroup.closure ({N, x⁻¹} : Set SL(2, ℝ)) :=
        Subgroup.subset_closure (mem_insert_of_mem _ rfl)
      simpa using inv_mem this
  have hmv : (fun z => h⁻¹ • z) '' L ≠ L := fun e => hh.moves <| by
    conv_lhs => rw [← e]
    simp [← image_comp]
  rw [isSeamFoot_iff_of_turns hp hc hS hG hR hconn hfree hfr hne hLR ht hN hNg hside hh.turn.inv
    hT hgen hmv r, show g⁻¹ * h⁻¹ * g = (g⁻¹ * h * g)⁻¹ by group,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [neg_div_neg_eq]

/-- **The feet, with the component on the left.** -/
theorem IsSeamPartner.isSeamFoot_left_iff (hside : IsRightOf p c R L (g * axisFlip))
    (hh : IsSeamPartner Δ p c R L N h) (r : {r : ℝ // 0 < r}) :
    IsSeamFoot ι (fun z => p (g • z)) (geodesicUnion p G) (-1) r ↔
      ∃ m : ℤ, Real.log r =
        Real.log |(g⁻¹ * h * g) 0 1 / (g⁻¹ * h * g) 1 0| / 2 + m * t := by
  have hNg' : ∀ w : ℍ, N⁻¹ • (g * axisFlip) • w = (g * axisFlip) • dil t • w := fun w => by
    rw [inv_smul_eq_iff, mul_smul, mul_smul, axisFlip_smul_dil, hNg, ← mul_smul (dil t),
      ← dil_add, add_neg_cancel, dil_zero, one_smul]
  have key := hh.inv_left.isSeamFoot_right_iff hp hc hS hG hR hconn hfree hfr hne hLR ht
    (Δ.inv_mem hN) hNg' hside (invHeight r)
  simp only [mul_smul] at key
  rw [isSeamFoot_neg_iff, key]
  have hr : Real.log (invHeight r : ℝ) = -Real.log r := Real.log_inv r
  have hH : Real.log |((g * axisFlip)⁻¹ * h * (g * axisFlip)) 0 1 /
      ((g * axisFlip)⁻¹ * h * (g * axisFlip)) 1 0| =
        -Real.log |(g⁻¹ * h * g) 0 1 / (g⁻¹ * h * g) 1 0| := by
    rw [← Real.log_inv, ← abs_inv, inv_div,
      show (g * axisFlip)⁻¹ * h * (g * axisFlip) = axisFlip⁻¹ * (g⁻¹ * h * g) * axisFlip by group]
    set H := g⁻¹ * h * g
    simp [axisFlip, coe_slMk, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      neg_div_neg_eq]
  rw [hr, hH]
  refine ⟨fun ⟨m, e⟩ => ⟨-m, ?_⟩, fun ⟨m, e⟩ => ⟨-m, ?_⟩⟩ <;> push_cast <;> linarith

end

end Teichmuller
