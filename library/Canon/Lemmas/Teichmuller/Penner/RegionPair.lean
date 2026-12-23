/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.RegionSign

/-!
# The partner of a boundary lift

At a boundary lift of a component over a piece, with deck element `N`, a second element `h`
generates with `N` the elements keeping the component, `h` and `N * h` are the turns of the other
two ends, up to inverses, and `h` moves the axis of `N` to an unlinked one.

## Main statements

* `Teichmuller.closure_pieceTurn`: any two of the turns generate.
* `Teichmuller.exists_seam_partner`: **the partner**.
-/

open UpperHalfPlane Topology Filter Set MeasureTheory Surface.PointPush
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The product of the turns in their cyclic order is `1`. -/
theorem pieceTurn_mul (A B : SL(2, ℝ)) (k : Fin 3) :
    pieceTurn A B k * pieceTurn A B (k + 1) * pieceTurn A B (k + 2) = 1 := by
  fin_cases k <;> simp [pieceTurn, mul_assoc]

/-- **Any two of the turns generate.** -/
theorem closure_pieceTurn (A B : SL(2, ℝ)) (k : Fin 3) :
    Subgroup.closure {pieceTurn A B k, pieceTurn A B (k + 1)} = Subgroup.closure {A, B} := by
  have hA : A ∈ Subgroup.closure ({A, B} : Set SL(2, ℝ)) := Subgroup.subset_closure (Or.inl rfl)
  have hB : B ∈ Subgroup.closure ({A, B} : Set SL(2, ℝ)) := Subgroup.subset_closure (Or.inr rfl)
  have hT : ∀ j, pieceTurn A B j ∈ Subgroup.closure {A, B} := fun j => by
    fin_cases j
    exacts [hA, hB, inv_mem (mul_mem hA hB)]
  have hall : ∀ j, pieceTurn A B j ∈
      Subgroup.closure {pieceTurn A B k, pieceTurn A B (k + 1)} := fun j => by
    have h0 : pieceTurn A B k ∈ Subgroup.closure {pieceTurn A B k, pieceTurn A B (k + 1)} :=
      Subgroup.subset_closure (Or.inl rfl)
    have h1 : pieceTurn A B (k + 1) ∈ Subgroup.closure {pieceTurn A B k, pieceTurn A B (k + 1)} :=
      Subgroup.subset_closure (Or.inr rfl)
    have h2 : pieceTurn A B (k + 2) ∈
        Subgroup.closure {pieceTurn A B k, pieceTurn A B (k + 1)} := by
      rw [eq_inv_of_mul_eq_one_right (pieceTurn_mul A B k)]
      exact inv_mem (mul_mem h0 h1)
    rcases (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) k j with rfl | rfl | rfl
    exacts [h0, h1, h2]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro _ (rfl | rfl) <;> exact hT _
  · rintro _ (rfl | rfl)
    exacts [hall 0, hall 1]

/-- An inverse has the same commutator determinant. -/
theorem det_commutator_inv (X Y : SL(2, ℝ)) :
    (((X⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * Y -
        (Y : Matrix (Fin 2) (Fin 2) ℝ) * (X⁻¹ : SL(2, ℝ))).det =
      ((X : Matrix (Fin 2) (Fin 2) ℝ) * Y - (Y : Matrix (Fin 2) (Fin 2) ℝ) * X).det := by
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  ring

/-- The order does not matter for the commutator determinant. -/
theorem det_commutator_swap (X Y : SL(2, ℝ)) :
    ((Y : Matrix (Fin 2) (Fin 2) ℝ) * X - (X : Matrix (Fin 2) (Fin 2) ℝ) * Y).det =
      ((X : Matrix (Fin 2) (Fin 2) ℝ) * Y - (Y : Matrix (Fin 2) (Fin 2) ℝ) * X).det := by
  rw [← neg_sub, Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul]

/-- Elements acting as powers of one element have a singular commutator. -/
theorem det_commutator_eq_zero_of_zpow {X Y : SL(2, ℝ)} {n : ℤ}
    (h : ∀ z : ℍ, Y • z = X ^ n • z) :
    ((X : Matrix (Fin 2) (Fin 2) ℝ) * Y - (Y : Matrix (Fin 2) (Fin 2) ℝ) * X).det = 0 := by
  rw [det_commutator_of_smul (g := 1) (a := X) (b := X ^ n) (fun w => by simp)
    (fun w => by simpa using h w), ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul, ← zpow_one_add, ← zpow_add_one, add_comm 1 n, sub_self,
    Matrix.det_zero]

/-- An element that does not commute with a deck element moves its axis to an unlinked one. -/
theorem unlinked_of_det_commutator_neg {S : Type*} [TopologicalSpace S] [T2Space S]
    {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*} [Finite κ] {c : κ → C(Circle, S)}
    (hp : IsUniformization Δ p) (hc : IsPantsSystem c) {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) {N h : SL(2, ℝ)} (hN : N ∈ Δ)
    (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) (hh : h ∈ Δ)
    (hdet : ((N : Matrix (Fin 2) (Fin 2) ℝ) * h - (h : Matrix (Fin 2) (Fin 2) ℝ) * N).det < 0)
    {g : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0) (hg : ∀ w : ℍ, N • g • w = g • dil t • w) {b : ℝ}
    (hcone : ∀ z ∈ range l, |(g⁻¹ • z).re| ≤ b * (g⁻¹ • z).im) :
    0 < (g⁻¹ * h * g) 0 0 * (g⁻¹ * h * g) 0 1 * (g⁻¹ * h * g) 1 0 * (g⁻¹ * h * g) 1 1 := by
  obtain ⟨m, hm, hml⟩ := exists_lift_smul hp hl hh
  have hne : range l ≠ range m := fun e => by
    obtain ⟨n, hn⟩ := exists_zpow_of_smul_mem_range hp hc hl hN hNl hh (s := 0) (by
      rw [e, ← hml]
      exact mem_range_self 0)
    exact hdet.ne (det_commutator_eq_zero_of_zpow hn)
  have hpos := axes_unlinked hp hc hl hm hne hN (M := h * N * h⁻¹)
    (Δ.mul_mem (Δ.mul_mem hh hN) (Δ.inv_mem hh)) (q := h * g) ht ht hg (fun w => by
      rw [mul_smul, mul_smul, mul_smul h g, inv_smul_smul, hg, mul_smul h g]) hcone (k' := b) (by
      rintro _ ⟨s, rfl⟩
      rw [hml, mul_inv_rev, mul_smul, inv_smul_smul]
      exact hcone _ (mem_range_self s))
  rwa [← mul_assoc] at hpos

variable {S : Type*} [TopologicalSpace S] [T2Space S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)} {R : Set ℍ} {q : ℍ → ℂ} {A B : SL(2, ℝ)}
  {E : Fin 3 → C(leftHalfPlane, ℍ)}
  (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R) (hconn : IsPreconnected R)
  (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
  (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))
  {D : Set ℍ} (hD : MeasurableSet D) (hDsurj : p '' D = univ) (hDfin : volume D < ⊤)
  (hq : IsPieceChart Δ R q)
  (hE : ∀ k, IsEndMap Δ R (fun z => toZero k (q z)) (E k) (pieceTurn A B k))

include hp hc hR hconn hfree hfr hD hDsurj hDfin hq hE

/-- Two of the turns, or their inverses, have a commutator of negative determinant. -/
theorem det_commutator_pieceTurn_neg_of_ne {j k : Fin 3} (hjk : j ≠ k) {X Y σ : SL(2, ℝ)}
    (hX : (∀ z : ℍ, X • σ • z = σ • pieceTurn A B k • z) ∨
      ∀ z : ℍ, X • σ • z = σ • (pieceTurn A B k)⁻¹ • z)
    (hY : (∀ z : ℍ, Y • σ • z = σ • pieceTurn A B j • z) ∨
      ∀ z : ℍ, Y • σ • z = σ • (pieceTurn A B j)⁻¹ • z) :
    ((X : Matrix (Fin 2) (Fin 2) ℝ) * Y - (Y : Matrix (Fin 2) (Fin 2) ℝ) * X).det < 0 := by
  have h := (hE k).det_commutator_neg hp hc hR hconn hfree hfr hD hDsurj hDfin (hq.comp k)
    (hq.comp j) (fun z hz h1 h2 => ?_) (hE j)
  · rcases hX with hX | hX <;> rcases hY with hY | hY <;> rw [det_commutator_of_smul hX hY]
    · exact h
    · rwa [det_commutator_swap, det_commutator_inv, det_commutator_swap]
    · rwa [det_commutator_inv]
    · rwa [det_commutator_inv, det_commutator_swap, det_commutator_inv, det_commutator_swap]
  · have hz0 := (mem_twicePuncturedPlane.1 (hq.mem z hz)).1
    have e1 : 1 ≤ ‖q z‖ + ‖1 - q z‖ := by simpa using norm_add_le (q z) (1 - q z)
    have e2 : ‖q z‖ ≤ 1 + ‖1 - q z‖ := by simpa using norm_sub_le (1 : ℂ) (1 - q z)
    have e3 : ‖q z‖ * ‖(q z)⁻¹‖ = 1 := by rw [← norm_mul, mul_inv_cancel₀ hz0, norm_one]
    fin_cases j <;> fin_cases k <;> simp [toZero] at hjk h1 h2 <;>
      nlinarith [norm_nonneg (q z), norm_nonneg ((q z)⁻¹), norm_nonneg (1 - q z), norm_inv (q z)]

variable {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) (hlR : range l ⊆ frontier R)
  {N : SL(2, ℝ)} (hN : N ∈ Δ) (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s)

include hl hlR hN hNl

omit hlR in
/-- An element that turns an end and does not commute with the deck element is parabolic with a
horoball in the component or the deck element, or the inverse, of another boundary lift. -/
theorem exists_horoball_or_lift_of_turn {j : Fin 3} {σ X : SL(2, ℝ)} (hσ : σ ∈ Δ)
    (hσR : ∀ z ∈ R, σ • z ∈ R)
    (hlt : ((N : Matrix (Fin 2) (Fin 2) ℝ) * X - (X : Matrix (Fin 2) (Fin 2) ℝ) * N).det < 0)
    (hX : (∀ z : ℍ, X • σ • z = σ • pieceTurn A B j • z) ∨
      ∀ z : ℍ, X • σ • z = σ • (pieceTurn A B j)⁻¹ • z) :
    (∃ (g : SL(2, ℝ)) (s : ℝ), s ≠ 0 ∧ (∀ w : ℍ, X • g • w = g • trans s • w) ∧
      ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → g • w ∈ R) ∨
    ∃ (i' : κ) (m : C(ℝ, ℍ)) (M : SL(2, ℝ)), (∀ s, p (m s) = turns (c i') s) ∧
      range m ⊆ frontier R ∧ range m ≠ range l ∧ M ∈ Δ ∧
      (∀ (n : ℤ) (s : ℝ), m (s + n) = M ^ n • m s) ∧
      ((∀ z : ℍ, X • z = M • z) ∨ ∀ z : ℍ, X • z = M⁻¹ • z) := by
  set T := σ * pieceTurn A B j * σ⁻¹ with hT
  obtain ⟨ε, hε, hXT⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z : ℍ, X • z = T ^ ε • z := by
    rcases hX with h | h
    · exact ⟨1, Or.inl rfl, fun z => by
        rw [zpow_one, hT, mul_smul, mul_smul, ← h, smul_inv_smul]⟩
    · exact ⟨-1, Or.inr rfl, fun z => by
        rw [zpow_neg_one, hT, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul, ← h,
          smul_inv_smul]⟩
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rcases ((hE j).smul (hq.comp j) hσ hσR).exists_translation_or_lift hp hc hR hconn hfree hfr
      (hq.comp j) hD hDsurj hDfin with
    ⟨g, s, hs, hg, Y, hY⟩ | ⟨i', m, M, hm, hmR, hM, hMm, -, -, hor⟩
  · refine Or.inl ⟨g, ε * s, mul_ne_zero (Int.cast_ne_zero.2 hε0) hs, fun w => ?_, Y,
      fun w hw => ?_⟩
    · rw [hXT, zpow_smul_of_smul hg, trans_zpow]
    · obtain ⟨v, -, e⟩ := hY w hw
      rw [← e]
      exact ((hE j).smul (hq.comp j) hσ hσR).mem v
  · have hXM : (∀ z : ℍ, X • z = M • z) ∨ ∀ z : ℍ, X • z = M⁻¹ • z := by
      rcases hε with rfl | rfl <;> rcases hor with h | h
      · exact Or.inl fun z => by rw [hXT, zpow_one, h]
      · exact Or.inr fun z => by rw [hXT, zpow_one, h]
      · exact Or.inr fun z => by
          rw [hXT, zpow_neg_one, inv_smul_eq_iff, h, smul_inv_smul]
      · exact Or.inl fun z => by rw [hXT, zpow_neg_one, inv_smul_eq_iff, h, inv_smul_smul]
    refine Or.inr ⟨i', m, M, hm, hmR, fun e => ?_, hM, hMm, hXM⟩
    have hNM := smul_eq_deck_of_range_eq hp hc hl hN hNl hm hM hMm e.symm
    refine hlt.ne ?_
    rcases hXM with h | h
    · exact det_commutator_eq_zero_of_zpow (n := 1) fun z => by rw [h, zpow_one, hNM]
    · exact det_commutator_eq_zero_of_zpow (n := -1) fun z => by
        rw [h, zpow_neg_one, eq_inv_smul_iff, hNM, smul_inv_smul]

/-- **The partner of a boundary lift.** An element `h` that generates with the deck element the
elements keeping the component, such that `h` and `N * h` turn the other two ends and `h` moves
the axis to an unlinked one. -/
theorem exists_seam_partner
    (hgen : ∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
      ∃ w ∈ Subgroup.closure {A, B}, ∀ z : ℍ, γ • z = w • z)
    {g : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0) (hg : ∀ w : ℍ, N • g • w = g • dil t • w) {b : ℝ}
    (hcone : ∀ z ∈ range l, |(g⁻¹ • z).re| ≤ b * (g⁻¹ • z).im) :
    ∃ h ∈ Δ, (∀ z ∈ R, h • z ∈ R) ∧
      (∀ γ ∈ Δ, ∀ z ∈ R, γ • z ∈ R →
        ∃ w ∈ Subgroup.closure {N, h}, ∀ z : ℍ, γ • z = w • z) ∧
      (∀ X ∈ ({h, N * h} : Set SL(2, ℝ)),
        (∃ (g' : SL(2, ℝ)) (s : ℝ), s ≠ 0 ∧ (∀ w : ℍ, X • g' • w = g' • trans s • w) ∧
          ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → g' • w ∈ R) ∨
        ∃ (i' : κ) (m : C(ℝ, ℍ)) (M : SL(2, ℝ)), (∀ s, p (m s) = turns (c i') s) ∧
          range m ⊆ frontier R ∧ range m ≠ range l ∧ M ∈ Δ ∧
          (∀ (n : ℤ) (s : ℝ), m (s + n) = M ^ n • m s) ∧
          ((∀ z : ℍ, X • z = M • z) ∨ ∀ z : ℍ, X • z = M⁻¹ • z)) ∧
      ((N : Matrix (Fin 2) (Fin 2) ℝ) * h - (h : Matrix (Fin 2) (Fin 2) ℝ) * N).det < 0 ∧
      0 < (g⁻¹ * h * g) 0 0 * (g⁻¹ * h * g) 0 1 * (g⁻¹ * h * g) 1 0 * (g⁻¹ * h * g) 1 1 := by
  obtain ⟨k, σ, hσ, hσR, -, hNσ⟩ := exists_smul_eq_pieceTurn_of_lift hp hc hR hconn hfree hfr
    hD hDsurj hDfin hl hlR hN hNl hq hE
  set T := pieceTurn A B
  have hTR : ∀ j, ∀ z ∈ R, T j • z ∈ R := fun j =>
    hq.smul_mem _ (hE j).mem_group _ ((hE j).mem ⟨-1, by simp⟩) ((hE j).turn_eq _ ▸ (hE j).mem _)
  have hTR' : ∀ j, ∀ z ∈ R, (T j)⁻¹ • z ∈ R := fun j => by
    let w₀ : leftHalfPlane := ⟨-1, by simp⟩
    exact hq.smul_mem _ (Δ.inv_mem (hE j).mem_group) _ (hTR j _ ((hE j).mem w₀))
      (by rw [inv_smul_smul]; exact (hE j).mem w₀)
  have hσR' : ∀ z ∈ R, σ⁻¹ • z ∈ R := by
    let w₀ : leftHalfPlane := ⟨-1, by simp⟩
    exact hq.smul_mem _ (Δ.inv_mem hσ) _ (hσR _ ((hE 0).mem w₀))
      (by rw [inv_smul_smul]; exact (hE 0).mem w₀)
  have hprod : ∀ z : ℍ, T k • T (k + 1) • T (k + 2) • z = z := fun z => by
    rw [← mul_smul, ← mul_smul, pieceTurn_mul, one_smul]
  -- the partner and the other turn
  obtain ⟨h, hh, hhR, j₁, j₂, hj₁, hj₂, hhσ, hNhσ, hT1⟩ : ∃ h ∈ Δ, (∀ z ∈ R, h • z ∈ R) ∧
      ∃ j₁ j₂ : Fin 3, j₁ ≠ k ∧ j₂ ≠ k ∧
      ((∀ z : ℍ, h • σ • z = σ • T j₁ • z) ∨ ∀ z : ℍ, h • σ • z = σ • (T j₁)⁻¹ • z) ∧
      ((∀ z : ℍ, (N * h) • σ • z = σ • T j₂ • z) ∨
        ∀ z : ℍ, (N * h) • σ • z = σ • (T j₂)⁻¹ • z) ∧
      ∃ w ∈ Subgroup.closure {N, h}, ∀ z : ℍ, w • σ • z = σ • T (k + 1) • z := by
    rcases hNσ with hpos | hneg
    · have hh : ∀ z : ℍ, (σ * T (k + 1) * σ⁻¹) • σ • z = σ • T (k + 1) • z := fun z => by
        rw [mul_smul, mul_smul, inv_smul_smul]
      refine ⟨_, Δ.mul_mem (Δ.mul_mem hσ (hE (k + 1)).mem_group) (Δ.inv_mem hσ), fun z hz => ?_,
        k + 1, k + 2, (by decide : ∀ a : Fin 3, a + 1 ≠ a) k,
        (by decide : ∀ a : Fin 3, a + 2 ≠ a) k, Or.inl hh, Or.inr fun z => ?_, _,
        Subgroup.subset_closure (Or.inr rfl), hh⟩
      · rw [mul_smul, mul_smul]
        exact hσR _ (hTR _ _ (hσR' z hz))
      · rw [mul_smul, hh, hpos]
        congr 1
        conv_lhs => rw [← smul_inv_smul (T (k + 2)) z]
        rw [hprod]
    · have hh : ∀ z : ℍ, (σ * (T (k + 2))⁻¹ * σ⁻¹) • σ • z = σ • (T (k + 2))⁻¹ • z := fun z => by
        rw [mul_smul, mul_smul, inv_smul_smul]
      have hNh : ∀ z : ℍ, (N * (σ * (T (k + 2))⁻¹ * σ⁻¹)) • σ • z = σ • T (k + 1) • z := fun z => by
        rw [mul_smul, hh, hneg]
        congr 1
        rw [inv_smul_eq_iff]
        conv_rhs => rw [← smul_inv_smul (T (k + 2)) z]
        rw [hprod]
      refine ⟨_, Δ.mul_mem (Δ.mul_mem hσ (Δ.inv_mem (hE (k + 2)).mem_group)) (Δ.inv_mem hσ),
        fun z hz => ?_, k + 2, k + 1, (by decide : ∀ a : Fin 3, a + 2 ≠ a) k,
        (by decide : ∀ a : Fin 3, a + 1 ≠ a) k, Or.inr hh,
        Or.inl hNh, _, mul_mem (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr rfl)), hNh⟩
      rw [mul_smul, mul_smul]
      exact hσR _ (hTR' _ _ (hσR' z hz))
  have hdet := det_commutator_pieceTurn_neg_of_ne hp hc hR hconn hfree hfr hD hDsurj hDfin hq hE
    hj₁ hNσ hhσ
  refine ⟨h, hh, hhR, fun γ hγ z hz hγz => ?_, fun X hX => ?_, hdet, ?_⟩
  · -- the generators, moved by `σ`
    let P : SL(2, ℝ) → Prop := fun w =>
      ∃ w' ∈ Subgroup.closure ({N, h} : Set SL(2, ℝ)), ∀ z : ℍ, w' • σ • z = σ • w • z
    have hP : ∀ w ∈ Subgroup.closure {T k, T (k + 1)}, P w := by
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · rcases hNσ with h' | h'
          · exact ⟨N, Subgroup.subset_closure (Or.inl rfl), h'⟩
          · refine ⟨N⁻¹, inv_mem (Subgroup.subset_closure (Or.inl rfl)), fun z => ?_⟩
            rw [inv_smul_eq_iff, h', inv_smul_smul]
        · exact hT1
      | one => exact ⟨1, one_mem _, fun z => by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨x', hx', ex⟩ := hx
        obtain ⟨y', hy', ey⟩ := hy
        exact ⟨x' * y', mul_mem hx' hy', fun z => by rw [mul_smul, ey, ex, mul_smul]⟩
      | inv x _ hx =>
        obtain ⟨x', hx', ex⟩ := hx
        refine ⟨x'⁻¹, inv_mem hx', fun z => ?_⟩
        rw [inv_smul_eq_iff, ex, smul_inv_smul]
    obtain ⟨w, hw, hwe⟩ := hgen (σ⁻¹ * γ * σ) (Δ.mul_mem (Δ.mul_mem (Δ.inv_mem hσ) hγ) hσ)
      (σ⁻¹ • z) (hσR' z hz) (by
        rw [mul_smul, mul_smul, smul_inv_smul]
        exact hσR' _ hγz)
    obtain ⟨w', hw', e⟩ := hP w (by rwa [closure_pieceTurn])
    refine ⟨w', hw', fun v => ?_⟩
    have := e (σ⁻¹ • v)
    rw [← hwe, smul_inv_smul, mul_smul, mul_smul, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  · rcases hX with rfl | rfl
    · exact exists_horoball_or_lift_of_turn hp hc hR hconn hfree hfr hD hDsurj hDfin hq hE hl
        hN hNl hσ hσR hdet hhσ
    · exact exists_horoball_or_lift_of_turn hp hc hR hconn hfree hfr hD hDsurj hDfin hq hE hl
        hN hNl hσ hσR (det_commutator_pieceTurn_neg_of_ne hp hc hR hconn hfree hfr hD hDsurj
          hDfin hq hE hj₂ hNσ hNhσ) hNhσ
  · exact unlinked_of_det_commutator_neg hp hc hl hN hNl hh hdet ht hg hcone

end Teichmuller
