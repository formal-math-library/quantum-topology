/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.BaseDefs
import Canon.Lemmas.Skein.RelKauffman.Heights

/-!
# The base of the induction: the heights of the layering

A gated family whose crossings agree with a layering is moved, through gated families, to one
whose cores have the heights of the layering.

The heights of a layering lie within the heights of the arena outside the windows
(`Skein.RelKauffmanCylinder.IsGated.abs_layering_sub_lt`), so the cores can be moved to these
heights by `Skein.RelKauffmanCylinder.IsGated.exists_cutClass_eq_of_heights`, with bands which
stay near their cores outside the windows.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The heights of a layering -/

/-- The heights of the standard band of the `g`-th of `2n` framed points lie between `1/2` and
`11/16`. -/
theorem abs_canonHeight_sub_lt (g : Fin (2 * n)) {τ : ℝ} (h0 : -(3 / 8) ≤ τ) (h1 : τ ≤ 11 / 8) :
    |canonHeight n g τ - 1 / 2| < 3 / 8 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hη : 0 < slabStep n := by
    unfold slabStep
    positivity
  have hηn : slabStep n * ((n : ℝ) + 1) = 1 / 32 := by
    unfold slabStep
    field_simp
  have hg : ((g : ℕ) : ℝ) + 1 ≤ 2 * n := by
    have := g.2
    exact_mod_cast this
  have hg0 : (0 : ℝ) ≤ ((g : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.smoothTransition (32 * τ + 2) *
      Real.smoothTransition (32 * (1 - τ) + 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hP1 : P ≤ 1 := by
    rw [hP]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hX : canonHeight n g τ - 1 / 2 = slabStep n * (3 * ((g : ℕ) : ℝ) + 1 + τ) * P := by
    rw [hP]
    unfold canonHeight slabLevel
    ring
  have hY0 : 0 ≤ slabStep n * (3 * ((g : ℕ) : ℝ) + 1 + τ) :=
    mul_nonneg hη.le (by linarith)
  have hY1 : slabStep n * (3 * ((g : ℕ) : ℝ) + 1 + τ) ≤ slabStep n * (6 * ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hη.le
  have hY2 : slabStep n * (6 * ((n : ℝ) + 1)) = 3 / 16 := by
    linear_combination 6 * hηn
  rw [hX, abs_lt]
  constructor
  · linarith [mul_nonneg hY0 hP0]
  · have := mul_le_of_le_one_right hY0 hP1
    linarith

/-- The coordinate of the standard band along the two ends of an arc. -/
theorem endCoord_mem (lo : Prop) [Decidable lo] {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (3 / 8)) :
    -(3 / 8) ≤ endCoord lo d ∧ endCoord lo d ≤ 11 / 8 := by
  obtain ⟨h0, h1⟩ := hd
  unfold endCoord
  split_ifs <;> constructor <;> linarith

/-- **The heights of a layering lie within the heights of the arena** outside the windows. -/
theorem IsGated.abs_layering_sub_lt (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {H : Fin k → ℝ → ℝ} (hH : IsLayering iW tW cW H) (i : Fin k)
    (s : ℝ) (hw : ¬ InWindow iW tW cW 0 1 i s) : |H i s - 1 / 2| < 3 / 8 := by
  obtain ⟨hHs, hHper, -, hHfree, hHarc⟩ := hH
  by_cases hi : ∀ l, iW l ≠ i
  · obtain ⟨h1, h2⟩ := hHfree i hi s
    rw [abs_lt]
    constructor <;> linarith
  rw [not_forall] at hi
  obtain ⟨l₀, hl₀⟩ := hi
  rw [not_not] at hl₀
  -- the parameter lies on an arc of the band
  obtain ⟨j, m, hji, h1, h2⟩ := (hg.isGapFamily hσ).exists_mem_arc ⟨l₀, hl₀⟩
    (fun l m hl h1 h2 => by
      obtain ⟨x, hx⟩ := hg.exists_param l (s - m)
      have hx' := (hg.exitAt_lt_iff l x).mp ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
      exact hw ⟨l, m, x, hl, by linarith [hx'.1], by linarith [hx'.2], by linarith⟩)
  obtain ⟨j', m', hj', he⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
  obtain ⟨hA1, hA2, hA3⟩ := hHarc j j' m' ⟨hj', he⟩
  have hZ : H (iW j) (s + m) = H i s := by
    have h : Function.Periodic (H i) 1 := hHper i
    rw [hji]
    simpa using h.int_mul m s
  rw [← hZ]
  have hc : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
  have hc' : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
  rcases le_or_gt (s + m) (innerStart tW cW j) with h3 | h3
  · -- the entry end of the arc
    have hd : (s + m - entryAt tW cW j) / |cW j| ∈ Icc (0 : ℝ) (3 / 8) := by
      refine ⟨div_nonneg (by linarith) hc.le, ?_⟩
      rw [div_le_iff₀ hc]
      unfold innerStart at h3
      linarith
    have e := hA1 _ hd
    rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel] at e
    rw [e]
    exact abs_canonHeight_sub_lt _ (endCoord_mem _ hd).1 (endCoord_mem _ hd).2
  rcases le_or_gt (innerEnd iW tW cW j j') (s + m) with h4 | h4
  · -- the exit end of the arc
    have hd : (entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j - (s + m)) / |cW j'| ∈
        Icc (0 : ℝ) (3 / 8) := by
      refine ⟨div_nonneg (by linarith) hc'.le, ?_⟩
      rw [div_le_iff₀ hc']
      unfold innerEnd at h4
      linarith
    have e := hA2 _ hd
    rw [mul_div_cancel₀ _ hc'.ne', sub_sub_cancel] at e
    rw [e]
    exact abs_canonHeight_sub_lt _ (endCoord_mem _ hd).1 (endCoord_mem _ hd).2
  -- the inner part of the arc: the height is monotone between its values at the two ends
  have hs3 : s + m ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') := ⟨h3.le, h4.le⟩
  have hle : innerStart tW cW j ≤ innerEnd iW tW cW j j' := hs3.1.trans hs3.2
  have hIs : innerStart tW cW j ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') :=
    left_mem_Icc.2 hle
  have hIe : innerEnd iW tW cW j j' ∈ Icc (innerStart tW cW j) (innerEnd iW tW cW j j') :=
    right_mem_Icc.2 hle
  have hdiff : Differentiable ℝ (H (iW j)) := (hHs (iW j)).differentiable (by simp)
  have h38 : (3 / 8 : ℝ) ∈ Icc (0 : ℝ) (3 / 8) := ⟨by norm_num, le_rfl⟩
  have b1 : |H (iW j) (innerStart tW cW j) - 1 / 2| < 3 / 8 := by
    have e := hA1 _ h38
    rw [innerStart, mul_comm, e]
    exact abs_canonHeight_sub_lt _ (endCoord_mem _ h38).1 (endCoord_mem _ h38).2
  have b2 : |H (iW j) (innerEnd iW tW cW j j') - 1 / 2| < 3 / 8 := by
    have e := hA2 _ h38
    rw [innerEnd, mul_comm, e]
    exact abs_canonHeight_sub_lt _ (endCoord_mem _ h38).1 (endCoord_mem _ h38).2
  rw [abs_lt] at b1 b2 ⊢
  by_cases hlt : entryGate cW j < exitGate cW j'
  · have hmono : MonotoneOn (H (iW j)) (Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          have := hA3 x (interior_subset hx)
          rw [arcSign, if_pos hlt, one_mul] at this
          exact this.le
    have l1 := hmono hIs hs3 hs3.1
    have l2 := hmono hs3 hIe hs3.2
    constructor <;> linarith
  · have hanti : AntitoneOn (H (iW j)) (Icc (innerStart tW cW j) (innerEnd iW tW cW j j')) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          have := hA3 x (interior_subset hx)
          rw [arcSign, if_neg hlt] at this
          linarith
    have l1 := hanti hIs hs3 hs3.1
    have l2 := hanti hs3 hIe hs3.2
    constructor <;> linarith

/-! ### The heights of the layering -/

/-- **The heights of the layering.**  A gated family whose crossings agree with a layering
`H` can be moved, through gated families, to one whose cores have the heights `H`, with thin
bands without window. -/
theorem exists_isGated_heights (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ hg.band)) {H : Fin k → ℝ → ℝ}
    (hH : IsLayering iW tW cW H)
    (hcr : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi)))) :
    ∃ (Ψ₁ : Fin k → ℝ × ℝ → E3) (hg₁ : IsGated σ Ψ₁ iW tW cW eW),
      hg.cutClass hσ = hg₁.cutClass hσ ∧ (∀ i s, Ψ₁ i (s, 0) 2 = H i s) ∧
      IsBoxed iW Ψ₁ := by
  -- the cores are moved to the heights of the layering, with thin bands outside the windows
  obtain ⟨Ψ₁, hg₁, hclass, -, -, hcore, hthin⟩ := hg.exists_cutClass_eq_of_heights hθ hσ hD
    hH.1 hH.2.1 hH.2.2.1 (hg.abs_layering_sub_lt hσ hH) hcr (ε := 1 / 16) (by norm_num)
  refine ⟨Ψ₁, hg₁, hclass, hcore, fun i hi s t ht => ?_⟩
  -- a band without window stays within `1/16` of its core, which lies between `1/8` and `3/8`
  have hw : ¬ InWindow iW tW cW (-(1 / 16)) (17 / 16) i s := by
    rintro ⟨l, -, -, hl, -⟩
    exact hi l hl
  have h1 : |Ψ₁ i (s, t) 2 - Ψ₁ i (s, 0) 2| ≤ 1 / 16 := by
    have h := (PiLp.norm_apply_le (Ψ₁ i (s, t) - Ψ₁ i (s, 0)) 2).trans (hthin i s t hw ht)
    rwa [PiLp.sub_apply, Real.norm_eq_abs] at h
  rw [hcore, abs_le] at h1
  obtain ⟨h2, h3⟩ := hH.2.2.2.1 i hi s
  constructor <;> linarith

end RelKauffmanCylinder

end Skein
