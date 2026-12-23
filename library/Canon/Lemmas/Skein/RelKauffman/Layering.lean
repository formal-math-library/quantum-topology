/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.ArcFunction
import Canon.Lemmas.Skein.RelKauffman.BaseArcs
import Canon.Lemmas.Skein.RelKauffman.CanonBand
import Canon.Lemmas.Skein.RelKauffman.StepPlateau
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Layerings exist

Every gated family in regular position has a layering which separates the branches at every
crossing.

## Main results

* `Skein.RelKauffmanCylinder.exists_strictMono_interpolation`: a smooth increasing function
  with two given affine germs.
* `Skein.RelKauffmanCylinder.exists_isLayering`: layerings exist.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### Monotone interpolation -/

/-- A strictly increasing smooth function with two given affine germs: for `s₁ < s₂`,
values `v₁ < v₂` and positive slopes `m₁`, `m₂` there is a smooth function with positive
derivative which is `v₁ + m₁ (s - s₁)` up to a little after `s₁` and `v₂ + m₂ (s - s₂)` from a
little before `s₂` on. -/
theorem exists_strictMono_interpolation {s₁ s₂ v₁ v₂ m₁ m₂ : ℝ} (hs : s₁ < s₂) (hv : v₁ < v₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∃ (F : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ F ∧
      (∀ s, s ≤ s₁ + δ → F s = v₁ + m₁ * (s - s₁)) ∧
      (∀ s, s₂ - δ ≤ s → F s = v₂ + m₂ * (s - s₂)) ∧ ∀ s, 0 < deriv F s := by
  have hm : 0 < m₁ + m₂ := by linarith
  set δ : ℝ := min ((s₂ - s₁) / 4) ((v₂ - v₁) / (2 * (m₁ + m₂))) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hδ1 : δ ≤ (s₂ - s₁) / 4 := min_le_left _ _
  have hδ2 : δ * (2 * (m₁ + m₂)) ≤ v₂ - v₁ := by
    have h2 : δ ≤ (v₂ - v₁) / (2 * (m₁ + m₂)) := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at h2
  obtain ⟨φ, hφ, hd, hl, hr⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := s₁ + δ) (b := s₂ - δ) (α₀ := m₁) (β₀ := v₁ - m₁ * s₁) (α₁ := m₂)
    (β₁ := v₂ - m₂ * s₂) (by linarith) hm₁ hm₂ (by nlinarith [mul_pos hδpos hm])
  exact ⟨φ, δ, hδpos, hφ, fun s h => by rw [hl s h]; ring, fun s h => by rw [hr s h]; ring, hd⟩

/-! ### Layerings exist -/

/-- **Layerings exist**, separate the branches at every crossing, and may be chosen to
agree with the given heights at the crossings of two bands without window.

On a band without window the height is an increasing affine function of the height of the
core.  On a band with windows it is `1/2` on the gaps, and along the arc after the window `j`
it is the height of the standard band at the coordinate `T` or `1 - T`, where `T` is a smooth
increasing function with the germs `(s - innerStart) / |cW j|` at the beginning and
`1 + (s - innerEnd) / |cW j'|` at the end of the inner part of the arc.  A crossing of the
projection lies off the extended windows, so each of its two parameter points lies on a band
without window, below the height `3/8`, or inside the inner part of an arc, in the slab of
that arc, on which the height is strictly monotone. -/
theorem exists_isLayering (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ) {k : ℕ}
    {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}
    (hg : IsGated σ Ψ iW tW cW eW) {D : PlaneDiagram k}
    (hD : D.IsProjectionOf (coreLink Ψ hg.band)) :
    ∃ H : Fin k → ℝ → ℝ, IsLayering iW tW cW H ∧ (∀ i s, H i (s + 1) = H i s) ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        H i (s / (2 * Real.pi)) ≠ H j (t / (2 * Real.pi)) ∧
        ((∀ l, iW l ≠ i) → (∀ l, iW l ≠ j) →
          (D.IsOver i s ↔ H j (t / (2 * Real.pi)) < H i (s / (2 * Real.pi)))) := by
  classical
  have hgap := hg.isGapFamily hσ
  have hη := slabStep_pos n
  have hc : ∀ l, 0 < |cW l| := fun l => abs_pos.2 (hg.cW_ne_zero l)
  -- the arcs
  choose nxt mm hnxt using fun j => exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
  have harc : ∀ j, IsArc iW tW cW j (nxt j) (mm j) := fun j => hnxt j
  have hin : ∀ j, innerStart tW cW j < innerEnd iW tW cW j (nxt j) := fun j =>
    hg.innerStart_lt_innerEnd hθ hσ (harc j)
  have hstart : ∀ j, innerStart tW cW j = entryAt tW cW j + 3 / 8 * |cW j| := fun j => rfl
  have hend : ∀ j, innerEnd iW tW cW j (nxt j) = entryAt tW cW j +
      arcLen iW (entryAt tW cW) (exitAt tW cW) j - 3 / 8 * |cW (nxt j)| := fun j => rfl
  -- the coordinate along each arc
  choose Tm δ hδ hTs hT1 hT2 hTd using fun j => exists_strictMono_interpolation (hin j)
    (zero_lt_one' ℝ) (one_div_pos.2 (hc j)) (one_div_pos.2 (hc (nxt j)))
  have hTmono : ∀ j, StrictMono (Tm j) := fun j => strictMono_of_deriv_pos (hTd j)
  have hTE : ∀ j d, d ≤ 3 / 8 → Tm j (entryAt tW cW j + |cW j| * d) = d - 3 / 8 := by
    intro j d hd
    have h1 := hc j
    rw [hT1 j _ (by rw [hstart]; nlinarith [hδ j]), hstart]
    field_simp
    ring
  have hTX : ∀ j d, d ≤ 3 / 8 → Tm j (entryAt tW cW j +
      arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW (nxt j)| * d) = 11 / 8 - d := by
    intro j d hd
    have h1 := hc (nxt j)
    rw [hT2 j _ (by rw [hend]; nlinarith [hδ j]), hend]
    field_simp
    ring
  have hT0 : ∀ j, Tm j (innerStart tW cW j) = 0 := by
    intro j
    rw [hT1 j _ (by linarith [hδ j]), sub_self, mul_zero, add_zero]
  have hT1' : ∀ j, Tm j (innerEnd iW tW cW j (nxt j)) = 1 := by
    intro j
    rw [hT2 j _ (by linarith [hδ j]), sub_self, mul_zero, add_zero]
  -- the heights along the arcs
  set τ : Fin n → ℝ → ℝ := fun j s =>
    if entryGate cW j < exitGate cW (nxt j) then Tm j s else 1 - Tm j s with hτ
  set G : Fin n → ℝ → ℝ := fun j s => canonHeight n (arcLo cW j (nxt j)) (τ j s) with hG
  have hτs : ∀ j, ContDiff ℝ ∞ (τ j) := by
    intro j
    by_cases hf : entryGate cW j < exitGate cW (nxt j)
    · simp only [hτ, if_pos hf]
      exact hTs j
    · simp only [hτ, if_neg hf]
      exact contDiff_const.sub (hTs j)
  have hGs : ∀ j, ContDiff ℝ ∞ (G j) := fun j => (contDiff_canonHeight n _).comp (hτs j)
  have hGE : ∀ j d, d ≤ 3 / 8 → G j (entryAt tW cW j + |cW j| * d) =
      canonHeight n (arcLo cW j (nxt j)) (endCoord (entryGate cW j < exitGate cW (nxt j)) d) := by
    intro j d hd
    simp only [hG, hτ]
    rw [hTE j d hd]
    by_cases hf : entryGate cW j < exitGate cW (nxt j)
    · rw [if_pos hf, endCoord, if_pos hf]
    · rw [if_neg hf, endCoord, if_neg hf]
      congr 1
      ring
  have hGX : ∀ j d, d ≤ 3 / 8 → G j (entryAt tW cW j +
      arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW (nxt j)| * d) =
      canonHeight n (arcLo cW j (nxt j)) (endCoord (exitGate cW (nxt j) < entryGate cW j) d) := by
    intro j d hd
    simp only [hG, hτ]
    rw [hTX j d hd]
    by_cases hf : entryGate cW j < exitGate cW (nxt j)
    · rw [if_pos hf, endCoord, if_neg (not_lt.2 hf.le)]
    · have hb : exitGate cW (nxt j) < entryGate cW j :=
        lt_of_le_of_ne (not_lt.1 hf) (entryGate_ne_exitGate cW j (nxt j)).symm
      rw [if_neg hf, endCoord, if_pos hb]
      congr 1
      ring
  -- near the ends of the arcs the height is `1/2`
  have hhalf : ∀ (g : ℕ) (p : Prop) [Decidable p] (d : ℝ), d ≤ 5 / 16 →
      canonHeight n g (endCoord p d) = 1 / 2 := by
    intro g p _ d hd
    by_cases hp : p
    · rw [endCoord, if_pos hp, canonHeight_of_le n g (by linarith)]
    · rw [endCoord, if_neg hp, canonHeight_of_ge n g (by linarith)]
  have hε : ∀ j, 0 < 5 / 16 * min |cW j| |cW (nxt j)| := fun j =>
    mul_pos (by norm_num) (lt_min (hc j) (hc (nxt j)))
  have h0 : ∀ j s, s ≤ entryAt tW cW j + 5 / 16 * min |cW j| |cW (nxt j)| → G j s = 1 / 2 := by
    intro j s hs
    have h1 := hc j
    have h2 : (s - entryAt tW cW j) / |cW j| ≤ 5 / 16 := by
      rw [div_le_iff₀ h1]
      nlinarith [min_le_left |cW j| |cW (nxt j)|]
    have h3 := hGE j ((s - entryAt tW cW j) / |cW j|) (by linarith)
    rw [mul_div_cancel₀ _ h1.ne', add_sub_cancel] at h3
    rw [h3, hhalf _ _ _ h2]
  have h1 : ∀ j s, entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j -
      5 / 16 * min |cW j| |cW (nxt j)| ≤ s → G j s = 1 / 2 := by
    intro j s hs
    have h1 := hc (nxt j)
    set ℓ := arcLen iW (entryAt tW cW) (exitAt tW cW) j with hℓ
    have h2 : (entryAt tW cW j + ℓ - s) / |cW (nxt j)| ≤ 5 / 16 := by
      rw [div_le_iff₀ h1]
      nlinarith [min_le_right |cW j| |cW (nxt j)|]
    have h3 := hGX j ((entryAt tW cW j + ℓ - s) / |cW (nxt j)|) (by linarith)
    rw [mul_div_cancel₀ _ h1.ne', sub_sub_cancel] at h3
    rw [h3, hhalf _ _ _ h2]
  obtain ⟨Hw, hHws, hHwper, hHwarc, hHwgap⟩ := hgap.exists_arcFunction (1 / 2) hGs hε h0 h1
  -- the heights
  set H : Fin k → ℝ → ℝ := fun i s =>
    if ∃ l, iW l = i then Hw i s else 1 / 8 + (Ψ i (s, 0) 2 - 1 / 8) / 3 with hH
  have hHfree : ∀ i, (∀ l, iW l ≠ i) → ∀ s, H i s = 1 / 8 + (Ψ i (s, 0) 2 - 1 / 8) / 3 := by
    intro i hi s
    simp only [hH]
    rw [if_neg (fun ⟨l, hl⟩ => hi l hl)]
  have hHarc : ∀ j s, entryAt tW cW j ≤ s →
      s ≤ entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j → H (iW j) s = G j s := by
    intro j s hs1 hs2
    simp only [hH]
    rw [if_pos ⟨j, rfl⟩, hHwarc j s hs1 hs2]
  have hHgap : ∀ l s, exitAt tW cW l ≤ s → s ≤ entryAt tW cW l → H (iW l) s = 1 / 2 := by
    intro l s hs1 hs2
    simp only [hH]
    rw [if_pos ⟨l, rfl⟩, hHwgap l s hs1 hs2]
  have hHper : ∀ i s, H i (s + 1) = H i s := by
    intro i s
    simp only [hH]
    split_ifs
    · exact hHwper i s
    · rw [hg.band.2.1 i s 0]
  have hHint : ∀ i (m : ℤ) s, H i (s + m) = H i s := by
    intro i m s
    have hp : Function.Periodic (H i) 1 := hHper i
    simpa using hp.int_mul m s
  have hHs : ∀ i, ContDiff ℝ ∞ (H i) := by
    intro i
    by_cases hi : ∃ l, iW l = i
    · have e : H i = Hw i := by
        funext s
        simp only [hH]
        rw [if_pos hi]
      rw [e]
      exact hHws i
    · have e : H i = fun s => 1 / 8 + (Ψ i (s, 0) 2 - 1 / 8) / 3 := by
        funext s
        simp only [hH]
        rw [if_neg hi]
      rw [e]
      have h1 : ContDiff ℝ ∞ fun s : ℝ => Ψ i (s, 0) :=
        (contMDiff_iff_contDiff.1 (hg.band.1 i)).comp (contDiff_id.prodMk contDiff_const)
      exact contDiff_const.add (((contDiff_euclidean.1 h1 2).sub contDiff_const).div_const 3)
  -- the two ends of the arcs
  have hLa : ∀ j, ∀ d ∈ Icc (0 : ℝ) (3 / 8), H (iW j) (entryAt tW cW j + |cW j| * d) =
      canonHeight n (arcLo cW j (nxt j)) (endCoord (entryGate cW j < exitGate cW (nxt j)) d) := by
    intro j d hd
    have h1 := hc j
    have h2 := hc (nxt j)
    have h3 := hin j
    rw [hstart, hend] at h3
    rw [hHarc j _ (by nlinarith [hd.1]) (by nlinarith [hd.2]), hGE j d hd.2]
  have hLb : ∀ j, ∀ d ∈ Icc (0 : ℝ) (3 / 8), H (iW j) (entryAt tW cW j +
      arcLen iW (entryAt tW cW) (exitAt tW cW) j - |cW (nxt j)| * d) =
      canonHeight n (arcLo cW j (nxt j)) (endCoord (exitGate cW (nxt j) < entryGate cW j) d) := by
    intro j d hd
    have h1 := hc j
    have h2 := hc (nxt j)
    have h3 := hin j
    rw [hstart, hend] at h3
    rw [hHarc j _ (by nlinarith [hd.2]) (by nlinarith [hd.1]), hGX j d hd.2]
  have hEntryHalf : ∀ l d, 0 ≤ d → d ≤ 5 / 16 →
      H (iW l) (entryAt tW cW l + |cW l| * d) = 1 / 2 := by
    intro l d hd0 hd
    rw [hLa l d ⟨hd0, by linarith⟩, hhalf _ _ _ hd]
  have hExitHalf : ∀ l d, 0 ≤ d → d ≤ 5 / 16 →
      H (iW l) (exitAt tW cW l - |cW l| * d) = 1 / 2 := by
    intro l d hd0 hd
    obtain ⟨j₀, m₀, hj₀, he₀⟩ := hgap.exists_add_arcLen_eq_exit l
    obtain ⟨hl, -⟩ := hg.isArc_unique hθ hσ (⟨hj₀.symm, he₀⟩ : IsArc iW tW cW j₀ l m₀) (harc j₀)
    have e : exitAt tW cW l - |cW l| * d = entryAt tW cW j₀ +
        arcLen iW (entryAt tW cW) (exitAt tW cW) j₀ - |cW (nxt j₀)| * d + ((-m₀ : ℤ) : ℝ) := by
      rw [← hl]
      push_cast
      linarith
    rw [e, hHint, ← hj₀, hLb j₀ d ⟨hd0, by linarith⟩, hhalf _ _ _ hd]
  refine ⟨H, ⟨hHs, hHper, fun l x hx0 hx1 => ?_, fun i hi s => ?_, fun j j' m hA => ?_⟩, hHper,
    fun i j s t hst hne => ?_⟩
  · -- the windows and the collar pieces
    have hE := hg.entryAt_add_abs_mul l
    have hX := hg.exitAt_sub_abs_mul l
    rcases lt_or_ge x (1 / 4) with hx | hx
    · rcases hg.sign_cases l with ⟨-, he⟩ | ⟨-, he⟩
      · have e : tW l + cW l * x = exitAt tW cW l - |cW l| * (1 / 4 - x) := by
          rw [hX, he]
          ring
        rw [e]
        exact hExitHalf l _ (by linarith) (by linarith)
      · have e : tW l + cW l * x = entryAt tW cW l + |cW l| * (1 / 4 - x) := by
          rw [hE, he]
          ring
        rw [e]
        exact hEntryHalf l _ (by linarith) (by linarith)
    rcases le_or_gt x (3 / 4) with hx' | hx'
    · obtain ⟨h1, h2⟩ := (hg.exitAt_le_iff l x).2 ⟨hx, hx'⟩
      exact hHgap l _ h1 h2
    · rcases hg.sign_cases l with ⟨-, he⟩ | ⟨-, he⟩
      · have e : tW l + cW l * x = entryAt tW cW l + |cW l| * (x - 3 / 4) := by
          rw [hE, he]
          ring
        rw [e]
        exact hEntryHalf l _ (by linarith) (by linarith)
      · have e : tW l + cW l * x = exitAt tW cW l - |cW l| * (x - 3 / 4) := by
          rw [hX, he]
          ring
        rw [e]
        exact hExitHalf l _ (by linarith) (by linarith)
  · -- the bands without window
    rw [hHfree i hi s]
    have h2 := (hg.inner i s 0 (by simp) (fun ⟨l, _, _, hl, _⟩ => hi l hl)).2
    rw [abs_lt] at h2
    constructor <;> linarith
  · -- the arcs
    obtain ⟨rfl, rfl⟩ := hg.isArc_unique hθ hσ hA (harc j)
    refine ⟨hLa j, hLb j, fun s hs => ?_⟩
    have h1 := hc j
    have h2 := hc (nxt j)
    have hs1 : entryAt tW cW j < s := by
      have := hs.1
      rw [hstart] at this
      linarith
    have hs2 : s < entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
      have := hs.2
      rw [hend] at this
      linarith
    have hev : H (iW j) =ᶠ[nhds s] G j := by
      filter_upwards [Ioo_mem_nhds hs1 hs2] with s' hs'
      exact hHarc j s' hs'.1.le hs'.2.le
    have hT01 : 0 ≤ Tm j s ∧ Tm j s ≤ 1 := by
      constructor
      · rw [← hT0 j]
        exact (hTmono j).monotone hs.1
      · rw [← hT1' j]
        exact (hTmono j).monotone hs.2
    have hTev : ∀ᶠ s' in nhds s, Tm j s' ∈ Ioo (-(1 / 32) : ℝ) (33 / 32) :=
      (hTs j).continuous.continuousAt.eventually
        (Ioo_mem_nhds (by linarith [hT01.1]) (by linarith [hT01.2]))
    have hdT : HasDerivAt (Tm j) (deriv (Tm j) s) s :=
      ((hTs j).differentiable (by simp) s).hasDerivAt
    by_cases hf : entryGate cW j < exitGate cW (nxt j)
    · have hev2 : G j =ᶠ[nhds s] fun s' =>
          slabLevel n (arcLo cW j (nxt j)) + slabStep n * Tm j s' := by
        filter_upwards [hTev] with s' hs'
        simp only [hG, hτ]
        rw [if_pos hf, canonHeight_of_mem n _ hs'.1.le hs'.2.le]
      rw [(hev.trans hev2).deriv_eq, ((hdT.const_mul (slabStep n)).const_add _).deriv, arcSign,
        if_pos hf, one_mul]
      exact mul_pos hη (hTd j s)
    · have hev2 : G j =ᶠ[nhds s] fun s' =>
          slabLevel n (arcLo cW j (nxt j)) + slabStep n * (1 - Tm j s') := by
        filter_upwards [hTev] with s' hs'
        simp only [hG, hτ]
        rw [if_neg hf, canonHeight_of_mem n _ (by linarith [hs'.2]) (by linarith [hs'.1])]
      rw [(hev.trans hev2).deriv_eq,
        (((hdT.const_sub 1).const_mul (slabStep n)).const_add _).deriv, arcSign, if_neg hf]
      nlinarith [mul_pos hη (hTd j s)]
  · -- the crossings: off the extended windows every parameter lies on a band without window
    -- or inside the inner part of an arc
    have hclass : ∀ (i : Fin k) (u : ℝ), ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i u →
        ((∀ l, iW l ≠ i) ∧ H i u < 3 / 8) ∨
        ∃ (j : Fin n) (m' : ℤ), iW j = i ∧
          H i u = slabLevel n (arcLo cW j (nxt j)) + slabStep n * τ j (u + m') ∧
          0 < τ j (u + m') ∧ τ j (u + m') < 1 ∧ 0 < Tm j (u + m') ∧ Tm j (u + m') < 1 := by
      intro i u hu
      by_cases hi : ∃ l, iW l = i
      · right
        obtain ⟨j, j', m, m', hA, hj, ha, hb⟩ := hg.exists_isArc_inner hσ hi hu
        obtain ⟨rfl, rfl⟩ := hg.isArc_unique hθ hσ hA (harc j)
        have h1 := hc j
        have h2 := hc (nxt j)
        have hT0' : 0 < Tm j (u + m') := by
          rw [← hT0 j]
          exact hTmono j ha
        have hT1'' : Tm j (u + m') < 1 := by
          rw [← hT1' j]
          exact hTmono j hb
        have hτ01 : 0 < τ j (u + m') ∧ τ j (u + m') < 1 := by
          simp only [hτ]
          split_ifs
          · exact ⟨hT0', hT1''⟩
          · exact ⟨by linarith, by linarith⟩
        refine ⟨j, m', hj, ?_, hτ01.1, hτ01.2, hT0', hT1''⟩
        rw [hstart] at ha
        rw [hend] at hb
        rw [← hHint i m' u, ← hj, hHarc j _ (by linarith) (by linarith)]
        simp only [hG]
        rw [canonHeight_of_mem n _ (by linarith [hτ01.1]) (by linarith [hτ01.2])]
      · left
        have hi' : ∀ l, iW l ≠ i := fun l hl => hi ⟨l, hl⟩
        refine ⟨hi', ?_⟩
        rw [hHfree i hi' u]
        have h2 := (hg.inner i u 0 (by simp) (fun ⟨l, _, _, hl, _⟩ => hi' l hl)).2
        rw [abs_lt] at h2
        linarith
    have hne' : ¬ SameParam j i t s := by
      rintro ⟨hji, z, hz⟩
      exact hne ⟨hji.symm, -z, by push_cast; linarith⟩
    have hwi := hg.not_inWindow_of_crossing hθ hσ hD hst hne
    have hwj := hg.not_inWindow_of_crossing hθ hσ hD hst.symm hne'
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    rcases hclass i _ hwi with ⟨hi, hi1⟩ | ⟨j₁, m₁, hj₁, hH₁, hτ₁, hτ₁', hT₁, hT₁'⟩ <;>
      rcases hclass j _ hwj with ⟨hj, hj1⟩ | ⟨j₂, m₂, hj₂, hH₂, hτ₂, hτ₂', hT₂, hT₂'⟩
    · -- two bands without window: the heights of the cores
      have hover : D.IsOver i s ↔
          Ψ j (t / (2 * Real.pi), 0) 2 < Ψ i (s / (2 * Real.pi), 0) 2 := hD.2 i j s t hst hne
      have hz : Ψ i (s / (2 * Real.pi), 0) 2 ≠ Ψ j (t / (2 * Real.pi), 0) 2 := by
        intro hz
        have hv : vertProj (Ψ i (s / (2 * Real.pi), 0)) = vertProj (Ψ j (t / (2 * Real.pi), 0)) :=
          (hD.1 i s).symm.trans (hst.trans (hD.1 j t))
        obtain ⟨hij, -, z, hz'⟩ := hg.band.2.2.2.1 i j _ 0 _ 0 (by simp) (by simp)
          (eq_of_vertProj_eq_of_height_eq hv hz)
        refine hne ⟨hij, -z, ?_⟩
        have e : t = s + z * (2 * Real.pi) := by
          field_simp at hz'
          linarith
        rw [e]
        push_cast
        ring
      rw [hHfree i hi, hHfree j hj]
      refine ⟨fun h => hz (by linarith), fun _ _ => ?_⟩
      rw [hover]
      constructor <;> intro h <;> linarith
    · refine ⟨?_, fun _ h => absurd hj₂ (h j₂)⟩
      have := half_lt_slabLevel n (arcLo cW j₂ (nxt j₂))
      have := mul_pos hη hτ₂
      linarith
    · refine ⟨?_, fun h _ => absurd hj₁ (h j₁)⟩
      have := half_lt_slabLevel n (arcLo cW j₁ (nxt j₁))
      have := mul_pos hη hτ₁
      linarith
    · refine ⟨?_, fun h _ => absurd hj₁ (h j₁)⟩
      by_cases hjj : j₁ = j₂
      · -- the same arc: the height is strictly monotone along its inner part
        subst hjj
        intro heq
        rw [hH₁, hH₂] at heq
        have hττ : τ j₁ (s / (2 * Real.pi) + m₁) = τ j₁ (t / (2 * Real.pi) + m₂) :=
          mul_left_cancel₀ hη.ne' (by linarith)
        have hTT : Tm j₁ (s / (2 * Real.pi) + m₁) = Tm j₁ (t / (2 * Real.pi) + m₂) := by
          simp only [hτ] at hττ
          split_ifs at hττ
          · exact hττ
          · linarith
        have hst' := (hTmono j₁).injective hTT
        refine hne ⟨hj₁.symm.trans hj₂, m₂ - m₁, ?_⟩
        have e : s = t + (m₂ - m₁) * (2 * Real.pi) := by
          field_simp at hst'
          linarith
        rw [e]
        push_cast
        ring
      · -- different arcs: disjoint slabs
        have hlo : arcLo cW j₁ (nxt j₁) ≠ arcLo cW j₂ (nxt j₂) := fun h =>
          hjj (hg.arcLo_injective hσ (harc j₁) (harc j₂) h)
        rw [hH₁, hH₂]
        rcases lt_or_gt_of_ne hlo with h | h
        · have := slabLevel_add_slabStep_lt n (Fin.lt_def.1 h)
          have := mul_pos hη hτ₂
          nlinarith
        · have := slabLevel_add_slabStep_lt n (Fin.lt_def.1 h)
          have := mul_pos hη hτ₁
          nlinarith

end RelKauffmanCylinder

end Skein
