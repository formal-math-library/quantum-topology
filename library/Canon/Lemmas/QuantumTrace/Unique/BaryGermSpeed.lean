/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.BaryGerm
import Canon.Lemmas.Skein.Wall.StraightWindow
import Canon.Lemmas.Skein.Wall.EndOrder
import Canon.Lemmas.Analysis.PeriodicReparam

/-!
# Constant speed at the ends of a germ of arcs

A germ of the arcs of a tangle of the thickened ideal triangle, in barycentric coordinates
(`Skein.IsBaryGerm`), whose cores leave the sides of the triangle transversally, is joined by a
family of germs to one whose cores leave the sides at constant speed
(`Skein.IsBaryGerm.exists_family_isUniformEnds`): near an end of a core, the barycentric
coordinate which vanishes at the end point is a constant multiple of the distance of the
parameter from the end.

The family consists of reparametrisations of the germ along its cores,
`B u j (t, s) = β j ((1 - u) t + u κ j t, s)`, where `κ j` is a smooth function of the line with
positive derivative which fixes `0` and `1`.  Near an end `e` the function `κ j` is the solution
`ψ` of `T (ψ t) = T' (e) (t - e)`, for `T` the vanishing coordinate along the core
(`Skein.exists_contDiff_baryGermSpeed_near`); the two solutions are extended by the identity and
composed (`Skein.exists_contDiff_baryGermSpeed`).

## Main results

* `Skein.IsBaryGerm.exists_end_coord_eq_zero`: an end point of a core lies on exactly one side.
* `Skein.IsBaryGerm.exists_family_isUniformEnds`: the family to constant speed.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

/-- **A transverse zero is run through at constant speed.**  Let `T` be smooth with `T e = 0`
and nonzero derivative at `e`.  Then there is a smooth function `ψ` which fixes `e`, has positive
derivative near `e`, and satisfies `T (ψ t) = T' (e) (t - e)` near `e`. -/
theorem exists_contDiff_baryGermSpeed_near {T : ℝ → ℝ} {e : ℝ} (hT : ContDiff ℝ ∞ T)
    (h0 : T e = 0) (hd : deriv T e ≠ 0) :
    ∃ (ψ : ℝ → ℝ) (η : ℝ), ContDiff ℝ ∞ ψ ∧ 0 < η ∧ ψ e = e ∧
      ∀ t, |t - e| ≤ η → 0 < deriv ψ t ∧ T (ψ t) = deriv T e * (t - e) := by
  have hcd : Continuous (deriv T) := hT.continuous_deriv (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcd.continuousAt.eventually_ne hd)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨ρ, G', hρ, hρid, hρδ, hGs, hG's, hG'G, hGG'⟩ :=
    KRel.exists_clamp_contDiff_inverse (g := T) (s₀ := e) hδ2 (fun s _ => hT.contDiffAt)
      (fun s hs => hball (by rw [Real.dist_eq]; linarith))
  have hρ0 : ρ 0 = 0 := hρid 0 (by simpa using (half_pos hδ2).le)
  have hG'0 : G' 0 = 0 := by simpa [hρ0, h0] using hG'G 0
  have hψs : ContDiff ℝ ∞ fun t : ℝ => e + G' (deriv T e * (t - e)) :=
    contDiff_const.add (hG's.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hψe : e + G' (deriv T e * (e - e)) = e := by simp [hG'0]
  have hcont : Continuous fun t : ℝ => G' (deriv T e * (t - e)) :=
    hG's.continuous.comp (by fun_prop)
  have hev1 : ∀ᶠ t in 𝓝 e, |G' (deriv T e * (t - e))| ≤ δ / 2 / 2 := by
    have h1 : Tendsto (fun t : ℝ => G' (deriv T e * (t - e))) (𝓝 e) (𝓝 0) := by
      simpa [hG'0] using hcont.tendsto e
    filter_upwards [h1 (Metric.closedBall_mem_nhds 0 (half_pos hδ2))] with t ht
    simpa [Real.dist_eq] using ht
  have hTψ : ∀ t, |G' (deriv T e * (t - e))| ≤ δ / 2 / 2 →
      T (e + G' (deriv T e * (t - e))) = deriv T e * (t - e) := by
    intro t ht
    have h := hGG' (deriv T e * (t - e))
    rw [hρid _ ht] at h
    simpa using h
  have hev2 : (fun t => T (e + G' (deriv T e * (t - e)))) =ᶠ[𝓝 e]
      fun t => deriv T e * (t - e) := hev1.mono fun t ht => hTψ t ht
  have hdψ : deriv (fun t : ℝ => e + G' (deriv T e * (t - e))) e = 1 := by
    have h1 : deriv (fun t => T (e + G' (deriv T e * (t - e)))) e = deriv T e := by
      rw [hev2.deriv_eq]
      simp
    have h2 : deriv (T ∘ fun t : ℝ => e + G' (deriv T e * (t - e))) e =
        deriv T (e + G' (deriv T e * (e - e))) *
          deriv (fun t : ℝ => e + G' (deriv T e * (t - e))) e :=
      deriv_comp e (hT.differentiable (by simp) _) (hψs.differentiable (by simp) _)
    rw [hψe] at h2
    have h3 : deriv T e * deriv (fun t : ℝ => e + G' (deriv T e * (t - e))) e =
        deriv T e * 1 := by
      rw [← h2, mul_one]
      exact h1
    exact mul_left_cancel₀ hd h3
  have hev3 : ∀ᶠ t in 𝓝 e, 0 < deriv (fun t : ℝ => e + G' (deriv T e * (t - e))) t :=
    (hψs.continuous_deriv (by simp)).continuousAt.eventually
      (lt_mem_nhds (by rw [hdψ]; exact one_pos))
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 (hev3.and hev1)
  refine ⟨fun t => e + G' (deriv T e * (t - e)), η / 2, hψs, half_pos hη, hψe, fun t ht => ?_⟩
  have h := hηball (show dist t e < η by rw [Real.dist_eq]; linarith)
  exact ⟨h.1, hTψ t h.2⟩

/-- **A change of the parameter to constant speed at both ends.**  Let `T₀` and `T₁` be smooth,
`T₀` with a transverse zero at `0` and `T₁` with a transverse zero at `1`.  Then there is a
smooth function `κ` with positive derivative which fixes `0` and `1`, such that
`T₀ (κ t) = T₀' (0) t` near `0` and `T₁ (κ t) = T₁' (1) (t - 1)` near `1`, on the unit
interval. -/
theorem exists_contDiff_baryGermSpeed {T₀ T₁ : ℝ → ℝ} (hT₀ : ContDiff ℝ ∞ T₀)
    (hT₁ : ContDiff ℝ ∞ T₁) (h₀ : T₀ 0 = 0) (h₁ : T₁ 1 = 0) (hd₀ : deriv T₀ 0 ≠ 0)
    (hd₁ : deriv T₁ 1 ≠ 0) :
    ∃ (κ : ℝ → ℝ) (η : ℝ), ContDiff ℝ ∞ κ ∧ 0 < η ∧ (∀ t, 0 < deriv κ t) ∧ κ 0 = 0 ∧ κ 1 = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) η, T₀ (κ t) = deriv T₀ 0 * t) ∧
      ∀ t ∈ Icc (1 - η) 1, T₁ (κ t) = deriv T₁ 1 * (t - 1) := by
  obtain ⟨ψ₀, η₀, hψ₀, hη₀, hψ₀e, hψ₀n⟩ := exists_contDiff_baryGermSpeed_near hT₀ h₀ hd₀
  obtain ⟨ψ₁, η₁, hψ₁, hη₁, hψ₁e, hψ₁n⟩ := exists_contDiff_baryGermSpeed_near hT₁ h₁ hd₁
  -- the piece at `0`, extended by the identity from `1 / 2` on
  have hev₀ : ∀ᶠ t in 𝓝 (0 : ℝ), ψ₀ t < 1 / 2 :=
    hψ₀.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hψ₀e]; norm_num))
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.eventually_nhds_iff.1 hev₀
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = min (min η₀ (ε₀ / 2)) (1 / 4) := ⟨_, rfl⟩
  have hb₀pos : 0 < b₀ := hb₀ ▸ lt_min (lt_min hη₀ (half_pos hε₀)) (by norm_num)
  have hb₀η : b₀ ≤ η₀ := hb₀ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hb₀ε : b₀ ≤ ε₀ / 2 := hb₀ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hb₀4 : b₀ ≤ 1 / 4 := hb₀ ▸ min_le_right _ _
  have hψ₀b : ψ₀ b₀ < 1 / 2 :=
    hball₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hb₀pos]; linarith)
  obtain ⟨σ₀, hσ₀, hσ₀pos, hσ₀eq, c₀', d₀', -, hd₀', -, hσ₀r⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (a := 0) (b := b₀) (c := -1) (d := 1 / 2) hψ₀
      (fun x hx => (hψ₀n x (by rw [sub_zero, abs_of_nonneg hx.1]; linarith [hx.2])).1)
      (by norm_num) hb₀pos.le (by linarith) (by rw [hψ₀e]; norm_num) hψ₀b
  -- the piece at `1`, extended by the identity up to `1 / 2`
  have hev₁ : ∀ᶠ t in 𝓝 (1 : ℝ), 1 / 2 < ψ₁ t :=
    hψ₁.continuous.continuousAt.eventually (lt_mem_nhds (by rw [hψ₁e]; norm_num))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hev₁
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : ℝ, b₁ = min (min η₁ (ε₁ / 2)) (1 / 4) := ⟨_, rfl⟩
  have hb₁pos : 0 < b₁ := hb₁ ▸ lt_min (lt_min hη₁ (half_pos hε₁)) (by norm_num)
  have hb₁η : b₁ ≤ η₁ := hb₁ ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hb₁ε : b₁ ≤ ε₁ / 2 := hb₁ ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hb₁4 : b₁ ≤ 1 / 4 := hb₁ ▸ min_le_right _ _
  have hψ₁a : 1 / 2 < ψ₁ (1 - b₁) :=
    hball₁ (by
      rw [Real.dist_eq, show 1 - b₁ - 1 = -b₁ by ring, abs_neg, abs_of_pos hb₁pos]
      linarith)
  obtain ⟨σ₁, hσ₁, hσ₁pos, hσ₁eq, c₁', d₁', hc₁', -, hσ₁l, -⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (a := 1 - b₁) (b := 1) (c := 1 / 2) (d := 2) hψ₁
      (fun x hx => (hψ₁n x (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])).1)
      (by linarith) (by linarith) (by norm_num) hψ₁a (by rw [hψ₁e]; norm_num)
  -- the composition
  have hmono₁ : StrictMono σ₁ := strictMono_of_deriv_pos hσ₁pos
  have hσ₁half : σ₁ (1 / 2) = 1 / 2 := hσ₁l _ hc₁'.le
  have hκr : ∀ t, 1 / 2 ≤ t → σ₀ (σ₁ t) = σ₁ t := fun t ht => by
    have h := hmono₁.monotone ht
    rw [hσ₁half] at h
    exact hσ₀r _ (by linarith)
  have hκl : ∀ t, t ≤ 1 / 2 → σ₀ (σ₁ t) = σ₀ t := fun t ht => by
    rw [hσ₁l t (ht.trans hc₁'.le)]
  refine ⟨σ₀ ∘ σ₁, min b₀ b₁, hσ₀.comp hσ₁, lt_min hb₀pos hb₁pos, fun t => ?_, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [deriv_comp t (hσ₀.differentiable (by simp) _) (hσ₁.differentiable (by simp) _)]
    exact mul_pos (hσ₀pos _) (hσ₁pos t)
  · show σ₀ (σ₁ 0) = 0
    rw [hκl 0 (by norm_num), hσ₀eq 0 ⟨le_rfl, hb₀pos.le⟩, hψ₀e]
  · show σ₀ (σ₁ 1) = 1
    rw [hκr 1 (by norm_num), hσ₁eq 1 ⟨by linarith, le_rfl⟩, hψ₁e]
  · have ht' : t ∈ Icc 0 b₀ := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    show T₀ (σ₀ (σ₁ t)) = _
    rw [hκl t (by linarith [ht'.2]), hσ₀eq t ht']
    have h := (hψ₀n t (by rw [sub_zero, abs_of_nonneg ht'.1]; linarith [ht'.2])).2
    simpa using h
  · have ht' : t ∈ Icc (1 - b₁) 1 := ⟨by linarith [ht.1, min_le_right b₀ b₁], ht.2⟩
    show T₁ (σ₀ (σ₁ t)) = _
    rw [hκr t (by linarith [ht'.1]), hσ₁eq t ht']
    exact (hψ₁n t (by rw [abs_le]; constructor <;> linarith [ht'.1, ht'.2])).2

variable {m : ℕ} {Z : Set ((Fin 3 → ℝ) × ℝ)} {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}

/-- **An end point of a core lies on exactly one side of the triangle**: exactly one of its
barycentric coordinates vanishes. -/
theorem IsBaryGerm.exists_end_coord_eq_zero (hβ : IsBaryGerm Z β) (j : Fin m) (b : Bool) :
    ∃ i : Fin 3, (β j (endParam b, 0)).1 i = 0 ∧
      ∀ i', (β j (endParam b, 0)).1 i' = 0 → i' = i := by
  have hx := hβ.mem j (endParam b) (endParam_mem_Icc b) 0
  have hnot : ¬ ∀ i, 0 < (β j (endParam b, 0)).1 i := fun h => by
    have h' := (hβ.pos_iff j (endParam b) (endParam_mem_Icc b) 0).1 h
    cases b <;> simp [endParam] at h'
  obtain ⟨i, hi⟩ := not_forall.1 hnot
  have hi0 : (β j (endParam b, 0)).1 i = 0 := le_antisymm (not_lt.1 hi) (hx.1.1 i)
  refine ⟨i, hi0, fun i' hi' => ?_⟩
  by_contra hne
  have h3 : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ d, d = a ∨ d = b ∨ d = c := by decide
  obtain ⟨c, hc⟩ := h3 i' i hne
  have hsum : ∑ d, (β j (endParam b, 0)).1 d = (β j (endParam b, 0)).1 c :=
    Finset.sum_eq_single c (fun d _ hdc => by
      rcases hc d with h | h | h
      · rw [h]; exact hi'
      · rw [h]; exact hi0
      · exact absurd h hdc) (by simp)
  exact hx.2 c (hsum ▸ hx.1.2)

/-- **Constant speed.**  A germ of arcs with transverse ends is joined by a family of germs, its
reparametrisations along the cores, to one whose cores leave the sides at constant speed. -/
theorem IsBaryGerm.exists_family_isUniformEnds (hβ : IsBaryGerm Z β)
    (ht : IsTransverseEnds β) :
    ∃ (B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (c : Fin m → Bool → ℝ) (η : ℝ),
      IsBaryGermFamily Z B ∧ B 0 = β ∧ IsUniformEnds (B 1) c η := by
  choose i hi hiu using fun j b => hβ.exists_end_coord_eq_zero j b
  have h3 : ∀ a : Fin 3, a + 1 + 2 = a := by decide
  have hTs : ∀ j (k : Fin 3), ContDiff ℝ ∞ fun t : ℝ => (β j (t, 0)).1 k := fun j k => by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => β j (t, 0) :=
      (hβ.contDiff j).comp (contDiff_id.prodMk contDiff_const)
    exact contDiff_pi.1 h1.fst k
  have hne : ∀ j b, 0 < endSign b * deriv (fun t => (β j (t, 0)).1 (i j b)) (endParam b) :=
    fun j b => by
      have h := ht j b (i j b + 1) (by rw [h3]; exact hi j b)
      rwa [h3] at h
  have hd₀ : ∀ j, deriv (fun t => (β j (t, 0)).1 (i j false)) 0 ≠ 0 := fun j => by
    have h := hne j false
    simp only [endSign, endParam, cond_false, one_mul] at h
    exact h.ne'
  have hd₁ : ∀ j, deriv (fun t => (β j (t, 0)).1 (i j true)) 1 ≠ 0 := fun j => by
    have h := hne j true
    simp only [endSign, endParam, cond_true] at h
    intro h0
    rw [h0] at h
    simp at h
  choose κ ηj hκs hηj hκpos hκ0 hκ1 hκe₀ hκe₁ using fun j =>
    exists_contDiff_baryGermSpeed (hTs j (i j false)) (hTs j (i j true)) (hi j false)
      (hi j true) (hd₀ j) (hd₁ j)
  obtain ⟨η, hη, hηj⟩ : ∃ η : ℝ, 0 < η ∧ ∀ j, η ≤ ηj j := by
    rcases isEmpty_or_nonempty (Fin m) with h | h
    · exact ⟨1, one_pos, fun j => h.elim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ηj
      exact ⟨ηj j₀, hηj j₀, hj₀⟩
  -- the changes of the parameter
  have hκm : ∀ j, StrictMono (κ j) := fun j => strictMono_of_deriv_pos (hκpos j)
  have hlm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, StrictMono fun t => (1 - u) * t + u * κ j t := by
    intro u hu j t t' htt'
    have h1 := hκm j htt'
    have h2 : 0 ≤ (1 - u) * (t' - t) := mul_nonneg (by linarith [hu.2]) (by linarith)
    have h4 : 0 ≤ u * (κ j t' - κ j t) := mul_nonneg hu.1 (by linarith)
    rcases le_or_gt u (1 / 2) with h5 | h5
    · have h6 : 0 < (1 - u) * (t' - t) := mul_pos (by linarith) (by linarith)
      show (1 - u) * t + u * κ j t < (1 - u) * t' + u * κ j t'
      nlinarith
    · have h6 : 0 < u * (κ j t' - κ j t) := mul_pos (by linarith) (by linarith)
      show (1 - u) * t + u * κ j t < (1 - u) * t' + u * κ j t'
      nlinarith
  have hl0 : ∀ u j, (1 - u) * 0 + u * κ j 0 = 0 := fun u j => by rw [hκ0]; ring
  have hl1 : ∀ u j, (1 - u) * 1 + u * κ j 1 = 1 := fun u j => by rw [hκ1]; ring
  have hle : ∀ u j b, (1 - u) * endParam b + u * κ j (endParam b) = endParam b := by
    intro u j b
    cases b
    · simpa [endParam] using hl0 u j
    · simpa [endParam] using hl1 u j
  have hlmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - u) * t + u * κ j t ∈ Icc (0 : ℝ) 1 := by
    intro u hu j t ht
    have h0 := (hlm u hu j).monotone ht.1
    have h1 := (hlm u hu j).monotone ht.2
    simp only [hl0, hl1] at h0 h1
    exact ⟨h0, h1⟩
  have hld : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t,
      HasDerivAt (fun t => (1 - u) * t + u * κ j t) ((1 - u) * 1 + u * deriv (κ j) t) t :=
    fun u _ j t => ((hasDerivAt_id t).const_mul (1 - u)).add
      (((hκs j).differentiable (by simp) t).hasDerivAt.const_mul u)
  have hldpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, 0 < (1 - u) * 1 + u * deriv (κ j) t := by
    intro u hu j t
    have h1 := hκpos j t
    rcases le_or_gt u (1 / 2) with h5 | h5
    · have h6 : 0 ≤ u * deriv (κ j) t := mul_nonneg hu.1 h1.le
      linarith
    · have h6 : 0 < u * deriv (κ j) t := mul_pos (by linarith) h1
      linarith [hu.2]
  refine ⟨fun u j p => β j ((1 - u) * p.1 + u * κ j p.1, p.2),
    fun j b => endSign b * deriv (fun t => (β j (t, 0)).1 (i j b)) (endParam b), min η (1 / 2),
    ⟨fun j => ?_, fun u hu => ?_⟩, ?_, lt_min hη (by norm_num), hne, ?_⟩
  · exact (hβ.contDiff j).comp
      ((((contDiff_const.sub contDiff_fst).mul contDiff_snd.fst).add
        (contDiff_fst.mul ((hκs j).comp contDiff_snd.fst))).prodMk contDiff_snd.snd)
  · have hΛs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 - u) * p.1 + u * κ j p.1, p.2) :=
      fun j => ((contDiff_const.mul contDiff_fst).add
        (contDiff_const.mul ((hκs j).comp contDiff_fst))).prodMk contDiff_snd
    refine ⟨fun j => (hβ.contDiff j).comp (hΛs j), fun j t ht s => hβ.mem j _ (hlmem u hu j t ht) s,
      fun j t ht s => ?_, fun j t ht => ?_, fun j j' t ht t' ht' h => ?_,
      fun j t ht => hβ.notMem j _ (hlmem u hu j t ht), fun j b s => ?_, fun j b => ?_,
      fun j b j' b' k h h' hh => ?_⟩
    · rw [hβ.pos_iff j _ (hlmem u hu j t ht) s]
      have hinj := (hlm u hu j).injective
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨fun h => h0 (by rw [h]; exact hl0 u j), fun h => h1 (by rw [h]; exact hl1 u j)⟩
      · rintro ⟨h0, h1⟩
        exact ⟨fun h => h0 (hinj (h.trans (hl0 u j).symm)),
          fun h => h1 (hinj (h.trans (hl1 u j).symm))⟩
    · have hΛ₁ : HasFDerivAt ((fun x : ℝ => (1 - u) * x + u * κ j x) ∘ Prod.fst)
          (((1 - u) * 1 + u * deriv (κ j) t) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, (0 : ℝ)) :=
        (hld u hu j t).comp_hasFDerivAt (t, (0 : ℝ)) hasFDerivAt_fst
      have hΛd : HasFDerivAt (fun p : ℝ × ℝ => ((1 - u) * p.1 + u * κ j p.1, p.2))
          ((((1 - u) * 1 + u * deriv (κ j) t) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, 0) :=
        HasFDerivAt.prodMk hΛ₁ hasFDerivAt_snd
      have hcomp : fderiv ℝ (fun p : ℝ × ℝ => β j ((1 - u) * p.1 + u * κ j p.1, p.2)) (t, 0) =
          (fderiv ℝ (β j) ((1 - u) * t + u * κ j t, 0)).comp
            ((((1 - u) * 1 + u * deriv (κ j) t) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
        (((hβ.contDiff j).differentiable (by simp) _).hasFDerivAt.comp (t, (0 : ℝ)) hΛd).fderiv
      rw [hcomp, ContinuousLinearMap.coe_comp]
      refine (hβ.injective_fderiv j _ (hlmem u hu j t ht)).comp fun w w' hww' => ?_
      have h1 := congrArg Prod.fst hww'
      have h2 := congrArg Prod.snd hww'
      simp only [ContinuousLinearMap.prod_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
      exact Prod.ext (mul_left_cancel₀ (hldpos u hu j t).ne' h1) h2
    · obtain ⟨rfl, h1⟩ := hβ.injective j j' _ (hlmem u hu j t ht) _ (hlmem u hu j' t' ht') h
      exact ⟨rfl, (hlm u hu j).injective h1⟩
    · show (β j ((1 - u) * endParam b + u * κ j (endParam b), s)).1 =
        (β j ((1 - u) * endParam b + u * κ j (endParam b), 0)).1
      rw [hle]
      exact hβ.end_vertical j b s
    · show 0 < deriv (fun s => (β j ((1 - u) * endParam b + u * κ j (endParam b), s)).2) 0
      rw [hle]
      exact hβ.end_upward j b
    · have e1 : (β j ((1 - u) * endParam b + u * κ j (endParam b), 0)) = β j (endParam b, 0) := by
        rw [hle]
      have e2 : (β j' ((1 - u) * endParam b' + u * κ j' (endParam b'), 0)) =
          β j' (endParam b', 0) := by
        rw [hle]
      change (β j ((1 - u) * endParam b + u * κ j (endParam b), 0)).1 (k + 2) = 0 at h
      change (β j' ((1 - u) * endParam b' + u * κ j' (endParam b'), 0)).1 (k + 2) = 0 at h'
      change (β j ((1 - u) * endParam b + u * κ j (endParam b), 0)).2 =
        (β j' ((1 - u) * endParam b' + u * κ j' (endParam b'), 0)).2 at hh
      rw [e1] at h hh
      rw [e2] at h' hh
      exact hβ.end_height j b j' b' k h h' hh
  · funext j p
    simp
  · intro j b k hk t ht htη
    have e1 : ∀ t : ℝ, (1 - (1 : ℝ)) * t + 1 * κ j t = κ j t := fun t => by ring
    change (β j ((1 - (1 : ℝ)) * endParam b + 1 * κ j (endParam b), 0)).1 (k + 2) = 0 at hk
    show (β j ((1 - (1 : ℝ)) * t + 1 * κ j t, 0)).1 (k + 2) = _
    rw [hle] at hk
    rw [e1, hiu j b (k + 2) hk]
    have htη' : |t - endParam b| ≤ ηj j := htη.trans ((min_le_left _ _).trans (hηj j))
    cases b
    · simp only [endParam, cond_false, sub_zero] at htη' ⊢
      rw [abs_of_nonneg ht.1] at htη' ⊢
      rw [hκe₀ j t ⟨ht.1, htη'⟩]
      simp [endSign]
    · simp only [endParam, cond_true] at htη' ⊢
      have h1 : |t - 1| = 1 - t := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [ht.2])
      rw [h1] at htη' ⊢
      rw [hκe₁ j t ⟨by linarith, ht.2⟩]
      simp only [endSign, cond_true]
      ring

end Skein
