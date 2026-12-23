/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.UnitHeight
import Canon.Lemmas.Skein.EndNormal.Window
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.ThinBand
import Canon.Lemmas.Skein.Wall.ThinIsotopy

/-!
# Tangles whose bands are vertical ribbons of constant height near the ends

Every boundary tangle is isotopic, with the same cores, to one whose bands with ends are, near
their ends, the vertical ribbons `(t, s) ↦ (x t, h t + ρ * s)` over the core `t ↦ (x t, h t)`:
the framing is made vertical near the end points, the heights are made to run at unit speed
along the transversals there, and the bands are made thin, by one width for all labellings of
the ends.

## Main results

* `Skein.KRel.snd_mfderivWithin_eq_fderivWithin`, `Skein.KRel.fderivWithin_strip_eq_deriv`,
  `Skein.KRel.continuousOn_fderivWithin_strip`: the vertical component of the transverse
  derivative of a band along its core.
* `Skein.IsTangleParam.exists_isotopicB_verticalEnds`: the isotopy to vertical ribbons near
  the ends.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The vertical component of the transverse derivative -/

/-- The vertical component of the differential of a band is the differential of its height. -/
theorem snd_mfderivWithin_eq_fderivWithin {D : Set (ℝ × ℝ)} {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p)
    (hb : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b D p) (v : ℝ × ℝ) :
    ContinuousLinearMap.snd ℝ E ℝ (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b D p v) =
      fderivWithin ℝ (fun q => (b q).2) D p v := by
  have h1 := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (b p)).comp_hasMFDerivWithinAt p
    hb.hasMFDerivWithinAt
  set D' : ℝ × ℝ →L[ℝ] E × ℝ := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) b D p with hD'
  have h2 : HasFDerivWithinAt (Prod.snd ∘ b) ((ContinuousLinearMap.snd ℝ E ℝ).comp D') D p :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  have h3 : fderivWithin ℝ (fun q => (b q).2) D p = (ContinuousLinearMap.snd ℝ E ℝ).comp D' :=
    h2.fderivWithin hD
  rw [h3]
  rfl

/-- The transverse derivative of a function on a strip, at a point of the core, is the
derivative along the transversal. -/
theorem fderivWithin_strip_eq_deriv {T : Set ℝ} {G : ℝ × ℝ → ℝ} {t : ℝ} (ht : t ∈ T)
    (hG : DifferentiableWithinAt ℝ G (T ×ˢ univ) (t, 0)) :
    fderivWithin ℝ G (T ×ˢ univ) (t, 0) (0, 1) = deriv (fun s => G (t, s)) 0 := by
  set γ : ℝ → ℝ × ℝ := fun s => (t, s) with hγ
  have hγd : HasFDerivWithinAt γ (ContinuousLinearMap.inr ℝ ℝ ℝ) univ 0 :=
    ((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasFDerivWithinAt
  have hcomp := hG.hasFDerivWithinAt.comp (0 : ℝ) hγd fun s _ => ⟨ht, mem_univ _⟩
  have hd : HasDerivAt (fun s => G (t, s))
      (fderivWithin ℝ G (T ×ˢ univ) (t, 0) ((0 : ℝ), (1 : ℝ))) 0 := by
    have h := hcomp.hasDerivWithinAt.hasDerivAt Filter.univ_mem
    have e : ((fderivWithin ℝ G (T ×ˢ univ) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 =
        fderivWithin ℝ G (T ×ˢ univ) (t, 0) ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e] at h
    exact h
  exact hd.deriv.symm

/-- The transverse derivative of a smooth function on a strip, at the points of the core, is
continuous along the core. -/
theorem continuousOn_fderivWithin_strip {T : Set ℝ} (hT : UniqueDiffOn ℝ (T ×ˢ (univ : Set ℝ)))
    {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (T ×ˢ univ)) :
    ContinuousOn (fun t => fderivWithin ℝ G (T ×ˢ univ) (t, 0) (0, 1)) T := by
  have h1 : ContinuousOn (fderivWithin ℝ G (T ×ˢ univ)) (T ×ˢ univ) :=
    hG.continuousOn_fderivWithin hT (by simp)
  have h2 : ContinuousOn (fun t : ℝ => fderivWithin ℝ G (T ×ˢ univ) (t, 0)) T :=
    h1.comp (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn h2

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A smooth function on the line with values in `[0, 1]`, equal to `1` within the distance
`w` of the ends of `[0, 1]` and to `0` farther than `2 * w` from them, for `w ≤ 1 / 4`. -/
theorem exists_contDiff_endCutoff {w : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, t ≤ w ∨ 1 - w ≤ t → χ t = 1) ∧ ∀ t, χ t ≠ 0 → t < 2 * w ∨ 1 - 2 * w < t := by
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_contDiff_cutoff (v := 2 * w) (by positivity)
  have hv : 2 * w / 2 = w := by ring
  rw [hv] at hβ1
  refine ⟨fun t => β t + β (1 - t), hβ.add (hβ.comp (by fun_prop)), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · show β t + β (1 - t) ∈ Icc (0 : ℝ) 1
    rcases le_total (2 * w) t with h | h
    · rw [hβ0 t h, zero_add]
      exact hβ01 _
    · rw [hβ0 (1 - t) (by linarith), add_zero]
      exact hβ01 _
  · rcases ht with h | h
    · show β t + β (1 - t) = 1
      rw [hβ1 t h, hβ0 (1 - t) (by linarith), add_zero]
    · show β t + β (1 - t) = 1
      rw [hβ1 (1 - t) (by linarith), hβ0 t (by linarith), zero_add]
  · by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact ht (by
      show β t + β (1 - t) = 0
      rw [hβ0 t hcon.1, hβ0 (1 - t) (by linarith), add_zero])

section Main

variable {X : Set S}

/-- **Near the ends the cores stay in a neighbourhood of the end points and the transversals
point upwards.**  For a germ of a tangle and an open set `N` of the surface containing the end
points of the arcs there is `0 < w ≤ 1 / 4` such that for every parameter `t` of `[0, 1]` nearer
than `2 * w` to an end, the point of the core of every arc at `t` lies over `N` and the
transverse derivative there has a positive vertical component. -/
theorem IsTangleGerm.exists_pos_forall_mem_upward (hg : IsTangleGerm I X c a) {N : Set S}
    (hN : IsOpen N) (hWN : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (a j (t, 0)).1 ∈ N) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t < 2 * w ∨ 1 - 2 * w < t →
      (a j (t, 0)).1 ∈ N ∧ 0 < ContinuousLinearMap.snd ℝ E ℝ
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
          (0, 1)) := by
  have hev : ∀ t₀ ∈ ({0, 1} : Set ℝ), ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < ε →
      ∀ j, (a j (t, 0)).1 ∈ N ∧ 0 < ContinuousLinearMap.snd ℝ E ℝ
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
          (0, 1)) := by
    intro t₀ ht₀
    have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by
      rcases ht₀ with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    have h : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, ∀ j, t ∈ Icc (0 : ℝ) 1 → ((a j (t, 0)).1 ∈ N ∧
        0 < ContinuousLinearMap.snd ℝ E ℝ
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
            (0, 1))) := by
      refine Filter.eventually_all.2 fun j => ?_
      have hline : ContinuousOn (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (Icc (0 : ℝ) 1) := by fun_prop
      have hcore : ContinuousOn (fun t : ℝ => (a j (t, 0)).1) (Icc (0 : ℝ) 1) :=
        continuous_fst.comp_continuousOn
          ((hg.contMDiffOn j).continuousOn.comp hline fun t ht => ⟨ht, mem_univ _⟩)
      have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, (a j (t, 0)).1 ∈ N :=
        (hcore t₀ ht₀').eventually (hN.mem_nhds (hWN j t₀ ht₀))
      set G : ℝ × ℝ → ℝ := fun q => (a j q).2 with hG
      have hGs : ContDiffOn ℝ ∞ G (Icc (0 : ℝ) 1 ×ˢ univ) :=
        (contMDiff_snd.comp_contMDiffOn (hg.contMDiffOn j)).contDiffOn
      have hcont := continuousOn_fderivWithin_strip uniqueDiffOn_strip hGs
      have hpos : 0 < fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ univ) (t₀, 0) (0, 1) := by
        rw [fderivWithin_strip_eq_deriv ht₀'
          (hGs.differentiableOn (by simp) _ ⟨ht₀', mem_univ _⟩)]
        exact hg.end_upward j t₀ ht₀
      have h2 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀,
          0 < fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1) :=
        (hcont t₀ ht₀').eventually (lt_mem_nhds hpos)
      filter_upwards [h1, h2] with t ht1 ht2 ht
      refine ⟨ht1, ?_⟩
      rw [snd_mfderivWithin_eq_fderivWithin (uniqueDiffOn_strip _ ⟨ht, mem_univ _⟩)
        ((hg.contMDiffOn j _ ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp))]
      exact ht2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    exact ⟨ε, hε, fun t ht hlt j => hball (by rwa [Real.dist_eq]) ht j ht⟩
  obtain ⟨ε₀, hε₀, h₀⟩ := hev 0 (by simp)
  obtain ⟨ε₁, hε₁, h₁⟩ := hev 1 (by simp)
  have hmin : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  refine ⟨min (min ε₀ ε₁ / 3) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun j t ht hnear => ?_⟩
  have hw : min (min ε₀ ε₁ / 3) (1 / 4) ≤ min ε₀ ε₁ / 3 := min_le_left _ _
  rcases hnear with h | h
  · refine h₀ t ht ?_ j
    rw [sub_zero, abs_of_nonneg ht.1]
    linarith [min_le_left ε₀ ε₁]
  · refine h₁ t ht ?_ j
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
    linarith [min_le_right ε₀ ε₁]

variable [T2Space S] [IsManifold I ∞ S] [FiniteDimensional ℝ E]

/-- **Vertical ribbons near the ends, all cores kept.**  A boundary tangle is isotopic, for
every labelling of its ends, to a tangle with the same closed cores and the same cores of arcs
whose bands with ends are vertical ribbons of one half-height `ρ` for the parameters within the
distance `w` of the ends. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_verticalEnds_cores
    (hp : IsTangleParam I (I.boundary S) c a) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (h' : IsTangleParam I (I.boundary S) c' a') (ρ w : ℝ), 0 < ρ ∧ 0 < w ∧ w ≤ 1 / 4 ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      (∀ i t, c' i (t, 0) = c i (t, 0)) ∧
      (∀ j t, a' j (t, 0) = a j (t, 0)) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
        a' j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + ρ * s) := by
  have hg₀ := hp.isTangleGerm_clampArc
  obtain ⟨θ, N, hθ, hθ01, hN, hWN, hθN, hstr⟩ := hg₀.exists_verticalizing_ends
  -- the framing made vertical near the end points
  have hF₁ := hg₀.isTangleGermFamily_const.verticalizeBy hθ hθ01 (lam := id) contDiff_id
    (fun _ hv => hv) fun _ _ => hstr
  have hg₁ := hg₀.verticalizeBy hθ hθ01 (r := 1) ⟨zero_le_one, le_rfl⟩ hstr
  set c₁ : Fin n → ℝ × ℝ → S × ℝ := fun i => verticalizeBy θ 1 (c i) with hc₁
  set a₁ : Fin m → ℝ × ℝ → S × ℝ := fun j => verticalizeBy θ 1 (clampArc a j) with ha₁
  have hcore₁ : ∀ j t, a₁ j (t, 0) = a j (t, 0) := fun j t => by
    show verticalizeBy θ 1 (clampArc a j) (t, 0) = a j (t, 0)
    rw [verticalizeBy_core, clampArc_zero]
  obtain ⟨w, hw, hw4, hnear⟩ := hg₁.exists_pos_forall_mem_upward hN fun j t ht => by
    show (a₁ j (t, 0)).1 ∈ N
    rw [hcore₁, ← clampArc_zero a j t]
    exact hWN j t ht
  have hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t < 2 * w ∨ 1 - 2 * w < t → ∀ s,
      (a₁ j (t, s)).1 = (a j (t, 0)).1 := by
    intro j t ht hn s
    have hmem : (clampArc a j (t, 0)).1 ∈ N := by
      have := (hnear j t ht hn).1
      rw [hcore₁] at this
      rwa [clampArc_zero]
    show (verticalizeBy θ 1 (clampArc a j) (t, s)).1 = (a j (t, 0)).1
    rw [verticalizeBy_one_of_eq_one (hθN _ hmem), clampArc_zero]
  -- the heights made to run at unit speed along the transversals near the ends
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_contDiff_endCutoff hw hw4
  have hstr₂ : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, χ t ≠ 0 → (∀ s, (a₁ j (t, s)).1 = (a₁ j (t, 0)).1) ∧
      0 < ContinuousLinearMap.snd ℝ E ℝ (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a₁ j)
        (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (0, 1)) := fun j t ht h =>
    ⟨fun s => by rw [hvert j t ht (hχ0 t h) s, hvert j t ht (hχ0 t h) 0],
      (hnear j t ht (hχ0 t h)).2⟩
  have hF₂ := hg₁.isTangleGermFamily_unitHeight hχ hχ01 hstr₂
  -- one width for the two families
  obtain ⟨ε₁, hε₁, hT₁⟩ := hF₁.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨ε₂, hε₂, hT₂⟩ := hF₂.exists_pos_forall_isTangleParam_thinBand
  set ρ : ℝ := min (min ε₁ ε₂) (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hε₁ hε₂) (by norm_num)
  have hρ2 : ρ ≤ 1 / 2 := min_le_right _ _
  have hρ₁ : ρ ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hfin := hT₂ 1 h01 ρ hρ hρ₂
  refine ⟨_, _, hfin, ρ, w, hρ, hw, hw4, fun {L} σ => ?_, fun i t => ?_, fun j t => ?_,
    fun j t ht hn s => ?_⟩
  · obtain ⟨h', hiso₀⟩ := hp.exists_isotopicB_thinBand_clampArc σ
      (T := StatedTangle.ofParam hp σ) rfl hρ hρ2
    have hiso₁ : (StatedTangle.ofParam h' σ).IsotopicB
        (StatedTangle.ofParam (hT₁ 1 h01 ρ hρ hρ₁) σ) :=
      isotopicB_of_thinBand_family (wd := fun _ => ρ) hF₁.contMDiff hF₁.contMDiffOn
        contDiff_const (fun u hu => hT₁ u hu ρ hρ hρ₁) σ (by
          simp only [id, verticalizeBy_zero]
          rfl) rfl
    have hiso₂ : (StatedTangle.ofParam (hT₁ 1 h01 ρ hρ hρ₁) σ).IsotopicB
        (StatedTangle.ofParam hfin σ) :=
      isotopicB_of_thinBand_family (wd := fun _ => ρ) hF₂.contMDiff hF₂.contMDiffOn
        contDiff_const (fun u hu => hT₂ u hu ρ hρ hρ₂) σ (by
          have e : (fun j => unitHeight (fun t => 0 * χ t) (a₁ j)) = a₁ := by
            funext j ⟨t, s⟩
            exact unitHeight_of_eq_zero (μ := fun t => 0 * χ t) (a₁ j) (zero_mul _) s
          rw [e]
          rfl) rfl
    exact (hiso₀.trans hiso₁).trans hiso₂
  · rw [thinBand_apply, mul_zero]
    exact verticalizeBy_core _ _ _ _
  · rw [thinBand_apply, mul_zero, unitHeight_core, hcore₁]
  · have hχt : (fun t => 1 * χ t) t = 1 := by
      show 1 * χ t = 1
      rw [one_mul, hχ1 t hn]
    have hn' : t < 2 * w ∨ 1 - 2 * w < t := by
      rcases hn with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [thinBand_apply, unitHeight_of_eq_one (μ := fun t => 1 * χ t) (a₁ j) hχt,
      hvert j t ht hn', hcore₁]

/-- **Vertical ribbons near the ends.**  A boundary tangle is isotopic, for every labelling of
its ends, to a tangle with the same cores whose bands with ends are, for the parameters within
the distance `w` of the ends, the vertical ribbons of half-height `ρ` over the core: the point
of parameter `(t, s)` lies over the point of the core at `t`, at the height of the core plus
`ρ * s`. -/
theorem _root_.Skein.IsTangleParam.exists_isotopicB_verticalEnds
    (hp : IsTangleParam I (I.boundary S) c a) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ)
      (h' : IsTangleParam I (I.boundary S) c' a') (ρ w : ℝ), 0 < ρ ∧ 0 < w ∧ w ≤ 1 / 4 ∧
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h' σ)) ∧
      (∀ j t, a' j (t, 0) = a j (t, 0)) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
        a' j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + ρ * s) := by
  obtain ⟨c', a', h', ρ, w, hρ, hw, hw4, hiso, -, ha, hrib⟩ :=
    hp.exists_isotopicB_verticalEnds_cores
  exact ⟨c', a', h', ρ, w, hρ, hw, hw4, hiso, ha, hrib⟩

end Main

end Skein.KRel
