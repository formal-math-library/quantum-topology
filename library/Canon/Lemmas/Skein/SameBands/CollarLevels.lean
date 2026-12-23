/-
Levels near the upper edge of a strip immersion which commutes with a translation.
-/
import Canon.Lemmas.Skein.SameBands.StripImmersion

/-!
# Levels of a periodic strip immersion near the upper edge

Let `ψ` be a strip immersion (`Skein.IsStripImmersion`) which commutes with the translation by
`T > 0` along the strip.  The change of parameters between two parametrisations of one band is
of this kind, with `T = 2π` for an annulus and `T = 4π` for a Möbius band, where going once
around is a glide.  By periodicity, what holds on the upper edge holds uniformly on a collar of
it: there the first coordinate of `ψ` increases along every level, and the second coordinate is
as close to `1` as one likes.  A level below the edge, on the other hand, stays away from the
edge.  So there are two levels near the upper edge whose images are separated by a horizontal
line: this is what the comparison of the curves parallel to the core of a band in two
parametrisations of the band uses.

## Main results

* `Skein.fderivWithin_closedStrip_add_period`: the derivative of a map of the closed strip which
  commutes with a translation along the strip is invariant under the translation.
* `Skein.IsStripImmersion.exists_collar_fst_deriv_pos`: a collar of the upper edge on which the
  first coordinate increases along the levels.
* `Skein.IsStripImmersion.exists_collar_lt_snd`: a collar of the upper edge which is mapped above
  a given height below `1`.
* `Skein.IsStripImmersion.exists_levels`: two levels near the upper edge, along which the first
  coordinate increases, and whose images lie below and above a horizontal line.
-/

open Set Filter Topology Function
open scoped ContDiff Pointwise

noncomputable section

namespace Skein

/-- **A collar of the upper edge.**  A function which is continuous on the closed strip and
periodic along it, and greater than `a` on the upper edge, is greater than `a` on a collar of the
upper edge. -/
theorem exists_collar_lt_of_periodic {f : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (univ ×ˢ Icc (-1 : ℝ) 1))
    (hper : ∀ s u : ℝ, |u| ≤ 1 → f (s + T, u) = f (s, u)) {a : ℝ} (ha : ∀ s, a < f (s, 1)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ, a < f (s, u) := by
  have hsub : Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 ⊆ (univ ×ˢ Icc (-1 : ℝ) 1) :=
    prod_mono (subset_univ _) (Icc_subset_Icc (by norm_num) le_rfl)
  -- a bound on one period of the edge
  obtain ⟨c, hac, hc⟩ := (isCompact_Icc.prod isCompact_singleton :
    IsCompact (Icc (0 : ℝ) T ×ˢ ({1} : Set ℝ))).exists_forall_le' (a := a)
    (hf.mono (prod_mono (subset_univ _) (by simp))) (fun p hp => by
      rw [show p = (p.1, 1) from Prod.ext rfl hp.2]
      exact ha p.1)
  -- which persists below the edge, by uniform continuity on one period
  have huc := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous (hf.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ0, hδ⟩ := huc (c - a) (by linarith)
  have hη0 : 0 < min (δ / 2) (1 / 2) := by positivity
  refine ⟨min (δ / 2) (1 / 2), hη0, by linarith [min_le_right (δ / 2) (1 / 2)],
    fun u hu s => ?_⟩
  have hu0 : 0 ≤ u := by linarith [hu.1, min_le_right (δ / 2) (1 / 2)]
  have hu1 : |u| ≤ 1 := abs_le.2 ⟨by linarith, hu.2⟩
  -- reduce to one period
  have hperf : Function.Periodic (fun s => f (s, u)) T := fun s => hper s u hu1
  obtain ⟨t, ht, hst⟩ := hperf.exists_mem_Ico₀ hT s
  rw [show f (s, u) = f (t, u) from hst]
  have ht' : t ∈ Icc (0 : ℝ) T := Ico_subset_Icc_self ht
  have h1 : dist (f (t, u)) (f (t, 1)) < c - a := by
    refine hδ (t, u) ⟨ht', hu0, hu.2⟩ (t, 1) ⟨ht', by simp⟩ ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
      abs_of_nonpos (by linarith [hu.2])]
    linarith [hu.1, min_le_left (δ / 2) (1 / 2)]
  have h2 := hc (t, 1) ⟨ht', rfl⟩
  rw [Real.dist_eq] at h1
  linarith [(abs_lt.1 h1).1]

/-- The derivative within the closed strip of a map which commutes with the translation by `T`
along the strip is invariant under this translation. -/
theorem fderivWithin_closedStrip_add_period {ψ : ℝ × ℝ → ℝ × ℝ} {T : ℝ}
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2))
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (p.1 + T, p.2) =
      fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p := by
  set S : Set (ℝ × ℝ) := univ ×ˢ Icc (-1 : ℝ) 1 with hS
  have hvadd : ((T, 0) : ℝ × ℝ) +ᵥ S = S := by
    ext q
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [hS]
  have hshift : ∀ x ∈ S, ψ (x + (T, 0)) = ψ x + (T, 0) := by
    intro x hx
    have h1 := hper x (abs_le.2 hx.2)
    rw [show x + ((T, 0) : ℝ × ℝ) = (x.1 + T, x.2) from Prod.ext rfl (by simp), h1]
    ext <;> simp
  have h1 : fderivWithin ℝ (fun x : ℝ × ℝ => ψ (x + (T, 0))) S p =
      fderivWithin ℝ ψ S (p + (T, 0)) := by
    rw [fderivWithin_comp_add_right, hvadd]
  have h2 : fderivWithin ℝ (fun x : ℝ × ℝ => ψ (x + (T, 0))) S p =
      fderivWithin ℝ (fun x : ℝ × ℝ => ψ x + (T, 0)) S p :=
    fderivWithin_congr hshift (hshift p (mem_closedStrip hp))
  rw [show ((p.1 + T, p.2) : ℝ × ℝ) = p + (T, 0) from Prod.ext rfl (by simp), ← h1, h2,
    fderivWithin_add_const]

namespace IsStripImmersion

variable {ψ : ℝ × ℝ → ℝ × ℝ} {T : ℝ}

/-- On the upper edge, the first coordinate of a strip immersion which commutes with the
translation by `T > 0` along the strip increases along the edge. -/
theorem fderivWithin_top_fst_pos (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) (s : ℝ) :
    0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (1, 0)).1 := by
  set f : ℝ → ℝ := fun t => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (t, 1) (1, 0)).1 with hf
  have htop : ∀ t : ℝ, ((t, 1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := fun t =>
    ⟨mem_univ _, by simp⟩
  have hfc : Continuous f :=
    continuous_fst.comp ((hψ.continuousOn_fderivWithin_apply (1, 0)).comp_continuous
      (by fun_prop) htop)
  -- the derivative along the edge does not vanish, since the edge goes to the edge
  have hne : ∀ t, f t ≠ 0 := by
    intro t h0
    have h1 : fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (t, 1) (1, 0) = 0 :=
      Prod.ext h0 (hψ.fderivWithin_top_snd t)
    have h2 := hψ.injective_fderivWithin _ (htop t) (h1.trans (map_zero _).symm)
    simpa using congrArg Prod.fst h2
  -- it is the derivative of the first coordinate along the edge
  have hder : ∀ t, HasDerivAt (fun r => (ψ (r, 1)).1) (f t) t := by
    intro t
    have hγ : HasDerivAt (fun r : ℝ => ((r, 1) : ℝ × ℝ)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t 1)
    exact hasFDerivAt_fst.comp_hasDerivAt t
      ((hψ.hasFDerivWithinAt (htop t)).comp_hasDerivAt t hγ (Eventually.of_forall htop))
  -- over one period the first coordinate increases by `T`: the mean value is `1`
  obtain ⟨s₀, -, hs₀⟩ := exists_hasDerivAt_eq_slope (fun r => (ψ (r, 1)).1) f hT
    (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hpos0 : 0 < f s₀ := by
    rw [hs₀]
    have h1 := congrArg Prod.fst (hper (0, 1) (by simp))
    simp only [zero_add] at h1
    rw [h1, show (ψ (0, 1)).1 + T - (ψ (0, 1)).1 = T - 0 by ring, div_self (by linarith)]
    exact one_pos
  -- a continuous function without zeros keeps its sign
  by_contra hle
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := s) (b := s₀) hfc.continuousOn
    (show (0 : ℝ) ∈ uIcc (f s) (f s₀) from mem_uIcc.2 (Or.inl ⟨not_lt.1 hle, hpos0.le⟩))
  exact hne t ht

/-- **The levels near the upper edge are graphs.**  For a strip immersion which commutes with
the translation by `T > 0` along the strip, there is a collar of the upper edge along whose
levels the first coordinate of the image increases. -/
theorem exists_collar_fst_deriv_pos (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ,
      0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).1 := by
  have hc : ContinuousOn (fun p => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).1)
      (univ ×ˢ Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn (hψ.continuousOn_fderivWithin_apply (1, 0))
  refine exists_collar_lt_of_periodic hT hc (fun s u hu => ?_)
    (hψ.fderivWithin_top_fst_pos hT hper)
  show (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s + T, u) (1, 0)).1 = _
  rw [fderivWithin_closedStrip_add_period hper (p := (s, u)) hu]

/-- **The levels near the upper edge stay near the upper edge.**  For a strip immersion which
commutes with the translation by `T > 0` along the strip, and a height `m < 1`, there is a collar
of the upper edge whose image lies above the height `m`. -/
theorem exists_collar_lt_snd (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) {m : ℝ}
    (hm : m < 1) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ u ∈ Icc (1 - η) 1, ∀ s : ℝ, m < (ψ (s, u)).2 := by
  have hc : ContinuousOn (fun p => (ψ p).2) (univ ×ˢ Icc (-1 : ℝ) 1) :=
    continuous_snd.comp_continuousOn hψ.continuousOn
  refine exists_collar_lt_of_periodic hT hc (fun s u hu => ?_) (fun s => ?_)
  · show (ψ (s + T, u)).2 = (ψ (s, u)).2
    rw [hper (s, u) hu]
  · show m < (ψ (s, 1)).2
    rw [hψ.snd_top]
    exact hm

/-- **A level below the upper edge stays away from it.**  For a strip immersion which commutes
with the translation by `T > 0` along the strip, the image of a level of the open strip lies
below a height less than `1`. -/
theorem exists_snd_le_of_abs_lt (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) {u : ℝ}
    (hu : |u| < 1) : ∃ m : ℝ, m < 1 ∧ ∀ s : ℝ, (ψ (s, u)).2 ≤ m := by
  have hc : Continuous fun s : ℝ => (ψ (s, u)).2 :=
    continuous_snd.comp (hψ.continuousOn.comp_continuous (by fun_prop)
      fun s => mem_closedStrip hu.le)
  obtain ⟨x, -, hx⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_isMaxOn
    (nonempty_Icc.2 hT.le) hc.continuousOn
  refine ⟨(ψ (x, u)).2, (abs_lt.1 (hψ.abs_snd_lt (x, u) hu)).2, fun s => ?_⟩
  have hperf : Function.Periodic (fun s => (ψ (s, u)).2) T := fun s => by
    show (ψ (s + T, u)).2 = (ψ (s, u)).2
    rw [hper (s, u) hu.le]
  obtain ⟨t, ht, hst⟩ := hperf.exists_mem_Ico₀ hT s
  rw [show (ψ (s, u)).2 = (ψ (t, u)).2 from hst]
  exact hx (Ico_subset_Icc_self ht)

/-- **Two levels near the upper edge.**  For a strip immersion which commutes with the
translation by `T > 0` along the strip there are two levels `l₀ < l₁` of the upper half of the
open strip, along which the first coordinate of the image increases, and a height `m` between
`0` and `1` such that the image of the level `l₀` lies in the upper half of the strip below the
height `m`, and the image of the level `l₁` above it. -/
theorem exists_levels (hψ : IsStripImmersion ψ) (hT : 0 < T)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → ψ (p.1 + T, p.2) = ((ψ p).1 + T, (ψ p).2)) :
    ∃ l₀ l₁ m : ℝ, 0 < l₀ ∧ l₀ < l₁ ∧ l₁ < 1 ∧ 0 < m ∧ m < 1 ∧
      (∀ s, 0 < (fderiv ℝ ψ (s, l₀) (1, 0)).1) ∧ (∀ s, 0 < (fderiv ℝ ψ (s, l₁) (1, 0)).1) ∧
      (∀ s, 0 < (ψ (s, l₀)).2) ∧ (∀ s, (ψ (s, l₀)).2 < m) ∧ ∀ s, m < (ψ (s, l₁)).2 := by
  obtain ⟨η₁, hη₁, hη₁', hA⟩ := hψ.exists_collar_fst_deriv_pos hT hper
  obtain ⟨η₂, hη₂, hη₂', hB⟩ := hψ.exists_collar_lt_snd hT hper (m := 0) one_pos
  -- the lower level
  set l₀ : ℝ := 1 - min η₁ η₂ with hl₀
  have hmin0 : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hl₀0 : 0 < l₀ := by linarith [min_le_left η₁ η₂]
  have hl₀1 : l₀ < 1 := by linarith
  have habs₀ : |l₀| < 1 := abs_lt.2 ⟨by linarith, hl₀1⟩
  obtain ⟨m₀, hm₀1, hm₀⟩ := hψ.exists_snd_le_of_abs_lt hT hper habs₀
  have hm₀0 : 0 < m₀ :=
    (hB l₀ ⟨by linarith [min_le_right η₁ η₂], hl₀1.le⟩ 0).trans_le (hm₀ 0)
  -- the height between the two images, and the upper level
  set m : ℝ := (m₀ + 1) / 2 with hm
  obtain ⟨η₃, hη₃, -, hB'⟩ := hψ.exists_collar_lt_snd hT hper (m := m) (by linarith)
  set l₁ : ℝ := 1 - min (min η₁ η₃) (1 - l₀) / 2 with hl₁
  have hmin1 : 0 < min (min η₁ η₃) (1 - l₀) := lt_min (lt_min hη₁ hη₃) (by linarith)
  have h1 : min (min η₁ η₃) (1 - l₀) ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h3 : min (min η₁ η₃) (1 - l₀) ≤ η₃ := (min_le_left _ _).trans (min_le_right _ _)
  have h4 : min (min η₁ η₃) (1 - l₀) ≤ 1 - l₀ := min_le_right _ _
  have hl₁1 : l₁ < 1 := by linarith
  have hl₀₁ : l₀ < l₁ := by linarith
  have habs₁ : |l₁| < 1 := abs_lt.2 ⟨by linarith, hl₁1⟩
  refine ⟨l₀, l₁, m, hl₀0, hl₀₁, hl₁1, by linarith, by linarith, fun s => ?_, fun s => ?_,
    fun s => ?_, fun s => ?_, fun s => ?_⟩
  · rw [← fderivWithin_of_mem_nhds (closedStrip_mem_nhds (p := (s, l₀)) habs₀)]
    exact hA l₀ ⟨by linarith [min_le_left η₁ η₂], hl₀1.le⟩ s
  · rw [← fderivWithin_of_mem_nhds (closedStrip_mem_nhds (p := (s, l₁)) habs₁)]
    exact hA l₁ ⟨by linarith, hl₁1.le⟩ s
  · exact hB l₀ ⟨by linarith [min_le_right η₁ η₂], hl₀1.le⟩ s
  · linarith [hm₀ s]
  · exact hB' l₁ ⟨by linarith, hl₁1.le⟩ s

end IsStripImmersion

end Skein
