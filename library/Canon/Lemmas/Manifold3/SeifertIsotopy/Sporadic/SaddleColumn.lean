/-
The column of arcs of a band at a saddle where a returning arc is resolved.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.Collar
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SaddleRoute
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition

/-!
# The column at a saddle

A band of heights with one saddle has a returning arc at the bottom and only spanning arcs at the
top.  Just above the saddle two neighbouring spanning arcs `k` and `k + 1` pass the box.  At the
bottom they have become a cap on each edge, each homotopic in the band to its route through the
saddle, and all other arcs persist.

## Main definitions

* `Manifold3.SeifertIsotopy.IsSaddleColumn`

## Main results

* `Manifold3.SeifertIsotopy.exists_isColumnFlow`
* `Manifold3.SeifertIsotopy.exists_saddleColumn`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {g : ℝ × ℝ → ℝ} {t₁ t₂ p d r c a b : ℝ} {z₀ : ℝ × ℝ} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ}
  {w : ℤ → ℝ → ℝ × ℝ} {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
  {T T' : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)}

/-- The column at a saddle: between the levels `t₁` and `ta` the arcs `k` and `k + 1` of the
spanning family at `ta` pass the two ends of the segment across the `m`-th box and turn into caps
at `t₁`, homotopic to the routes, while all other arcs persist. -/
structure IsSaddleColumn (g : ℝ × ℝ → ℝ) (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (t₁ ta r : ℝ) (n : ℕ) (τ k m : ℤ) (σ : ℝ) (θ θ' θ₁ θ₁' : ℤ → ℝ) (w : ℤ → ℝ → ℝ × ℝ) :
    Prop where
  sign : |σ| = 1
  segment : axisSegment e r m ⊆ bandDomain g t₁ ta
  mem : e.symm (σ * r, 0) + (0, (m : ℝ)) ∈ w k '' Icc (-1) 1
  mem' : e.symm (-σ * r, 0) + (0, (m : ℝ)) ∈ w (k + 1) '' Icc (-1) 1
  crossings : IsCrossings (fun s => g (-1, s)) t₁ θ₁
  crossings' : IsCrossings (fun s => g (1, s)) t₁ θ₁'
  period : ∀ l, θ₁ (l + n) = θ₁ l + 1
  period' : ∀ l, θ₁' (l + n) = θ₁' l + 1
  edge : ∀ l, ({-1} ×ˢ uIcc (θ₁ l) (θ l) : Set (ℝ × ℝ)) ⊆ bandDomain g t₁ ta
  edge' : ∀ l, ({1} ×ˢ uIcc (θ₁' l) (θ' l) : Set (ℝ × ℝ)) ⊆ bandDomain g t₁ ta
  cap : ∃ L, IsSideArc g t₁ (-1) (θ₁ k) (θ₁ (k + 1)) L ∧
    IsCapRoute (bandDomain g t₁ ta) (-1) (θ₁ k) (θ k) (θ (k + 1)) (θ₁ (k + 1))
      (e.symm (σ * r, 0) + (0, (m : ℝ))) (e.symm (-σ * r, 0) + (0, (m : ℝ)))
      (L '' Icc (-1) 1) (w k '' Icc (-1) 1) (axisSegment e r m) (w (k + 1) '' Icc (-1) 1)
  cap' : ∃ L, IsSideArc g t₁ 1 (θ₁' (k + τ)) (θ₁' (k + 1 + τ)) L ∧
    IsCapRoute (bandDomain g t₁ ta) 1 (θ₁' (k + τ)) (θ' (k + τ)) (θ' (k + 1 + τ))
      (θ₁' (k + 1 + τ)) (e.symm (σ * r, 0) + (0, (m : ℝ))) (e.symm (-σ * r, 0) + (0, (m : ℝ)))
      (L '' Icc (-1) 1) (w k '' Icc (-1) 1) (axisSegment e r m) (w (k + 1) '' Icc (-1) 1)
  persist : ∀ l, ¬(n : ℤ) ∣ l - k → ¬(n : ℤ) ∣ l - (k + 1) →
    ∃ L, IsBandArc g t₁ L ∧ L (-1) = (-1, θ₁ l) ∧ L 1 = (1, θ₁' (l + τ)) ∧
      IsArcRoute (bandDomain g t₁ ta) (θ₁ l) (θ l) (θ' (l + τ)) (θ₁' (l + τ))
        (L '' Icc (-1) 1) (w l '' Icc (-1) 1)

/-- A level which is regular as a zero level is regular. -/
theorem Thin.IsRegularLevel.of_sub_const {t : ℝ} (h : IsRegularLevel (fun z => g z - t) 0) :
    IsRegularLevel g t where
  smooth := by simpa using h.smooth.add (contDiff_const (c := t))
  period z := sub_left_injective (h.period z)
  regular z hz he := by
    rw [← fderiv_sub_const (f := g) t]
    exact h.regular z hz (sub_eq_zero.2 he)
  edge z hz he := by
    rw [← fderiv_sub_const (f := g) t]
    exact h.edge z hz (sub_eq_zero.2 he)

/-- An arc which meets the image of another under a flow holds all of it. -/
theorem Thin.IsLevelFlow.mem_image {F : ℝ × (ℝ × ℝ) → ℝ} (hT : IsLevelFlow F T) {s r : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hreg : IsRegularLevel (fun z => F (r, z)) 0) {W W' : ℝ → ℝ × ℝ}
    (hW : IsBandArc (fun z => F (s, z)) 0 W) (hW' : IsBandArc (fun z => F (r, z)) 0 W')
    (hmeet : T (s, r, W (-1)) ∈ W' '' Icc (-1) 1) :
    ∀ y ∈ Icc (-1 : ℝ) 1, T (s, r, W y) ∈ W' '' Icc (-1) 1 := by
  obtain ⟨V, hV, hVa, -, hVm⟩ := hT.exists_arc hs hr hreg hW
  obtain ⟨y', hy', he⟩ := hmeet
  intro y hy
  rw [← image_eq_of_meet hreg hV hW' (left_mem_Icc.2 (by norm_num)) hy' (hVa.trans he.symm)]
  exact hVm y hy

/-- **For small `r` the pushed levels flow to `t₁` and to the level `g z₀ + r ^ 2`**, which spans
as the top does. -/
theorem exists_isColumnFlow (h : IsSimpleBand g t₁ t₂ p z₀)
    (hB : IsMorseBox g t₁ t₂ z₀ e 1 (-1) d)
    (hspan : ∀ v, IsBandArc g t₂ v → (v (-1)).1 ≠ (v 1).1) :
    ∃ η > 0, ∀ r ∈ Ioo (0 : ℝ) η, g z₀ + r ^ 2 < t₂ ∧ IsRegularLevel g (g z₀ + r ^ 2) ∧
      (∀ v, IsBandArc g (g z₀ + r ^ 2) v → (v (-1)).1 ≠ (v 1).1) ∧
      (∀ v, IsBandArc (boxPush g z₀ e d (-(r ^ 2)) (g z₀)) 0 v → (v (-1)).1 ≠ (v 1).1) ∧
      ∃ T T', IsColumnFlow g t₁ t₂ z₀ e d r T T' := by
  obtain ⟨ε₁, hε₁, hε₁d, hsmall, hreg₁⟩ := hB.exists_push h
  obtain ⟨ε₂, hε₂, -, -, hreg₂⟩ := hB.neg.exists_push h.neg
  obtain ⟨hlo, hhi⟩ := hB.band z₀ hB.center_mem
  set ε₀ := min (min ε₁ ε₂) (min (g z₀ - t₁) ((t₂ - g z₀) / 2))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hε₁ hε₂) (lt_min (sub_pos.2 hlo) (by linarith))
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun r hr => ?_⟩
  set ε := r ^ 2
  have hε : 0 < ε := pow_pos hr.1 2
  have hrε : ε ≤ r := by
    simpa [ε, sq] using mul_le_of_le_one_left hr.1.le (hr.2.le.trans (min_le_right _ _))
  have hle := hrε.trans (hr.2.le.trans (min_le_left _ _))
  simp only [ε₀, le_min_iff] at hle
  obtain ⟨⟨hle₁, hle₂⟩, hlow, hhigh⟩ := hle
  have hg := h.low.smooth
  have hup : ∀ s ∈ Icc (0 : ℝ) 1,
      IsRegularLevel (fun z => pushUp g z₀ e d t₁ ε (s, z)) 0 := fun s hs => by
    obtain ⟨h₁, h₂, h₃⟩ := push_segment_mem hlo ⟨hε, hle₁⟩ hs
    exact hreg₁ _ h₁ _ h₂ h₃
  have hdown : ∀ s ∈ Icc (0 : ℝ) 1,
      IsRegularLevel (fun z => pushDown g z₀ e d ε (s, z)) 0 := fun s hs => by
    obtain ⟨h₁, h₂, h₃⟩ := push_segment_mem (t := -(g z₀ + ε)) (v := -g z₀) (by linarith)
      ⟨hε, hle₂⟩ hs
    have := (hreg₂ _ h₁ _ ⟨le_trans (by linarith) h₂.1, h₂.2⟩ h₃).neg
    rw [show -(g z₀ + ε) + s * (-g z₀ - -(g z₀ + ε)) = -(g z₀ + (1 - s) * ε) by ring,
      boxPush_boxSwap] at this
    simpa [pushDown] using this
  have hreg : ∀ t ∈ Ioc (g z₀) t₂, IsRegularLevel g t := fun t ht => by
    have := (hreg₂ 0 ⟨le_rfl, hε₂.le⟩ (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1.le⟩
      (Or.inr (neg_lt_neg ht.1))).neg
    rw [boxPush_boxSwap] at this
    exact IsRegularLevel.of_sub_const (by simpa [boxPush] using this)
  have hperUp : ∀ s z, pushUp g z₀ e d t₁ ε (s, z + (0, 1)) = pushUp g z₀ e d t₁ ε (s, z) :=
    fun s z => boxPush_add_one h.low.period _ _ z
  have hperDown : ∀ s z, pushDown g z₀ e d ε (s, z + (0, 1)) = pushDown g z₀ e d ε (s, z) :=
    fun s z => boxPush_add_one h.low.period _ _ z
  have hsmoothUp : ContDiff ℝ ∞ (pushUp g z₀ e d t₁ ε) := hB.contDiff_push hg ε t₁ (g z₀)
  have hsmoothDown : ContDiff ℝ ∞ (pushDown g z₀ e d ε) :=
    ((hg.comp contDiff_snd).add ((contDiff_fst.mul contDiff_const).neg.mul
      (hB.contDiff_boxBump.comp contDiff_snd))).sub
        (contDiff_const.add ((contDiff_const.sub contDiff_fst).mul contDiff_const))
  obtain ⟨T, hT⟩ := exists_isLevelFlow hsmoothUp hperUp hup
  obtain ⟨T', hT'⟩ := exists_isLevelFlow hsmoothDown hperDown hdown
  have hlt : g z₀ + ε < t₂ := by linarith
  -- spanning spreads down from the top
  have hspanA : ∀ v, IsBandArc g (g z₀ + ε) v → (v (-1)).1 ≠ (v 1).1 := fun v hv => by
    obtain ⟨R, hR⟩ := exists_isLevelFlow_of_levels hlt.le fun s hs =>
      hreg s ⟨by linarith [hs.1], hs.2⟩
    obtain ⟨V, hV, hVa, hVb, -⟩ := hR.exists_arc (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (by simpa using h.high.sub_const)
      (hv.congr fun y hy => by simp [hv.level y hy])
    have := hspan V (hV.congr fun y hy => by simpa [sub_eq_zero] using hV.level y hy)
    rwa [hVa, hVb, hR.edge _ _ _ hv.start, hR.edge _ _ _ hv.finish] at this
  refine ⟨hlt, hreg _ ⟨by linarith, hlt.le⟩, hspanA, fun v hv => ?_, T, T',
    ⟨⟨hB, h.low.period, hε, hle₁.trans hε₁d, fun x hx =>
        (mul_le_mul_of_nonneg_right hle₁ (abs_nonneg _)).trans_lt (hsmall x hx), ?_, ?_⟩,
      hr.1, hlow, hT, hT', hg, hup, hdown⟩⟩
  · obtain ⟨V, hV, hVa, hVb, -⟩ := hT'.exists_arc (right_mem_Icc.2 zero_le_one)
      (left_mem_Icc.2 zero_le_one) (hdown 0 (left_mem_Icc.2 zero_le_one))
      (hv.congr fun y hy => (pushDown_one ..).trans (hv.level y hy))
    have := hspanA V (hV.congr fun y hy => by
      have := hV.level y hy
      rwa [pushDown_zero, sub_eq_zero] at this)
    rwa [hVa, hVb, hT'.edge _ _ _ hv.start, hT'.edge _ _ _ hv.finish] at this
  · simpa [pushUp] using hup 1 (right_mem_Icc.2 zero_le_one)
  · simpa [pushDown] using hdown 1 (right_mem_Icc.2 zero_le_one)

/-- The crossings of the critical value under the flow down from the level above it. -/
def saddleCrossings (T' : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)) (c : ℝ) (θ : ℤ → ℝ) (l : ℤ) : ℝ :=
  (T' (0, 1, (c, θ l))).2

/-- The crossings of the level below under the flows down to it. -/
def lowCrossings (T T' : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)) (c : ℝ) (θ : ℤ → ℝ) (l : ℤ) : ℝ :=
  (T (1, 0, (c, saddleCrossings T' c θ l))).2

/-- The crossings of a family have the periods of the strip. -/
theorem IsSpanningFamily.crossing_period {t : ℝ} (F : IsSpanningFamily g t n τ θ θ' w) (l j : ℤ) :
    θ (l + j * n) = θ l + j ∧ θ' (l + j * n) = θ' l + j := by
  have h1 := congrArg Prod.snd (F.period_mul l j (-1))
  have h2 := congrArg Prod.snd (F.period_mul (l - τ) j 1)
  rw [F.left, F.left] at h1
  rw [F.right, F.right, show l - τ + j * n + τ = l + j * n by ring, sub_add_cancel] at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

namespace IsColumnFlow

variable (hC : IsColumnFlow g t₁ t₂ z₀ e d r T T')
include hC

/-- Crossings flowed to the critical value, and on to the bottom. -/
theorem crossings_down (hc : |c| = 1) (hθ : IsCrossings (fun s => g (c, s)) (g z₀ + r ^ 2) θ) :
    IsCrossings (fun s => g (c, s)) (g z₀) (saddleCrossings T' c θ) ∧
      IsCrossings (fun s => g (c, s)) t₁ (lowCrossings T T' c θ) ∧
      ∀ l, T' (1, 0, (c, saddleCrossings T' c θ l)) = (c, θ l) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb : ∀ a, boxBump z₀ e d (c, a) = 0 := fun a => hC.saddle.box.boxBump_edge hc
  have hv : IsCrossings (fun s => g (c, s)) (g z₀) (saddleCrossings T' c θ) :=
    (hC.down.isCrossings hc h0 h1 (hθ.congr_zero fun a => pushDown_zero ..)).of_zero fun a => by
      simp [pushDown, boxPush, hb]
  refine ⟨hv, ?_, fun l => ?_⟩
  · refine (hC.up.isCrossings hc h1 h0 (hv.congr_zero fun a => ?_)).of_zero fun a => pushUp_zero ..
    simp [pushUp, boxPush, hb]
  · rw [saddleCrossings, ← hC.down.eq_edge hc, hC.down.comp 0 h0 1 h1 _ _ hc.le, hC.down.refl]

/-- The crossings repeat with the periods. -/
theorem crossings_period {j : ℤ} (hθ : ∀ l, θ (l + j * n) = θ l + j) (l : ℤ) :
    saddleCrossings T' c θ (l + j * n) = saddleCrossings T' c θ l + j ∧
      lowCrossings T T' c θ (l + j * n) = lowCrossings T T' c θ l + j := by
  have h1 : saddleCrossings T' c θ (l + j * n) = saddleCrossings T' c θ l + j := by
    simp only [saddleCrossings, hθ]
    rw [show ((c, θ l + j) : ℝ × ℝ) = (c, θ l) + (0, (j : ℝ)) by simp, hC.down.add_int]
    rfl
  refine ⟨h1, ?_⟩
  simp only [lowCrossings, h1]
  rw [show ((c, saddleCrossings T' c θ l + j) : ℝ × ℝ) =
    (c, saddleCrossings T' c θ l) + (0, (j : ℝ)) by simp, hC.up.add_int]
  rfl

/-- Along the flows the height falls or rises at a crossing as at its images. -/
theorem pos_iff_crossings (hc : |c| = 1)
    (hθ : IsCrossings (fun s => g (c, s)) (g z₀ + r ^ 2) θ) (l : ℤ) :
    (0 < fderiv ℝ g (c, θ l) (0, 1) ↔ 0 < fderiv ℝ g (c, saddleCrossings T' c θ l) (0, 1)) ∧
      (0 < fderiv ℝ g (c, saddleCrossings T' c θ l) (0, 1) ↔
        0 < fderiv ℝ g (c, lowCrossings T T' c θ l) (0, 1)) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb : ∀ a, boxBump z₀ e d (c, a) = 0 := fun a => hC.saddle.box.boxBump_edge hc
  have hd : ∀ (F : ℝ × ℝ → ℝ) (k : ℝ), ContDiff ℝ ∞ F → (∀ a, F (c, a) = g (c, a) - k) →
      ∀ a, fderiv ℝ F (c, a) (0, 1) = fderiv ℝ g (c, a) (0, 1) := fun F k hF he a => by
    refine (hasDerivAt_edge hF c a).unique ?_
    simp only [he]
    exact (hasDerivAt_edge hC.smooth c a).sub_const k
  have hdown : ∀ s a, fderiv ℝ (fun z => pushDown g z₀ e d (r ^ 2) (s, z)) (c, a) (0, 1) =
      fderiv ℝ g (c, a) (0, 1) := fun s a =>
    hd _ (g z₀ + (1 - s) * r ^ 2) (hC.contDiff_pushDown.comp (contDiff_prodMk_right s))
      (fun a => by simp [pushDown, boxPush, hb]) a
  have hup : ∀ s a, fderiv ℝ (fun z => pushUp g z₀ e d t₁ (r ^ 2) (s, z)) (c, a) (0, 1) =
      fderiv ℝ g (c, a) (0, 1) := fun s a =>
    hd _ (t₁ + s * (g z₀ - t₁)) (hC.contDiff_pushUp.comp (contDiff_prodMk_right s))
      (fun a => by simp [pushUp, boxPush, hb]) a
  obtain ⟨hv, -, -⟩ := hC.crossings_down hc hθ
  constructor
  · have h := hC.down.pos_iff hC.contDiff_pushDown hC.regular_down hc h0 h1 (a := θ l)
      (by rw [pushDown_zero, sub_eq_zero]; exact (hθ.iff _).2 ⟨l, rfl⟩)
    rwa [hdown, hC.down.eq_edge hc, hdown] at h
  · have h := hC.up.pos_iff hC.contDiff_pushUp hC.regular_up hc h1 h0
      (a := saddleCrossings T' c θ l)
      (by rw [pushUp_one]; simp [boxPush, hb, (hv.iff _).2 ⟨l, rfl⟩])
    rwa [hup, hC.up.eq_edge hc, hup] at h

/-- A crossing of the critical value and its images bound segments of the edge in the band. -/
theorem edge_subset (hc : |c| = 1) (hθ : IsCrossings (fun s => g (c, s)) (g z₀ + r ^ 2) θ) (l : ℤ) :
    ({c} ×ˢ uIcc (lowCrossings T T' c θ l) (θ l) : Set (ℝ × ℝ)) ⊆
      bandDomain g t₁ (g z₀ + r ^ 2) := by
  obtain ⟨hv, -, hback⟩ := hC.crossings_down hc hθ
  obtain ⟨U, -, -, hUX, -, hUI⟩ := hC.exists_edge_hull hc (α := saddleCrossings T' c θ l)
    ((hv.iff _).2 ⟨l, rfl⟩)
  rw [hback] at hUI
  exact fun z hz => hUX ⟨hz.1, hUI hz.2⟩

/-- The ends of the arcs pushed down are the crossings of the family, two by two. -/
theorem exists_index (hF : IsSpanningFamily g (g z₀ + r ^ 2) n τ θ θ' w)
    (hθ : IsCrossings (fun s => g (-1, s)) (g z₀ + r ^ 2) θ)
    (hθ' : IsCrossings (fun s => g (1, s)) (g z₀ + r ^ 2) θ') {u : ℝ → ℝ × ℝ} {α α' : ℝ}
    (hu : IsBandArc (boxPush g z₀ e d (-(r ^ 2)) (g z₀)) 0 u) (hua : u (-1) = (-1, α))
    (hub : u 1 = (1, α')) :
    ∃ l, α = saddleCrossings T' (-1) θ l ∧ α' = saddleCrossings T' 1 θ' (l + τ) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, T' (1, 0, u y) ∈ w l '' Icc (-1) 1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hl : |(-1 : ℝ)| = 1 := by simp
  have hr : |(1 : ℝ)| = 1 := by simp
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  obtain ⟨hv, -, hback⟩ := hC.crossings_down hl hθ
  obtain ⟨hv', -, hback'⟩ := hC.crossings_down hr hθ'
  obtain ⟨l, hl'⟩ := (hv.iff α).1 (by
    have := hu.level (-1) hm1
    rwa [hua, boxPush, hC.saddle.box.boxBump_edge hl, mul_zero, add_zero, sub_eq_zero] at this)
  have hmem := hC.down.mem_image h1 h0 (hC.regular_down 0 h0)
    (hu.congr fun y hy => (pushDown_one ..).trans (hu.level y hy))
    ((hF.arc l).congr fun y hy => by rw [pushDown_zero, (hF.arc l).level y hy, sub_self])
    ⟨-1, hm1, by rw [hua, ← hl', hback, hF.left]⟩
  refine ⟨l, hl'.symm, ?_, hmem⟩
  have h := (hF.arc l).eq_or_eq_of_edge (hmem 1 hp1)
    (by rw [hub, hC.down.edge _ _ _ hr]; exact hr)
  rw [hub, hC.down.eq_edge hr, hF.left, hF.right, Prod.mk.injEq, Prod.mk.injEq] at h
  rcases h with h | h
  · norm_num at h
  · rw [saddleCrossings, ← h.2, ← hC.down.eq_edge hr, hC.down.comp 1 h1 0 h0 _ _ hr.le,
      hC.down.refl]

/-- **The column of a split between two neighbouring crossings.** -/
theorem isSaddleColumn (hF : IsSpanningFamily g (g z₀ + r ^ 2) n τ θ θ' w)
    (hθ : IsCrossings (fun s => g (-1, s)) (g z₀ + r ^ 2) θ)
    (hθ' : IsCrossings (fun s => g (1, s)) (g z₀ + r ^ 2) θ') {k m : ℤ} {α β α' β' i j : ℝ}
    {W W' u u' : ℝ → ℝ × ℝ}
    (h : IsSplit g z₀ e d (r ^ 2) (-1) α β α' β' i j m W W' u u')
    (hα : α = saddleCrossings T' (-1) θ k) (hβ : β = saddleCrossings T' (-1) θ (k + 1))
    (hfall : ¬ 0 < fderiv ℝ g (-1, saddleCrossings T' (-1) θ k) (0, 1)) :
    IsSaddleColumn g e t₁ (g z₀ + r ^ 2) r n τ k m i θ θ' (lowCrossings T T' (-1) θ)
      (lowCrossings T T' 1 θ') w := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hl : |(-1 : ℝ)| = 1 := by simp
  have hr : |(1 : ℝ)| = 1 := by simp
  obtain ⟨hv, hlow, hback⟩ := hC.crossings_down hl hθ
  obtain ⟨hv', hlow', hback'⟩ := hC.crossings_down hr hθ'
  obtain ⟨l, hla, hlb, hum⟩ := hC.exists_index hF hθ hθ' h.down h.down_ends.1
    (by simpa using h.down_ends.2)
  obtain rfl : l = k := hv.mono.injective (hla.symm.trans hα)
  obtain ⟨l', hla', hlb', hum'⟩ := hC.exists_index hF hθ hθ' h.down' h.down_ends'.1
    (by simpa using h.down_ends'.2)
  obtain rfl : l' = l + 1 := hv.mono.injective (hla'.symm.trans hβ)
  -- the caps at the bottom
  have hcap : ∀ V : ℝ → ℝ × ℝ, IsBandArc (boxPush g z₀ e d (r ^ 2) (g z₀)) 0 V →
      ∃ L, IsBandArc g t₁ L ∧ L (-1) = T (1, 0, V (-1)) ∧ L 1 = T (1, 0, V 1) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, T (1, 0, V y) ∈ L '' Icc (-1) 1 := fun V hV => by
    obtain ⟨L, hL, ha, hb, hm⟩ := hC.up.exists_arc h1 h0 (hC.regular_up 0 h0)
      (hV.congr fun y hy => (pushUp_one ..).trans (hV.level y hy))
    exact ⟨L, hL.congr fun y hy => by
      have := hL.level y hy
      rwa [pushUp_zero, sub_eq_zero] at this, ha, hb, hm⟩
  have hbelow : ∀ (c : ℝ) (ϑ : ℤ → ℝ), IsCrossings (fun s => g (c, s)) t₁ ϑ → ∀ K,
      |c| = 1 → ¬ 0 < fderiv ℝ g (c, ϑ K) (0, 1) →
      ∀ s ∈ Ioo (ϑ K) (ϑ (K + 1)), g (c, s) < t₁ := fun c ϑ hϑ K hc hneg s hs => by
    refine hϑ.lt_of_deriv_neg (hC.smooth.continuous.comp (by fun_prop))
      (hasDerivAt_edge hC.smooth c (ϑ K)) (lt_of_le_of_ne (not_lt.1 hneg) fun h0' => ?_) hs
    have hreg : IsRegularLevel g t₁ := IsRegularLevel.of_sub_const (by
      simpa only [pushUp_zero] using hC.regular_up 0 h0)
    exact hreg.edge (c, ϑ K) hc ((hϑ.iff _).2 ⟨K, rfl⟩) h0'
  -- the signs
  have hfall₁ : ¬ 0 < fderiv ℝ g (-1, lowCrossings T T' (-1) θ l) (0, 1) := by
    rwa [← (hC.pos_iff_crossings hl hθ l).2]
  have hfall₂ : ¬ 0 < fderiv ℝ g (1, lowCrossings T T' 1 θ' (l + τ)) (0, 1) := by
    rw [← (hC.pos_iff_crossings hr hθ' _).2, ← (hC.pos_iff_crossings hr hθ' _).1]
    have hreg : IsRegularLevel g (g z₀ + r ^ 2) := IsRegularLevel.of_sub_const (by
      simpa only [pushDown_zero] using hC.regular_down 0 h0)
    have := sign_ends hreg (hF.arc l) (by rw [hF.left]) (by rw [hF.right])
    rw [hF.left, hF.right] at this
    rwa [← this, (hC.pos_iff_crossings hl hθ l).1]
  have hroute := fun {L} hL hLm => hC.isCapRoute h (L := L) hL (hF.arc l) (hF.arc (l + 1))
    hLm hum hum'
  have himage : ∀ v : ℝ → ℝ × ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, -y ∈ Icc (-1 : ℝ) 1 :=
    fun _ y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨L, hL, hLa, hLb, hLm⟩ := hcap W h.up
  obtain ⟨L', hL', hL'a, hL'b, hL'm⟩ := hcap W' h.up'
  rw [h.up_ends.1, hC.up.eq_edge hl, hα] at hLa
  rw [h.up_ends.2, hC.up.eq_edge hl, hβ] at hLb
  rw [h.up_ends'.1, neg_neg, hC.up.eq_edge hr, hlb] at hL'a
  rw [h.up_ends'.2, neg_neg, hC.up.eq_edge hr, hlb'] at hL'b
  obtain ⟨hq, hq', hcapL⟩ := hroute hL hLm
  obtain ⟨-, -, hcapR⟩ := hC.isCapRoute h.swap (L := L') hL' (hF.arc l) (hF.arc (l + 1)) hL'm
    (fun y hy => hum _ (himage u y hy)) fun y hy => hum' _ (himage u y hy)
  simp only [hα, hβ, hback] at hcapL
  simp only [neg_neg, hlb, hlb', hback'] at hcapR
  refine ⟨h.fst, (hC.isSimplyConnected_disc m).2.2.trans (hC.isSimplyConnected_disc m).2.1, hq, hq',
    hlow, hlow', fun x => ?_, fun x => ?_, hC.edge_subset hl hθ, hC.edge_subset hr hθ',
    ⟨L, ⟨hL, hLa, hLb, hlow.mono (lt_add_one l), hbelow _ _ hlow l hl hfall₁⟩, hcapL⟩,
    ⟨L', ⟨hL', hL'a, hL'b, hlow'.mono (by linarith), ?_⟩, hcapR⟩, fun x hx hx' => ?_⟩
  · simpa using (hC.crossings_period (c := -1) (j := 1) (n := n)
      (fun y => (hF.crossing_period y 1).1) x).2
  · simpa using (hC.crossings_period (c := 1) (j := 1) (n := n)
      (fun y => (hF.crossing_period y 1).2) x).2
  · rw [add_right_comm]
    exact hbelow _ _ hlow' _ hr hfall₂
  -- the other arcs avoid the box
  obtain ⟨V, hV, hVa, hVb, -⟩ := hC.down.exists_arc h0 h1 (hC.regular_down 1 h1)
    ((hF.arc x).congr fun y hy => by rw [pushDown_zero, (hF.arc x).level y hy, sub_self])
  have hV' : IsBandArc (boxPush g z₀ e d (-(r ^ 2)) (g z₀)) 0 V :=
    hV.congr fun y hy => by rw [← pushDown_one]; exact hV.level y hy
  rw [hF.left, hC.down.eq_edge hl] at hVa
  rw [hF.right, hC.down.eq_edge hr] at hVb
  have hnt : ¬ Touches z₀ e d V := h.not_touches hC.saddle hV' fun N p hp he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, h.down_ends, h.down_ends', neg_neg] at hp
    rw [hVa] at he
    have hs : ∀ K, ((-1 : ℝ), (T' (0, 1, (-1, θ x))).2) + (0, (N : ℝ)) =
        ((-1 : ℝ), saddleCrossings T' (-1) θ K) → (n : ℤ) ∣ x - K := fun K hK => by
      have hK' := congrArg Prod.snd hK
      simp only [Prod.snd_add] at hK'
      rw [← saddleCrossings,
        ← (hC.crossings_period (c := -1) (fun y => (hF.crossing_period y N).1) x).1] at hK'
      exact ⟨-N, by rw [← hv.mono.injective hK']; ring⟩
    rcases hp with rfl | rfl | rfl | rfl
    · exact hx (hs l (he.trans (by rw [hα])))
    · have := congrArg Prod.fst he; norm_num at this
    · exact hx' (hs (l + 1) (he.trans (by rw [hβ])))
    · have := congrArg Prod.fst he; norm_num at this
  obtain ⟨L₁, hL₁, hL₁a, hL₁b, hL₁m⟩ := hcap V
    (hC.saddle.box.isBandArc_of_not_touches hV' hnt (r ^ 2))
  refine ⟨L₁, hL₁, ?_, ?_, ?_⟩
  · rw [hL₁a, hVa, hC.up.eq_edge hl]
    rfl
  · rw [hL₁b, hVb, hC.up.eq_edge hr]
    rfl
  have := hC.isArcRoute hV' hnt hVa hVb hL₁ (hF.arc x) hL₁m
    (hC.down.mem_image h1 h0 (hC.regular_down 0 h0) hV
      ((hF.arc x).congr fun y hy => by rw [pushDown_zero, (hF.arc x).level y hy, sub_self])
      ⟨-1, hm1, by rw [hVa, ← saddleCrossings, hback, hF.left]⟩)
  rw [← saddleCrossings, ← saddleCrossings, hback, hback'] at this
  exact this

end IsColumnFlow

/-- **The column at a saddle where a returning arc is resolved.** In a band with one saddle, with a
low arc at the bottom and spanning arcs alone at the top, every spanning family just above the
saddle has two neighbouring arcs which make the column. -/
theorem exists_saddleColumn (h : IsSimpleBand g t₁ t₂ p z₀)
    (hB : IsMorseBox g t₁ t₂ z₀ e 1 (-1) d)
    (hspan : ∀ v, IsBandArc g t₂ v → (v (-1)).1 ≠ (v 1).1) {wl : ℝ → ℝ × ℝ}
    (hL : IsSideArc g t₁ c a b wl) :
    ∃ η > 0, ∀ r ∈ Ioo (0 : ℝ) η, g z₀ + r ^ 2 < t₂ ∧ IsRegularLevel g (g z₀ + r ^ 2) ∧
      (∀ v, IsBandArc g (g z₀ + r ^ 2) v → (v (-1)).1 ≠ (v 1).1) ∧
      ∀ (n : ℕ) (τ : ℤ) (θ θ' : ℤ → ℝ) (w : ℤ → ℝ → ℝ × ℝ),
        IsSpanningFamily g (g z₀ + r ^ 2) n τ θ θ' w →
        IsCrossings (fun s => g (-1, s)) (g z₀ + r ^ 2) θ →
        IsCrossings (fun s => g (1, s)) (g z₀ + r ^ 2) θ' →
        ∃ (k m : ℤ) (σ : ℝ) (θ₁ θ₁' : ℤ → ℝ),
          IsSaddleColumn g e t₁ (g z₀ + r ^ 2) r n τ k m σ θ θ' θ₁ θ₁' w := by
  obtain ⟨η, hη, hall⟩ := exists_isColumnFlow h hB hspan
  refine ⟨η, hη, fun r hr => ?_⟩
  obtain ⟨hlt, hreg, hspanA, hspanV, T, T', hC⟩ := hall r hr
  refine ⟨hlt, hreg, hspanA, fun n τ θ θ' w hF hθ hθ' => ?_⟩
  obtain ⟨α, β, hR⟩ := h.exists_pushed hB hL (ε := r ^ 2) fun s hs => hC.regular_up s hs
  obtain ⟨W, hW, hWa, hWb⟩ := hR.arc
  have hαβ : α < β := hR.left_lt.trans (hL.lt.trans hR.lt_right)
  obtain ⟨α', β', i, j, m, W', u, u', hsplit⟩ := exists_isSplit hC.saddle hspanV hW hWa hWb
    fun N hN => by
      have h1 : (0 : ℝ) < N := by linarith
      have h2 : (N : ℝ) < 1 := by linarith [hR.short, h.period_le]
      norm_cast at h1 h2
      omega
  have hl : |(-1 : ℝ)| = 1 := by simp
  have hr' : |(1 : ℝ)| = 1 := by simp
  -- neighbouring crossings on the edge of the low arc
  have hkey : ∀ (ϑ : ℤ → ℝ), IsCrossings (fun s => g (c, s)) (g z₀) ϑ → ∀ K K' : ℤ,
      ϑ K = α → ϑ K' = β → K' = K + 1 ∧ ¬ 0 < fderiv ℝ g (c, ϑ K) (0, 1) :=
    fun ϑ hϑ K K' hK hK' => by
      refine ⟨hϑ.eq_succ (by rw [hK, hK']; exact hαβ) fun s hs => ?_, ?_⟩
      · rw [hK, hK'] at hs
        exact (hR.below s hs).ne
      · rw [hK, ← (hasDerivAt_edge h.low.smooth c α).deriv]
        exact not_lt.2 hR.deriv_left.le
  rcases hL.edge_eq with rfl | rfl
  · have hswap := hsplit.swap
    obtain ⟨k, hka, hkb, -⟩ := hC.exists_index hF hθ hθ' hswap.down
      (by simpa using hswap.down_ends.1) (by simpa using hswap.down_ends.2)
    obtain ⟨k', hka', hkb', -⟩ := hC.exists_index hF hθ hθ' hswap.down'
      (by simpa using hswap.down_ends'.1) (by simpa using hswap.down_ends'.2)
    obtain ⟨hk, hneg⟩ := hkey _ (hC.crossings_down hr' hθ').1 _ _ hkb.symm hkb'.symm
    obtain rfl : k' = k + 1 := by linarith
    refine ⟨k, m, i, _, _, hC.isSaddleColumn hF hθ hθ' (k := k) hswap hka hka' ?_⟩
    rw [← (hC.pos_iff_crossings hl hθ k).1]
    have := sign_ends hreg (hF.arc k) (by rw [hF.left]) (by rw [hF.right])
    rw [hF.left, hF.right] at this
    rwa [this, (hC.pos_iff_crossings hr' hθ' _).1]
  · obtain ⟨k, hka, -, -⟩ := hC.exists_index hF hθ hθ' hsplit.down hsplit.down_ends.1
      (by simpa using hsplit.down_ends.2)
    obtain ⟨k', hka', -, -⟩ := hC.exists_index hF hθ hθ' hsplit.down' hsplit.down_ends'.1
      (by simpa using hsplit.down_ends'.2)
    obtain ⟨rfl, hneg⟩ := hkey _ (hC.crossings_down hl hθ).1 _ _ hka.symm hka'.symm
    exact ⟨k, m, i, _, _, hC.isSaddleColumn hF hθ hθ' (k := k) hsplit hka hka' hneg⟩

end Manifold3.SeifertIsotopy

end
