/-
Moves of two strands, of a turnback and of a small arc in a slot at the boundary.
-/
import Canon.Other.Proofs.Lemmas.Skein.Splitting.EdgeExchange
import Canon.Other.Proofs.Lemmas.Skein.Splitting.LoneCap

/-!
# Moves in a slot at the boundary

The pictures of the boundary relations may be drawn in a slot in many ways: two strands of any
heights, a turnback of any U shape, a small arc of any U shape.  They are isotopic to the standard
ones, so the tangles with these pictures satisfy the boundary relations.

## Main results

* `Links5.exists_isBoundaryTriple_of_isFilled`: two strands and a turnback.
* `Links5.exists_isCapExtension_of_isFilled`: a small arc.
-/

open Set Filter
open Canon.Skein Canon.Skein.Splitting
open Canon.Skein.Bigon
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F} {O : Outlet o}
  {bl bt : ℝ} {α α' β : Canon.Skein.StatedTangle F}

/-- A single arc in a slot, with its ends on the far side, is a configuration. -/
theorem isSlotPart_uCurve {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {ξ η ζ : ℝ → ℝ}
    (h : IsUShape a 1 1 ξ η ζ) (hζ : ζ (-1) ≠ ζ 1) :
    IsSlotPart (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) where
  isStripTangle := isStripTangle_single (h.isArc ha (.inr rfl) hζ)
  edge i b hx := by
    exfalso
    cases b <;> norm_num [uCurve, endTime, h.ends] at hx

/-- **Two strands in a slot** are isotopic to two strands of standard heights. -/
theorem exists_edgeChords_of_isGraphPair (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (hne : bl ≠ bt) {g : Fin 2 → ℝ → ℝ}
    (hg : IsGraphPair bl bt ![fun _ => -(1 / 4), fun _ => 1 / 4] g) (hs : g 1 0 < g 0 0)
    (he : ∀ i, ∀ t, 7 / 8 ≤ t → g i t = ![bl, bt] i) {ν μ : Fin 2 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i) (g i)) ν μ α) :
    ∃ α', O.IsFilled (fun i : Fin 0 => i.elim0) (edgeChords bl bt) ν μ α' ∧ α.IsIsotopic α' := by
  have hc := isGraphPair_chords hl ht
    (show (9 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num)
    (show (7 / 16 : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) by norm_num) (by norm_num)
  refine Outlet.IsFilled.exists_isotopic (isMove_graph hne hg hc he fun i t h' => ?_)
    (fun p hp => ?_) h
  · fin_cases i <;> simp [pairChordHeight_of_ge h']
  have hm := hg.mix hc hp (fun t _ => .inl ⟨by norm_num, by norm_num⟩)
    (.inr ⟨hs, by norm_num [pairChordHeight, isProfile_lateRamp.zero]⟩)
  convert IsSlotPart.of_isPairPart (hm.isPairPart hne) using 1
  funext i
  simp only [StripCurve.mix, edgeChords, graphCurve, StripCurve.mk.injEq]
  exact ⟨funext fun t => by simp only [id_eq]; ring, trivial, trivial⟩

/-- **Two turnbacks in a slot** which agree near the far side are isotopic. -/
theorem exists_isotopic_of_isUShape {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {ξ η ζ ξ' η' ζ' : ℝ → ℝ}
    (hU : IsUShape a 1 1 ξ η ζ) (hU' : IsUShape a 1 1 ξ' η' ζ') (hne : ζ (-1) ≠ ζ 1)
    (he : ∀ s ∈ Icc (-1 : ℝ) 1, 31 / 32 ≤ |s| → ξ s = ξ' s ∧ η s = η' s ∧ ζ s = ζ' s)
    {ν μ : Fin 1 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) ν μ β) :
    ∃ β', O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ' η' ζ') ν μ β' ∧
      β.IsIsotopic β' := by
  have e0 : ζ (-1) = ζ' (-1) := (he (-1) ⟨le_rfl, by norm_num⟩ (by norm_num)).2.2
  have e1 : ζ 1 = ζ' 1 := (he 1 ⟨by norm_num, le_rfl⟩ (by norm_num)).2.2
  refine Outlet.IsFilled.exists_isotopic ⟨isSlotPart_uCurve ha hU hne,
    isSlotPart_uCurve ha hU' (by rwa [← e0, ← e1]), fun i b => ?_, fun i b _ => ?_⟩
    (fun p hp => ?_) h
  · cases b <;> norm_num [uCurve, endTime, hU.ends, hU'.ends]
  · have hnear : ∀ᶠ t in 𝓝[Icc 0 1] endTime b, (31 / 32 : ℝ) ≤ |2 * t - 1| := by
      refine mem_nhdsWithin_of_mem_nhds ((continuous_abs.comp ((continuous_const.mul
        continuous_id).sub continuous_const)).continuousAt.preimage_mem_nhds (Ici_mem_nhds ?_))
      cases b <;> norm_num [endTime]
    filter_upwards [hnear, self_mem_nhdsWithin] with t h1 h2
    obtain ⟨e, e', e''⟩ := he _ (two_mul_sub_one_mem h2) h1
    simp only [StripCurve.coord, uCurve, e, e', e'']
  · convert isSlotPart_uCurve ha (hU.mix hU' hp) ?_ using 1
    · rfl
    · simp only [← e0, ← e1]
      exact fun e => hne (by linarith)

/-- **A turnback in a slot** is isotopic to the standard turnback. -/
theorem exists_farArc_of_isUShape (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (hne : bl ≠ bt) {ξ η ζ : ℝ → ℝ} (hU : IsUShape (1 / 192) 1 1 ξ η ζ)
    (he : ∀ s ∈ Icc (-1 : ℝ) 1, 31 / 32 ≤ |s| → ξ s = farX s ∧ η s = farY s ∧
      ζ s = slantHeight bl bt (farX s) (farY s)) {ν μ : Fin 1 → ℤˣ}
    (h : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) ν μ β) :
    ∃ β', O.IsFilled (fun i : Fin 0 => i.elim0) (farArc bl bt) ν μ β' ∧ β.IsIsotopic β' := by
  have hf := isTurn_far hl ht
  refine exists_isotopic_of_isUShape (by norm_num) hU hf.shape ?_ he h
  rw [(he (-1) ⟨le_rfl, by norm_num⟩ (by norm_num)).2.2,
    (he 1 ⟨by norm_num, le_rfl⟩ (by norm_num)).2.2, hf.finish.1, hf.finish.2]
  exact hne

/-- **Exchanges of states in a slot.**  Two strands with both orders of the states at the edge, and
a turnback in their place, are isotopic to a boundary triple. -/
theorem exists_isBoundaryTriple_of_isFilled (hl : bl ∈ Ioo (0 : ℝ) 1) (ht : bt ∈ Ioo (0 : ℝ) 1)
    (hne : bl ≠ bt) {g : Fin 2 → ℝ → ℝ}
    (hg : IsGraphPair bl bt ![fun _ => -(1 / 4), fun _ => 1 / 4] g) (hs : g 1 0 < g 0 0)
    (he : ∀ i, ∀ t, 7 / 8 ≤ t → g i t = ![bl, bt] i) {ξ η ζ : ℝ → ℝ}
    (hU : IsUShape (1 / 192) 1 1 ξ η ζ)
    (he' : ∀ s ∈ Icc (-1 : ℝ) 1, 31 / 32 ≤ |s| → ξ s = farX s ∧ η s = farY s ∧
      ζ s = slantHeight bl bt (farX s) (farY s)) {μ μ' : ℤˣ} {ν₀ μ₀ : Fin 1 → ℤˣ}
    (hα : O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i) (g i)) ![-1, 1] ![μ, μ'] α)
    (hα' : O.IsFilled (fun i : Fin 0 => i.elim0)
      (fun i => graphCurve (![fun _ => -(1 / 4), fun _ => 1 / 4] i) (g i)) ![1, -1] ![μ, μ'] α')
    (hβ : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) ν₀ μ₀ β) :
    ∃ α₁ α₁' β₁ : Canon.Skein.StatedTangle F, Canon.Skein.IsBoundaryTriple o α₁ α₁' β₁ ∧
      α.IsIsotopic α₁ ∧ α'.IsIsotopic α₁' ∧ β.IsIsotopic β₁ := by
  obtain ⟨α₁, h1, i1⟩ := exists_edgeChords_of_isGraphPair hl ht hne hg hs he hα
  obtain ⟨α₁', h2, i2⟩ := exists_edgeChords_of_isGraphPair hl ht hne hg hs he hα'
  obtain ⟨β₁, h3, i3⟩ := exists_farArc_of_isUShape hl ht hne hU he' hβ
  exact ⟨α₁, α₁', β₁, Outlet.IsFilled.isBoundaryTriple_chords hl ht μ μ' h1 h2 h3, i1, i2, i3⟩

/-- **Small arcs in a slot.**  An arc in a slot with both ends at the edge, the higher one later
there, is isotopic to a small arc. -/
theorem exists_isCapExtension_of_isFilled {ξ η ζ : ℝ → ℝ} (hc : IsCap ξ η ζ) {ε ε' : ℤˣ}
    (hβ : O.IsFilled (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) β)
    (hα : O.IsFilled (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) (fun _ => ε)
      (fun _ => ε') α) :
    ∃ α₁ : Canon.Skein.StatedTangle F, Canon.Skein.IsCapExtension o ε ε' β α₁ ∧
      α.IsIsotopic α₁ := by
  have key : ∀ {ξ η ζ : ℝ → ℝ}, IsCap ξ η ζ →
      IsSlotPart (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => uCurve ξ η ζ) := fun h =>
    ⟨isStripTangle_single h.isArc, fun i b _ =>
      (h.near _ (two_mul_sub_one_mem (Canon.Skein.endTime_mem b))).2⟩
  obtain ⟨α₁, h1, i1⟩ := Outlet.IsFilled.exists_isotopic (loop' := fun i : Fin 0 => i.elim0)
    (arc' := fun _ : Fin 1 => loneCap) ⟨key hc, key isCap_round, fun i b => by
      cases b <;> norm_num [loneCap, uCurve, endTime, hc.shape.ends, isCap_round.shape.ends],
      fun i b hx => by
        exfalso
        cases b <;> norm_num [uCurve, endTime, hc.shape.ends] at hx⟩
    (fun p hp => by
      convert key (hc.mix isCap_round hp) using 1
      rfl) hα
  exact ⟨α₁, Outlet.IsFilled.isCapExtension_loneCap ε ε' hβ h1, i1⟩

end Links5
