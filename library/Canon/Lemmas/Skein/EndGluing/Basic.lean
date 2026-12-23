/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Relative
import Canon.Lemmas.Skein.EndGluing.Itinerary
import Canon.Lemmas.Skein.EndGluing.Patching
import Canon.Lemmas.Analysis.Seeley.Rectangle

/-!
# Rectangles joined at their ends

Finitely many smooth rectangles `r p : [0, 1] × [-1, 1] → V`, depending on a parameter `u`, some
of whose ends are mated in pairs: near two mated ends the two rectangles are the two halves of one
smooth strip, which does not depend on `u`.  This file sets up the data and continues every
rectangle, in either direction, to a smooth strip which runs on into the next rectangle.

## Main definitions and results

* `Skein.EndGluing.rect`: the rectangle `[0, 1] × [-1, 1]`.
* `Skein.EndGluing.endChart r h`: the rectangle `r h.1` read from its end `h`.
* `Skein.EndGluing.IsJoined r mate ρ`: the rectangles `r u p` are joined at the mated ends.
* `Skein.EndGluing.IsJoined.exists_strips`: the strips.
-/

open Set Function

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace EndGluing

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {P : Type*}

/-- The rectangle `[0, 1] × [-1, 1]`. -/
abbrev rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- The rectangle `r p` read from one of its ends, inwards: from the first end `(p, false)` as it
is, from the second end `(p, true)` backwards and turned over.  This is also the rectangle run
through in the direction which begins at this end. -/
def endChart (r : P → ℝ × ℝ → V) (h : P × Bool) (q : ℝ × ℝ) : V :=
  if h.2 then r h.1 (1 - q.1, -q.2) else r h.1 q

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
/-- A rectangle read from its other end. -/
theorem endChart_flip (r : P → ℝ × ℝ → V) (h : P × Bool) (x t : ℝ) :
    endChart r (flip h) (x, t) = endChart r h (1 - x, -t) := by
  obtain ⟨p, e⟩ := h
  cases e <;> simp [endChart, flip]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
/-- A rectangle read from its other end. -/
theorem endChart_flip' (r : P → ℝ × ℝ → V) (h : P × Bool) (x t : ℝ) :
    endChart r h (x, t) = endChart r (flip h) (1 - x, -t) := by
  rw [endChart_flip, sub_sub_cancel, neg_neg]

/-- The point `(1 - x, -t)` of the rectangle. -/
theorem flip_mem_rect {q : ℝ × ℝ} (hq : q ∈ rect) : ((1 - q.1, -q.2) : ℝ × ℝ) ∈ rect :=
  ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩⟩

/-- The rectangles `r u p`, which depend on a parameter `u`, are *joined* at the ends mated by
`mate`: the mating is symmetric and without fixed points; the rectangles are smooth in the
parameter jointly with their variables and immersed; near two mated ends, to the depth `ρ`, the
two rectangles are the two halves of one smooth strip which does not depend on the parameter; and
two rectangles meet only along mated ends. -/
structure IsJoined (r : ℝ → P → ℝ × ℝ → V) (mate : P × Bool → Option (P × Bool)) (ρ : ℝ) :
    Prop where
  /-- The depth is positive. -/
  pos : 0 < ρ
  /-- The depth is at most the length of a rectangle. -/
  le : ρ ≤ 1
  /-- The mate of the mate of an end is this end. -/
  symm : ∀ h h', mate h = some h' → mate h' = some h
  /-- No end is its own mate. -/
  irrefl : ∀ h, mate h ≠ some h
  /-- Smooth in the parameter jointly with the variables. -/
  contDiffOn : ∀ p, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => r q.1 p q.2) (univ ×ˢ rect)
  /-- Immersed. -/
  immersion : ∀ u p, ∀ x ∈ rect, Injective (fderivWithin ℝ (r u p) rect x)
  /-- Near two mated ends the rectangles are the two halves of one smooth strip. -/
  germ : ∀ h h', mate h = some h' → ∃ g : ℝ × ℝ → V, ContDiff ℝ ∞ g ∧
    ∀ u, ∀ x ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
      endChart (r u) h (x, t) = g (x, t) ∧ endChart (r u) h' (x, t) = g (-x, -t)
  /-- Two rectangles meet only along mated ends. -/
  injective : ∀ u p p', ∀ x ∈ rect, ∀ x' ∈ rect, r u p x = r u p' x' →
    (p = p' ∧ x = x') ∨ ∃ e e', mate (p, e) = some (p', e') ∧
      x.1 = (if e then 1 else 0) ∧ x'.1 = (if e' then 1 else 0)

namespace IsJoined

variable {r : ℝ → P → ℝ × ℝ → V} {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}

omit [CompleteSpace V] in
/-- A rectangle read from an end is smooth in the parameter jointly with the variables. -/
theorem contDiffOn_endChart (h : IsJoined r mate ρ) (δ : P × Bool) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => endChart (r q.1) δ q.2) (univ ×ˢ rect) := by
  obtain ⟨p, e⟩ := δ
  cases e
  · simpa [endChart] using h.contDiffOn p
  · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => ((q.1, 1 - q.2.1, -q.2.2) : ℝ × ℝ × ℝ))
        (univ ×ˢ rect) := by
      apply ContDiff.contDiffOn
      fun_prop
    have h2 := (h.contDiffOn p).comp h1 fun q hq => ⟨mem_univ _, flip_mem_rect hq.2⟩
    simp only [endChart, ↓reduceIte]
    exact h2

omit [CompleteSpace V] in
/-- A rectangle read from an end is smooth, at every value of the parameter. -/
theorem contDiffOn_endChart_apply (h : IsJoined r mate ρ) (u : ℝ) (δ : P × Bool) :
    ContDiffOn ℝ ∞ (endChart (r u) δ) rect := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((u, q) : ℝ × ℝ × ℝ)) rect := by
    apply ContDiff.contDiffOn
    fun_prop
  exact (h.contDiffOn_endChart δ).comp h1 fun q hq => ⟨mem_univ _, hq⟩

omit [CompleteSpace V] in
/-- A rectangle read from an end is immersed. -/
theorem injective_fderivWithin_endChart (h : IsJoined r mate ρ) (u : ℝ) (δ : P × Bool)
    {q : ℝ × ℝ} (hq : q ∈ rect) : Injective (fderivWithin ℝ (endChart (r u) δ) rect q) := by
  have hS : UniqueDiffOn ℝ rect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  obtain ⟨p, e⟩ := δ
  have hr : ContDiffOn ℝ ∞ (r u p) rect :=
    (h.contDiffOn_endChart_apply u (p, false)).congr fun q' _ => by simp [endChart]
  cases e
  · have : endChart (r u) (p, false) = r u p := by
      funext q'
      simp [endChart]
    rw [this]
    exact h.immersion u p q hq
  · have : endChart (r u) (p, true) = fun q' : ℝ × ℝ => r u p (1 - q'.1, -q'.2) := by
      funext q'
      simp [endChart]
    rw [this]
    have hφ : HasFDerivAt (fun q : ℝ × ℝ => ((1 - q.1, -q.2) : ℝ × ℝ))
        (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) - q)
          (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := (hasFDerivAt_id q).const_sub _
      have h2 : (fun q : ℝ × ℝ => ((1 - q.1, -q.2) : ℝ × ℝ)) =
          fun q : ℝ × ℝ => (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) - q := by
        funext q'
        ext <;> simp
      rw [h2]
      exact h1
    have hD : HasFDerivWithinAt (r u p) (fderivWithin ℝ (r u p) rect (1 - q.1, -q.2))
        rect (1 - q.1, -q.2) :=
      ((hr.differentiableOn (by simp)) _ (flip_mem_rect hq)).hasFDerivWithinAt
    have hc : HasFDerivWithinAt (fun q : ℝ × ℝ => r u p (1 - q.1, -q.2))
        ((fderivWithin ℝ (r u p) rect (1 - q.1, -q.2)).comp
          (-(ContinuousLinearMap.id ℝ (ℝ × ℝ)))) rect q :=
      hD.comp q hφ.hasFDerivWithinAt fun q' hq' => flip_mem_rect hq'
    rw [hc.fderivWithin (hS q hq)]
    intro a b hab
    have h3 := h.immersion u p _ (flip_mem_rect hq) hab
    simpa using h3

/-- **The strips.**  Every rectangle, read from either end, is continued to a smooth map `S δ`
of the parameter and the plane, in such a way that beyond an end with a mate the strip runs on
into the rectangle of the mate: if the end at which `δ` stops is mated with `δ'`, the strip of
`δ'` is the strip of `δ` shifted by the length `1`, near the common end on the closed strip. -/
theorem exists_strips (h : IsJoined r mate ρ) :
    ∃ S : P × Bool → ℝ × ℝ × ℝ → V, (∀ δ, ContDiff ℝ ∞ (S δ)) ∧
      (∀ δ u, ∀ q ∈ rect, S δ (u, q) = endChart (r u) δ q) ∧
      (∀ δ u, ∀ q ∈ rect, Injective (fderiv ℝ (fun q' : ℝ × ℝ => S δ (u, q')) q)) ∧
      ∀ δ δ', mate (flip δ) = some δ' → ∀ u x t, |x| < ρ → |t| ≤ 1 →
        S δ' (u, x, t) = S δ (u, 1 + x, t) := by
  classical
  have hud : UniqueDiffOn ℝ rect :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  -- smooth continuations of the rectangles, without regard to the mates
  have hZ : ∀ δ : P × Bool, ∃ Z : ℝ × ℝ × ℝ → V, ContDiff ℝ ∞ Z ∧
      ∀ u, ∀ q ∈ rect, Z (u, q) = endChart (r u) δ q := fun δ =>
    SeeleyExtension.exists_contDiff_extension_rect _ (h.contDiffOn_endChart δ)
  choose Z hZs hZe using hZ
  -- the map to be continued: beyond an end with a mate it is the rectangle of the mate
  set F : P × Bool → ℝ × ℝ × ℝ → V := fun δ q =>
    if q.2.1 < 0 then (match mate δ with
      | some η => Z η (q.1, -q.2.1, -q.2.2)
      | none => Z δ q)
    else if 1 < q.2.1 then (match mate (flip δ) with
      | some δ' => Z δ' (q.1, q.2.1 - 1, q.2.2)
      | none => Z δ q)
    else Z δ q with hF
  have hFmid : ∀ δ u x t, 0 ≤ x → x ≤ 1 → F δ (u, x, t) = Z δ (u, x, t) := by
    intro δ u x t h0 h1
    simp only [hF, not_lt.2 h0, not_lt.2 h1, if_false]
  have hFneg : ∀ δ η u x t, mate δ = some η → x < 0 → F δ (u, x, t) = Z η (u, -x, -t) := by
    intro δ η u x t hm hx
    simp only [hF, hx, if_true, hm]
  have hFneg' : ∀ δ u x t, mate δ = none → x < 0 → F δ (u, x, t) = Z δ (u, x, t) := by
    intro δ u x t hm hx
    simp only [hF, hx, if_true, hm]
  have hFpos : ∀ δ δ' u x t, mate (flip δ) = some δ' → 1 < x →
      F δ (u, x, t) = Z δ' (u, x - 1, t) := by
    intro δ δ' u x t hm hx
    have hx0 : ¬ x < 0 := by linarith
    simp only [hF, hx0, hx, if_true, if_false, hm]
  have hFpos' : ∀ δ u x t, mate (flip δ) = none → 1 < x → F δ (u, x, t) = Z δ (u, x, t) := by
    intro δ u x t hm hx
    have hx0 : ¬ x < 0 := by linarith
    simp only [hF, hx0, hx, if_true, if_false, hm]
  -- smooth maps of the variables in the order used for patching
  have hsw : ∀ {G : ℝ × ℝ × ℝ → V}, ContDiff ℝ ∞ G →
      ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => G (q.2.1, q.1, q.2.2) := fun hG =>
    hG.comp (by fun_prop)
  -- the patching
  have hS : ∀ δ : P × Bool, ∃ β : ℝ × ℝ × ℝ → V, ContDiff ℝ ∞ β ∧
      ∀ x, ∀ τ ∈ {τ : ℝ × ℝ | |τ.2| ≤ 1}, β (x, τ) = F δ (τ.1, x, τ.2) := by
    intro δ
    refine exists_contDiff_eqOn {τ : ℝ × ℝ | |τ.2| ≤ 1} (fun q => F δ (q.2.1, q.1, q.2.2))
      fun x₀ => ?_
    rcases lt_trichotomy x₀ 0 with hx0 | hx0 | hx0
    · -- before the first end
      cases hm : mate δ with
      | none =>
        exact ⟨Iio 0, Iio_mem_nhds hx0, _, hsw (hZs δ), fun x hx τ _ => hFneg' δ _ _ _ hm hx⟩
      | some η =>
        refine ⟨Iio 0, Iio_mem_nhds hx0, fun q => Z η (q.2.1, -q.1, -q.2.2),
          (hZs η).comp (by fun_prop), fun x hx τ _ => hFneg δ η _ _ _ hm hx⟩
    · -- at the first end
      subst hx0
      cases hm : mate δ with
      | none =>
        refine ⟨Iio 1, Iio_mem_nhds one_pos, _, hsw (hZs δ), fun x hx τ _ => ?_⟩
        rcases lt_or_ge x 0 with hx' | hx'
        · exact hFneg' δ _ _ _ hm hx'
        · exact hFmid δ _ _ _ hx' (le_of_lt hx)
      | some η =>
        obtain ⟨g, hg, hgr⟩ := h.germ δ η hm
        refine ⟨Ioo (-ρ) ρ, Ioo_mem_nhds (by linarith [h.pos]) h.pos,
          fun q => g (q.1, q.2.2), hg.comp (by fun_prop), fun x hx τ hτ => ?_⟩
        have hτ' : τ.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hτ
        have hτ'' : -τ.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
        rcases lt_or_ge x 0 with hx' | hx'
        · show F δ (τ.1, x, τ.2) = g (x, τ.2)
          rw [hFneg δ η _ _ _ hm hx',
            hZe η τ.1 (-x, -τ.2) ⟨⟨by linarith, by linarith [hx.1, h.le]⟩, hτ''⟩,
            (hgr τ.1 (-x) ⟨by linarith, by linarith [hx.1]⟩ (-τ.2) hτ'').2, neg_neg, neg_neg]
        · show F δ (τ.1, x, τ.2) = g (x, τ.2)
          rw [hFmid δ _ _ _ hx' (by linarith [hx.2, h.le]),
            hZe δ τ.1 (x, τ.2) ⟨⟨hx', by linarith [hx.2, h.le]⟩, hτ'⟩,
            (hgr τ.1 x ⟨hx', hx.2.le⟩ τ.2 hτ').1]
    · rcases lt_trichotomy x₀ 1 with hx1 | hx1 | hx1
      · -- inside
        exact ⟨Ioo 0 1, Ioo_mem_nhds hx0 hx1, _, hsw (hZs δ),
          fun x hx τ _ => hFmid δ _ _ _ hx.1.le hx.2.le⟩
      · -- at the second end
        subst hx1
        cases hm : mate (flip δ) with
        | none =>
          refine ⟨Ioi 0, Ioi_mem_nhds one_pos, _, hsw (hZs δ), fun x hx τ _ => ?_⟩
          rcases le_or_gt x 1 with hx' | hx'
          · exact hFmid δ _ _ _ (le_of_lt hx) hx'
          · exact hFpos' δ _ _ _ hm hx'
        | some δ' =>
          obtain ⟨g, hg, hgr⟩ := h.germ (flip δ) δ' hm
          refine ⟨Ioo (1 - ρ) (1 + ρ), Ioo_mem_nhds (by linarith [h.pos]) (by linarith [h.pos]),
            fun q => g (1 - q.1, -q.2.2), hg.comp (by fun_prop), fun x hx τ hτ => ?_⟩
          have hτ' : τ.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hτ
          have hτ'' : -τ.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
          rcases le_or_gt x 1 with hx' | hx'
          · show F δ (τ.1, x, τ.2) = g (1 - x, -τ.2)
            rw [hFmid δ _ _ _ (by linarith [hx.1, h.le]) hx',
              hZe δ τ.1 (x, τ.2) ⟨⟨by linarith [hx.1, h.le], hx'⟩, hτ'⟩, endChart_flip',
              (hgr τ.1 (1 - x) ⟨by linarith, by linarith [hx.1]⟩ (-τ.2) hτ'').1]
          · show F δ (τ.1, x, τ.2) = g (1 - x, -τ.2)
            rw [hFpos δ δ' _ _ _ hm hx',
              hZe δ' τ.1 (x - 1, τ.2) ⟨⟨by linarith, by linarith [hx.2, h.le]⟩, hτ'⟩,
              (hgr τ.1 (x - 1) ⟨by linarith, by linarith [hx.2]⟩ τ.2 hτ').2, neg_sub]
      · -- beyond the second end
        cases hm : mate (flip δ) with
        | none =>
          exact ⟨Ioi 1, Ioi_mem_nhds hx1, _, hsw (hZs δ), fun x hx τ _ => hFpos' δ _ _ _ hm hx⟩
        | some δ' =>
          refine ⟨Ioi 1, Ioi_mem_nhds hx1, fun q => Z δ' (q.2.1, q.1 - 1, q.2.2),
            (hZs δ').comp (by fun_prop), fun x hx τ _ => hFpos δ δ' _ _ _ hm hx⟩
  choose β hβ hβF using hS
  have hSe : ∀ δ u, ∀ q ∈ rect, β δ (q.1, u, q.2) = endChart (r u) δ q := fun δ u q hq => by
    rw [hβF δ q.1 (u, q.2) (abs_le.2 hq.2), hFmid δ u q.1 q.2 hq.1.1 hq.1.2, hZe δ u q hq]
  refine ⟨fun δ q => β δ (q.2.1, q.1, q.2.2), fun δ => (hβ δ).comp (by fun_prop),
    hSe, fun δ u q hq => ?_, fun δ δ' hm u x t hx ht => ?_⟩
  · have hsm : ContDiff ℝ ∞ fun q' : ℝ × ℝ => β δ (q'.1, u, q'.2) := (hβ δ).comp (by fun_prop)
    show Injective (fderiv ℝ (fun q' : ℝ × ℝ => β δ (q'.1, u, q'.2)) q)
    rw [← ((hsm.differentiable (by simp)) q).fderivWithin (hud q hq),
      fderivWithin_congr (fun q' hq' => hSe δ u q' hq') (hSe δ u q hq)]
    exact h.injective_fderivWithin_endChart u δ hq
  · show β δ' (x, u, t) = β δ (1 + x, u, t)
    rw [hβF δ' x (u, t) ht, hβF δ (1 + x) (u, t) ht]
    show F δ' (u, x, t) = F δ (u, 1 + x, t)
    have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    have ht'' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    have hx' := abs_lt.1 hx
    rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
    · rw [hFneg δ' (flip δ) u x t (h.symm _ _ hm) hx0,
        hFmid δ u (1 + x) t (by linarith [h.le]) (by linarith),
        hZe (flip δ) u (-x, -t) ⟨⟨by linarith, by linarith [h.le]⟩, ht''⟩,
        hZe δ u (1 + x, t) ⟨⟨by linarith [h.le], by linarith⟩, ht'⟩, endChart_flip]
      congr 2
      · ring
      · ring
    · subst hx0
      obtain ⟨g, hg, hgr⟩ := h.germ (flip δ) δ' hm
      rw [hFmid δ' u 0 t le_rfl zero_le_one, add_zero, hFmid δ u 1 t zero_le_one le_rfl,
        hZe δ' u (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht'⟩, hZe δ u (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht'⟩,
        (hgr u 0 ⟨le_rfl, h.pos.le⟩ t ht').2, endChart_flip', sub_self,
        (hgr u 0 ⟨le_rfl, h.pos.le⟩ (-t) ht'').1, neg_zero]
    · rw [hFmid δ' u x t hx0.le (by linarith [h.le]), hFpos δ δ' u (1 + x) t hm (by linarith),
        add_sub_cancel_left]

end IsJoined

end EndGluing

end Skein
