/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.RibbonSurgery.Window
import Canon.Lemmas.Skein.Wall.CapPieces
import Canon.Lemmas.Skein.Wall.LengthwiseGlue
import Canon.Lemmas.Skein.Wall.StrandZone

/-!
# The pieces of the surgery at the cap form a system of pieces

Let `(c, a)` be a parametrisation with standard strands in the picture `(ψ, f)` of an exchange
of states (`Skein.KRel.IsStrandParam`).  The pieces of the surgery at the cap
(`Skein.KRel.capPieceMap`): the closed bands, the rectangles cut where the two strands pass
`x₀ = 19/8`, and the cap between its two points over `x₀ = 19/8`, form a system of pieces in the
sense of `Skein.RibbonSurgery.IsPieceSystem`, with the margin `1 / (8 (μu + μl))`: on the
margins beyond a cut the rectangle and the cap are both the straight strand over
`9/4 ≤ x₀ ≤ 5/2`.

## Main results

* `Skein.KRel.IsStrandParam.endChart_upper`, `Skein.KRel.IsStrandParam.endChart_lower`,
  `Skein.KRel.endChart_cap_false`, `Skein.KRel.endChart_cap_true`: near a cut, the rectangle and
  the cap read from the cut are the standard strand.
* `Skein.KRel.IsStrandParam.capPieceMap_inj`: two points of the pieces coincide only at mated
  ends.
* `Skein.KRel.IsStrandParam.isPieceSystem_capPieceMap`: the system of pieces.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

open RibbonSurgery

/-! ### The lengths cut off -/

section Trim

variable {n m : ℕ} {ju jl : Fin m} {eu el : Bool} {μu μl : ℝ}

/-- An end of a rectangle is the end of the upper strand, the end of the lower strand, or none
of the two; this decides the length which is cut off and the mate of the end. -/
theorem capTrim_cases (j : Fin m) (e : Bool) :
    ((j, e) = (ju, eu) ∧ capTrim ju jl eu el μu μl j e = 19 / 8 / μu ∧
        capPieceMate (n := n) ju jl eu el (some (Sum.inr j), e) = some (none, false)) ∨
      ((j, e) = (jl, el) ∧ capTrim ju jl eu el μu μl j e = 19 / 8 / μl ∧
        capPieceMate (n := n) ju jl eu el (some (Sum.inr j), e) = some (none, true)) ∨
      ((j, e) ≠ (ju, eu) ∧ (j, e) ≠ (jl, el) ∧ capTrim ju jl eu el μu μl j e = 0 ∧
        capPieceMate (n := n) ju jl eu el (some (Sum.inr j), e) = none) := by
  by_cases h1 : (j, e) = (ju, eu)
  · exact Or.inl ⟨h1, by rw [capTrim, if_pos h1], by rw [capPieceMate, if_pos h1]⟩
  by_cases h2 : (j, e) = (jl, el)
  · exact Or.inr (Or.inl ⟨h2, by rw [capTrim, if_neg h1, if_pos h2],
      by rw [capPieceMate, if_neg h1, if_pos h2]⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, by rw [capTrim, if_neg h1, if_neg h2],
      by rw [capPieceMate, if_neg h1, if_neg h2]⟩)

end Trim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ} {q : ℝ → ℝ}

namespace IsStrandParam

section Lengths

variable (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
include h

/-- The two lengths cut off a rectangle leave more than a twentieth of it. -/
theorem capTrim_add_lt (j : Fin m) :
    capTrim ju jl eu el μu μl j false + capTrim ju jl eu el μu μl j true < 19 / 20 := by
  obtain ⟨hne, hμu, hμl, hjj⟩ := h.ne_and_lt
  have hA : 19 / 8 / μu < 19 / 20 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hB : 19 / 8 / μl < 19 / 20 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hA0 : 0 < 19 / 8 / μu := by positivity
  have hB0 : 0 < 19 / 8 / μl := by positivity
  have hAB : ju = jl → 19 / 8 / μu + 19 / 8 / μl < 19 / 20 := by
    intro hj
    have h1 := (hjj hj).2
    have e1 : 19 / 8 / μu = 19 / 20 * (5 / 2 / μu) := by
      field_simp
      ring
    have e2 : 19 / 8 / μl = 19 / 20 * (5 / 2 / μl) := by
      field_simp
      ring
    rw [e1, e2]
    linarith
  rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
    (μl := μl) j false with ⟨h1, e1, -⟩ | ⟨h1, e1, -⟩ | ⟨-, -, e1, -⟩ <;>
  rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
    (μl := μl) j true with ⟨h2, e2, -⟩ | ⟨h2, e2, -⟩ | ⟨-, -, e2, -⟩ <;> rw [e1, e2]
  · exact absurd ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm) (by decide)
  · exact hAB ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1)
  · linarith
  · have := hAB ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1)
    linarith
  · exact absurd ((Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm) (by decide)
  · linarith
  · linarith
  · linarith
  · linarith

/-- The margin is positive and smaller than a fortieth. -/
theorem capMargin_pos_lt : 0 < 1 / (8 * (μu + μl)) ∧ 1 / (8 * (μu + μl)) < 1 / 40 := by
  obtain ⟨-, hμu, hμl, -⟩ := h.ne_and_lt
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The pieces are longer than the margin. -/
theorem capMargin_lt_capPieceLen (p : Option (Fin n ⊕ Fin m)) :
    1 / (8 * (μu + μl)) < capPieceLen ju jl eu el μu μl p := by
  obtain ⟨-, hμu, hμl, -⟩ := h.ne_and_lt
  have hρ := h.capMargin_pos_lt.2
  rcases p with _ | i | j
  · have h1 : 1 / (8 * (μu + μl)) < 1 / (2 * (μu + μl)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 0 < 1 / (8 * μu) := by positivity
    have h3 : 0 < 1 / (8 * μl) := by positivity
    change _ < 1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl)
    linarith
  · change _ < (1 : ℝ)
    linarith
  · have := h.capTrim_add_lt j
    change _ < 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true
    linarith

/-- A length which is cut off is at least the margin. -/
theorem capMargin_le_capTrim {j : Fin m} {e : Bool}
    (hm : capPieceMate (n := n) ju jl eu el (some (Sum.inr j), e) ≠ none) :
    1 / (8 * (μu + μl)) ≤ capTrim ju jl eu el μu μl j e := by
  obtain ⟨hne, hμu, hμl, -⟩ := h.ne_and_lt
  rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
    (μl := μl) j e with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨-, -, -, e1⟩
  · rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · exact absurd e1 hm

end Lengths

/-! ### The pieces read from the cuts -/

omit [TopologicalSpace S] in
/-- A rectangle read from one of its ends is the rectangle at the distance from this end of its
parameters. -/
theorem endChart_capPieceMap_inr (j : Fin m) (e : Bool) (x t : ℝ) :
    endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl)
      (some (Sum.inr j), e) (x, t) = a j (fromEnd e (capTrim ju jl eu el μu μl j e + x), t) := by
  cases e
  · rfl
  · change a j (capTrim ju jl eu el μu μl j false + (1 - capTrim ju jl eu el μu μl j false -
      capTrim ju jl eu el μu μl j true - x), t) =
      a j (1 - (capTrim ju jl eu el μu μl j true + x), t)
    congr 2
    ring

section Charts

variable (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
include h

/-- Near its cut the rectangle of the upper strand, read from the cut, is the upper strand. -/
theorem endChart_upper {x t : ℝ} (hx : |x| ≤ 1 / (8 * μu)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl)
      (some (Sum.inr ju), eu) (x, t) = upperStrand ψ f (19 / 8 + μu * x, t) := by
  have hμ := h.speed_upper_pos
  have h8 : 0 < 1 / (8 * μu) := by positivity
  have e19 : 19 / 8 / μu = 19 * (1 / (8 * μu)) := by
    field_simp
  have e52 : 5 / 2 / μu = 20 * (1 / (8 * μu)) := by
    field_simp
    norm_num
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  rw [endChart_capPieceMap_inr, show capTrim ju jl eu el μu μl ju eu = 19 / 8 / μu from if_pos rfl,
    h.upper (19 / 8 / μu + x) ⟨by rw [e19]; linarith, by rw [e19, e52]; linarith⟩ t ht]
  congr 2
  field_simp

/-- Near its cut the rectangle of the lower strand, read from the cut, is the lower strand. -/
theorem endChart_lower {x t : ℝ} (hx : |x| ≤ 1 / (8 * μl)) (ht : t ∈ Icc (-1 : ℝ) 1) :
    endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl)
      (some (Sum.inr jl), el) (x, t) = lowerStrand ψ f (19 / 8 + μl * x, t) := by
  have hμ := h.speed_lower_pos
  have hne := h.ne_and_lt.1
  have h8 : 0 < 1 / (8 * μl) := by positivity
  have e19 : 19 / 8 / μl = 19 * (1 / (8 * μl)) := by
    field_simp
  have e52 : 5 / 2 / μl = 20 * (1 / (8 * μl)) := by
    field_simp
    norm_num
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have htrim : capTrim ju jl eu el μu μl jl el = 19 / 8 / μl := by
    rw [capTrim, if_neg (Ne.symm hne), if_pos rfl]
  rw [endChart_capPieceMap_inr, htrim,
    h.lower (19 / 8 / μl + x) ⟨by rw [e19]; linarith, by rw [e19, e52]; linarith⟩ t ht]
  congr 2
  field_simp

end Charts

end IsStrandParam

omit [TopologicalSpace S] in
/-- Near its first end the cap, read from this end, is the upper strand. -/
theorem endChart_cap_false (hμu : 0 < μu) (hμl : 0 < μl)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w)) {x : ℝ} (hx : x ≤ 1 / (8 * μu))
    (t : ℝ) :
    endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl)
      (none, false) (x, t) = upperStrand ψ f (19 / 8 - μu * x, t) := by
  have hw : (μu + μl) * (x - 1 / (8 * μu)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  change capPiece ψ f q ((μu + μl) * (x - 1 / (8 * μu)), t) = _
  rw [capPiece_eq_upperStrand (κu := μu / (μu + μl)) (by positivity) hq0 hw]
  congr 2
  field_simp
  ring

omit [TopologicalSpace S] in
/-- Near its second end the cap, read from this end, is the lower strand. -/
theorem endChart_cap_true (hμu : 0 < μu) (hμl : 0 < μl)
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) {x : ℝ}
    (hx : x ≤ 1 / (8 * μl)) (t : ℝ) :
    endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl)
      (none, true) (x, t) = lowerStrand ψ f (19 / 8 - μl * x, t) := by
  have e : (μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - x - 1 / (8 * μu)) =
      1 / 2 + (μu + μl) * (1 / (8 * μl) - x) := by
    field_simp
    ring
  have hw : 1 / 2 ≤ (μu + μl) *
      (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - x - 1 / (8 * μu)) := by
    rw [e]
    have : 0 ≤ (μu + μl) * (1 / (8 * μl) - x) := mul_nonneg (by positivity) (by linarith)
    linarith
  change capPiece ψ f q ((μu + μl) *
    (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - x - 1 / (8 * μu)), t) = _
  rw [capPiece_eq_lowerStrand (κl := μl / (μu + μl)) (by positivity) hq1 hw, e]
  congr 2
  field_simp
  ring


/-! ### The mating -/

omit [TopologicalSpace S] in
/-- No end of a piece of the surgery at the cap is its own mate. -/
theorem capPieceMate_ne (e e' : Option (Fin n ⊕ Fin m) × Bool)
    (he : capPieceMate ju jl eu el e = some e') : e' ≠ e := by
  obtain ⟨_ | i | j, β⟩ := e
  · cases β
    · obtain rfl : e' = (some (Sum.inr ju), eu) := (Option.some.inj he).symm
      simp
    · obtain rfl : e' = (some (Sum.inr jl), el) := (Option.some.inj he).symm
      simp
  · obtain rfl : e' = (some (Sum.inl i), !β) := (Option.some.inj he).symm
    simp
  · rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := 0)
      (μl := 0) j β with ⟨-, -, hm⟩ | ⟨-, -, hm⟩ | ⟨-, -, -, hm⟩ <;> rw [hm] at he
    · obtain rfl : e' = (none, false) := (Option.some.inj he).symm
      simp
    · obtain rfl : e' = (none, true) := (Option.some.inj he).symm
      simp
    · exact absurd he (by simp)

omit [TopologicalSpace S] in
/-- The mating of the ends of the pieces of the surgery at the cap is symmetric. -/
theorem capPieceMate_symm (hne : (ju, eu) ≠ (jl, el)) (e e' : Option (Fin n ⊕ Fin m) × Bool)
    (he : capPieceMate ju jl eu el e = some e') : capPieceMate ju jl eu el e' = some e := by
  obtain ⟨_ | i | j, β⟩ := e
  · cases β
    · obtain rfl : e' = (some (Sum.inr ju), eu) := (Option.some.inj he).symm
      rw [capPieceMate, if_pos rfl]
    · obtain rfl : e' = (some (Sum.inr jl), el) := (Option.some.inj he).symm
      rw [capPieceMate, if_neg (Ne.symm hne), if_pos rfl]
  · obtain rfl : e' = (some (Sum.inl i), !β) := (Option.some.inj he).symm
    change some (some (Sum.inl i), !!β) = _
    rw [Bool.not_not]
  · rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := 0)
      (μl := 0) j β with ⟨h1, -, hm⟩ | ⟨h1, -, hm⟩ | ⟨-, -, -, hm⟩ <;> rw [hm] at he
    · obtain rfl : e' = (none, false) := (Option.some.inj he).symm
      change some (some (Sum.inr ju), eu) = _
      rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h1).2]
    · obtain rfl : e' = (none, true) := (Option.some.inj he).symm
      change some (some (Sum.inr jl), el) = _
      rw [← (Prod.mk.inj h1).1, ← (Prod.mk.inj h1).2]
    · exact absurd he (by simp)

namespace IsStrandParam

section Fields

variable (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
include h

/-! ### Smoothness -/

/-- The parameters of the piece of a band are parameters of the band. -/
theorem capPieceStart_add_mem (k : Fin n ⊕ Fin m) {x : ℝ}
    (hx : x ∈ Icc 0 (capPieceLen ju jl eu el μu μl (some k))) :
    capPieceStart ju jl eu el μu μl k + x ∈ coreDom (n := n) (m := m) k := by
  rcases k with i | j
  · exact mem_univ _
  · have h0 := capTrim_nonneg (ju := ju) (jl := jl) (eu := eu) (el := el) h.speed_upper_pos.le
      h.speed_lower_pos.le j false
    have h1 := capTrim_nonneg (ju := ju) (jl := jl) (eu := eu) (el := el) h.speed_upper_pos.le
      h.speed_lower_pos.le j true
    obtain ⟨hx0, hx1⟩ := hx
    change x ≤ 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true at hx1
    constructor
    · change 0 ≤ capTrim ju jl eu el μu μl j false + x
      linarith
    · change capTrim ju jl eu el μu μl j false + x ≤ 1
      linarith

/-- A length which is cut off is less than `19/20`. -/
theorem capTrim_lt (j : Fin m) (e : Bool) : capTrim ju jl eu el μu μl j e < 19 / 20 := by
  have h0 := capTrim_nonneg (ju := ju) (jl := jl) (eu := eu) (el := el) h.speed_upper_pos.le
    h.speed_lower_pos.le j false
  have h1 := capTrim_nonneg (ju := ju) (jl := jl) (eu := eu) (el := el) h.speed_upper_pos.le
    h.speed_lower_pos.le j true
  have h2 := h.capTrim_add_lt j
  cases e <;> linarith

omit h [IsManifold I ∞ S] in
/-- The cap, as a piece, is smooth. -/
theorem contMDiff_capPieceMap_none (hψ : ContMDiff (𝓡∂ 2) I ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hq : ContDiff ℝ ∞ q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (capPieceMap ju jl eu el μu μl ψ f q c a none) :=
  (contMDiff_capPiece hψ hf hq).comp
    ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk contDiff_snd).contMDiff

/-- The pieces are smooth. -/
theorem contMDiffOn_capPieceMap (hq : ContDiff ℝ ∞ q) (p : Option (Fin n ⊕ Fin m)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (capPieceMap ju jl eu el μu μl ψ f q c a p)
      (Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1) 1) := by
  rcases p with _ | k
  · exact (contMDiff_capPieceMap_none h.chart.1 h.height.1 hq).contMDiffOn
  · refine (h.param.1.contMDiffOn_window k (capPieceStart ju jl eu el μu μl k) 1 (u := 0)
      (v := capPieceLen ju jl eu el μu μl (some k)) fun x hx => ?_).congr fun p _ => ?_
    · rw [one_mul]
      exact h.capPieceStart_add_mem k hx
    · rw [capPieceMap_some, one_mul]

/-- At a mated end a piece is smooth on both sides of the end. -/
theorem contMDiffOn_endChart_capPieceMap (hq : ContDiff ℝ ∞ q)
    (e e' : Option (Fin n ⊕ Fin m) × Bool) (he : capPieceMate (n := n) ju jl eu el e = some e') :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl) e)
      (Ioo (-(1 / (8 * (μu + μl)))) (1 / (8 * (μu + μl))) ×ˢ Icc (-1) 1) := by
  have hflip : ∀ L : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : ℝ × ℝ => (L - p.1, p.2) :=
    fun L => ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
  obtain ⟨_ | i | j, β⟩ := e
  · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (capPieceMap ju jl eu el μu μl ψ f q c a none) :=
      contMDiff_capPieceMap_none h.chart.1 h.height.1 hq
    cases β
    · exact hc.contMDiffOn
    · exact (hc.comp (hflip _)).contMDiffOn
  · have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (capPieceMap ju jl eu el μu μl ψ f q c a (some (Sum.inl i))) :=
      (h.param.1.1.1 i).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff
    cases β
    · exact hc.contMDiffOn
    · exact (hc.comp (hflip _)).contMDiffOn
  · have hm : capPieceMate (n := n) ju jl eu el (some (Sum.inr j), β) ≠ none := by
      rw [he]
      simp
    have hρ := h.capMargin_le_capTrim hm
    have hρ' := h.capMargin_pos_lt.2
    have htr := h.capTrim_lt j β
    have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ℝ => (fromEnd β (capTrim ju jl eu el μu μl j β + p.1), p.2) := by
      cases β
      · exact ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff
      · exact ((contDiff_const.sub (contDiff_const.add contDiff_fst)).prodMk
          contDiff_snd).contMDiff
    refine ((h.param.1.2.1 j).comp hg.contMDiffOn fun p hp => ?_).congr fun p _ => ?_
    · refine ⟨fromEnd_mem_Icc β ⟨?_, ?_⟩, hp.2⟩
      · linarith [hp.1.1]
      · linarith [hp.1.2]
    · exact endChart_capPieceMap_inr j β p.1 p.2

/-! ### The joins -/

/-- Mated ends continue each other. -/
theorem endChart_capPieceMap_join (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (e e' : Option (Fin n ⊕ Fin m) × Bool) (he : capPieceMate (n := n) ju jl eu el e = some e')
    (x t : ℝ) (hx : |x| < 1 / (8 * (μu + μl))) (ht : |t| ≤ 1) :
    endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl) e' (x, t) =
      endChart (capPieceMap ju jl eu el μu μl ψ f q c a) (capPieceLen ju jl eu el μu μl) e
        (-x, t) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
  have hρu : (1 / (8 * (μu + μl))) ≤ 1 / (8 * μu) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hρl : (1 / (8 * (μu + μl))) ≤ 1 / (8 * μl) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have hxu : |x| ≤ 1 / (8 * μu) := hx.le.trans hρu
  have hxl : |x| ≤ 1 / (8 * μl) := hx.le.trans hρl
  have hxu' : |-x| ≤ 1 / (8 * μu) := by rwa [abs_neg]
  have hxl' : |-x| ≤ 1 / (8 * μl) := by rwa [abs_neg]
  obtain ⟨_ | i | j, β⟩ := e
  · cases β
    · obtain rfl : e' = (some (Sum.inr ju), eu) := (Option.some.inj he).symm
      rw [h.endChart_upper hxu ht', endChart_cap_false hμu hμl hq0 (by linarith)]
      congr 2
      ring
    · obtain rfl : e' = (some (Sum.inr jl), el) := (Option.some.inj he).symm
      rw [h.endChart_lower hxl ht', endChart_cap_true hμu hμl hq1 (by linarith)]
      congr 2
      ring
  · obtain rfl : e' = (some (Sum.inl i), !β) := (Option.some.inj he).symm
    have hper := h.param.1.1.2.1 i
    cases β
    · change c i (0 + (1 - x), t) = c i (0 + -x, t)
      rw [← hper (0 + -x) t]
      congr 2
      ring
    · change c i (0 + x, t) = c i (0 + (1 - -x), t)
      rw [← hper (0 + x) t]
      congr 2
      ring
  · rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := 0)
      (μl := 0) j β with ⟨h1, -, hm⟩ | ⟨h1, -, hm⟩ | ⟨-, -, -, hm⟩ <;> rw [hm] at he
    · obtain rfl : e' = (none, false) := (Option.some.inj he).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [h.endChart_upper hxu' ht', endChart_cap_false hμu hμl hq0 (by linarith)]
      congr 2
      ring
    · obtain rfl : e' = (none, true) := (Option.some.inj he).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [h.endChart_lower hxl' ht', endChart_cap_true hμu hμl hq1 (by linarith)]
      congr 2
      ring
    · exact absurd he (by simp)

/-! ### The pieces are immersed -/

/-- The pieces are immersed. -/
theorem injective_mfderivWithin_capPieceMap (hq : ContDiff ℝ ∞ q) (hq' : ∀ w, 0 < deriv q w)
    (p : Option (Fin n ⊕ Fin m)) {z : ℝ × ℝ}
    (hz : z ∈ Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1 : ℝ) 1) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (capPieceMap ju jl eu el μu μl ψ f q c a p)
      (Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1) 1) z) := by
  have hℓ : 0 < capPieceLen ju jl eu el μu μl p :=
    h.capMargin_pos_lt.1.trans (h.capMargin_lt_capPieceLen p)
  rcases p with _ | k
  · have hμ : μu + μl ≠ 0 := (add_pos h.speed_upper_pos h.speed_lower_pos).ne'
    refine injective_mfderivWithin_of_eventually_lengthwise (A := capPiece ψ f q) (D := univ)
      (α := μu + μl) (β := -((μu + μl) * (1 / (8 * μu)))) hμ ?_ ?_ hz
      (uniqueMDiffWithinAt_rect hℓ hz) ?_
    · exact (contMDiff_capPiece h.chart.1 h.height.1 hq).contMDiffAt.contMDiffWithinAt
    · rw [mfderivWithin_univ]
      exact injective_mfderiv_capPiece h.chart.1 (injective_mfderiv_of_preserves h.chart.2.1)
        h.height.1 h.height.2 hq hq' _
    · refine Filter.Eventually.of_forall fun x => ⟨mem_univ _, ?_⟩
      rw [capPieceMap_none]
      congr 2
      ring
  · have e : capPieceMap ju jl eu el μu μl ψ f q c a (some k) = fun q : ℝ × ℝ =>
        Sum.elim c a k (capPieceStart ju jl eu el μu μl k + 1 * q.1, q.2) := by
      funext q
      rw [capPieceMap_some, one_mul]
    rw [e]
    exact h.param.1.injective_mfderivWithin_window k (capPieceStart ju jl eu el μu μl k)
      one_ne_zero hℓ (fun x hx => by rw [one_mul]; exact h.capPieceStart_add_mem k hx) z hz

/-! ### Boundary points and extensions -/

/-- The points of the cap are not boundary points. -/
theorem capPiece_notMem_boundary (p : ℝ × ℝ) :
    capPiece ψ f q p ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  intro hb
  have h1 : (capPiece ψ f q p).1 ∈ I.boundary S := TangleStack.mem_boundary_prod_real_iff.1 hb
  have h2 : (capPiece ψ f q p).1 = ψ (halfPlanePt (3 / 2 + q p.1 ^ 2) (capCoord (q p.1))) := rfl
  rw [h2, h.chart.2.2.2, halfPlanePt_val_zero] at h1
  have h3 : (0 : ℝ) < 3 / 2 + q p.1 ^ 2 := by positivity
  rw [max_eq_left h3.le] at h1
  linarith

/-- The boundary points of the pieces are the points of the ends without a mate. -/
theorem capPieceMap_mem_boundary_iff (p : Option (Fin n ⊕ Fin m)) {x : ℝ}
    (hx : x ∈ Icc 0 (capPieceLen ju jl eu el μu μl p)) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    capPieceMap ju jl eu el μu μl ψ f q c a p (x, t) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      ∃ β, capPieceMate (n := n) ju jl eu el (p, β) = none ∧
        x = endPos (capPieceLen ju jl eu el μu μl) (p, β) := by
  rcases p with _ | i | j
  · constructor
    · intro hb
      exact absurd hb (h.capPiece_notMem_boundary _)
    · rintro ⟨β, hβ, -⟩
      cases β <;> exact absurd hβ (by simp [capPieceMate])
  · constructor
    · intro hb
      obtain ⟨j, hj, -⟩ := (h.param.1.elim_mem_boundary_iff
        (h.capPieceStart_add_mem (Sum.inl i) hx) ht).1 hb
      exact absurd hj (by simp)
    · rintro ⟨β, hβ, -⟩
      exact absurd hβ (by simp [capPieceMate])
  · have h0 := capTrim_nonneg (ju := ju) (jl := jl) (eu := eu) (el := el) h.speed_upper_pos.le
      h.speed_lower_pos.le j false
    have h1 := capTrim_nonneg (ju := ju) (jl := jl) (eu := eu) (el := el) h.speed_upper_pos.le
      h.speed_lower_pos.le j true
    have hμu := h.speed_upper_pos
    have hμl := h.speed_lower_pos
    have hA0 : 0 < 19 / 8 / μu := by positivity
    have hB0 : 0 < 19 / 8 / μl := by positivity
    obtain ⟨hx0, hx1⟩ := hx
    change x ≤ 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true at hx1
    have hiff := h.param.1.elim_mem_boundary_iff (k := Sum.inr j)
      (s := capTrim ju jl eu el μu μl j false + x)
      (⟨by linarith, by linarith⟩ : capTrim ju jl eu el μu μl j false + x ∈ Icc (0 : ℝ) 1) ht
    change a j (capTrim ju jl eu el μu μl j false + x, t) ∈ _ ↔ _
    rw [show a j (capTrim ju jl eu el μu μl j false + x, t) =
      Sum.elim c a (Sum.inr j) (capTrim ju jl eu el μu μl j false + x, t) from rfl, hiff]
    constructor
    · rintro ⟨-, -, h01 | h01⟩
      · rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
          (μl := μl) j false with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨-, -, e1, hm⟩
        · linarith
        · linarith
        · exact ⟨false, hm, by change x = 0; linarith⟩
      · rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
          (μl := μl) j true with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨-, -, e1, hm⟩
        · linarith
        · linarith
        · refine ⟨true, hm, ?_⟩
          change x = 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true
          linarith
    · rintro ⟨β, hβ, hxβ⟩
      refine ⟨j, rfl, ?_⟩
      rcases capTrim_cases (n := n) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
        (μl := μl) j β with ⟨-, -, hm⟩ | ⟨-, -, hm⟩ | ⟨-, -, e1, -⟩
      · rw [hm] at hβ
        exact absurd hβ (by simp)
      · rw [hm] at hβ
        exact absurd hβ (by simp)
      · cases β
        · left
          have : x = 0 := hxβ
          linarith
        · right
          have : x = 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true :=
            hxβ
          linarith

/-- Off the boundary the pieces extend smoothly beyond their long edges. -/
theorem exists_extension_capPieceMap [FiniteDimensional ℝ E] (hq : ContDiff ℝ ∞ q)
    (p : Option (Fin n ⊕ Fin m)) {x : ℝ} (hx : x ∈ Icc 0 (capPieceLen ju jl eu el μu μl p)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1)
    (hnb : capPieceMap ju jl eu el μu μl ψ f q c a p (x, t) ∉ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    ∃ O ∈ 𝓝 ((x, t) : ℝ × ℝ), ∃ R' : ℝ × ℝ → S × ℝ,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ R' O ∧
        ∀ z ∈ O, |z.2| ≤ 1 → capPieceMap ju jl eu el μu μl ψ f q c a p z = R' z := by
  rcases p with _ | k
  · exact ⟨univ, Filter.univ_mem, capPieceMap ju jl eu el μu μl ψ f q c a none,
      (contMDiff_capPieceMap_none h.chart.1 h.height.1 hq).contMDiffOn, fun _ _ _ => rfl⟩
  · have hs := h.capPieceStart_add_mem k hx
    have hint : capPieceStart ju jl eu el μu μl k + 1 * x ∈
        interior (coreDom (n := n) (m := m) k) := by
      rw [one_mul]
      rcases k with i | j
      · simp
      · have hne : ¬(capPieceStart (n := n) ju jl eu el μu μl (Sum.inr j) + x = 0 ∨
            capPieceStart (n := n) ju jl eu el μu μl (Sum.inr j) + x = 1) := fun h01 =>
          hnb ((h.param.1.elim_mem_boundary_iff hs ht).2 ⟨j, rfl, h01⟩)
        push Not at hne
        rw [coreDom_inr, interior_Icc]
        exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩
    obtain ⟨O, hO, R', hR', hRR'⟩ := h.param.1.exists_extension_window k
      (capPieceStart ju jl eu el μu μl k) one_ne_zero hint ht
    exact ⟨O, hO, R', hR', fun z hz hz2 => by rw [capPieceMap_some, ← hRR' z hz hz2, one_mul]⟩

/-! ### Two points of the pieces coincide only at mated ends -/

omit h [TopologicalSpace S] [IsManifold I ∞ S] in
/-- On the cap piece the parameter `q` of the cap stays between its values over `x₀ = 19/8`. -/
theorem capParam_sq_le (hμu : 0 < μu) (hμl : 0 < μl) (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) {y : ℝ}
    (hy : y ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none)) :
    q ((μu + μl) * (y - 1 / (8 * μu))) ^ 2 ≤ 7 / 8 := by
  have hmono : StrictMono q := strictMono_of_deriv_pos hq'
  obtain ⟨hy0, hy1⟩ := hy
  change y ≤ 1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) at hy1
  have hμ : 0 < μu + μl := by positivity
  have hw0 : (μu + μl) * (0 - 1 / (8 * μu)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμ.le (by rw [zero_sub, neg_nonpos]; positivity)
  have e1 : (μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - 1 / (8 * μu)) =
      1 / 2 + (μu + μl) / (8 * μl) := by
    field_simp
    ring
  have hw1 : 1 / 2 ≤
      (μu + μl) * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - 1 / (8 * μu)) := by
    rw [e1]
    have : 0 ≤ (μu + μl) / (8 * μl) := by positivity
    linarith
  have hq0' : q ((μu + μl) * (0 - 1 / (8 * μu))) = -√(7 / 8) := by
    rw [hq0 _ hw0]
    congr 2
    field_simp
    ring
  have hq1' : q ((μu + μl) *
      (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - 1 / (8 * μu))) = √(7 / 8) := by
    rw [hq1 _ hw1, e1]
    congr 1
    field_simp
    ring
  have hlo : -√(7 / 8) ≤ q ((μu + μl) * (y - 1 / (8 * μu))) := by
    rw [← hq0']
    exact hmono.monotone (mul_le_mul_of_nonneg_left (by linarith) hμ.le)
  have hhi : q ((μu + μl) * (y - 1 / (8 * μu))) ≤ √(7 / 8) := by
    rw [← hq1']
    exact hmono.monotone (mul_le_mul_of_nonneg_left (by linarith) hμ.le)
  have := sq_le_sq' hlo hhi
  rwa [Real.sq_sqrt (by norm_num)] at this

/-- The cap piece is injective. -/
theorem capPieceMap_none_inj (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) {y y' t t' : ℝ}
    (hy : y ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none))
    (hy' : y' ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none))
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (he : capPieceMap ju jl eu el μu μl ψ f q c a none (y, t) =
      capPieceMap ju jl eu el μu μl ψ f q c a none (y', t')) : y = y' ∧ t = t' := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have h1 := capParam_sq_le hμu hμl hq' hq0 hq1 hy
  have h2 := capParam_sq_le hμu hμl hq' hq0 hq1 hy'
  have h3 := injOn_capPiece h.injOn_chart h.height.2 hq'
    (show ((μu + μl) * (y - 1 / (8 * μu)), t) ∈ {p : ℝ × ℝ | q p.1 ^ 2 ≤ 3 / 2 ∧
      p.2 ∈ Icc (-1 : ℝ) 1} from ⟨by linarith, ht⟩)
    (show ((μu + μl) * (y' - 1 / (8 * μu)), t') ∈ {p : ℝ × ℝ | q p.1 ^ 2 ≤ 3 / 2 ∧
      p.2 ∈ Icc (-1 : ℝ) 1} from ⟨by linarith, ht'⟩) he
  have h4 : (μu + μl) * (y - 1 / (8 * μu)) = (μu + μl) * (y' - 1 / (8 * μu)) :=
    congrArg Prod.fst h3
  have h5 := mul_left_cancel₀ (add_pos hμu hμl).ne' h4
  exact ⟨by linarith, congrArg Prod.snd h3⟩

omit h [TopologicalSpace S] [IsManifold I ∞ S] in
/-- A parameter of the piece of a rectangle which lies, on a strand, at most as far as
`x₀ = 19/8` from the end of the strand is the cut. -/
theorem eq_endPos_of_eq_fromEnd {j : Fin m} {e : Bool} {μ ξ x : ℝ} (hμ : 0 < μ)
    (htrim : capTrim ju jl eu el μu μl j e = 19 / 8 / μ)
    (hx : x ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl (some (Sum.inr j))))
    (hξ : ξ ≤ 19 / 8) (he : capTrim ju jl eu el μu μl j false + x = fromEnd e (ξ / μ)) :
    x = endPos (capPieceLen (n := n) ju jl eu el μu μl) (some (Sum.inr j), e) := by
  have h1 : ξ / μ ≤ 19 / 8 / μ := div_le_div_of_nonneg_right hξ hμ.le
  obtain ⟨hx0, hx1⟩ := hx
  change x ≤ 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true at hx1
  cases e
  · change x = 0
    rw [fromEnd_false] at he
    linarith
  · change x = 1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true
    rw [fromEnd_true] at he
    linarith

/-- A point of the piece of a band is a point of the cap piece only at a cut, which is mated
with an end of the cap. -/
theorem capPieceMap_some_eq_none (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (k : Fin n ⊕ Fin m) {x y t t' : ℝ} (hx : x ∈ Icc 0 (capPieceLen ju jl eu el μu μl (some k)))
    (hy : y ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none))
    (ht : t ∈ Icc (-1 : ℝ) 1) (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (he : capPieceMap ju jl eu el μu μl ψ f q c a (some k) (x, t) =
      capPieceMap ju jl eu el μu μl ψ f q c a none (y, t')) :
    t = t' ∧ ∃ β γ, capPieceMate ju jl eu el (some k, β) = some (none, γ) ∧
      x = endPos (capPieceLen ju jl eu el μu μl) (some k, β) ∧
      y = endPos (capPieceLen (n := n) ju jl eu el μu μl) (none, γ) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hne := h.ne_and_lt.1
  have hsq := capParam_sq_le hμu hμl hq' hq0 hq1 hy
  have hz : capCurve (q ((μu + μl) * (y - 1 / (8 * μu))), t') ∈ halfBox :=
    capCurve_mem_halfBox ⟨abs_le.1 (Real.abs_le_sqrt (by linarith)), ht'⟩
  have hz198 : (capCurve (q ((μu + μl) * (y - 1 / (8 * μu))), t')).1.1 ≤ 19 / 8 := by
    change 3 / 2 + q ((μu + μl) * (y - 1 / (8 * μu))) ^ 2 ≤ 19 / 8
    linarith
  have he' : Sum.elim c a k (capPieceStart ju jl eu el μu μl k + x, t) =
      halfChart ψ f (capCurve (q ((μu + μl) * (y - 1 / (8 * μu))), t')) := he
  have h0 : (0 : ℝ) ∈ Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none) :=
    ⟨le_rfl, (h.capMargin_pos_lt.1.trans (h.capMargin_lt_capPieceLen none)).le⟩
  have hℓ : capPieceLen (n := n) ju jl eu el μu μl none ∈
      Icc 0 (capPieceLen (n := n) ju jl eu el μu μl none) :=
    ⟨(h.capMargin_pos_lt.1.trans (h.capMargin_lt_capPieceLen none)).le, le_rfl⟩
  have h8u : |(0 : ℝ)| ≤ 1 / (8 * μu) := by
    rw [abs_zero]
    positivity
  have h8l : |(0 : ℝ)| ≤ 1 / (8 * μl) := by
    rw [abs_zero]
    positivity
  rcases k with i | j
  · exact absurd he' (h.closed_ne_halfChart i _ (abs_le.2 ht) hz (by linarith))
  · have hs := h.capPieceStart_add_mem (Sum.inr j) hx
    rcases h.eq_of_eq_halfChart (p := (capTrim ju jl eu el μu μl j false + x, t)) ⟨hs, ht⟩ hz
      (by linarith) he' with ⟨hj, hp1, -⟩ | ⟨hj, hp1, -⟩
    · obtain rfl : ju = j := hj.symm
      have hxe := eq_endPos_of_eq_fromEnd hμu
        capTrim_upper hx hz198 hp1
      have hval : capPieceMap ju jl eu el μu μl ψ f q c a (some (Sum.inr ju)) (x, t) =
          capPieceMap ju jl eu el μu μl ψ f q c a none (0, t) := by
        have e1 := h.endChart_upper (q := q) h8u ht
        have e2 := endChart_cap_false (ju := ju) (jl := jl) (eu := eu) (el := el) (ψ := ψ)
          (f := f) (c := c) (a := a) hμu hμl hq0 (x := 0) (by positivity) t
        rw [mul_zero, add_zero] at e1
        rw [mul_zero, sub_zero] at e2
        rw [hxe]
        refine Eq.trans ?_ (e1.trans e2.symm)
        cases eu
        · rfl
        · change _ = capPieceMap ju jl true el μu μl ψ f q c a (some (Sum.inr ju))
            (capPieceLen ju jl true el μu μl (some (Sum.inr ju)) - 0, t)
          rw [sub_zero]
          rfl
      obtain ⟨hy0, htt⟩ := h.capPieceMap_none_inj hq' hq0 hq1 hy h0 ht' ht (he.symm.trans hval)
      exact ⟨htt.symm, eu, false, by rw [capPieceMate, if_pos rfl], hxe, hy0⟩
    · obtain rfl : jl = j := hj.symm
      have hxe := eq_endPos_of_eq_fromEnd hμl
        (show capTrim ju jl eu el μu μl jl el = 19 / 8 / μl by
          rw [capTrim, if_neg (Ne.symm hne), if_pos rfl]) hx hz198 hp1
      have hval : capPieceMap ju jl eu el μu μl ψ f q c a (some (Sum.inr jl)) (x, t) =
          capPieceMap ju jl eu el μu μl ψ f q c a none
            (capPieceLen (n := n) ju jl eu el μu μl none, t) := by
        have e1 := h.endChart_lower (q := q) h8l ht
        have e2 := endChart_cap_true (ju := ju) (jl := jl) (eu := eu) (el := el) (ψ := ψ)
          (f := f) (c := c) (a := a) hμu hμl hq1 (x := 0) (by positivity) t
        rw [mul_zero, add_zero] at e1
        rw [mul_zero, sub_zero] at e2
        rw [hxe]
        refine Eq.trans ?_ (e1.trans (e2.symm.trans ?_))
        · cases el
          · rfl
          · change _ = capPieceMap ju jl eu true μu μl ψ f q c a (some (Sum.inr jl))
              (capPieceLen ju jl eu true μu μl (some (Sum.inr jl)) - 0, t)
            rw [sub_zero]
            rfl
        · change capPieceMap ju jl eu el μu μl ψ f q c a none
            (capPieceLen (n := n) ju jl eu el μu μl none - 0, t) = _
          rw [sub_zero]
      obtain ⟨hy0, htt⟩ := h.capPieceMap_none_inj hq' hq0 hq1 hy hℓ ht' ht (he.symm.trans hval)
      exact ⟨htt.symm, el, true, by rw [capPieceMate, if_neg (Ne.symm hne), if_pos rfl], hxe,
        hy0⟩

/-- Two points of the pieces coincide only at mated ends. -/
theorem capPieceMap_inj (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (p p' : Option (Fin n ⊕ Fin m)) {x y t t' : ℝ}
    (hx : x ∈ Icc 0 (capPieceLen ju jl eu el μu μl p))
    (hy : y ∈ Icc 0 (capPieceLen ju jl eu el μu μl p')) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (he : capPieceMap ju jl eu el μu μl ψ f q c a p (x, t) =
      capPieceMap ju jl eu el μu μl ψ f q c a p' (y, t')) :
    t = t' ∧ ((p = p' ∧ x = y) ∨ ∃ β γ, capPieceMate ju jl eu el (p, β) = some (p', γ) ∧
      x = endPos (capPieceLen ju jl eu el μu μl) (p, β) ∧
      y = endPos (capPieceLen ju jl eu el μu μl) (p', γ)) := by
  rcases p with _ | k <;> rcases p' with _ | k'
  · obtain ⟨hxy, htt⟩ := h.capPieceMap_none_inj hq' hq0 hq1 hx hy ht ht' he
    exact ⟨htt, Or.inl ⟨rfl, hxy⟩⟩
  · obtain ⟨htt, β, γ, hm, hy', hx'⟩ := h.capPieceMap_some_eq_none hq' hq0 hq1 k' hy hx ht' ht
      he.symm
    exact ⟨htt.symm, Or.inr ⟨γ, β, capPieceMate_symm h.ne_and_lt.1 _ _ hm, hx', hy'⟩⟩
  · obtain ⟨htt, β, γ, hm, hx', hy'⟩ := h.capPieceMap_some_eq_none hq' hq0 hq1 k hx hy ht ht' he
    exact ⟨htt, Or.inr ⟨β, γ, hm, hx', hy'⟩⟩
  · have hs := h.capPieceStart_add_mem k hx
    have hs' := h.capPieceStart_add_mem k' hy
    obtain ⟨⟨rfl, hss⟩, htt⟩ := (h.param.1.elim_eq_iff hs hs' ht ht').1 he
    refine ⟨htt, ?_⟩
    rcases hss with hss | ⟨hk, z, hz⟩
    · exact Or.inl ⟨rfl, add_left_cancel hss⟩
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      obtain ⟨hx0, hx1⟩ := hx
      obtain ⟨hy0, hy1⟩ := hy
      change x ≤ 1 at hx1
      change y ≤ 1 at hy1
      have hz' : (0 : ℝ) + y = 0 + x + z := hz
      have hz1 : (-1 : ℝ) ≤ z := by linarith
      have hz2 : (z : ℝ) ≤ 1 := by linarith
      have hz1' : -1 ≤ z := by exact_mod_cast hz1
      have hz2' : z ≤ 1 := by exact_mod_cast hz2
      interval_cases z
      · refine Or.inr ⟨true, false, rfl, ?_, ?_⟩
        · change x = 1
          push_cast at hz'
          linarith
        · change y = 0
          push_cast at hz'
          linarith
      · refine Or.inl ⟨rfl, ?_⟩
        push_cast at hz'
        linarith
      · refine Or.inr ⟨false, true, rfl, ?_, ?_⟩
        · change x = 0
          push_cast at hz'
          linarith
        · change y = 1
          push_cast at hz'
          linarith

end Fields

/-- **The pieces of the surgery at the cap form a system of pieces**: the closed bands, the
rectangles cut where the two standard strands pass `x₀ = 19/8`, and the cap between its two
points over `x₀ = 19/8`, with the margin `1 / (8 (μu + μl))`. -/
theorem isPieceSystem_capPieceMap [FiniteDimensional ℝ E]
    (h : IsStrandParam o ψ f c a ju jl eu el μu μl) (hq : ContDiff ℝ ∞ q)
    (hq' : ∀ w, 0 < deriv q w) (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2))) :
    IsPieceSystem (I.prod 𝓘(ℝ, ℝ)) (capPieceMap ju jl eu el μu μl ψ f q c a)
      (capPieceLen ju jl eu el μu μl) (capPieceMate ju jl eu el) (1 / (8 * (μu + μl))) where
  rho_pos := h.capMargin_pos_lt.1
  rho_lt := h.capMargin_lt_capPieceLen
  mate_ne := capPieceMate_ne
  mate_symm := capPieceMate_symm h.ne_and_lt.1
  contMDiffOn := h.contMDiffOn_capPieceMap hq
  contMDiffOn_endChart := h.contMDiffOn_endChart_capPieceMap hq
  join := h.endChart_capPieceMap_join hq0 hq1
  injective_mfderivWithin := fun p _ hz => h.injective_mfderivWithin_capPieceMap hq hq' p hz
  inj := fun p p' _ _ _ _ hx hy ht ht' he => h.capPieceMap_inj hq' hq0 hq1 p p' hx hy ht ht' he
  mem_boundary_iff := fun p _ hx _ ht => h.capPieceMap_mem_boundary_iff p hx ht
  exists_extension := fun p _ hx _ ht hnb => h.exists_extension_capPieceMap hq p hx ht hnb

end IsStrandParam

end Skein.KRel
