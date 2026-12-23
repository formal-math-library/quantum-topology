/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.CapPieces
import Canon.Lemmas.Skein.Wall.StrandZone
import Canon.Lemmas.Skein.ComponentCount

/-!
# The pieces of the surgery at the cap sweep out the third tangle

The pieces of the surgery at the cap (`Canon/Lemmas/Skein/Wall/CapPieces.lean`) of a
parametrisation with standard strands are the closed bands, the rectangles without the parts of
the two strands as far as `x₀ = 19/8`, and the cap between its two points over `x₀ = 19/8`.
Together they sweep out the third tangle of the picture of an exchange of states: the bands of
the first tangle outside the neck `x₀ < 9/4` of the half-ball, and the part `x₀ ≤ 9/4` of the
cap.

## Main results

* `Skein.KRel.IsStrandParam.iUnion_image_capPieceMap`: the union of the pieces is the third
  tangle.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {ju jl : Fin m} {eu el : Bool}
  {μu μl : ℝ} {q : ℝ → ℝ}

/-- **The pieces sweep out the third tangle of the picture.** -/
theorem IsStrandParam.iUnion_image_capPieceMap (h : IsStrandParam o ψ f c a ju jl eu el μu μl)
    (hq : ContDiff ℝ ∞ q) (hq' : ∀ w, 0 < deriv q w)
    (hq0 : ∀ w ≤ 0, q w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    {B₃ : Set (S × ℝ)}
    (h₃ : B₃ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (endCap ∩ standardHalfBall))
    (hout : bandSystemSet c a \ Prod.map ψ f '' standardHalfBall =
      B₃ \ Prod.map ψ f '' standardHalfBall) :
    ⋃ p, capPieceMap ju jl eu el μu μl ψ f q c a p ''
      (Icc 0 (capPieceLen ju jl eu el μu μl p) ×ˢ Icc (-1) 1) = B₃ := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  have hne := h.ne_and_lt.1
  have hκu : 0 ≤ μu / (μu + μl) := (div_pos hμu hμ).le
  have hκl : 0 ≤ μl / (μu + μl) := (div_pos hμl hμ).le
  have hinj := injOn_halfChart h.injOn_chart h.height.2
  have htrim := capTrim_nonneg (ju := ju) (jl := jl) (eu := eu) (el := el) hμu.le hμl.le
  have hN : Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 < 9 / 4}) =
      halfChart ψ f '' (halfBox ∩ {z | z.1.1 < 9 / 4}) := by
    rw [image_prodMap_eq_image_halfChart, halfZoneCoord_image_inter _ fun x => x < 9 / 4,
      halfZoneCoord_image_standardHalfBall]
  rw [h.eq_diff_union_cap h₃ hout, ← image_capPiece hq hq' hq0 hq1, hN]
  -- the two strands between `x₀ = 9/4` and `x₀ = 19/8` are outside the neck
  have hU : ∀ X ∈ Icc (9 / 4 : ℝ) (19 / 8), ∀ t ∈ Icc (-1 : ℝ) 1, upperStrand ψ f (X, t) ∈
      bandSystemSet c a \ halfChart ψ f '' (halfBox ∩ {z | z.1.1 < 9 / 4}) := by
    intro X hX t ht
    have hp : ((X, t) : ℝ × ℝ) ∈ strandRect := ⟨⟨by linarith [hX.1], by linarith [hX.2]⟩, ht⟩
    refine ⟨h.upperStrand_mem hp, ?_⟩
    rintro ⟨z, ⟨hz, hz94⟩, he⟩
    have h1 := hinj hz (upperStrandCurve_mem_halfBox hp) he
    have h2 : z.1.1 = X := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) h1
    have hz94' : z.1.1 < 9 / 4 := hz94
    linarith [hX.1]
  have hL : ∀ X ∈ Icc (9 / 4 : ℝ) (19 / 8), ∀ t ∈ Icc (-1 : ℝ) 1, lowerStrand ψ f (X, t) ∈
      bandSystemSet c a \ halfChart ψ f '' (halfBox ∩ {z | z.1.1 < 9 / 4}) := by
    intro X hX t ht
    have hp : ((X, t) : ℝ × ℝ) ∈ strandRect := ⟨⟨by linarith [hX.1], by linarith [hX.2]⟩, ht⟩
    refine ⟨h.lowerStrand_mem hp, ?_⟩
    rintro ⟨z, ⟨hz, hz94⟩, he⟩
    have h1 := hinj hz (lowerStrandCurve_mem_halfBox hp) he
    have h2 : z.1.1 = X := congrArg (fun z : (ℝ × ℝ) × ℝ => z.1.1) h1
    have hz94' : z.1.1 < 9 / 4 := hz94
    linarith [hX.1]
  -- the cap piece along the two strands
  have hcapU : ∀ x : ℝ, x ≤ 1 / (8 * μu) → ∀ t : ℝ,
      capPiece ψ f q ((μu + μl) * (x - 1 / (8 * μu)), t) =
        upperStrand ψ f (19 / 8 - μu * x, t) := by
    intro x hx t
    rw [capPiece_eq_upperStrand hκu hq0
      (mul_nonpos_of_nonneg_of_nonpos hμ.le (by linarith)) t]
    congr 2
    field_simp
    ring
  have hcapL : ∀ x : ℝ, 1 / (2 * (μu + μl)) + 1 / (8 * μu) ≤ x → ∀ t : ℝ,
      capPiece ψ f q ((μu + μl) * (x - 1 / (8 * μu)), t) =
        lowerStrand ψ f (19 / 8 - μl * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - x),
          t) := by
    intro x hx t
    have hw : 1 / 2 ≤ (μu + μl) * (x - 1 / (8 * μu)) := by
      have h1 : (μu + μl) * (1 / (2 * (μu + μl))) ≤ (μu + μl) * (x - 1 / (8 * μu)) :=
        mul_le_mul_of_nonneg_left (by linarith) hμ.le
      have h2 : (μu + μl) * (1 / (2 * (μu + μl))) = 1 / 2 := by
        field_simp
      linarith
    rw [capPiece_eq_lowerStrand hκl hq1 hw t]
    congr 2
    field_simp
    ring
  apply subset_antisymm
  · -- every piece lies in the third tangle
    refine iUnion_subset fun p => ?_
    rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    rcases p with _ | (i | j)
    · -- the cap
      have hx' : x ∈ Icc (0 : ℝ) (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl)) := hx
      rw [capPieceMap_none]
      rcases le_or_gt x (1 / (8 * μu)) with h1 | h1
      · left
        rw [hcapU x h1 t]
        refine hU _ ⟨?_, ?_⟩ t ht
        · have : μu * x ≤ μu * (1 / (8 * μu)) := mul_le_mul_of_nonneg_left h1 hμu.le
          have e : μu * (1 / (8 * μu)) = 1 / 8 := by field_simp
          linarith
        · have := mul_nonneg hμu.le hx'.1
          linarith
      · rcases le_or_gt (1 / (2 * (μu + μl)) + 1 / (8 * μu)) x with h2 | h2
        · left
          rw [hcapL x h2 t]
          refine hL _ ⟨?_, ?_⟩ t ht
          · have : μl * (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) - x) ≤
                μl * (1 / (8 * μl)) := mul_le_mul_of_nonneg_left (by linarith) hμl.le
            have e : μl * (1 / (8 * μl)) = 1 / 8 := by field_simp
            linarith
          · have := mul_nonneg hμl.le (sub_nonneg.2 hx'.2)
            linarith
        · right
          refine ⟨((μu + μl) * (x - 1 / (8 * μu)), t), ⟨⟨?_, ?_⟩, ht⟩, rfl⟩
          · exact mul_nonneg hμ.le (by linarith)
          · have h3 : (μu + μl) * (x - 1 / (8 * μu)) ≤ (μu + μl) * (1 / (2 * (μu + μl))) :=
              mul_le_mul_of_nonneg_left (by linarith) hμ.le
            have e : (μu + μl) * (1 / (2 * (μu + μl))) = 1 / 2 := by field_simp
            linarith
    · -- a closed band
      left
      have hx' : x ∈ Icc (0 : ℝ) 1 := hx
      rw [capPieceMap_some]
      refine ⟨Or.inl ⟨i, _, t, abs_le.2 ht, rfl⟩, ?_⟩
      rintro ⟨z, ⟨hz, hz94⟩, he⟩
      have hz94' : z.1.1 < 9 / 4 := hz94
      exact h.closed_ne_halfChart i _ (abs_le.2 ht) hz (by linarith) he.symm
    · -- a rectangle without the cut parts
      left
      have hx' : x ∈ Icc (0 : ℝ) (1 - capTrim ju jl eu el μu μl j false -
          capTrim ju jl eu el μu μl j true) := hx
      rw [capPieceMap_some]
      change a j (capTrim ju jl eu el μu μl j false + x, t) ∈ _
      set s : ℝ := capTrim ju jl eu el μu μl j false + x with hs
      have hs0 : capTrim ju jl eu el μu μl j false ≤ s := by linarith [hx'.1]
      have hs1 : s ≤ 1 - capTrim ju jl eu el μu μl j true := by linarith [hx'.2]
      have hsr : ((s, t) : ℝ × ℝ) ∈ bandRect :=
        ⟨⟨(htrim j false).trans hs0, hs1.trans (by linarith [htrim j true])⟩, ht⟩
      have hfrom : ∀ e : Bool, capTrim ju jl eu el μu μl j e ≤ fromEnd e s := by
        intro e
        cases e
        · exact hs0
        · rw [fromEnd_true]
          linarith
      refine ⟨Or.inr (mem_iUnion.2 ⟨j, (s, t), hsr, rfl⟩), ?_⟩
      rintro ⟨z, ⟨hz, hz94⟩, he⟩
      have hz94' : z.1.1 < 9 / 4 := hz94
      rcases h.eq_of_eq_halfChart hsr hz (by linarith) he.symm with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩
      · have h2 := hfrom eu
        rw [capTrim_upper] at h2
        have h3 : fromEnd eu s = z.1.1 / μu := by
          have h4 : s = fromEnd eu (z.1.1 / μu) := h1
          rw [h4, fromEnd_fromEnd]
        rw [h3, div_le_div_iff_of_pos_right hμu] at h2
        linarith
      · have h2 := hfrom el
        rw [capTrim_lower hne] at h2
        have h3 : fromEnd el s = z.1.1 / μl := by
          have h4 : s = fromEnd el (z.1.1 / μl) := h1
          rw [h4, fromEnd_fromEnd]
        rw [h3, div_le_div_iff_of_pos_right hμl] at h2
        linarith
  · -- every point of the third tangle lies on a piece
    rintro y (⟨hy, hyN⟩ | hy)
    · rcases hy with hy | hy
      · -- on a closed band
        rw [bandSet_eq_iUnion] at hy
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        rw [h.param.1.1.band_eq_image_Icc i] at hi
        obtain ⟨⟨s, t⟩, hst, rfl⟩ := hi
        refine mem_iUnion.2 ⟨some (Sum.inl i), (s, t), hst, ?_⟩
        rw [capPieceMap_some]
        change c i (0 + s, t) = c i (s, t)
        rw [zero_add]
      · -- on a rectangle
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        obtain ⟨⟨s, t⟩, hst, rfl⟩ := hj
        have hs : s ∈ Icc (0 : ℝ) 1 := hst.1
        have ht : t ∈ Icc (-1 : ℝ) 1 := hst.2
        by_cases hcut : ∀ e : Bool, capTrim ju jl eu el μu μl j e ≤ fromEnd e s
        · -- a parameter which is not cut off
          have h0 := hcut false
          have h1 := hcut true
          rw [fromEnd_false] at h0
          rw [fromEnd_true] at h1
          refine mem_iUnion.2 ⟨some (Sum.inr j),
            (s - capTrim ju jl eu el μu μl j false, t), ⟨?_, ht⟩, ?_⟩
          · change s - capTrim ju jl eu el μu μl j false ∈ Icc (0 : ℝ)
              (1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true)
            exact ⟨by linarith, by linarith⟩
          · rw [capPieceMap_some]
            change a j (capTrim ju jl eu el μu μl j false +
              (s - capTrim ju jl eu el μu μl j false), t) = a j (s, t)
            rw [add_sub_cancel]
        · -- a parameter which is cut off: a point of a strand between `9/4` and `19/8`
          obtain ⟨e, he⟩ := not_forall.1 hcut
          rw [not_le] at he
          have hτ0 : 0 ≤ fromEnd e s := (fromEnd_mem_Icc e hs).1
          have hse : s = fromEnd e (fromEnd e s) := (fromEnd_fromEnd e s).symm
          by_cases hup : (j, e) = (ju, eu)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hup
            rw [capTrim_upper, lt_div_iff₀ hμu] at he
            have hτ : fromEnd e s ∈ Icc (0 : ℝ) (5 / 2 / μu) :=
              ⟨hτ0, by rw [le_div_iff₀ hμu]; linarith⟩
            have hy' : a j (s, t) = upperStrand ψ f (μu * fromEnd e s, t) := by
              rw [← h.upper _ hτ t ht, ← hse]
            have hX0 : 0 ≤ μu * fromEnd e s := mul_nonneg hμu.le hτ0
            have hX : 9 / 4 ≤ μu * fromEnd e s := by
              by_contra hcon
              rw [not_le] at hcon
              refine hyN ⟨upperStrandCurve (μu * fromEnd e s, t), ⟨upperStrandCurve_mem_halfBox
                ⟨⟨hX0, by linarith⟩, ht⟩, hcon⟩, ?_⟩
              rw [hy']
              rfl
            refine mem_iUnion.2 ⟨none, ((19 / 8 - μu * fromEnd e s) / μu, t), ⟨?_, ht⟩, ?_⟩
            · change (19 / 8 - μu * fromEnd e s) / μu ∈
                Icc (0 : ℝ) (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl))
              refine ⟨div_nonneg (by linarith [mul_comm μu (fromEnd e s)]) hμu.le, ?_⟩
              have h1 : (19 / 8 - μu * fromEnd e s) / μu ≤ 1 / (8 * μu) := by
                rw [div_le_div_iff₀ hμu (by positivity)]
                nlinarith
              have h2 : 0 < 1 / (2 * (μu + μl)) := by positivity
              have h3 : 0 < 1 / (8 * μl) := by positivity
              linarith
            · rw [capPieceMap_none, hy']
              have h1 : (19 / 8 - μu * fromEnd e s) / μu ≤ 1 / (8 * μu) := by
                rw [div_le_div_iff₀ hμu (by positivity)]
                nlinarith
              rw [hcapU _ h1 t]
              congr 2
              field_simp
              ring
          · have hlow : (j, e) = (jl, el) := by
              by_contra hcon
              rw [capTrim_of_ne hup hcon] at he
              linarith
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlow
            rw [capTrim_lower hne, lt_div_iff₀ hμl] at he
            have hτ : fromEnd e s ∈ Icc (0 : ℝ) (5 / 2 / μl) :=
              ⟨hτ0, by rw [le_div_iff₀ hμl]; linarith⟩
            have hy' : a j (s, t) = lowerStrand ψ f (μl * fromEnd e s, t) := by
              rw [← h.lower _ hτ t ht, ← hse]
            have hX0 : 0 ≤ μl * fromEnd e s := mul_nonneg hμl.le hτ0
            have hX : 9 / 4 ≤ μl * fromEnd e s := by
              by_contra hcon
              rw [not_le] at hcon
              refine hyN ⟨lowerStrandCurve (μl * fromEnd e s, t), ⟨lowerStrandCurve_mem_halfBox
                ⟨⟨hX0, by linarith⟩, ht⟩, hcon⟩, ?_⟩
              rw [hy']
              rfl
            have h1 : (19 / 8 - μl * fromEnd e s) / μl ≤ 1 / (8 * μl) := by
              rw [div_le_div_iff₀ hμl (by positivity)]
              nlinarith
            have h1' : 0 ≤ (19 / 8 - μl * fromEnd e s) / μl :=
              div_nonneg (by linarith [mul_comm μl (fromEnd e s)]) hμl.le
            refine mem_iUnion.2 ⟨none, (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) -
              (19 / 8 - μl * fromEnd e s) / μl, t), ⟨?_, ht⟩, ?_⟩
            · change 1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) -
                (19 / 8 - μl * fromEnd e s) / μl ∈
                Icc (0 : ℝ) (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl))
              have h2 : 0 < 1 / (2 * (μu + μl)) := by positivity
              have h3 : 0 < 1 / (8 * μu) := by positivity
              exact ⟨by linarith, by linarith⟩
            · rw [capPieceMap_none, hy', hcapL _ (by linarith) t]
              congr 2
              field_simp
              ring
    · -- on the part `x₀ ≤ 9/4` of the cap
      obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩ := hy
      have hw' : w ∈ Icc (0 : ℝ) (1 / 2) := hw
      refine mem_iUnion.2 ⟨none, (w / (μu + μl) + 1 / (8 * μu), t), ⟨?_, ht⟩, ?_⟩
      · change w / (μu + μl) + 1 / (8 * μu) ∈
          Icc (0 : ℝ) (1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl))
        have h1 : 0 ≤ w / (μu + μl) := div_nonneg hw'.1 hμ.le
        have h2 : w / (μu + μl) ≤ 1 / (2 * (μu + μl)) := by
          rw [div_le_div_iff₀ hμ (by positivity)]
          nlinarith [hw'.2]
        have h3 : 0 < 1 / (8 * μu) := by positivity
        have h4 : 0 < 1 / (8 * μl) := by positivity
        exact ⟨by linarith, by linarith⟩
      · rw [capPieceMap_none]
        congr 2
        field_simp
        ring

end Skein.KRel
