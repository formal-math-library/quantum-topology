import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureArcs
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureGauge

/-!
# Strands and routes

The routes of the point of a strand in the end disc of one side of a triangle and of the mirrored
point on the other side are, as a set, the two legs and the arch between them.

## Main results

* `Canon.ChainMail.image_route_pair`.
-/

open Set Real

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

/-- The disc coordinates of the mirrored strand. -/
theorem strandDisc_rev (m : Fin 3) :
    (strandDisc m.rev).1 = -(strandDisc m).1 ∧ (strandDisc m.rev).2 = (strandDisc m).2 := by
  obtain ⟨h1, -, h2, h3, -, -⟩ := strandDisc_props
  fin_cases m
  · exact ⟨h2, h3⟩
  · exact ⟨by simp [h1], rfl⟩
  · exact ⟨by simp [h2], h3.symm⟩

variable {β : Type*} [DecidableEq β] {L L' : List β}

/-- An arch point outside the middle third is a point of the straight part of a leg: on the left
leg before it, on the mirrored strand of the right leg after it. -/
theorem archStrand_eq_legStrand (hp : L.Perm L') {x y : β} (hx : L'.idxOf x % 2 = 0)
    (hy : L'.idxOf y = L'.idxOf x + 1) (m : Fin 3) {t : ℝ}
    (hlow : stepStart L'.length ≤
      archHeight L' - archRadius (L'.idxOf x) (strandDisc m).1 * |t|) :
    (t ≤ -1 → archStrand strandDisc L' x m t = legStrand strandDisc L L' x m
        (archHeight L' + archRadius (L'.idxOf x) (strandDisc m).1 * t)) ∧
      (1 ≤ t → archStrand strandDisc L' x m t = legStrand strandDisc L L' y m.rev
        (archHeight L' - archRadius (L'.idxOf x) (strandDisc m).1 * t)) := by
  have hr := (archRadius_mem (L'.idxOf x) (abs_strandDisc_fst_le m)).1
  have hy2 : L'.idxOf y % 2 ≠ 0 := by omega
  have hry : archRadius (L'.idxOf y) (strandDisc m.rev).1 =
      archRadius (L'.idxOf x) (strandDisc m).1 := by
    rw [(strandDisc_rev m).1, archRadius, archRadius, if_neg hy2, if_pos hx, sub_eq_add_neg]
  have hcancel : archRadius (L'.idxOf x) (strandDisc m).1 * t /
      archRadius (L'.idxOf x) (strandDisc m).1 = t := mul_div_cancel_left₀ _ (by linarith)
  constructor <;> intro ht
  · rw [abs_of_nonpos (by linarith)] at hlow
    rw [legStrand_eq_archStrand isStrandPlacement_strandDisc hp x m (by linarith) (by nlinarith),
        if_pos hx]
    congr 1
    rw [sub_add_cancel_left, neg_div, hcancel]
    ring
  · rw [abs_of_nonneg (by linarith)] at hlow
    rw [legStrand_eq_archStrand isStrandPlacement_strandDisc hp y m.rev hlow
        (by rw [hry]; nlinarith), if_neg hy2, hry,
      one_mul, sub_sub_cancel, hcancel, archStrand_mirror isStrandPlacement_strandDisc hx hy m]

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- Some parameter of a route over an arch reaches each parameter short of its start. -/
private theorem exists_share {z : T.Simplex 2 × Bool} (m : Fin 3) {t : ℝ}
    (h₀ : -((archHeight (capRow T) - (joinHeight (capRow T) + (strandDisc m).2 / 4)) /
      archRadius ((capRow T).idxOf z) (strandDisc m).1) ≤ t)
    (h₁ : t < (archHeight (capRow T) - legHeight (holeOf (blockRow T) z) 1 (strandDisc m).1) /
      archRadius ((capRow T).idxOf z) (strandDisc m).1) :
    ∃ s ∈ Ioc (1 : ℝ) 2,
      routeParameter (blockRow T) (capRow T) z s (strandDisc m).1 (strandDisc m).2 = t := by
  obtain ⟨s, hs, e⟩ := exists_routeParameter_eq (abs_strandDisc_fst_le m)
    ((abs_strandDisc_le m).2.trans (by norm_num)) h₀ h₁.le
  refine ⟨s, ⟨hs.1.lt_of_ne fun e' => ?_, hs.2⟩, e⟩
  subst e'
  rw [routeParameter] at e
  norm_num at e
  linarith

/-- The routes of a strand and of its mirrored strand make the two legs and the arch. -/
theorem image_route_pair (c : T.Simplex 2) (m : Fin 3) :
    let L := blockRow T
    let L' := capRow T
    (fun s => routePoint L L' (c, true) s (strandDisc m).1 (strandDisc m).2) '' Ioc 1 2 ∪
        (fun s => routePoint L L' (c, false) s (strandDisc m.rev).1 (strandDisc m.rev).2) ''
          Ioc 1 2 =
      legStrand strandDisc L L' (c, true) m '' legInterval L L' (c, true) m ∪
        legStrand strandDisc L L' (c, false) m.rev '' legInterval L L' (c, false) m.rev ∪
        archStrand strandDisc L' (c, true) m '' Ioo (-(3 / 2)) (3 / 2) := by
  intro L L'
  have hp : L.Perm L' := blockRow_perm_capRow T
  obtain ⟨hx, hy⟩ := idxOf_capRow c
  have hy2 : L'.idxOf (c, false) % 2 ≠ 0 := by
    simp only [L']
    omega
  set x : T.Simplex 2 × Bool := (c, true)
  set y : T.Simplex 2 × Bool := (c, false)
  replace hx : L'.idxOf x % 2 = 0 := hx
  obtain ⟨eu, ev⟩ := strandDisc_rev m
  have hu := abs_strandDisc_fst_le m
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) hu
  obtain ⟨v0, v1⟩ := abs_le.1 (abs_strandDisc_le m).2
  obtain ⟨-, l1⟩ := legHeight_one_mem (holeOf L x) hu
  obtain ⟨-, k1⟩ := legHeight_one_mem (holeOf L y) (abs_strandDisc_fst_le m.rev)
  have hmir : archStrand strandDisc L' y m.rev = archStrand strandDisc L' x m := archStrand_mirror
      isStrandPlacement_strandDisc hx hy m
  have hry : archRadius (L'.idxOf y) (strandDisc m.rev).1 =
      archRadius (L'.idxOf x) (strandDisc m).1 := by
    rw [eu, archRadius, archRadius, if_neg hy2, if_pos hx, sub_eq_add_neg]
  have h25 := twentyFive_le_stepStart L'.length
  have eJ : joinHeight L' = stepStart L'.length + 1 := rfl
  have eH : archHeight L' = stepStart L'.length + 16 := rfl
  have branch := fun t hlow => archStrand_eq_legStrand hp (x := x) (y := y) hx hy m (t := t) hlow
  have routeY : ∀ s t, routeParameter L L' y s (strandDisc m.rev).1 (strandDisc m.rev).2 = t →
      routePoint L L' y s (strandDisc m.rev).1 (strandDisc m.rev).2 =
        if 1 ≤ t then legStrand strandDisc L L' y m.rev
          (archHeight L' - archRadius (L'.idxOf x) (strandDisc m).1 * t)
        else archStrand strandDisc L' x m t := by
    intro s t e
    rw [← hmir, routePoint, if_neg hy2, e, ← hry]
    rfl
  have share : ∀ t, -((archHeight L' - (joinHeight L' + (strandDisc m).2 / 4)) /
        archRadius (L'.idxOf x) (strandDisc m).1) ≤ t →
      t < (archHeight L' - legHeight (holeOf L y) 1 (strandDisc m.rev).1) /
        archRadius (L'.idxOf x) (strandDisc m).1 →
      ∃ s ∈ Ioc (1 : ℝ) 2,
        routeParameter L L' y s (strandDisc m.rev).1 (strandDisc m.rev).2 = t := by
    rw [← hry, ← ev]
    exact fun t => exists_share m.rev
  set r := archRadius (L'.idxOf x) (strandDisc m).1
  set H := archHeight L'
  set l := legHeight (holeOf L x) 1 (strandDisc m).1
  set k := legHeight (holeOf L y) 1 (strandDisc m.rev).1
  set J := joinHeight L' + (strandDisc m).2 / 4
  have hr0 : 0 < r := by linarith
  have eJv : J = joinHeight L' + (strandDisc m).2 / 4 := rfl
  have hJ : J ∈ Icc (stepStart L'.length + 63 / 64) (stepStart L'.length + 65 / 64) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨J0, J1⟩ := hJ
  -- membership in the intervals of the two legs and of the arch
  have inX : ∀ h, l < h → h < H - r → h ∈ legInterval L L' x m := fun h a b => ⟨a, b⟩
  have inY : ∀ h, k < h → h < H - r → h ∈ legInterval L L' y m.rev := fun h a b =>
    ⟨a, by rw [hry]; exact b⟩
  refine Subset.antisymm (union_subset ?_ ?_) (union_subset (union_subset ?_ ?_) ?_)
  · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine .inl (.inl ⟨l + (s - 1) * (J - l), inX _ ?_ ?_, ?_⟩)
    · exact lt_add_of_pos_right _ (mul_pos (by linarith) (by linarith))
    · linarith [mul_le_of_le_one_left (by linarith : 0 ≤ J - l) (by linarith : s - 1 ≤ 1)]
    · simp only [routePoint, if_pos hx, legStrand]
      congr 1
      ring
  · rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
    set t := routeParameter L L' y s (strandDisc m.rev).1 (strandDisc m.rev).2 with ht
    have et : r * t = (2 - s) * (H - k) - (s - 1) * (H - J) := by
      rw [ht, routeParameter, hry, ev, eJv]
      field_simp
      ring
    have hlt : r * t < H - k := by
      rw [et]
      nlinarith [mul_pos (sub_pos.2 hs1) (by linarith : 0 < 2 * H - k - J)]
    have hge : -(H - J) ≤ r * t := by
      rw [et]
      nlinarith [mul_nonneg (sub_nonneg.2 hs2) (by linarith : 0 ≤ 2 * H - k - J)]
    show routePoint L L' y s _ _ ∈ _
    rw [routeY s t rfl]
    rcases lt_trichotomy t 1 with h1 | h1 | h1
    · rw [if_neg (not_le.2 h1)]
      rcases lt_or_ge (-(3 / 2)) t with h | h
      · exact .inr ⟨t, ⟨h, by linarith⟩, rfl⟩
      · have := mul_le_mul_of_nonneg_left h hr0.le
        have hlow : stepStart L'.length ≤ H - r * |t| := by
          rw [abs_of_nonpos (by linarith)]
          linarith
        exact .inl (.inl ⟨H + r * t, inX _ (by linarith) (by linarith),
          ((branch t hlow).1 (by linarith)).symm⟩)
    · rw [if_pos h1.ge, ← (branch t (by rw [h1, abs_one]; linarith)).2 h1.ge]
      exact .inr ⟨t, ⟨by linarith, by linarith⟩, rfl⟩
    · rw [if_pos h1.le]
      have := mul_lt_mul_of_pos_left h1 hr0
      exact .inl (.inr ⟨_, inY _ (by linarith) (by linarith), rfl⟩)
  · rintro _ ⟨h, ⟨hl, hh⟩, rfl⟩
    replace hl : l < h := hl
    replace hh : h < H - r := hh
    rcases le_or_gt h J with hJh | hJh
    · refine .inl ⟨1 + (h - l) / (J - l), ⟨?_, ?_⟩, ?_⟩
      · exact lt_add_of_pos_right _ (div_pos (by linarith) (by linarith))
      · linarith [(div_le_one (by linarith : 0 < J - l)).2 (by linarith : h - l ≤ J - l)]
      · simp only [routePoint, if_pos hx, legStrand]
        congr 1
        have : J - l ≠ 0 := by linarith
        field_simp
        ring
    · set t := (h - H) / r with ht
      have hrt : r * t = h - H := mul_div_cancel₀ _ hr0.ne'
      have ht1 : t < -1 := by rw [ht, div_lt_iff₀ hr0]; linarith
      obtain ⟨s, hs, e⟩ := share t
        (by rw [neg_le, ← neg_div, div_le_div_iff_of_pos_right hr0]; linarith)
        (by rw [ht, div_lt_div_iff_of_pos_right hr0]; linarith)
      refine .inr ⟨s, hs, ?_⟩
      show routePoint L L' y s _ _ = _
      have hlow : stepStart L'.length ≤ H - r * |t| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [routeY s t e, if_neg (by linarith), (branch t hlow).1 ht1.le,
        show H + r * t = h by linarith]
  · rintro _ ⟨h, ⟨hl, hh⟩, rfl⟩
    replace hl : k < h := hl
    replace hh : h < H - r := by rwa [hry] at hh
    set t := (H - h) / r with ht
    have ht1 : 1 < t := by rw [ht, one_lt_div hr0]; linarith
    have hb : 0 ≤ (H - J) / r := div_nonneg (by linarith) hr0.le
    obtain ⟨s, hs, e⟩ := share t (by linarith)
      (by rw [ht, div_lt_div_iff_of_pos_right hr0]; linarith)
    refine .inr ⟨s, hs, ?_⟩
    show routePoint L L' y s _ _ = _
    rw [routeY s t e, if_pos ht1.le, ht, mul_div_cancel₀ _ hr0.ne', sub_sub_cancel]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hb : 3 / 2 ≤ (H - J) / r := by rw [le_div_iff₀ hr0]; linarith
    have ha : 3 / 2 ≤ (H - k) / r := by rw [le_div_iff₀ hr0]; linarith
    obtain ⟨s, hs, e⟩ := share t (by linarith) (by linarith)
    refine .inr ⟨s, hs, ?_⟩
    show routePoint L L' y s _ _ = _
    rw [routeY s t e]
    split_ifs with h1
    · have := mul_lt_mul_of_pos_left ht1 hr0
      exact ((branch t (by rw [abs_of_nonneg (by linarith)]; linarith)).2 h1).symm
    · rfl

end Canon.ChainMail

end
