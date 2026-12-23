/-
The trivial arc at the left edge of the bigon and its reflection.
-/
import Canon.Lemmas.Skein.BigonStrandExchange
import Canon.Lemmas.Skein.BigonCapValue

/-!
# The reflected trivial arc of the bigon

The bigon is the strip `[0, 1] × ℝ`.  Its left edge is oriented downwards, so a trivial arc at
the left edge with its ends in positive order has its higher end below its lower end: this is
the arc `Skein.Bigon.returnCapTangle`, the image of the standard trivial arc under the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)`.  The arc `Skein.Bigon.reflectedCapTangle` stands over
the same curve with the heights reversed: its ends are in negative order.

## Main definitions and statements

* `Skein.Bigon.returnCapTangle τ`, `Skein.Bigon.reflectedCapTangle τ`: the two arcs, with their
  points and the points of their ends.
* `Skein.Bigon.returnCapTangle_bands`, `Skein.Bigon.returnCapTangle_ends`,
  `Skein.Bigon.reflectedCapTangle_bands`, `Skein.Bigon.reflectedCapTangle_ends`: the two arcs
  are the images of the standard trivial arc under the chart, the heights being kept for the
  first and reversed by `h ↦ 1 - h` for the second.
* `Skein.Bigon.isTrivialArcUnion_returnCapTangle`: the first is a trivial arc.
* `Skein.Bigon.isotopic_joinedTangle_returnCapTangle`,
  `Skein.Bigon.isotopic_joinedTangle_reflectedCapTangle`: the arc joining the left ends of two
  parallel arcs of the bigon is isotopic to the first arc when the left end over `y = 0` is the
  higher one, and to the second otherwise.
* `Skein.Bigon.mk_returnCapTangle_pos_neg`, `Skein.Bigon.mk_returnCapTangle_neg_pos`,
  `Skein.Bigon.mk_returnCapTangle_same`: the values `r⁻¹`, `-r⁻⁵` and `0` of the trivial arc.
* `Skein.Bigon.mk_reflectedCapTangle_pos_neg`, `Skein.Bigon.mk_reflectedCapTangle_same`: the
  values `-r⁵` and `0` of the reflected trivial arc.

## Proof of the value of the reflected arc

The state exchange relation at the right edge (`Skein.Bigon.mk_levelTangle_pos_neg`) writes the
arc that joins the left ends of two parallel arcs through two pairs of parallel arcs; the skein
relation (`Skein.Bigon.mk_levelTangle_flat`) exchanges the heights of the left ends of such a
pair, up to two caps; and the state exchange relation for the pairs with exchanged heights
gives back the trivial arc.  The caps are trivial arcs, one of them with the states `-` and
`+` (`Skein.Bigon.mk_rightCapTangle_neg_pos`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

variable {L : Type*}

/-! ### Arcs at the left edge -/

/-- The curve `t ↦ (t (1 - t) / (1 + t (1 - t)), t)` of the strip, which leaves the left edge at
the point `(0, 0)` and returns to it at the point `(0, 1)`, is the middle line of the ribbon of a
tangle for every smooth height function whose values at the two ends differ by more than
`1 / 2`. -/
theorem isRibbonFamily_leftArc {H : ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H (Icc 0 1))
    (h : 1 / 2 < |H 0 - H 1|) :
    IsRibbonFamily (fun _ : Fin 1 => capX 0) (fun _ t => t) (fun _ => H) where
  contDiffOn_fst := fun _ => isRibbonFamily_cap.contDiffOn_fst 0
  contDiffOn_snd := fun _ => contDiffOn_id
  contDiffOn_height := fun _ => hH
  mem_Icc := fun _ => isRibbonFamily_cap.mem_Icc 0
  boundary_iff := fun _ => isRibbonFamily_cap.boundary_iff 0
  velocity := fun _ t _ => Or.inr ⟨1, one_ne_zero, hasDerivWithinAt_id t _⟩
  separated := fun _ _ _ _ _ _ _ e2 => Or.inl ⟨Subsingleton.elim _ _, e2⟩
  ends_separated := by
    intro j j' t ht t' ht' _
    by_cases htt : t = t'
    · exact Or.inl ⟨Subsingleton.elim _ _, htt⟩
    · right
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact absurd rfl htt
      · exact h
      · rw [abs_sub_comm]
        exact h
      · exact absurd rfl htt

/-- The trivial arc at the left edge of the bigon: the ribbon over the curve
`t ↦ (t (1 - t) / (1 + t (1 - t)), t)` with its middle line at the height `1 - t`.  Its end over
the point `(0, 0)`, at the height `1`, has the label `τ false`; its end over the point `(0, 1)`,
at the height `0`, has the label `τ true`. -/
def returnCapTangle (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle _ _ _ (isRibbonFamily_leftArc (H := fun t => 1 - t)
    (ContDiff.contDiffOn (by fun_prop)) (by norm_num)) fun _ => τ

/-- The reflected trivial arc at the left edge of the bigon: the ribbon over the curve
`t ↦ (t (1 - t) / (1 + t (1 - t)), t)` with its middle line at the height `t`.  Its end over the
point `(0, 0)`, at the height `0`, has the label `τ false`; its end over the point `(0, 1)`, at
the height `1`, has the label `τ true`. -/
def reflectedCapTangle (τ : Bool → L) : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle _ _ _ (isRibbonFamily_leftArc (H := fun t => t) contDiffOn_id (by norm_num))
    fun _ => τ

/-- The points of the trivial arc at the left edge. -/
theorem mem_returnCapTangle_bands (τ : Bool → L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (returnCapTangle τ).1.1 ↔
      q.1.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1.1 : ℝ) = capX 0 q.1.2 ∧ |q.2 - (1 - q.1.2)| ≤ 1 / 4 := by
  rw [returnCapTangle, mem_ribbonTangle_bands]
  constructor
  · rintro ⟨-, t, ht, e1, e2, e3⟩
    rw [e2]
    exact ⟨ht, e1, e3⟩
  · rintro ⟨ht, e1, e3⟩
    exact ⟨0, _, ht, e1, rfl, e3⟩

/-- The points of the reflected trivial arc at the left edge. -/
theorem mem_reflectedCapTangle_bands (τ : Bool → L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (reflectedCapTangle τ).1.1 ↔
      q.1.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1.1 : ℝ) = capX 0 q.1.2 ∧ |q.2 - q.1.2| ≤ 1 / 4 := by
  rw [reflectedCapTangle, mem_ribbonTangle_bands]
  constructor
  · rintro ⟨-, t, ht, e1, e2, e3⟩
    rw [e2]
    exact ⟨ht, e1, e3⟩
  · rintro ⟨ht, e1, e3⟩
    exact ⟨0, _, ht, e1, rfl, e3⟩

/-- The points of the ends of the trivial arc at the left edge with the label `l`: the end over
`(0, 0)` at the heights `[3/4, 5/4]` and the end over `(0, 1)` at the heights `[-1/4, 1/4]`. -/
theorem mem_returnCapTangle_ends (τ : Bool → L) (l : L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (returnCapTangle τ).1.2 l ↔
      (τ false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 0 ∧ |q.2 - 1| ≤ 1 / 4) ∨
      (τ true = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 1 ∧ |q.2| ≤ 1 / 4) := by
  rw [returnCapTangle, mem_ribbonTangle_ends]
  norm_num [capX_zero]

/-- The points of the ends of the reflected trivial arc at the left edge with the label `l`:
the end over `(0, 0)` at the heights `[-1/4, 1/4]` and the end over `(0, 1)` at the heights
`[3/4, 5/4]`. -/
theorem mem_reflectedCapTangle_ends (τ : Bool → L) (l : L) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (reflectedCapTangle τ).1.2 l ↔
      (τ false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 0 ∧ |q.2| ≤ 1 / 4) ∨
      (τ true = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 1 ∧ |q.2 - 1| ≤ 1 / 4) := by
  rw [reflectedCapTangle, mem_ribbonTangle_ends]
  norm_num [capX_zero]

/-! ### The chart of the left edge -/

/-- A point of the thickened strip lies in the image of a set `A` of the thickened half-plane
under the chart `(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` of the left edge, with the heights
changed by `f`, exactly when it does not lie over the right edge and its height is the image
of a height `h` such that the point with the coordinates `x₀ = x / (1 - x)`, `x₁ = 2 y - 1` and
the height `h` lies in `A`. -/
theorem mem_image_leftChart_iff (f : ℝ → ℝ) (A : Set (EuclideanHalfSpace 2 × ℝ))
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (leftChart (1 / 2) (1 / 2)) f '' A ↔
      (q.1.1 : ℝ) < 1 ∧ ∃ h, f h = q.2 ∧
        (HalfPlaneBand.pt (q.1.1 / (1 - q.1.1)) (2 * q.1.2 - 1), h) ∈ A := by
  constructor
  · rintro ⟨⟨x, h⟩, hA, rfl⟩
    have h0 : 0 ≤ x.1 0 := x.2
    have hpos : 0 < 1 + x.1 0 := by linarith
    have e1 : ((leftChart (1 / 2) (1 / 2) x).1 : ℝ) = x.1 0 / (1 + x.1 0) :=
      leftChart_fst_coe _ _ x
    have e2 : (leftChart (1 / 2) (1 / 2) x).2 = 1 / 2 * x.1 1 + 1 / 2 := rfl
    refine ⟨?_, h, rfl, ?_⟩
    · show ((leftChart (1 / 2) (1 / 2) x).1 : ℝ) < 1
      rw [e1, div_lt_one hpos]
      linarith
    · show (HalfPlaneBand.pt (((leftChart (1 / 2) (1 / 2) x).1 : ℝ) /
          (1 - ((leftChart (1 / 2) (1 / 2) x).1 : ℝ))) (2 * (leftChart (1 / 2) (1 / 2) x).2 - 1),
            h) ∈ A
      have e3 : x.1 0 / (1 + x.1 0) / (1 - x.1 0 / (1 + x.1 0)) = x.1 0 := by
        field_simp
        ring
      have e4 : 2 * (1 / 2 * x.1 1 + 1 / 2) - 1 = x.1 1 := by ring
      rw [e1, e2, e3, e4, HalfPlaneArc.pt_val_self]
      exact hA
  · rintro ⟨hlt, h, hf, hA⟩
    have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
    have hpos : (0 : ℝ) < 1 - q.1.1 := by linarith
    have ha : 0 ≤ (q.1.1 : ℝ) / (1 - q.1.1) := div_nonneg h0 hpos.le
    refine ⟨_, hA, Prod.ext (Prod.ext (Subtype.ext ?_) ?_) hf⟩
    · show ((leftChart (1 / 2) (1 / 2) (HalfPlaneBand.pt _ _)).1 : ℝ) = q.1.1
      rw [leftChart_fst_coe, HalfPlaneBand.pt_val_zero, max_eq_left ha]
      field_simp
      ring
    · show 1 / 2 * (HalfPlaneBand.pt _ _).1 1 + 1 / 2 = q.1.2
      rw [HalfPlaneBand.pt_val_one]
      ring

/-- The standard trivial arc in the coordinates of the chart of the left edge. -/
theorem mem_returnArc_pt {x y h : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1), h) ∈ returnArc ↔
      y ∈ Icc (0 : ℝ) 1 ∧ x = capX 0 y ∧ |h - (1 - y)| ≤ 1 / 4 := by
  have hpos : 0 < 1 - x := by linarith
  have ha : 0 ≤ x / (1 - x) := div_nonneg hx0 hpos.le
  have e0 : (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 0 = x / (1 - x) := by
    rw [HalfPlaneBand.pt_val_zero, max_eq_left ha]
  have e1 : (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 1 = 2 * y - 1 :=
    HalfPlaneBand.pt_val_one _ _
  show 4 * (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 0 =
      1 - (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 1 ^ 2 ∧
    |h - (1 - (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 1) / 2| ≤ 1 / 4 ↔ _
  have e2 : (1 - (2 * y - 1)) / 2 = 1 - y := by ring
  rw [e0, e1, e2, capX_zero]
  constructor
  · rintro ⟨heq, hh⟩
    have hw : x / (1 - x) = y * (1 - y) := by linarith
    have hw0 : 0 ≤ y * (1 - y) := hw ▸ ha
    have hy : y ∈ Icc (0 : ℝ) 1 := by
      constructor
      · by_contra hy
        nlinarith [not_le.1 hy]
      · by_contra hy
        nlinarith [not_le.1 hy]
    refine ⟨hy, ?_, hh⟩
    rw [div_eq_iff hpos.ne'] at hw
    rw [eq_div_iff (by linarith)]
    linarith
  · rintro ⟨hy, hxy, hh⟩
    have hw0 : 0 ≤ y * (1 - y) := mul_nonneg hy.1 (by linarith [hy.2])
    refine ⟨?_, hh⟩
    rw [eq_div_iff (by linarith)] at hxy
    have hw : x / (1 - x) = y * (1 - y) := by
      rw [div_eq_iff hpos.ne']
      linarith
    rw [hw]
    ring

/-- The upper end in the coordinates of the chart of the left edge. -/
theorem mem_upperEnd_pt {x y h : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1), h) ∈ upperEnd ↔
      x = 0 ∧ y = 0 ∧ |h - 1| ≤ 1 / 4 := by
  have hpos : 0 < 1 - x := by linarith
  have ha : 0 ≤ x / (1 - x) := div_nonneg hx0 hpos.le
  show (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 0 = 0 ∧
    (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 1 = -1 ∧ |h - 1| ≤ 1 / 4 ↔ _
  rw [HalfPlaneBand.pt_val_zero, max_eq_left ha, HalfPlaneBand.pt_val_one, div_eq_zero_iff]
  constructor
  · rintro ⟨h0 | h0, h1, hh⟩
    · exact ⟨h0, by linarith, hh⟩
    · linarith
  · rintro ⟨rfl, rfl, hh⟩
    exact ⟨Or.inl rfl, by norm_num, hh⟩

/-- The lower end in the coordinates of the chart of the left edge. -/
theorem mem_lowerEnd_pt {x y h : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1), h) ∈ lowerEnd ↔
      x = 0 ∧ y = 1 ∧ |h| ≤ 1 / 4 := by
  have hpos : 0 < 1 - x := by linarith
  have ha : 0 ≤ x / (1 - x) := div_nonneg hx0 hpos.le
  show (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 0 = 0 ∧
    (HalfPlaneBand.pt (x / (1 - x)) (2 * y - 1)).1 1 = 1 ∧ |h| ≤ 1 / 4 ↔ _
  rw [HalfPlaneBand.pt_val_zero, max_eq_left ha, HalfPlaneBand.pt_val_one, div_eq_zero_iff]
  constructor
  · rintro ⟨h0 | h0, h1, hh⟩
    · exact ⟨h0, by linarith, hh⟩
    · linarith
  · rintro ⟨rfl, rfl, hh⟩
    exact ⟨Or.inl rfl, by norm_num, hh⟩

/-- The left cap curve stays away from the right edge. -/
theorem capX_zero_lt_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : capX 0 t < 1 := by
  have hw := (mul_one_sub_mem_Icc ht).1
  rw [capX_zero, div_lt_one (by linarith)]
  linarith

/-- The trivial arc at the left edge is the image of the standard trivial arc under the chart
`(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` of the left edge, the heights being kept. -/
theorem returnCapTangle_bands (τ : Bool → L) :
    (returnCapTangle τ).1.1 = Prod.map (leftChart (1 / 2) (1 / 2)) id '' returnArc := by
  ext q
  have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
  rw [mem_returnCapTangle_bands, mem_image_leftChart_iff]
  constructor
  · rintro ⟨hy, hx, hh⟩
    have hlt : (q.1.1 : ℝ) < 1 := hx ▸ capX_zero_lt_one hy
    exact ⟨hlt, q.2, rfl, (mem_returnArc_pt h0 hlt).2 ⟨hy, hx, hh⟩⟩
  · rintro ⟨hlt, h, rfl, hA⟩
    exact (mem_returnArc_pt h0 hlt).1 hA

/-- The reflected trivial arc at the left edge is the image of the standard trivial arc under
the chart `(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` of the left edge, with the heights reversed
by `h ↦ 1 - h`. -/
theorem reflectedCapTangle_bands (τ : Bool → L) :
    (reflectedCapTangle τ).1.1 =
      Prod.map (leftChart (1 / 2) (1 / 2)) (fun h => 1 - h) '' returnArc := by
  ext q
  have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
  rw [mem_reflectedCapTangle_bands, mem_image_leftChart_iff]
  constructor
  · rintro ⟨hy, hx, hh⟩
    have hlt : (q.1.1 : ℝ) < 1 := hx ▸ capX_zero_lt_one hy
    refine ⟨hlt, 1 - q.2, sub_sub_cancel _ _, (mem_returnArc_pt h0 hlt).2 ⟨hy, hx, ?_⟩⟩
    rw [abs_sub_comm]
    have e : 1 - q.1.2 - (1 - q.2) = q.2 - q.1.2 := by ring
    rw [e]
    exact hh
  · rintro ⟨hlt, h, hf, hA⟩
    obtain ⟨hy, hx, hh⟩ := (mem_returnArc_pt h0 hlt).1 hA
    refine ⟨hy, hx, ?_⟩
    rw [← hf, abs_sub_comm]
    have e : q.1.2 - (1 - h) = h - (1 - q.1.2) := by ring
    rw [e]
    exact hh

/-- The ends of the trivial arc at the left edge are the images of the upper end, with the
label `τ false`, and of the lower end, with the label `τ true`, under the chart of the left
edge, the heights being kept. -/
theorem returnCapTangle_ends (τ : Bool → L) :
    (returnCapTangle τ).1.2 = addEnds (fun _ => ∅)
      (Prod.map (leftChart (1 / 2) (1 / 2)) id '' upperEnd)
      (Prod.map (leftChart (1 / 2) (1 / 2)) id '' lowerEnd) (τ false) (τ true) := by
  funext l
  ext q
  have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
  rw [mem_returnCapTangle_ends]
  simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or,
    mem_image_leftChart_iff]
  constructor
  · rintro (⟨hl, e1, e2, hh⟩ | ⟨hl, e1, e2, hh⟩)
    · have hlt : (q.1.1 : ℝ) < 1 := by linarith
      exact Or.inl ⟨⟨hlt, q.2, rfl, (mem_upperEnd_pt h0 hlt).2 ⟨e1, e2, hh⟩⟩, hl⟩
    · have hlt : (q.1.1 : ℝ) < 1 := by linarith
      exact Or.inr ⟨⟨hlt, q.2, rfl, (mem_lowerEnd_pt h0 hlt).2 ⟨e1, e2, hh⟩⟩, hl⟩
  · rintro (⟨⟨hlt, h, rfl, hA⟩, hl⟩ | ⟨⟨hlt, h, rfl, hA⟩, hl⟩)
    · exact Or.inl ⟨hl, (mem_upperEnd_pt h0 hlt).1 hA⟩
    · exact Or.inr ⟨hl, (mem_lowerEnd_pt h0 hlt).1 hA⟩

/-- The ends of the reflected trivial arc at the left edge are the images of the upper end,
with the label `τ false`, and of the lower end, with the label `τ true`, under the chart of the
left edge with the heights reversed by `h ↦ 1 - h`: the image of the upper end is the lower of
the two. -/
theorem reflectedCapTangle_ends (τ : Bool → L) :
    (reflectedCapTangle τ).1.2 = addEnds (fun _ => ∅)
      (Prod.map (leftChart (1 / 2) (1 / 2)) (fun h => 1 - h) '' upperEnd)
      (Prod.map (leftChart (1 / 2) (1 / 2)) (fun h => 1 - h) '' lowerEnd) (τ false)
      (τ true) := by
  funext l
  ext q
  have h0 : (0 : ℝ) ≤ q.1.1 := q.1.1.2.1
  rw [mem_reflectedCapTangle_ends]
  simp only [addEnds, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or,
    mem_image_leftChart_iff]
  constructor
  · rintro (⟨hl, e1, e2, hh⟩ | ⟨hl, e1, e2, hh⟩)
    · have hlt : (q.1.1 : ℝ) < 1 := by linarith
      refine Or.inl ⟨⟨hlt, 1 - q.2, sub_sub_cancel _ _,
        (mem_upperEnd_pt h0 hlt).2 ⟨e1, e2, ?_⟩⟩, hl⟩
      have e : 1 - q.2 - 1 = -q.2 := by ring
      rw [e, abs_neg]
      exact hh
    · have hlt : (q.1.1 : ℝ) < 1 := by linarith
      refine Or.inr ⟨⟨hlt, 1 - q.2, sub_sub_cancel _ _,
        (mem_lowerEnd_pt h0 hlt).2 ⟨e1, e2, ?_⟩⟩, hl⟩
      rw [abs_sub_comm]
      exact hh
  · rintro (⟨⟨hlt, h, hf, hA⟩, hl⟩ | ⟨⟨hlt, h, hf, hA⟩, hl⟩)
    · obtain ⟨e1, e2, hh⟩ := (mem_upperEnd_pt h0 hlt).1 hA
      refine Or.inl ⟨hl, e1, e2, ?_⟩
      rw [← hf]
      have e : 1 - h = -(h - 1) := by ring
      rw [e, abs_neg]
      exact hh
    · obtain ⟨e1, e2, hh⟩ := (mem_lowerEnd_pt h0 hlt).1 hA
      refine Or.inr ⟨hl, e1, e2, ?_⟩
      rw [← hf]
      have e : 1 - h - 1 = -h := by ring
      rw [e, abs_neg]
      exact hh

/-- The trivial arc at the left edge of the bigon is the empty tangle together with a trivial
arc, whose higher end has the label `τ false` and whose lower end has the label `τ true`: the
chart is `(x₀, x₁) ↦ (x₀ / (1 + x₀), (x₁ + 1) / 2)` and the heights are not changed. -/
theorem isTrivialArcUnion_returnCapTangle (τ : Bool → L) :
    StatedTangle.IsTrivialArcUnion orientation (τ false) (τ true)
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
      (returnCapTangle τ) := by
  refine ⟨leftChart (1 / 2) (1 / 2), id, isOrientedHalfDisc_leftChart (by norm_num) _,
    ⟨contDiff_id, fun h => by simp⟩, disjoint_empty _, fun p hp => absurd hp (notMem_empty p),
    ?_, returnCapTangle_ends τ⟩
  rw [returnCapTangle_bands]
  exact (empty_union _).symm

/-! ### The arc joining two strands, up to isotopy -/

/-- The derivative of the first coordinate of the left cap curve. -/
theorem hasDerivAt_capX_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (capX 0) ((1 - 2 * t) / (1 + t * (1 - t)) ^ 2) t := by
  have hw := (mul_one_sub_mem_Icc ht).1
  have hne : 1 + t * (1 - t) ≠ 0 := by linarith
  have a1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
  have hnum : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - t) + t * -1) t :=
    a1.mul (a1.const_sub 1)
  have h : HasDerivAt (capX 0) (((1 * (1 - t) + t * -1) * (1 + t * (1 - t)) -
      t * (1 - t) * (1 * (1 - t) + t * -1)) / (1 + t * (1 - t)) ^ 2) t :=
    hnum.div (hnum.const_add 1) hne
  have e : ((1 * (1 - t) + t * -1) * (1 + t * (1 - t)) -
      t * (1 - t) * (1 * (1 - t) + t * -1)) / (1 + t * (1 - t)) ^ 2 =
      (1 - 2 * t) / (1 + t * (1 - t)) ^ 2 := by
    congr 1
    ring
  rwa [e] at h

/-- **The arc joining two strands and the arcs at the left edge.**  A stage of the straight-line
homotopy from the arc that joins the left ends of two strands to the ribbon over the left cap
curve with a height function `H₁` is the ribbon of a tangle, when the two homotopic arcs have
their ends in the same order of heights. -/
theorem isRibbonFamily_joined_segment {hl : Fin 2 → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    {H₁ : ℝ → ℝ} (hH : ContDiffOn ℝ ∞ H₁ (Icc 0 1))
    (hends : (hl 1 + 1 / 2 < hl 0 ∧ H₁ 1 + 1 / 2 < H₁ 0) ∨
      (hl 0 + 1 / 2 < hl 1 ∧ H₁ 0 + 1 / 2 < H₁ 1)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsRibbonFamily (fun (_ : Fin 1) t => (1 - u) * capArcX t + u * capX 0 t)
      (fun _ t => (1 - u) * capArcY t + u * t)
      (fun _ t => (1 - u) * joinedHeight hl t + u * H₁ t) := by
  have hgap : 1 / 2 < |H₁ 0 - H₁ 1| := by
    rw [lt_abs]
    rcases hends with ⟨-, h⟩ | ⟨-, h⟩
    · left
      linarith
    · right
      linarith
  refine isRibbonFamily_segment (isRibbonFamily_joined hL) (isRibbonFamily_leftArc hH hgap) hu
    (fun _ => ?_) (fun _ => ?_) ?_ ?_ ?_
  · show capArcX 0 = capX 0 0
    rw [capArcX_zero, capX_zero]
    norm_num
  · show capArcX 1 = capX 0 1
    rw [capArcX_one, capX_zero]
    norm_num
  · intro _ t ht
    by_cases hhalf : t = 1 / 2
    · right
      obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_capArcY_half
      rw [hhalf]
      refine ⟨(1 - u) * d + u * 1, ?_,
        ((hder.const_mul (1 - u)).add ((hasDerivAt_id (1 / 2 : ℝ)).const_mul u)).hasDerivWithinAt⟩
      have h1 : 0 ≤ (1 - u) * d := mul_nonneg (sub_nonneg.2 hu.2) hd.le
      rcases le_or_gt u (1 / 2) with hle | hgt
      · have h2 : 0 < (1 - u) * d := mul_pos (by linarith) hd
        linarith [hu.1]
      · linarith
    · left
      have hw := (mul_one_sub_mem_Icc ht).1
      have hpos : 0 < (1 + t * (1 - t)) ^ 2 := by positivity
      refine ⟨(1 - u) * (8 / 5 * (1 - 2 * t)) + u * ((1 - 2 * t) / (1 + t * (1 - t)) ^ 2), ?_,
        (((hasDerivAt_capArcX t).const_mul (1 - u)).add
          ((hasDerivAt_capX_zero ht).const_mul u)).hasDerivWithinAt⟩
      have e : (1 - u) * (8 / 5 * (1 - 2 * t)) + u * ((1 - 2 * t) / (1 + t * (1 - t)) ^ 2) =
          (1 - 2 * t) * ((1 - u) * (8 / 5) + u / (1 + t * (1 - t)) ^ 2) := by ring
      rw [e]
      refine mul_ne_zero (fun h => hhalf (by linarith)) (ne_of_gt ?_)
      have h1 : 0 ≤ (1 - u) * (8 / 5) := mul_nonneg (sub_nonneg.2 hu.2) (by norm_num)
      have h2 : 0 ≤ u / (1 + t * (1 - t)) ^ 2 := div_nonneg hu.1 hpos.le
      rcases le_or_gt u (1 / 2) with hle | hgt
      · have h3 : 0 < (1 - u) * (8 / 5) := mul_pos (by linarith) (by norm_num)
        linarith
      · have h3 : 0 < u / (1 + t * (1 - t)) ^ 2 := div_pos (by linarith) hpos
        linarith
  · intro j j' t ht t' ht' e0 e1
    refine Or.inl ⟨Subsingleton.elim _ _, ?_⟩
    have hw := (mul_one_sub_mem_Icc ht).1
    have hw' := (mul_one_sub_mem_Icc ht').1
    have hmono : ∀ {w w' : ℝ}, 0 ≤ w → 0 ≤ w' → w < w' →
        (1 - u) * (8 / 5 * w) + u * (w / (1 + w)) <
          (1 - u) * (8 / 5 * w') + u * (w' / (1 + w')) := by
      intro w w' h0 h0' hlt
      refine convex_lt hu (by linarith) ?_
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have e0' : (1 - u) * (8 / 5 * (t * (1 - t))) + u * (t * (1 - t) / (1 + t * (1 - t))) =
        (1 - u) * (8 / 5 * (t' * (1 - t'))) + u * (t' * (1 - t') / (1 + t' * (1 - t'))) := e0
    have hww : t * (1 - t) = t' * (1 - t') := by
      rcases lt_trichotomy (t * (1 - t)) (t' * (1 - t')) with h | h | h
      · exact absurd e0' (hmono hw hw' h).ne
      · exact h
      · exact absurd e0' (hmono hw' hw h).ne'
    have hprod : (t - t') * (1 - t - t') = 0 := by linarith
    rcases mul_eq_zero.1 hprod with h | h
    · linarith
    · have et : t' = 1 - t := by linarith
      rw [et, capArcY_one_sub] at e1
      have hY : (1 - u) * capArcY t + u * t = 1 / 2 := by linarith
      have hc : (1 - u) * (1 / 2 : ℝ) + u * (1 / 2) = 1 / 2 := by ring
      rcases lt_trichotomy t (1 / 2) with h1 | h1 | h1
      · have := convex_lt hu (capArcY_lt_half h1) h1
        linarith
      · linarith
      · have := convex_lt hu (half_lt_capArcY h1) h1
        linarith
  · intro j j' t ht t' ht' _
    by_cases htt : t = t'
    · exact Or.inl ⟨Subsingleton.elim _ _, htt⟩
    · right
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact absurd rfl htt
      · rw [joinedHeight_zero, joinedHeight_one]
        exact half_lt_abs_segment_sub hu hends
      · rw [joinedHeight_zero, joinedHeight_one]
        exact half_lt_abs_segment_sub hu hends.symm
      · exact absurd rfl htt

/-- The arc that joins the left ends of two strands, of which the one over `y = 0` is the
higher one, is isotopic to the trivial arc at the left edge. -/
theorem isotopic_joinedTangle_returnCapTangle (τ : Bool → L) :
    (joinedTangle separated_twist₂ τ).IsotopicB (returnCapTangle τ) :=
  isotopic_ribbonTangle_segment _ _ (fun _ hu =>
    isRibbonFamily_joined_segment separated_twist₂
      (H₁ := fun t => 1 - t) (ContDiff.contDiffOn (by fun_prop))
      (Or.inl ⟨by norm_num, by norm_num⟩) hu) _

/-- The arc that joins the left ends of two strands, of which the one over `y = 1` is the
higher one, is isotopic to the reflected trivial arc at the left edge. -/
theorem isotopic_joinedTangle_reflectedCapTangle (τ : Bool → L) :
    (joinedTangle separated_flat₂ τ).IsotopicB (reflectedCapTangle τ) :=
  isotopic_ribbonTangle_segment _ _ (fun _ hu =>
    isRibbonFamily_joined_segment separated_flat₂ (H₁ := fun t => t) contDiffOn_id
      (Or.inr ⟨by norm_num, by norm_num⟩) hu) _

/-! ### The classes of the two arcs -/

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The trivial arc at the left edge of the bigon with the state `+` on its higher end, over
`(0, 0)`, and the state `-` on its lower end, over `(0, 1)`, has the value `r⁻¹`. -/
theorem mk_returnCapTangle_pos_neg (τ : Bool → ℤˣ) (h0 : τ false = 1) (h1 : τ true = -1) :
    StatedSkein.mk orientation R r (returnCapTangle τ) =
      ((r⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r) := by
  have key := isTrivialArcUnion_returnCapTangle τ
  rw [h0, h1] at key
  rw [StatedSkein.mk_trivialArc key, StatedSkein.one_def]

/-- The trivial arc at the left edge of the bigon with the same state on its two ends has the
value `0`. -/
theorem mk_returnCapTangle_same (τ : Bool → ℤˣ) (h : τ false = τ true) :
    StatedSkein.mk orientation R r (returnCapTangle τ) = 0 := by
  have key := isTrivialArcUnion_returnCapTangle τ
  rw [← h] at key
  rcases Int.units_eq_one_or (τ false) with h1 | h1
  · rw [h1] at key
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inl key)
  · rw [h1] at key
    exact StatedSkein.mk_trivialArc_eq_zero (Or.inr key)

/-- The trivial arc at the left edge of the bigon with the state `-` on its higher end, over
`(0, 0)`, and the state `+` on its lower end, over `(0, 1)`, has the value `-r⁻⁵`. -/
theorem mk_returnCapTangle_neg_pos (τ : Bool → ℤˣ) (h0 : τ false = -1) (h1 : τ true = 1) :
    StatedSkein.mk orientation R r (returnCapTangle τ) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r)) := by
  have hψ : IsOrientedHalfDisc orientation (leftChart (1 / 2) (1 / 2)) :=
    isOrientedHalfDisc_leftChart (by norm_num) _
  rw [StatedSkein.one_def]
  refine StatedSkein.mk_image_returnArc_neg_pos R r hψ (injective_leftChart (by norm_num) _)
    (returnCapTangle_bands τ) ?_
  rw [returnCapTangle_ends, h0, h1]

/-- **The skein relation for two parallel arcs of the bigon.**  The class of two parallel arcs,
the second above the first on both edges, is `r²` times the class of the two caps plus `r⁻²`
times the class of two parallel arcs whose heights are exchanged on the left edge. -/
theorem mk_levelTangle_flat (σ : Fin 2 → Bool → ℤˣ) :
    StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          σ) =
      ((r ^ 2 : Rˣ) : R) • StatedSkein.mk orientation R r (capTangle (zeroLabels σ)) +
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
          (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂
            separated_flat₂ (inftyLabels σ)) := by
  have hmk : ∀ T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ,
      (Quot.mk _ T : StatedTangle.Class ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) = Quot.mk _ T' →
      StatedSkein.mk orientation R r T = StatedSkein.mk orientation R r T' := by
    intro T T' h
    unfold StatedSkein.mk
    rw [h]
  rw [← hmk _ _ (mk_crossTangle σ), ← hmk _ _ (mk_zeroTangle σ), ← hmk _ _ (mk_inftyTangle σ)]
  exact StatedSkein.mk_skein (isSkeinTriple_crossTangle σ)

/-- The elimination behind the value of the reflected trivial arc: from two state exchange
relations and two skein relations in a module. -/
theorem eq_of_exchange_of_skein {M : Type*} [AddCommGroup M] [Module R M]
    {F₁ F₂ T₁ T₂ Y₁ Y₂ J J' : M}
    (h1 : F₁ = ((r ^ 4 : Rˣ) : R) • F₂ + ((r⁻¹ : Rˣ) : R) • J)
    (h2 : T₁ = ((r ^ 4 : Rˣ) : R) • T₂ + ((r⁻¹ : Rˣ) : R) • J')
    (h3 : F₁ = ((r ^ 2 : Rˣ) : R) • Y₁ + (((r ^ 2)⁻¹ : Rˣ) : R) • T₁)
    (h4 : F₂ = ((r ^ 2 : Rˣ) : R) • Y₂ + (((r ^ 2)⁻¹ : Rˣ) : R) • T₂) :
    J = ((r ^ 3 : Rˣ) : R) • (Y₁ - ((r ^ 4 : Rˣ) : R) • Y₂) + (((r ^ 2)⁻¹ : Rˣ) : R) • J' := by
  have e : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := Units.mul_inv r
  have hJ : J = (r : R) • (F₁ - ((r ^ 4 : Rˣ) : R) • F₂) := by
    rw [h1, add_sub_cancel_left, smul_smul, e, one_smul]
  have e3 : ((r ^ 3 : Rˣ) : R) = (r : R) * ((r ^ 2 : Rˣ) : R) := by
    rw [← Units.val_mul, ← pow_succ']
  have e5 : (((r ^ 2)⁻¹ : Rˣ) : R) • J' =
      ((r : R) * ((((r ^ 2)⁻¹ : Rˣ) : R) * ((r⁻¹ : Rˣ) : R))) • J' := by
    rw [mul_left_comm, e, mul_one]
  rw [hJ, h3, h4, h2, e3, e5]
  module

/-- **The reflected trivial arc through the caps of the bigon.**  The class of the reflected
trivial arc with the state `a₀` on its lower end and the state `a₁` on its higher end is
`r³ (Y₁ - r⁴ Y₂) + r⁻² P`, where `Y₁` and `Y₂` are classes of two caps and `P` is the class of
the trivial arc at the left edge with the state `a₁` on its higher and `a₀` on its lower end.
This comes from the state exchange relation at the right edge, applied to two parallel arcs of
either order of heights on the left edge, and from the skein relation. -/
theorem mk_reflectedCapTangle (a₀ a₁ : ℤˣ) :
    StatedSkein.mk orientation R r (reflectedCapTangle fun b => bif b then a₁ else a₀) =
      ((r ^ 3 : Rˣ) : R) •
          (StatedSkein.mk orientation R r
              (capTangle (zeroLabels (endLabels ![a₀, a₁] ![1, -1]))) -
            ((r ^ 4 : Rˣ) : R) • StatedSkein.mk orientation R r
              (capTangle (zeroLabels (endLabels ![a₀, a₁] ![-1, 1])))) +
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
          (returnCapTangle fun b => bif b then a₀ else a₁) := by
  have hinf : ∀ b₀ b₁ : ℤˣ, inftyLabels (endLabels ![a₀, a₁] ![b₀, b₁]) =
      endLabels ![a₁, a₀] ![b₀, b₁] := by
    intro b₀ b₁
    funext j b
    fin_cases j <;> cases b <;> rfl
  have h1 := mk_levelTangle_pos_neg R r separated_flat₂ a₀ a₁
  have h2 := mk_levelTangle_pos_neg R r separated_twist₂ a₁ a₀
  have h3 := mk_levelTangle_flat R r (endLabels ![a₀, a₁] ![1, -1])
  have h4 := mk_levelTangle_flat R r (endLabels ![a₀, a₁] ![-1, 1])
  rw [hinf] at h3 h4
  rw [StatedSkein.mk_eq_of_isotopic (isotopic_joinedTangle_reflectedCapTangle _)] at h1
  rw [StatedSkein.mk_eq_of_isotopic (isotopic_joinedTangle_returnCapTangle _)] at h2
  exact eq_of_exchange_of_skein R r h1 h2 h3 h4

/-- **The reflected trivial arc with the states `+` and `-`.**  In the stated skein algebra of
the bigon the class of the reflected trivial arc at the left edge, whose ends are in negative
order, with the state `+` on its higher end, over `(0, 1)`, and the state `-` on its lower end,
over `(0, 0)`, is `-r⁵`, that is `-q^(5/2)`: it is `-q³` times the value `q^(-1/2)` of the
trivial arc with the same states on its higher and on its lower end. -/
theorem mk_reflectedCapTangle_pos_neg (τ : Bool → ℤˣ) (h0 : τ false = -1) (h1 : τ true = 1) :
    StatedSkein.mk orientation R r (reflectedCapTangle τ) =
      -(((r ^ 5 : Rˣ) : R) • (1 : StatedSkein orientation R r)) := by
  have hτ : τ = fun b => bif b then (1 : ℤˣ) else -1 := by
    funext b
    cases b
    · exact h0
    · exact h1
  have hY₁ : StatedSkein.mk orientation R r
      (capTangle (zeroLabels (endLabels ![(-1 : ℤˣ), 1] ![1, -1]))) =
      ((r⁻¹ : Rˣ) : R) • -((((r ^ 5)⁻¹ : Rˣ) : R) • (1 : StatedSkein orientation R r)) := by
    have key : StatedTangle.IsTrivialArcUnion orientation (1 : ℤˣ) (-1)
        (rightCapTangle (zeroLabels (endLabels ![(-1 : ℤˣ), 1] ![1, -1]) 1))
        (capTangle (zeroLabels (endLabels ![(-1 : ℤˣ), 1] ![1, -1]))) :=
      isTrivialArcUnion_capTangle _
    rw [StatedSkein.mk_trivialArc key, mk_rightCapTangle_neg_pos R r _ rfl rfl]
  rw [hτ, mk_reflectedCapTangle R r (-1) 1, hY₁, mk_capTangle_pos_neg R r _ rfl rfl rfl rfl,
    mk_returnCapTangle_pos_neg R r _ rfl rfl]
  have e2 : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e5 : (((r ^ 5)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 5 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e2, e5, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  simp only [smul_smul, ← neg_smul, ← sub_smul, ← add_smul]
  congr 1
  linear_combination (-((r⁻¹ : Rˣ) : R) ^ 3 * ((r : R) ^ 2 * ((r⁻¹ : Rˣ) : R) ^ 2 +
    (r : R) * ((r⁻¹ : Rˣ) : R) + 1) - (r : R) ^ 5 * ((r : R) * ((r⁻¹ : Rˣ) : R) + 1)) *
      Units.mul_inv r

/-- **The reflected trivial arc with the same state on its two ends** has the value `0` in the
stated skein algebra of the bigon. -/
theorem mk_reflectedCapTangle_same (τ : Bool → ℤˣ) (h : τ false = τ true) :
    StatedSkein.mk orientation R r (reflectedCapTangle τ) = 0 := by
  have hτ : τ = fun b => bif b then τ false else τ false := by
    funext b
    cases b
    · rfl
    · exact h.symm
  rw [hτ, mk_reflectedCapTangle R r (τ false) (τ false),
    mk_capTangle_eq_zero_left R r _ rfl, mk_capTangle_eq_zero_left R r _ rfl,
    mk_returnCapTangle_same R r _ rfl]
  simp

end Bigon

end Skein
