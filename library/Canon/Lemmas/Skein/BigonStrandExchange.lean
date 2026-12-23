/-
The exchange of states at the right edge of the bigon, for two strands across it.
-/
import Canon.Lemmas.Skein.BigonIsotopies
import Canon.Lemmas.Skein.CapArc
import Canon.Lemmas.Skein.HalfPlaneArc

/-!
# Exchange of states at the right edge of the bigon

The bigon is the strip `[0, 1] × ℝ`.  The chart `(x₀, x₁) ↦ (1 / (1 + x₀), (1 - x₁) / 2)` of its
right edge carries the two standard strands of the state exchange relation of stated skein
modules to two arcs over the lines `y = 0` and `y = 1`, and the standard cap to an arc that
joins these two lines and turns back at the point `(2/5, 1/2)`.  Continued to the left edge,
where they end at two prescribed heights, these are three stated tangles of the bigon: two
strands across the bigon, the same two strands with the states of their right ends exchanged,
and an arc that leaves the left edge and returns to it.

## Main definitions and statements

* `Skein.Bigon.strandTangle hL σ`: the two strands; their left ends are at the heights `hl`,
  their right ends at the heights `0` and `1`.
* `Skein.Bigon.joinedTangle hL τ`: the arc with both ends on the left edge, at the heights `hl`.
* `Skein.Bigon.isStateExchange_strandTangle`: the three tangles are related by an exchange of
  states at the right edge.
* `Skein.Bigon.isotopic_strandTangle_levelTangle`: the two strands are isotopic to two parallel
  arcs.
* `Skein.Bigon.mk_levelTangle_pos_neg`: the resulting state exchange relation for two parallel
  arcs of the bigon.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-! ### The heights -/

/-- A smooth function of the first coordinate that is `1` on the left edge `x = 0` of the strip
and `0` where `x ≥ 1/8`. -/
def strandFall (x : ℝ) : ℝ :=
  Real.smoothTransition (1 - 8 * x)

/-- The height of the upper standard strand of the state exchange relation over the point `x` of
the segment, in the chart of the right edge: `smoothTransition ((2 x - 1) / x)`, which is
`smoothTransition (1 - x₀)` for `x = 1 / (1 + x₀)`.  It is `0` where `x ≤ 1/2` and `1` at
`x = 1`. -/
def strandRise (x : ℝ) : ℝ :=
  Real.smoothTransition ((2 * x - 1) / x)

/-- The height of the middle lines of the strands and of the arc joining them over the point
`(x, y)` of the strip: on the left edge it is `hl 0` on the line `y = 0` and `hl 1` on the line
`y = 1`; where `1/8 ≤ x ≤ 1/2` it vanishes; on the right edge it is `y`. -/
def strandHeight (hl : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  (hl 0 * (1 - y) + hl 1 * y) * strandFall x + y * strandRise x

/-- On the left edge the first height function is `1`. -/
theorem strandFall_zero : strandFall 0 = 1 := by
  rw [strandFall, mul_zero, sub_zero, Real.smoothTransition.one]

/-- Where `x ≥ 1/8` the first height function vanishes. -/
theorem strandFall_of_le {x : ℝ} (h : 1 / 8 ≤ x) : strandFall x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The first height function is smooth. -/
theorem contDiff_strandFall : ContDiff ℝ ∞ strandFall :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- Where `0 ≤ x ≤ 1/2` the height of the upper standard strand vanishes. -/
theorem strandRise_of_le {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : strandRise x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0)

/-- On the right edge the height of the upper standard strand is `1`. -/
theorem strandRise_one : strandRise 1 = 1 := by
  rw [strandRise, show ((2 : ℝ) * 1 - 1) / 1 = 1 by norm_num, Real.smoothTransition.one]

/-- The height of the upper standard strand in the coordinate `x₀ = (1 - x) / x` of the
half-plane. -/
theorem strandRise_eq {x : ℝ} (h : x ≠ 0) :
    strandRise x = Real.smoothTransition (1 - (1 - x) / x) := by
  rw [strandRise]
  congr 1
  field_simp
  ring

/-- The height of the upper standard strand is smooth on `[0, 1]`. -/
theorem contDiffOn_strandRise : ContDiffOn ℝ ∞ strandRise (Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h0
  · have hev : strandRise =ᶠ[nhdsWithin 0 (Icc 0 1)] fun _ => 0 := by
      have hmem : Iio (1 / 2 : ℝ) ∈ nhdsWithin (0 : ℝ) (Icc 0 1) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs'
      exact strandRise_of_le hs'.1 (le_of_lt hs)
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev
      (strandRise_of_le le_rfl (by norm_num))
  · have hd : ContDiffAt ℝ ∞ (fun s : ℝ => (2 * s - 1) / s) x :=
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).div contDiffAt_id h0.ne'
    exact (Real.smoothTransition.contDiff.contDiffAt.comp x hd).contDiffWithinAt

/-- On the left edge the strands are at the heights `hl`. -/
theorem strandHeight_zero (hl : Fin 2 → ℝ) (j : Fin 2) :
    strandHeight hl 0 ((![0, 1] : Fin 2 → ℝ) j) = hl j := by
  rw [strandHeight, strandFall_zero, strandRise_of_le le_rfl (by norm_num)]
  fin_cases j <;> simp

/-- On the right edge the strands are at the heights `0` and `1`. -/
theorem strandHeight_one (hl : Fin 2 → ℝ) (y : ℝ) : strandHeight hl 1 y = y := by
  rw [strandHeight, strandFall_of_le (by norm_num), strandRise_one]
  ring

/-- Where `1/8 ≤ x` the height is `y` times the height of the upper standard strand. -/
theorem strandHeight_of_le (hl : Fin 2 → ℝ) {x : ℝ} (h : 1 / 8 ≤ x) (y : ℝ) :
    strandHeight hl x y = y * strandRise x := by
  rw [strandHeight, strandFall_of_le h]
  ring

/-- Where `1/8 ≤ x ≤ 1/2` the height vanishes. -/
theorem strandHeight_of_le_of_le (hl : Fin 2 → ℝ) {x : ℝ} (h : 1 / 8 ≤ x) (h' : x ≤ 1 / 2)
    (y : ℝ) : strandHeight hl x y = 0 := by
  rw [strandHeight_of_le hl h, strandRise_of_le (by linarith) h', mul_zero]

/-! ### The two strands -/

variable {L : Type*} {hl : Fin 2 → ℝ}

/-- Two strands across the strip over the lines `y = 0` and `y = 1`, with the heights
`strandHeight hl`, are the ribbons of a tangle when the heights `hl` of their left ends differ
by at least `1`. -/
theorem isRibbonFamily_strand (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) :
    IsRibbonFamily (fun (_ : Fin 2) t => t) (fun j _ => (![0, 1] : Fin 2 → ℝ) j)
      (fun j t => strandHeight hl t ((![0, 1] : Fin 2 → ℝ) j)) where
  contDiffOn_fst := fun _ => contDiffOn_id
  contDiffOn_snd := fun _ => contDiffOn_const
  contDiffOn_height := fun j =>
    (contDiffOn_const.mul contDiff_strandFall.contDiffOn).add
      (contDiffOn_const.mul contDiffOn_strandRise)
  mem_Icc := fun _ _ ht => ht
  boundary_iff := fun _ _ _ => Iff.rfl
  velocity := fun _ t _ => Or.inl ⟨1, one_ne_zero, hasDerivWithinAt_id t _⟩
  separated := fun j j' t _ t' _ e1 e2 => Or.inl ⟨injective_levels₂ e2, e1⟩
  ends_separated := by
    intro j j' t ht t' ht' e
    have e' : t = t' := e
    subst e'
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      rcases ht with rfl | rfl
      · rw [strandHeight_zero, strandHeight_zero]
        linarith [hL j j' hj]
      · rw [strandHeight_one, strandHeight_one]
        linarith [separated_flat₂ j j' hj]

/-- The stated tangle of two strands across the strip over the lines `y = 0` and `y = 1`: their
left ends are at the heights `hl 0` and `hl 1`, their right ends at the heights `0` and `1`, and
where `x ≥ 1/4` they are the images of the two standard strands of the state exchange relation
under the chart `(x₀, x₁) ↦ (1 / (1 + x₀), (1 - x₁) / 2)` of the right edge.  The strand over
`y = j` has the label `σ j false` on its left and `σ j true` on its right end. -/
def strandTangle (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (σ : Fin 2 → Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle _ _ _ (isRibbonFamily_strand hL) σ

/-- The points of the two strands. -/
theorem mem_strandTangle_bands (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (σ : Fin 2 → Bool → L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (strandTangle hL σ).1.1 ↔
      (q.1.2 = 0 ∨ q.1.2 = 1) ∧ |q.2 - strandHeight hl q.1.1 q.1.2| ≤ 1 / 4 := by
  rw [strandTangle, mem_ribbonTangle_bands, Fin.exists_fin_two]
  constructor
  · rintro (⟨t, -, e1, e2, e3⟩ | ⟨t, -, e1, e2, e3⟩)
    · refine ⟨Or.inl e2, ?_⟩
      rw [e1, e2]
      exact e3
    · refine ⟨Or.inr e2, ?_⟩
      rw [e1, e2]
      exact e3
  · rintro ⟨e2 | e2, e3⟩
    · refine Or.inl ⟨_, q.1.1.2, rfl, e2, ?_⟩
      rw [e2] at e3
      exact e3
    · refine Or.inr ⟨_, q.1.1.2, rfl, e2, ?_⟩
      rw [e2] at e3
      exact e3

/-- The points of the ends of the two strands with the label `l`: the left ends, over the
points `(0, 0)` and `(0, 1)` at the heights `hl 0` and `hl 1`, and the right ends, over the
points `(1, 0)` and `(1, 1)` at the heights `0` and `1`. -/
theorem mem_strandTangle_ends (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (a₀ a₁ b₀ b₁ l : L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (strandTangle hL (endLabels ![a₀, a₁] ![b₀, b₁])).1.2 l ↔
      (a₀ = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 0 ∧ |q.2 - hl 0| ≤ 1 / 4) ∨
      (a₁ = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 1 ∧ |q.2 - hl 1| ≤ 1 / 4) ∨
      (b₀ = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 0 ∧ |q.2| ≤ 1 / 4) ∨
      (b₁ = l ∧ (q.1.1 : ℝ) = 1 ∧ q.1.2 = 1 ∧ |q.2 - 1| ≤ 1 / 4) := by
  have e0 := strandHeight_zero hl 0
  have e1 := strandHeight_zero hl 1
  have e2 := strandHeight_one hl ((![0, 1] : Fin 2 → ℝ) 0)
  have e3 := strandHeight_one hl ((![0, 1] : Fin 2 → ℝ) 1)
  rw [strandTangle, mem_ribbonTangle_ends, Fin.exists_fin_two, e0, e1, e2, e3]
  simp only [endLabels, Matrix.cons_val_zero, Matrix.cons_val_one, cond_false, cond_true,
    sub_zero]
  tauto

/-! ### The arc joining the two strands -/

/-- The height of the middle line of the arc joining the two strands, at the time `t`: the arc
is at the height `0` except near its two ends, which are at the heights `hl 0` and `hl 1`. -/
def joinedHeight (hl : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  (hl 0 * (1 - capArcY t) + hl 1 * capArcY t) * strandFall (capArcX t)

/-- The height of the arc joining the two strands is the height function of the strip at its
points. -/
theorem joinedHeight_eq (hl : Fin 2 → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    joinedHeight hl t = strandHeight hl (capArcX t) (capArcY t) := by
  rw [strandHeight, strandRise_of_le (capArcX_nonneg ht) (by linarith [capArcX_le t]), mul_zero,
    add_zero, joinedHeight]

/-- The first end of the arc is at the height `hl 0`. -/
theorem joinedHeight_zero (hl : Fin 2 → ℝ) : joinedHeight hl 0 = hl 0 := by
  rw [joinedHeight, capArcX_zero, capArcY_zero, strandFall_zero]
  ring

/-- The last end of the arc is at the height `hl 1`. -/
theorem joinedHeight_one (hl : Fin 2 → ℝ) : joinedHeight hl 1 = hl 1 := by
  rw [joinedHeight, capArcX_one, capArcY_one, strandFall_zero]
  ring

/-- The cap arc, with the heights `joinedHeight hl`, is the ribbon of a tangle when the heights
`hl` of its two ends differ by at least `1`. -/
theorem isRibbonFamily_joined (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) :
    IsRibbonFamily (fun _ : Fin 1 => capArcX) (fun _ => capArcY) (fun _ => joinedHeight hl) where
  contDiffOn_fst := fun _ => ContDiff.contDiffOn (by unfold capArcX; fun_prop)
  contDiffOn_snd := fun _ => contDiffOn_capArcY
  contDiffOn_height := fun _ =>
    (((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_capArcY)).add
      (contDiffOn_const.mul contDiffOn_capArcY)).mul
        (contDiff_strandFall.comp (by unfold capArcX; fun_prop :
          ContDiff ℝ ∞ capArcX)).contDiffOn)
  mem_Icc := fun _ t ht => ⟨capArcX_nonneg ht, by linarith [capArcX_le t]⟩
  boundary_iff := by
    intro _ t _
    constructor
    · rintro (h | h)
      · exact capArcX_eq_zero_iff.1 h
      · linarith [capArcX_le t]
    · exact fun h => Or.inl (capArcX_eq_zero_iff.2 h)
  velocity := by
    intro _ t _
    by_cases ht : t = 1 / 2
    · right
      obtain ⟨d, hd, hder⟩ := exists_hasDerivAt_capArcY_half
      rw [ht]
      exact ⟨d, hd.ne', hder.hasDerivWithinAt⟩
    · left
      refine ⟨8 / 5 * (1 - 2 * t), mul_ne_zero (by norm_num) ?_,
        (hasDerivAt_capArcX t).hasDerivWithinAt⟩
      intro h
      exact ht (by linarith)
  separated := fun j j' t _ t' _ e1 e2 =>
    Or.inl ⟨Subsingleton.elim _ _, capArc_injective e1 e2⟩
  ends_separated := by
    intro j j' t ht t' ht' _
    by_cases htt : t = t'
    · exact Or.inl ⟨Subsingleton.elim _ _, htt⟩
    · right
      have h01 := hL 0 1 (by decide)
      have h10 := hL 1 0 (by decide)
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact absurd rfl htt
      · rw [joinedHeight_zero, joinedHeight_one]
        linarith
      · rw [joinedHeight_zero, joinedHeight_one]
        linarith
      · exact absurd rfl htt

/-- The stated tangle of the arc joining the two strands: it leaves the left edge at the point
`(0, 0)` at the height `hl 0`, with the label `τ false`, runs along the line `y = 0`, turns
back at the point `(2/5, 1/2)` and returns along the line `y = 1` to the point `(0, 1)` of the
left edge, at the height `hl 1`, with the label `τ true`.  Where `x ≥ 1/4` it is the image of
the standard cap of the state exchange relation under the chart
`(x₀, x₁) ↦ (1 / (1 + x₀), (1 - x₁) / 2)` of the right edge. -/
def joinedTangle (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (τ : Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ribbonTangle _ _ _ (isRibbonFamily_joined hL) fun _ => τ

/-- The points of the arc joining the two strands. -/
theorem mem_joinedTangle_bands (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (τ : Bool → L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (joinedTangle hL τ).1.1 ↔
      OnCapArc q.1.1 q.1.2 ∧ |q.2 - strandHeight hl q.1.1 q.1.2| ≤ 1 / 4 := by
  rw [joinedTangle, mem_ribbonTangle_bands]
  constructor
  · rintro ⟨-, t, ht, e1, e2, e3⟩
    refine ⟨((exists_capArc_iff _ _).1 ⟨t, ht, e1, e2⟩).2, ?_⟩
    rw [e1, e2, ← joinedHeight_eq hl ht]
    exact e3
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, e1, e2⟩ := (exists_capArc_iff _ _).2 ⟨q.1.1.2.1, h1⟩
    refine ⟨0, t, ht, e1, e2, ?_⟩
    rw [joinedHeight_eq hl ht, ← e1, ← e2]
    exact h2

/-- The points of the ends of the arc joining the two strands with the label `l`: the ends over
the points `(0, 0)` and `(0, 1)` of the left edge, at the heights `hl 0` and `hl 1`. -/
theorem mem_joinedTangle_ends (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (τ : Bool → L) (l : L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (joinedTangle hL τ).1.2 l ↔
      (τ false = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 0 ∧ |q.2 - hl 0| ≤ 1 / 4) ∨
      (τ true = l ∧ (q.1.1 : ℝ) = 0 ∧ q.1.2 = 1 ∧ |q.2 - hl 1| ≤ 1 / 4) := by
  rw [joinedTangle, mem_ribbonTangle_ends, capArcX_zero, capArcX_one, capArcY_zero, capArcY_one,
    joinedHeight_zero, joinedHeight_one]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-! ### The chart of the right edge -/

/-- A point of the thickened strip lies in the image of a set `A` of the thickened half-plane
under the chart `(x₀, x₁) ↦ (1 / (1 + x₀), (1 - x₁) / 2)` of the right edge, the heights being
kept, exactly when it does not lie over the left edge and the point with the coordinates
`x₀ = (1 - x) / x`, `x₁ = 1 - 2 y` and the same height lies in `A`. -/
theorem mem_image_rightChart_iff (A : Set (EuclideanHalfSpace 2 × ℝ))
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart (1 / 2) (1 / 2)) id '' A ↔
      0 < (q.1.1 : ℝ) ∧
        (HalfPlaneBand.pt ((1 - q.1.1) / q.1.1) (1 - 2 * q.1.2), q.2) ∈ A := by
  constructor
  · rintro ⟨⟨x, h⟩, hA, rfl⟩
    have hpos : 0 < 1 + x.1 0 := by
      have := x.2
      linarith
    have e1 : ((rightChart (1 / 2) (1 / 2) x).1 : ℝ) = 1 / (1 + x.1 0) :=
      rightChart_fst_coe _ _ x
    have e2 : (rightChart (1 / 2) (1 / 2) x).2 = 1 / 2 - 1 / 2 * x.1 1 := rfl
    refine ⟨?_, ?_⟩
    · show 0 < ((rightChart (1 / 2) (1 / 2) x).1 : ℝ)
      rw [e1]
      positivity
    · show (HalfPlaneBand.pt ((1 - ((rightChart (1 / 2) (1 / 2) x).1 : ℝ)) /
          ((rightChart (1 / 2) (1 / 2) x).1 : ℝ)) (1 - 2 * (rightChart (1 / 2) (1 / 2) x).2),
            h) ∈ A
      have e3 : (1 - 1 / (1 + x.1 0)) / (1 / (1 + x.1 0)) = x.1 0 := by
        field_simp
        ring
      have e4 : 1 - 2 * (1 / 2 - 1 / 2 * x.1 1) = x.1 1 := by ring
      rw [e1, e2, e3, e4, HalfPlaneArc.pt_val_self]
      exact hA
  · rintro ⟨hpos, hA⟩
    have h1 : (q.1.1 : ℝ) ≤ 1 := q.1.1.2.2
    have ha : 0 ≤ (1 - (q.1.1 : ℝ)) / q.1.1 := div_nonneg (by linarith) hpos.le
    refine ⟨_, hA, Prod.ext (Prod.ext (Subtype.ext ?_) ?_) rfl⟩
    · show ((rightChart (1 / 2) (1 / 2) (HalfPlaneBand.pt _ _)).1 : ℝ) = q.1.1
      rw [rightChart_fst_coe, HalfPlaneBand.pt_val_zero, max_eq_left ha]
      field_simp
      ring
    · show 1 / 2 - 1 / 2 * (HalfPlaneBand.pt _ _).1 1 = q.1.2
      rw [HalfPlaneBand.pt_val_one]
      ring

/-- The image of the standard half-ball under the chart of the right edge: the points with
`1/4 ≤ x`, `-1 ≤ y ≤ 2` and height in `[-3, 3]`. -/
theorem mem_image_rightChart_halfBall (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart (1 / 2) (1 / 2)) id '' standardHalfBall ↔
      1 / 4 ≤ (q.1.1 : ℝ) ∧ -1 ≤ q.1.2 ∧ q.1.2 ≤ 2 ∧ |q.2| ≤ 3 := by
  have h1 : (q.1.1 : ℝ) ≤ 1 := q.1.1.2.2
  rw [mem_image_rightChart_iff]
  constructor
  · rintro ⟨hpos, hdisc, hh⟩
    have ha : 0 ≤ (1 - (q.1.1 : ℝ)) / q.1.1 := div_nonneg (by linarith) hpos.le
    have h0 := hdisc 0
    have h1' := hdisc 1
    rw [HalfPlaneBand.pt_val_zero, max_eq_left ha, abs_of_nonneg ha, div_le_iff₀ hpos] at h0
    rw [HalfPlaneBand.pt_val_one, abs_le] at h1'
    exact ⟨by linarith, by linarith [h1'.2], by linarith [h1'.1], abs_le.2 hh⟩
  · rintro ⟨hx, hy1, hy2, hh⟩
    have hpos : 0 < (q.1.1 : ℝ) := by linarith
    have ha : 0 ≤ (1 - (q.1.1 : ℝ)) / q.1.1 := div_nonneg (by linarith) hpos.le
    refine ⟨hpos, fun k => ?_, abs_le.1 hh⟩
    fin_cases k
    · show |(HalfPlaneBand.pt _ _).1 0| ≤ 3
      rw [HalfPlaneBand.pt_val_zero, max_eq_left ha, abs_of_nonneg ha, div_le_iff₀ hpos]
      linarith
    · show |(HalfPlaneBand.pt _ _).1 1| ≤ 3
      rw [HalfPlaneBand.pt_val_one, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- The image under the chart of the right edge of the part of a set in the standard
half-ball. -/
theorem mem_image_rightChart_inter_halfBall (A : Set (EuclideanHalfSpace 2 × ℝ))
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart (1 / 2) (1 / 2)) id '' (A ∩ standardHalfBall) ↔
      (1 / 4 ≤ (q.1.1 : ℝ) ∧ -1 ≤ q.1.2 ∧ q.1.2 ≤ 2 ∧ |q.2| ≤ 3) ∧
        (HalfPlaneBand.pt ((1 - q.1.1) / q.1.1) (1 - 2 * q.1.2), q.2) ∈ A := by
  rw [mem_image_rightChart_iff, ← mem_image_rightChart_halfBall, mem_image_rightChart_iff]
  exact ⟨fun ⟨h0, hA, hB⟩ => ⟨⟨h0, hB⟩, hA⟩, fun ⟨⟨h0, hB⟩, hA⟩ => ⟨h0, hA, hB⟩⟩

/-- The image of the upper end under the chart of the right edge: the points over `(1, 1)` at
the heights `[3/4, 5/4]`. -/
theorem mem_image_rightChart_upperEnd_iff (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart (1 / 2) (1 / 2)) id '' upperEnd ↔
      (q.1.1 : ℝ) = 1 ∧ q.1.2 = 1 ∧ |q.2 - 1| ≤ 1 / 4 := by
  have h1 : (q.1.1 : ℝ) ≤ 1 := q.1.1.2.2
  rw [mem_image_rightChart_iff]
  constructor
  · rintro ⟨hpos, h0, h1', hh⟩
    have ha : 0 ≤ (1 - (q.1.1 : ℝ)) / q.1.1 := div_nonneg (by linarith) hpos.le
    rw [HalfPlaneBand.pt_val_zero, max_eq_left ha, div_eq_zero_iff] at h0
    rw [HalfPlaneBand.pt_val_one] at h1'
    refine ⟨?_, by linarith, hh⟩
    rcases h0 with h0 | h0
    · linarith
    · linarith
  · rintro ⟨e1, e2, hh⟩
    refine ⟨by rw [e1]; norm_num, ?_, ?_, hh⟩
    · show (HalfPlaneBand.pt _ _).1 0 = 0
      rw [HalfPlaneBand.pt_val_zero, e1]
      norm_num
    · show (HalfPlaneBand.pt _ _).1 1 = -1
      rw [HalfPlaneBand.pt_val_one, e2]
      norm_num

/-- The image of the lower end under the chart of the right edge: the points over `(1, 0)` at
the heights `[-1/4, 1/4]`. -/
theorem mem_image_rightChart_lowerEnd_iff (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (rightChart (1 / 2) (1 / 2)) id '' lowerEnd ↔
      (q.1.1 : ℝ) = 1 ∧ q.1.2 = 0 ∧ |q.2| ≤ 1 / 4 := by
  have h1 : (q.1.1 : ℝ) ≤ 1 := q.1.1.2.2
  rw [mem_image_rightChart_iff]
  constructor
  · rintro ⟨hpos, h0, h1', hh⟩
    have ha : 0 ≤ (1 - (q.1.1 : ℝ)) / q.1.1 := div_nonneg (by linarith) hpos.le
    rw [HalfPlaneBand.pt_val_zero, max_eq_left ha, div_eq_zero_iff] at h0
    rw [HalfPlaneBand.pt_val_one] at h1'
    refine ⟨?_, by linarith, hh⟩
    rcases h0 with h0 | h0
    · linarith
    · linarith
  · rintro ⟨e1, e2, hh⟩
    refine ⟨by rw [e1]; norm_num, ?_, ?_, hh⟩
    · show (HalfPlaneBand.pt _ _).1 0 = 0
      rw [HalfPlaneBand.pt_val_zero, e1]
      norm_num
    · show (HalfPlaneBand.pt _ _).1 1 = 1
      rw [HalfPlaneBand.pt_val_one, e2]
      norm_num

/-- Where `1/4 ≤ x` the two strands are the image of the two standard strands under the chart
of the right edge. -/
theorem mem_endStrands_pt (hl : Fin 2 → ℝ) {x y h : ℝ} (hx : 1 / 4 ≤ x) (hx1 : x ≤ 1) :
    (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y), h) ∈ endStrands ↔
      (y = 0 ∨ y = 1) ∧ |h - strandHeight hl x y| ≤ 1 / 4 := by
  have hpos : 0 < x := by linarith
  have ha : 0 ≤ (1 - x) / x := div_nonneg (by linarith) hpos.le
  have e0 : (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 0 = (1 - x) / x := by
    rw [HalfPlaneBand.pt_val_zero, max_eq_left ha]
  have e1 : (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 1 = 1 - 2 * y :=
    HalfPlaneBand.pt_val_one _ _
  show ((HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 1 = -1 ∧
      |h - Real.smoothTransition (1 - (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 0)| ≤
        1 / 4) ∨
    ((HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 1 = 1 ∧ |h| ≤ 1 / 4) ↔ _
  rw [e0, e1, ← strandRise_eq hpos.ne']
  constructor
  · rintro (⟨hy, hh⟩ | ⟨hy, hh⟩)
    · have hy' : y = 1 := by linarith
      refine ⟨Or.inr hy', ?_⟩
      rw [strandHeight_of_le hl (by linarith), hy', one_mul]
      exact hh
    · have hy' : y = 0 := by linarith
      refine ⟨Or.inl hy', ?_⟩
      rw [strandHeight_of_le hl (by linarith), hy', zero_mul, sub_zero]
      exact hh
  · rintro ⟨rfl | rfl, hh⟩
    · right
      rw [strandHeight_of_le hl (by linarith), zero_mul, sub_zero] at hh
      exact ⟨by norm_num, hh⟩
    · left
      rw [strandHeight_of_le hl (by linarith), one_mul] at hh
      exact ⟨by norm_num, hh⟩

/-- Where `1/4 ≤ x` the arc joining the two strands is the image of the standard cap under the
chart of the right edge. -/
theorem mem_endCap_pt (hl : Fin 2 → ℝ) {x y h : ℝ} (hx : 1 / 4 ≤ x) (hx1 : x ≤ 1) :
    (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y), h) ∈ endCap ↔
      OnCapArc x y ∧ |h - strandHeight hl x y| ≤ 1 / 4 := by
  have hpos : 0 < x := by linarith
  have ha : 0 ≤ (1 - x) / x := div_nonneg (by linarith) hpos.le
  have e0 : (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 0 = (1 - x) / x := by
    rw [HalfPlaneBand.pt_val_zero, max_eq_left ha]
  have e1 : (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 1 = 1 - 2 * y :=
    HalfPlaneBand.pt_val_one _ _
  show (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 1 *
        (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 1 +
      2 * Real.smoothTransition (2 - (HalfPlaneBand.pt ((1 - x) / x) (1 - 2 * y)).1 0) = 1 ∧
    |h| ≤ 1 / 4 ↔ _
  rw [e0, e1]
  constructor
  · rintro ⟨heq, hh⟩
    have hc : OnCapArc x y := Or.inr ⟨hx, heq⟩
    refine ⟨hc, ?_⟩
    rw [strandHeight_of_le_of_le hl (by linarith) (by linarith [hc.le]), sub_zero]
    exact hh
  · rintro ⟨hc, hh⟩
    rw [strandHeight_of_le_of_le hl (by linarith) (by linarith [hc.le]), sub_zero] at hh
    exact ⟨hc.equation hx, hh⟩

/-- Where `1/8 ≤ x` the points of the strands and of the arc joining them have heights in
`[-3, 3]`. -/
theorem abs_le_three_of_strandHeight (hl : Fin 2 → ℝ) {x y h : ℝ} (hx : 1 / 8 ≤ x)
    (hy : y ∈ Icc (0 : ℝ) 1) (hh : |h - strandHeight hl x y| ≤ 1 / 4) : |h| ≤ 3 := by
  rw [strandHeight_of_le hl hx, strandRise] at hh
  have a := Real.smoothTransition.nonneg ((2 * x - 1) / x)
  have b := Real.smoothTransition.le_one ((2 * x - 1) / x)
  have h0 : 0 ≤ y * Real.smoothTransition ((2 * x - 1) / x) := mul_nonneg hy.1 a
  have h1 : y * Real.smoothTransition ((2 * x - 1) / x) ≤ 1 := mul_le_one₀ hy.2 a b
  rw [abs_le] at hh ⊢
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-! ### The exchange of states -/

/-- **An exchange of states at the right edge of the bigon.**  Two strands across the bigon
whose right ends, over the points `(1, 1)` and `(1, 0)` at the heights `1` and `0`, have the
labels `μ` and `ν`; the same strands with these two labels exchanged; and the arc that joins
the two left ends: these three stated tangles are related by an exchange of states.  The chart
is `(x₀, x₁) ↦ (1 / (1 + x₀), (1 - x₁) / 2)` and the heights are not changed. -/
theorem isStateExchange_strandTangle (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (μ ν a₀ a₁ : L) :
    StatedTangle.IsStateExchange orientation μ ν
      (strandTangle hL (endLabels ![a₀, a₁] ![ν, μ]))
      (strandTangle hL (endLabels ![a₀, a₁] ![μ, ν]))
      (joinedTangle hL fun b => bif b then a₁ else a₀) := by
  have h01 : ∀ {y : ℝ}, y = 0 ∨ y = 1 → y ∈ Icc (0 : ℝ) 1 := by
    rintro y (rfl | rfl) <;> constructor <;> norm_num
  refine ⟨rightChart (1 / 2) (1 / 2), id, isOrientedHalfDisc_rightChart (by norm_num) _,
    ⟨contDiff_id, fun h => by simp⟩, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · ext q
    rw [mem_inter_iff, mem_strandTangle_bands, mem_image_rightChart_halfBall,
      mem_image_rightChart_inter_halfBall]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (mem_endStrands_pt hl h2.1 q.1.1.2.2).2 h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨(mem_endStrands_pt hl h2.1 q.1.1.2.2).1 h1, h2⟩
  · ext q
    rw [mem_inter_iff, mem_joinedTangle_bands, mem_image_rightChart_halfBall,
      mem_image_rightChart_inter_halfBall]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (mem_endCap_pt hl h2.1 q.1.1.2.2).2 h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨(mem_endCap_pt hl h2.1 q.1.1.2.2).1 h1, h2⟩
  · ext q
    rw [mem_sdiff, mem_sdiff, mem_strandTangle_bands, mem_joinedTangle_bands,
      mem_image_rightChart_halfBall]
    constructor
    · rintro ⟨⟨hy, hh⟩, hnb⟩
      have hx : (q.1.1 : ℝ) < 1 / 4 := by
        by_contra hx
        have hx' : 1 / 4 ≤ (q.1.1 : ℝ) := not_lt.1 hx
        have hyI := h01 hy
        exact hnb ⟨hx', by linarith [hyI.1], by linarith [hyI.2],
          abs_le_three_of_strandHeight hl (by linarith) hyI hh⟩
      exact ⟨⟨Or.inl ⟨by linarith, hy⟩, hh⟩, hnb⟩
    · rintro ⟨⟨hc, hh⟩, hnb⟩
      have hx : (q.1.1 : ℝ) < 1 / 4 := by
        by_contra hx
        have hx' : 1 / 4 ≤ (q.1.1 : ℝ) := not_lt.1 hx
        have hyI := hc.mem_Icc
        exact hnb ⟨hx', by linarith [hyI.1], by linarith [hyI.2],
          abs_le_three_of_strandHeight hl (by linarith) hyI hh⟩
      exact ⟨⟨hc.eq_zero_or_eq_one (by linarith), hh⟩, hnb⟩
  · intro p hp hpb hcc
    exfalso
    have hcap := ((mem_joinedTangle_bands hL _ p).1 hp).1
    have hp0 : (p.1.1 : ℝ) = 0 := by
      rcases (mem_boundary_strip_iff p.1).1 hpb with h | h
      · exact h
      · linarith [hcap.le]
    have hz : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
    have h1 : ((rightChart (1 / 2) (1 / 2) 0).1 : ℝ) = 1 := by
      rw [rightChart_fst_coe, hz, add_zero, div_one]
    exact connectedComponentIn_boundary_ne hp0 h1 hcc
  · funext l
    ext q
    rw [mem_strandTangle_ends]
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_joinedTangle_ends,
      mem_image_rightChart_upperEnd_iff, mem_image_rightChart_lowerEnd_iff, cond_false,
      cond_true]
    tauto
  · funext l
    ext q
    rw [mem_strandTangle_ends]
    simp only [addEnds, mem_union, mem_ofPred_eq, mem_joinedTangle_ends,
      mem_image_rightChart_upperEnd_iff, mem_image_rightChart_lowerEnd_iff, cond_false,
      cond_true]
    tauto

/-! ### The two strands up to isotopy -/

/-- The two strands are isotopic to two parallel arcs with the same heights of the ends: the
straight-line homotopy of the heights. -/
theorem isotopic_strandTangle_levelTangle (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (σ : Fin 2 → Bool → L) :
    (strandTangle hL σ).IsotopicB
      (levelTangle ![0, 1] hl ![0, 1] injective_levels₂ hL separated_flat₂ σ) := by
  rw [levelTangle_eq_ribbonTangle]
  refine isotopic_ribbonTangle_segment _ _ (fun u hu => ?_) σ
  have hX : ∀ {t t' : ℝ}, (1 - u) * t + u * t = (1 - u) * t' + u * t' → t = t' := by
    intro t t' e
    linarith
  refine isRibbonFamily_segment (isRibbonFamily_strand hL)
    (isRibbonFamily_level injective_levels₂ hL separated_flat₂) hu (fun _ => rfl) (fun _ => rfl)
    ?_ ?_ ?_
  · intro j t _
    left
    refine ⟨(1 - u) * 1 + u * 1, by rw [show (1 - u) * 1 + u * 1 = (1 : ℝ) by ring]; norm_num,
      ?_⟩
    exact (((hasDerivAt_id t).const_mul (1 - u)).add
      ((hasDerivAt_id t).const_mul u)).hasDerivWithinAt
  · intro j j' t _ t' _ e0 e1
    refine Or.inl ⟨injective_levels₂ ?_, hX e0⟩
    linarith
  · intro j j' t ht t' ht' e0
    obtain rfl : t = t' := hX e0
    by_cases hj : j = j'
    · exact Or.inl ⟨hj, rfl⟩
    · right
      have hflat := separated_flat₂ j j' hj
      rcases ht with rfl | rfl
      · have e : (1 - u) * strandHeight hl 0 ((![0, 1] : Fin 2 → ℝ) j) +
            u * (hl j + ((![0, 1] : Fin 2 → ℝ) j - hl j) * 0) -
            ((1 - u) * strandHeight hl 0 ((![0, 1] : Fin 2 → ℝ) j') +
              u * (hl j' + ((![0, 1] : Fin 2 → ℝ) j' - hl j') * 0)) = hl j - hl j' := by
          rw [strandHeight_zero, strandHeight_zero]
          ring
        rw [e]
        linarith [hL j j' hj]
      · have e : (1 - u) * strandHeight hl 1 ((![0, 1] : Fin 2 → ℝ) j) +
            u * (hl j + ((![0, 1] : Fin 2 → ℝ) j - hl j) * 1) -
            ((1 - u) * strandHeight hl 1 ((![0, 1] : Fin 2 → ℝ) j') +
              u * (hl j' + ((![0, 1] : Fin 2 → ℝ) j' - hl j') * 1)) =
            (![0, 1] : Fin 2 → ℝ) j - (![0, 1] : Fin 2 → ℝ) j' := by
          rw [strandHeight_one, strandHeight_one]
          ring
        rw [e]
        linarith

/-! ### The class of the arc joining the two strands -/

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The state exchange relation for two parallel arcs of the bigon.**  In the stated skein
algebra of the bigon, the class of two parallel arcs whose right ends, at the heights `0` and
`1`, have the states `+` and `-`, is `r⁴` times the class of the same arcs with these two
states exchanged plus `r⁻¹` times the class of the arc that joins their two left ends. -/
theorem mk_levelTangle_pos_neg (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (a₀ a₁ : ℤˣ) :
    StatedSkein.mk orientation R r
        (levelTangle ![0, 1] hl ![0, 1] injective_levels₂ hL separated_flat₂
          (endLabels ![a₀, a₁] ![1, -1])) =
      ((r ^ 4 : Rˣ) : R) • StatedSkein.mk orientation R r
          (levelTangle ![0, 1] hl ![0, 1] injective_levels₂ hL separated_flat₂
            (endLabels ![a₀, a₁] ![-1, 1])) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk orientation R r
          (joinedTangle hL fun b => bif b then a₁ else a₀) := by
  have key := StatedSkein.mk_stateExchange (R := R) (r := r)
    (isStateExchange_strandTangle hL (-1 : ℤˣ) 1 a₀ a₁)
  rw [StatedSkein.mk_eq_of_isotopic (isotopic_strandTangle_levelTangle hL _),
    StatedSkein.mk_eq_of_isotopic (isotopic_strandTangle_levelTangle hL _)] at key
  exact key

end Bigon

end Skein
