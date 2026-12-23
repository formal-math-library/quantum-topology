/-
The finger of a mark is retracted: the diagram cut along the tails, with a cup at the two feet
of a mark, is moved to a diagram whose ribbon crosses the square of the mark along the bridge.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutRetract
import Canon.Lemmas.RibbonGraph.EvalLaws.CutSite
import Canon.Lemmas.RibbonGraph.TailIndep.EventDip

/-!
# Retracting the finger of a mark

When a diagram is cut along a clear system of tails, the two ribbons attached to a mark run down
the band of the mark to their feet. If the two feet are joined by a cup, the joined ribbon is a
finger that hangs down the band; the finger is retracted into the square of the mark, where the
ribbon then crosses the square along the bridge of the mark.

## Main results

* `RibbonGraphB.Diagram.TailSystem.IsClear.lt_of_fromBottom_mem`: a cut ribbon read from its
  foot lies over the chart of its coupon only before the splice.
* `RibbonGraphB.Diagram.IsCupJoin.exists_retract`: the retraction for a site for a cup whose
  two ribbons are, near their feet, a turn and a shift in the chart of a tail.
* `RibbonGraphB.Diagram.IsMark.exists_retract`: the retraction for the two feet of a mark; the
  ribbons of the new diagram are ribbons of the cut diagram away from the continuations of the
  two legs, or the bridge of the mark.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- A jet of a framed curve lies over the point of the curve. -/
theorem fst_eq_of_mem_jetSet {γ ν : ℝ → ℝ × ℝ × ℝ} {ε : ℝ} {X : C} {s : ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ jetSet γ ν ε X s) :
    z.1 = γ s := by
  obtain ⟨a, -, b, -, c, rfl⟩ := hz
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A A' A'' B : Boundary C} {W : Diagram A B}

/-- The parameter of a ribbon at the height `z` above an end, read at the speed `c`. -/
theorem level_sub_outward_mul_mem (e : Bool) {z c : ℝ} (hc : 0 < c) (h0 : 0 ≤ z) (h1 : z ≤ c) :
    level e - outward e * (z / c) ∈ Icc (0 : ℝ) 1 := by
  have h2 : 0 ≤ z / c := div_nonneg h0 hc.le
  have h3 : z / c ≤ 1 := (div_le_one hc).2 h1
  cases e
  · simp only [level, outward, Bool.false_eq_true, if_false]
    constructor <;> linarith
  · simp only [level, outward, if_true]
    constructor <;> linarith

namespace TailSystem

variable (τ : W.TailSystem) {G : Diagram A' B} {δ : ℝ}

/-- After the splice, the continuation of a leg is the cut ribbon of the leg read from its
foot. -/
theorem cont_eq_fromBottom (hδ : 0 < δ)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) (ℓ : W.graph.Leg)
    {t : ℝ} (ht : 2 * δ ≤ t) :
    τ.cont ℓ t = G.fromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
      (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) (τ.legTime ℓ - τ.legSpeed ℓ * t) := by
  have hsp := τ.legSpeed_pos ℓ
  have h := (τ.fromBottom_eq_cont hδ hG ℓ (z := τ.legTime ℓ - τ.legSpeed ℓ * t)
    (by nlinarith)).1
  rw [h]
  congr 1
  rw [lead]
  field_simp
  ring

/-- The speed at which the cut ribbon of a leg is read from its foot is positive, and the
ribbon is read up to a height above the lower edge of the band. -/
theorem legTime_lt_mul_cutScale (ℓ : W.graph.Leg) :
    τ.legTime ℓ < τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1 := by
  rw [← τ.legSpeed_mul_lead ℓ]
  exact mul_lt_mul_of_pos_left (τ.lead_lt_cutScale ℓ) (τ.legSpeed_pos ℓ)

/-- A point of the cut ribbon of a leg at or above the end of the splice, read from the foot,
is not a point of the continuation of the leg after the splice. -/
theorem fromBottom_notMem_cont (hδ : 0 < δ)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) (ℓ : W.graph.Leg)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : τ.legTime ℓ - 2 * δ * τ.legSpeed ℓ ≤ z)
    (hzc : z ≤ τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) :
    G.fromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
      (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z ∉
        τ.cont ℓ '' Ioc (2 * δ) (τ.lead ℓ) := by
  rintro ⟨t, ht, h⟩
  have hsp := τ.legSpeed_pos ℓ
  have hc : 0 < τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1 :=
    (τ.legTime_pos ℓ).trans (τ.legTime_lt_mul_cutScale ℓ)
  have ht' : τ.legSpeed ℓ * t ≤ τ.legTime ℓ := by
    rw [← τ.legSpeed_mul_lead ℓ]
    exact mul_le_mul_of_nonneg_left ht.2 hsp.le
  have ht0 : 0 ≤ τ.legSpeed ℓ * t := mul_nonneg hsp.le (by linarith [ht.1])
  have hlt := τ.legTime_lt_mul_cutScale ℓ
  rw [τ.cont_eq_fromBottom hδ hG ℓ ht.1.le] at h
  have hinj := (G.strand_injective _ _ _ _
    (level_sub_outward_mul_mem _ hc (by linarith) (by linarith))
    (level_sub_outward_mul_mem _ hc hz0 hzc) h).2
  rcases hinj with h1 | ⟨h1, -⟩
  · have h2 : (τ.legTime ℓ - τ.legSpeed ℓ * t) /
        (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) =
        z / (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) :=
      mul_left_cancel₀ (outward_ne_zero (W.graph.legEnd ℓ).2) (by linarith)
    have h3 : τ.legTime ℓ - τ.legSpeed ℓ * t = z := (div_left_inj' hc.ne').1 h2
    nlinarith [ht.1]
  · have h4 : G.graph.annular (hG.ribbon (W.graph.legEnd ℓ).1) = false :=
      (annular_cast hG.1 _).trans (W.graph.annular_legEnd ℓ)
    exact absurd (h1.symm.trans h4) (by simp)

/-- A point of another ribbon of the cut diagram is not a point of the continuation of a leg
after the splice. -/
theorem strand_notMem_cont_of_ne (hδ : 0 < δ)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) (ℓ : W.graph.Leg)
    {ρ : Fin G.graph.ribbons} (hρ : ρ ≠ hG.ribbon (W.graph.legEnd ℓ).1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : G.strand ρ u ∉ τ.cont ℓ '' Ioc (2 * δ) (τ.lead ℓ) := by
  rintro ⟨t, ht, h⟩
  have hsp := τ.legSpeed_pos ℓ
  have hc : 0 < τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1 :=
    (τ.legTime_pos ℓ).trans (τ.legTime_lt_mul_cutScale ℓ)
  have ht' : τ.legSpeed ℓ * t ≤ τ.legTime ℓ := by
    rw [← τ.legSpeed_mul_lead ℓ]
    exact mul_le_mul_of_nonneg_left ht.2 hsp.le
  have ht0 : 0 ≤ τ.legSpeed ℓ * t := mul_nonneg hsp.le (by linarith [ht.1])
  have hlt := τ.legTime_lt_mul_cutScale ℓ
  rw [τ.cont_eq_fromBottom hδ hG ℓ ht.1.le] at h
  exact hρ (G.strand_injective _ _ _ _ hu
    (level_sub_outward_mul_mem _ hc (by linarith) (by linarith)) h.symm).1

variable {τ}

/-- **A cut ribbon read from its foot is over the chart only before the splice.** Let the
tails be clear with their bands off the squares, let `R` be a part of the chart of the coupon
`c` that stays below the height `2 / 3` and meets the base only in the band, and let no arc of a
splice pass over `R`. If the leg `ℓ` is the only leg of `c` on its ribbon and the point of the
cut ribbon of `ℓ` at the height `z` above its foot lies over `R`, then `z` is below the
splice. -/
theorem IsClear.lt_of_fromBottom_mem (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂, ∀ q ∈ (τ c₁).band, q.2 < 0 → (τ c₁).chart q ∉ W.plaque c₂ '' unitSquare)
    {c : Fin W.graph.coupons} {R : Set (ℝ × ℝ)} (hR : R ⊆ (τ c).region)
    (hR2 : ∀ q ∈ R, q.2 ≤ 2 / 3) (hR0 : ∀ q ∈ R, q.2 ≤ 0 → q ∈ (τ c).band)
    (hδ : 0 < δ)
    (hsp : ∀ ℓ : W.graph.Leg, ∀ t ∈ Icc 0 (2 * δ), τ.splice δ ℓ t ∉ (τ c).chart '' R)
    (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ)) (ℓ : W.graph.Leg)
    (huniq : ∀ ℓ' : W.graph.Leg, ℓ'.coupon = c →
      (W.graph.legEnd ℓ').1 = (W.graph.legEnd ℓ).1 → ℓ' = ℓ)
    {z : ℝ} (hz0 : 0 ≤ z) (hzc : z ≤ τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1)
    (hmem : G.fromBottom (hG.ribbon (W.graph.legEnd ℓ).1) (W.graph.legEnd ℓ).2
      (τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1) z ∈ (τ c).chart '' R) :
    z < τ.legTime ℓ - 2 * δ * τ.legSpeed ℓ := by
  have hsp' := τ.legSpeed_pos ℓ
  have hc : 0 < τ.legSpeed ℓ * τ.cutScale (W.graph.legEnd ℓ).1 :=
    (τ.legTime_pos ℓ).trans (τ.legTime_lt_mul_cutScale ℓ)
  have hs : G.strand (hG.ribbon (W.graph.legEnd ℓ).1) = τ.cutStrand δ (W.graph.legEnd ℓ).1 :=
    hG.strand_ribbon _
  rw [fromBottom, hs] at hmem
  obtain ⟨ℓ', hc', hr', t, ht, hpar⟩ := IsClear.exists_leg_of_cutStrand_mem τ hτ hoff hR hR2 hR0
    hδ hsp _ (level_sub_outward_mul_mem _ hc hz0 hzc) hmem
  obtain rfl := huniq ℓ' hc' hr'
  rw [τ.cutParam_fromBottom ℓ' z] at hpar
  have h2 : τ.lead ℓ' - z / τ.legSpeed ℓ' = t :=
    mul_left_cancel₀ (outward_ne_zero (W.graph.legEnd ℓ').2) (by linarith)
  have h3 : 2 * δ < τ.lead ℓ' - z / τ.legSpeed ℓ' := by rw [h2]; exact ht.1
  rw [lead, ← sub_div, lt_div_iff₀ hsp'] at h3
  linarith

end TailSystem

/-- **Retracting the finger of a cup.** Let `E` be the diagram `G` with a cup put in at a site
whose two ribbons are, near their feet and before the heights `2 * h + depth - t₀` and
`1 + depth - u₀`, the images under the chart of a tail of a turn onto the column `p` and of a
shift onto the column `p'`. If no other part of `G` lies over the region of the chart swept by
the retraction of the finger, there is a diagram `Y` without coupons and annuli, with the
tangles of `E` up to isotopy, every jet of whose ribbons is a jet of another ribbon of `G`, a
jet of one of the two ribbons at or above these heights, or a jet of the path `chordCol` across
the unit square in the chart, between the heights `t₀` and `1 - u₀`. -/
theorem IsCupJoin.exists_retract {G : Diagram A' B} {ρ₁ ρ₂ : Fin G.graph.ribbons}
    {e₁ e₂ : Bool} {c₁ c₂ y₁ y₂ z₀ z₁ d : ℝ}
    (hS : G.IsCupSite ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d)
    (hGann : ∀ r, G.graph.annular r = false) (hA'' : A''.IsCentred) (hB : B.IsCentred)
    {E : Diagram A'' B} (hE : G.IsCupJoin ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d E)
    {c : Fin W.graph.coupons} (T : W.Tail c) (hKinj : InjOn T.chart T.region)
    {dt x p h p' x' w t₀ u₀ : ℝ} (hF : IsFinger dt x p h d p' (z₀ - T.depth))
    (hdt : 2 * dt ≤ h) (hw : 0 < w) (hwx : w ≤ x) (hwx' : w ≤ x') (hx'1 : x' < 1)
    (hp : T.column - T.halfWidth ≤ p) (hp' : p' + w ≤ T.column + T.halfWidth)
    (hy₁ : y₁ = T.shift + p) (hy₂ : y₂ = T.shift + p') (hz₁ : z₁ < T.margin)
    (ht₀ : 0 < t₀) (ht₀' : t₀ < dt / 4) (hu₀ : 0 < u₀) (hu₀' : u₀ < 1 / 3)
    (hc₁ : 2 * h + T.depth < c₁) (hc₂ : 1 + T.depth < c₂)
    (hlo : ∀ z ≤ 2 * h + T.depth - t₀,
      G.fromBottom ρ₁ e₁ c₁ z = T.chart (turnCurve dt x p h (2 * h + T.depth - z)) ∧
      G.frameFromBottom ρ₁ e₁ c₁ z =
        chartNormal T.chart (turnCurve dt x p h (2 * h + T.depth - z)))
    (hhi : ∀ z ≤ 1 + T.depth - u₀,
      G.fromBottom ρ₂ e₂ c₂ z = T.chart (shiftCurve x' p' (1 + T.depth - z)) ∧
      G.frameFromBottom ρ₂ e₂ c₂ z = chartNormal T.chart (shiftCurve x' p' (1 + T.depth - z)))
    (hcl₁ : ∀ z, 0 ≤ z → z ≤ c₁ → G.fromBottom ρ₁ e₁ c₁ z ∈ T.chart ''
        (Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc (dt / 4) (2 / 3) ∪
          Icc p (p' + w) ×ˢ Icc (z₀ - T.depth) (2 / 3)) → z < 2 * h + T.depth - t₀)
    (hcl₂ : ∀ z, 0 ≤ z → z ≤ c₂ → G.fromBottom ρ₂ e₂ c₂ z ∈ T.chart ''
        (Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc (dt / 4) (2 / 3) ∪
          Icc p (p' + w) ×ˢ Icc (z₀ - T.depth) (2 / 3)) → z < 1 + T.depth - u₀)
    (hcl₃ : ∀ r, r ≠ ρ₁ → r ≠ ρ₂ → ∀ u ∈ Icc (0 : ℝ) 1, G.strand r u ∉ T.chart ''
        (Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc (dt / 4) (2 / 3) ∪
          Icc p (p' + w) ×ˢ Icc (z₀ - T.depth) (2 / 3))) :
    ∃ (Y : Diagram A'' B) (h0 : Y.graph.coupons = 0),
      Y.tangleClass h0 hA'' hB = E.tangleClass hE.coupons hA'' hB ∧
      (∀ ρ, Y.graph.annular ρ = false) ∧
      ∀ z ∈ Y.figure.1,
        (∃ r, r ≠ ρ₁ ∧ r ≠ ρ₂ ∧ ∃ u ∈ Icc (0 : ℝ) 1, z ∈ jetSet (G.strand r) (G.framing r)
          (outward (G.graph.dir r)) (G.colouring.ribbon r) u) ∨
        (∃ ζ, 2 * h + T.depth - t₀ ≤ ζ ∧ ζ ≤ c₁ ∧ z ∈ jetSet (G.strand ρ₁) (G.framing ρ₁)
          (outward (G.graph.dir ρ₁)) (G.colouring.ribbon ρ₁)
          (level e₁ - outward e₁ * (ζ / c₁))) ∨
        (∃ ζ, 1 + T.depth - u₀ ≤ ζ ∧ ζ ≤ c₂ ∧ z ∈ jetSet (G.strand ρ₂) (G.framing ρ₂)
          (outward (G.graph.dir ρ₂)) (G.colouring.ribbon ρ₂)
          (level e₂ - outward e₂ * (ζ / c₂))) ∨
        ∃ η ∈ Ioo t₀ (1 - u₀), z ∈ jetSet (fun η => T.chart (chordCol x x' η, η))
          (fun η => chartNormal T.chart (chordCol x x' η, η))
          (outward (G.graph.dir ρ₁ == e₁)) (G.colouring.ribbon ρ₁) η := by
  have hd := hS.d_pos
  have hz₀ := hS.z₀_pos
  have hzd := hS.lt_z₁
  have hdt0 := hF.d_pos
  have hmd := T.margin_lt
  have hhn := hF.hairpin_neg
  have hh3 := hF.h_lt
  obtain ⟨ρ₀, ι, hann₀, hcol₀, ⟨rev, hdir₀, hstr₀⟩, hrest⟩ := hE.exists_ribbons
  have ha : 0 < c₁ + c₂ - 2 * z₀ := by linarith [hS.lt_c₁, hS.lt_c₂]
  have hc₁0 : 0 < c₁ := by linarith [hS.lt_c₁]
  have hc₂0 : 0 < c₂ := by linarith [hS.lt_c₂]
  -- the time of the finger along the joined ribbon
  obtain ⟨κ₀, κ, hκθ, hκsign, hκmem, hκ⟩ : ∃ κ₀ κ : ℝ,
      (∀ s : ℝ, z₀ - c₁ + (if rev then 1 - s else s) * (c₁ + c₂ - 2 * z₀) =
        κ₀ + κ * s - (2 * h - (z₀ - T.depth))) ∧
      outward (E.graph.dir ρ₀) * κ = outward (G.graph.dir ρ₁ == e₁) * (c₁ + c₂ - 2 * z₀) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        κ₀ + κ * s - (2 * h - (z₀ - T.depth)) ∈ Icc (z₀ - c₁) (c₂ - z₀)) ∧
      (κ₀ < t₀ ∧ 1 + 2 * (h - (z₀ - T.depth)) - u₀ < κ₀ + κ ∨
        κ₀ + κ < t₀ ∧ 1 + 2 * (h - (z₀ - T.depth)) - u₀ < κ₀) := by
    cases rev
    · refine ⟨z₀ - c₁ + (2 * h - (z₀ - T.depth)), c₁ + c₂ - 2 * z₀, fun s => ?_, ?_, ?_, ?_⟩
      · simp only [Bool.false_eq_true, if_false]
        ring
      · rw [hdir₀]
        simp
      · intro s hs
        constructor <;> nlinarith [hs.1, hs.2]
      · left
        constructor <;> linarith
    · refine ⟨c₂ - z₀ + (2 * h - (z₀ - T.depth)), -(c₁ + c₂ - 2 * z₀), fun s => ?_, ?_, ?_, ?_⟩
      · simp only [if_true]
        ring
      · rw [hdir₀]
        simp [outward_not]
        ring
      · intro s hs
        constructor <;> nlinarith [hs.1, hs.2]
      · right
        constructor <;> linarith
  have hstr : ∀ s : ℝ,
      E.strand ρ₀ s = G.joinCurve ρ₁ ρ₂ e₁ e₂ c₁ c₂ y₁ y₂ z₀ z₁ d
        (κ₀ + κ * s - (2 * h - (z₀ - T.depth))) ∧
      E.framing ρ₀ s = G.joinFrame ρ₁ ρ₂ e₁ e₂ c₁ c₂ z₀ z₁ d
        (κ₀ + κ * s - (2 * h - (z₀ - T.depth))) := by
    intro s
    rw [← hκθ s]
    exact hstr₀ s
  have hstrand : ∀ s, κ₀ + κ * s ∈ Icc t₀ (1 + 2 * (h - (z₀ - T.depth)) - u₀) →
      E.strand ρ₀ s = T.chart (fingerCurve dt x p h d p' (z₀ - T.depth) x' (κ₀ + κ * s)) ∧
      E.framing ρ₀ s =
        chartNormal T.chart (fingerCurve dt x p h d p' (z₀ - T.depth) x' (κ₀ + κ * s)) := by
    intro s hs
    have key := hS.joinCurve_eq_chart_fingerCurve hF hy₁ hy₂ hz₁ T.chart_foot
      (fun q hq => T.chartNormal_foot hq) hlo hhi
      (θ := κ₀ + κ * s - (2 * h - (z₀ - T.depth))) (by linarith [hs.1]) (by linarith [hs.2])
    have e : κ₀ + κ * s - (2 * h - (z₀ - T.depth)) + (2 * h - (z₀ - T.depth)) = κ₀ + κ * s := by
      ring
    rw [e] at key
    rw [(hstr s).1, (hstr s).2]
    exact key
  have hclear : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ q ∈ Icc (min x x' - w) (max (p' + w) x') ×ˢ Icc (dt / 4) (2 / 3) ∪
        Icc p (p' + w) ×ˢ Icc (z₀ - T.depth) (2 / 3),
      E.strand r s = T.chart q →
        r = ρ₀ ∧ κ₀ + κ * s ∈ Icc t₀ (1 + 2 * (h - (z₀ - T.depth)) - u₀) := by
    intro r s hs q hq hEq
    by_cases hr : r = ρ₀
    · subst hr
      refine ⟨rfl, ?_⟩
      have hθ := hκmem s hs
      by_contra hcon
      rw [mem_Icc, not_and_or, not_le, not_le] at hcon
      rcases hcon with hcon | hcon
      · have h3 : κ₀ + κ * s - (2 * h - (z₀ - T.depth)) ≤ -d := by linarith
        have hlt := hcl₁ (z₀ - (κ₀ + κ * s - (2 * h - (z₀ - T.depth)))) (by linarith)
          (by linarith [hθ.1]) ⟨q, hq, by rw [← hEq, (hstr s).1, hS.joinCurve_of_le h3]⟩
        linarith
      · have h3 : d ≤ κ₀ + κ * s - (2 * h - (z₀ - T.depth)) := by linarith
        have hlt := hcl₂ (z₀ + (κ₀ + κ * s - (2 * h - (z₀ - T.depth)))) (by linarith)
          (by linarith [hθ.2]) ⟨q, hq, by rw [← hEq, (hstr s).1, hS.joinCurve_of_ge h3]⟩
        linarith
    · exfalso
      obtain ⟨-, -, revr, -, hstrr⟩ := hrest (ι.symm ⟨r, hr⟩)
      rw [Equiv.apply_symm_apply] at hstrr
      have hs' : (if revr then 1 - s else s) ∈ Icc (0 : ℝ) 1 := by
        cases revr
        · exact hs
        · exact ⟨by simp only [if_true]; linarith [hs.2], by simp only [if_true]; linarith [hs.1]⟩
      exact hcl₃ _ (ι.symm ⟨r, hr⟩).2.1 (ι.symm ⟨r, hr⟩).2.2 _ hs'
        ⟨q, hq, by rw [← hEq]; exact (hstrr s).1⟩
  obtain ⟨S, hSc, hSmono, hSlo, hShi, hSd, Y, hY, hYcol, hiso⟩ :=
    exists_retract_of_finger hA'' hB E hE.coupons ρ₀ hann₀ T hKinj hF hdt hw hwx hwx' hx'1 hp hp'
      (by linarith) ht₀ ht₀' (by linarith) (by linarith) hκ hstrand hclear
  have h0 : Y.graph.coupons = 0 := by
    rw [hY.1]
    exact hE.coupons
  refine ⟨Y, h0, ?_, ?_, ?_⟩
  · exact (tangleClass_eq_of_forall_fixedEndIsotopic rfl hY.1 hE.coupons h0 hA'' hB
      (fun hT hT' => hiso hT hT')).symm
  · intro ρ
    obtain ⟨ρ', rfl⟩ := hY.exists_ribbon_eq ρ
    have e : Y.graph.annular (hY.ribbon ρ') = E.graph.annular ρ' := annular_cast hY.1 ρ'
    rw [e]
    by_cases hr : ρ' = ρ₀
    · rw [hr]
      exact hann₀
    · obtain ⟨hannr, -⟩ := hrest (ι.symm ⟨ρ', hr⟩)
      rw [Equiv.apply_symm_apply] at hannr
      rw [hannr]
      exact hGann _
  · have hYs : ∀ s', Y.strand (hY.ribbon ρ₀) s' = E.strand ρ₀ s' +
        (T.chart (chordCol x x' (S (κ₀ + κ * s')), S (κ₀ + κ * s')) -
          T.chart (fingerCurve dt x p h d p' (z₀ - T.depth) x' (κ₀ + κ * s'))) := by
      intro s'
      rw [hY.strand_ribbon]
      exact congrArg (E.strand ρ₀ s' + ·) (if_pos rfl)
    have hYf : ∀ s', Y.framing (hY.ribbon ρ₀) s' = E.framing ρ₀ s' +
        (chartNormal T.chart (chordCol x x' (S (κ₀ + κ * s')), S (κ₀ + κ * s')) -
          chartNormal T.chart (fingerCurve dt x p h d p' (z₀ - T.depth) x' (κ₀ + κ * s'))) := by
      intro s'
      rw [hY.framing_ribbon]
      exact congrArg (E.framing ρ₀ s' + ·) (if_pos rfl)
    -- before and after the finger the retraction does not move the ribbon
    have hzero : ∀ t : ℝ, t ≤ dt / 4 →
        (chordCol x x' (S t), S t) = fingerCurve dt x p h d p' (z₀ - T.depth) x' t := by
      intro t ht
      rw [hSlo t ht, chordCol_of_le (by linarith), fingerCurve_of_le hF x' (by linarith),
        turnCurve_of_le hdt0 (by linarith)]
    have hzero' : ∀ t : ℝ, 2 / 3 + 2 * (h - (z₀ - T.depth)) ≤ t →
        (chordCol x x' (S t), S t) = fingerCurve dt x p h d p' (z₀ - T.depth) x' t := by
      intro t ht
      rw [hShi t (by linarith), chordCol_of_ge (by linarith), fingerCurve_of_ge hF x' (by linarith),
        shiftCurve_of_le (by linarith)]
      exact Prod.ext rfl (by simp only; ring)
    have hcont : Continuous fun s' : ℝ => κ₀ + κ * s' := by fun_prop
    have hder : ∀ s : ℝ, HasDerivAt (fun s' : ℝ => κ₀ + κ * s') κ s := by
      intro s
      simpa using ((hasDerivAt_id s).const_mul κ).const_add κ₀
    intro z hz
    obtain ⟨rY, s, hs, hzj⟩ := Y.mem_figure_fst_iff.1 hz
    obtain ⟨r, rfl⟩ := hY.exists_ribbon_eq rY
    have edir : Y.graph.dir (hY.ribbon r) = E.graph.dir r := hY.dir_ribbon r
    rw [edir, hYcol r] at hzj
    by_cases hr : r = ρ₀
    · subst hr
      have hθ := hκmem s hs
      rw [hcol₀] at hzj
      rcases le_or_gt (κ₀ + κ * s) t₀ with h1 | h1
      · -- the first ribbon, above the splice
        right
        left
        have hopen : ∀ᶠ s' in 𝓝 s, κ₀ + κ * s' < dt / 4 :=
          (hcont.tendsto s).eventually (gt_mem_nhds (by linarith))
        have hev : Y.strand (hY.ribbon r) =ᶠ[𝓝 s] fun s' => G.strand ρ₁
            (level e₁ - outward e₁ * ((z₀ - (κ₀ + κ * s' - (2 * h - (z₀ - T.depth)))) / c₁)) := by
          filter_upwards [hopen] with s' hs'
          rw [hYs s', hzero _ hs'.le, sub_self, add_zero, (hstr s').1,
            hS.joinCurve_of_le (by linarith)]
          rfl
        have hφ : HasDerivAt (fun s' : ℝ =>
            level e₁ - outward e₁ * ((z₀ - (κ₀ + κ * s' - (2 * h - (z₀ - T.depth)))) / c₁))
            (outward e₁ * (κ / c₁)) s := by
          have h2 := (((((hder s).sub_const (2 * h - (z₀ - T.depth))).const_sub z₀).div_const
            c₁).const_mul (outward e₁)).const_sub (level e₁)
          exact h2.congr_deriv (by ring)
        have hν : Y.framing (hY.ribbon r) s = G.framing ρ₁
            (level e₁ - outward e₁ * ((z₀ - (κ₀ + κ * s - (2 * h - (z₀ - T.depth)))) / c₁)) := by
          rw [hYf s, hzero _ (by linarith), sub_self, add_zero, (hstr s).2,
            hS.joinFrame_of_le (by linarith)]
          rfl
        have hε : outward (E.graph.dir r) * (outward e₁ * (κ / c₁)) =
            (c₁ + c₂ - 2 * z₀) / c₁ * outward (G.graph.dir ρ₁) := by
          calc outward (E.graph.dir r) * (outward e₁ * (κ / c₁))
              = outward (E.graph.dir r) * κ * outward e₁ / c₁ := by ring
            _ = (c₁ + c₂ - 2 * z₀) / c₁ * (outward (G.graph.dir ρ₁ == e₁) * outward e₁) := by
              rw [hκsign]
              ring
            _ = (c₁ + c₂ - 2 * z₀) / c₁ * outward (G.graph.dir ρ₁) := by
              rw [outward_beq_mul_outward]
        exact ⟨z₀ - (κ₀ + κ * s - (2 * h - (z₀ - T.depth))), by linarith, by linarith [hθ.1],
          jetSet_subset_of_comp hev hφ ((G.strand_contDiff ρ₁).differentiable (by simp) _) hν
            (div_pos ha hc₁0) hε hzj⟩
      rcases le_or_gt (1 + 2 * (h - (z₀ - T.depth)) - u₀) (κ₀ + κ * s) with h4 | h4
      · -- the second ribbon, above the splice
        right
        right
        left
        have hopen : ∀ᶠ s' in 𝓝 s, 2 / 3 + 2 * (h - (z₀ - T.depth)) < κ₀ + κ * s' :=
          (hcont.tendsto s).eventually (lt_mem_nhds (by linarith))
        have hev : Y.strand (hY.ribbon r) =ᶠ[𝓝 s] fun s' => G.strand ρ₂
            (level e₂ - outward e₂ * ((z₀ + (κ₀ + κ * s' - (2 * h - (z₀ - T.depth)))) / c₂)) := by
          filter_upwards [hopen] with s' hs'
          rw [hYs s', hzero' _ hs'.le, sub_self, add_zero, (hstr s').1,
            hS.joinCurve_of_ge (by linarith)]
          rfl
        have hφ : HasDerivAt (fun s' : ℝ =>
            level e₂ - outward e₂ * ((z₀ + (κ₀ + κ * s' - (2 * h - (z₀ - T.depth)))) / c₂))
            (-(outward e₂ * (κ / c₂))) s := by
          have h2 := (((((hder s).sub_const (2 * h - (z₀ - T.depth))).const_add z₀).div_const
            c₂).const_mul (outward e₂)).const_sub (level e₂)
          exact h2
        have hν : Y.framing (hY.ribbon r) s = G.framing ρ₂
            (level e₂ - outward e₂ * ((z₀ + (κ₀ + κ * s - (2 * h - (z₀ - T.depth)))) / c₂)) := by
          rw [hYf s, hzero' _ (by linarith), sub_self, add_zero, (hstr s).2,
            hS.joinFrame_of_ge (by linarith)]
          rfl
        have hdir : outward (G.graph.dir ρ₁ == e₁) = -outward (G.graph.dir ρ₂ == e₂) := by
          rw [hS.dir, outward_not]
        have hε : outward (E.graph.dir r) * (-(outward e₂ * (κ / c₂))) =
            (c₁ + c₂ - 2 * z₀) / c₂ * outward (G.graph.dir ρ₂) := by
          calc outward (E.graph.dir r) * (-(outward e₂ * (κ / c₂)))
              = -(outward (E.graph.dir r) * κ) * outward e₂ / c₂ := by ring
            _ = (c₁ + c₂ - 2 * z₀) / c₂ * (outward (G.graph.dir ρ₂ == e₂) * outward e₂) := by
              rw [hκsign, hdir]
              ring
            _ = (c₁ + c₂ - 2 * z₀) / c₂ * outward (G.graph.dir ρ₂) := by
              rw [outward_beq_mul_outward]
        rw [hS.colour] at hzj
        exact ⟨z₀ + (κ₀ + κ * s - (2 * h - (z₀ - T.depth))), by linarith, by linarith [hθ.2],
          jetSet_subset_of_comp hev hφ ((G.strand_contDiff ρ₂).differentiable (by simp) _) hν
            (div_pos ha hc₂0) hε hzj⟩
      · -- the path across the square
        right
        right
        right
        have hSt₀ : S t₀ = t₀ := hSlo t₀ (by linarith)
        have hSt₄ : S (1 + 2 * (h - (z₀ - T.depth)) - u₀) = 1 - u₀ := by
          rw [hShi _ (by linarith)]
          ring
        have hopen : ∀ᶠ s' in 𝓝 s,
            κ₀ + κ * s' ∈ Ioo t₀ (1 + 2 * (h - (z₀ - T.depth)) - u₀) :=
          (hcont.tendsto s).eventually (Ioo_mem_nhds h1 h4)
        have hev : Y.strand (hY.ribbon r) =ᶠ[𝓝 s] fun s' =>
            T.chart (chordCol x x' (S (κ₀ + κ * s')), S (κ₀ + κ * s')) := by
          filter_upwards [hopen] with s' hs'
          rw [hYs s', (hstrand s' ⟨hs'.1.le, hs'.2.le⟩).1]
          abel
        have hφ : HasDerivAt (fun s' : ℝ => S (κ₀ + κ * s')) (deriv S (κ₀ + κ * s) * κ) s :=
          ((hSc.differentiable (by simp) _).hasDerivAt).comp s (hder s)
        have hdiff : DifferentiableAt ℝ (fun η : ℝ => T.chart (chordCol x x' η, η))
            (S (κ₀ + κ * s)) :=
          ((T.chart_contDiff.comp ((contDiff_chordCol x x').prodMk contDiff_id)).differentiable
            (by simp)) _
        have hν : Y.framing (hY.ribbon r) s =
            chartNormal T.chart (chordCol x x' (S (κ₀ + κ * s)), S (κ₀ + κ * s)) := by
          rw [hYf s, (hstrand s ⟨h1.le, h4.le⟩).2]
          abel
        have hε : outward (E.graph.dir r) * (deriv S (κ₀ + κ * s) * κ) =
            deriv S (κ₀ + κ * s) * (c₁ + c₂ - 2 * z₀) * outward (G.graph.dir ρ₁ == e₁) := by
          calc outward (E.graph.dir r) * (deriv S (κ₀ + κ * s) * κ)
              = deriv S (κ₀ + κ * s) * (outward (E.graph.dir r) * κ) := by ring
            _ = deriv S (κ₀ + κ * s) * (c₁ + c₂ - 2 * z₀) * outward (G.graph.dir ρ₁ == e₁) := by
              rw [hκsign]
              ring
        refine ⟨S (κ₀ + κ * s), ⟨?_, ?_⟩, jetSet_subset_of_comp hev hφ hdiff hν
          (mul_pos (hSd _) ha) hε hzj⟩
        · rw [← hSt₀]
          exact hSmono h1
        · rw [← hSt₄]
          exact hSmono h4
    · -- the other ribbons
      left
      obtain ⟨-, hcolr, revr, hdirr, hstrr⟩ := hrest (ι.symm ⟨r, hr⟩)
      rw [Equiv.apply_symm_apply] at hcolr hdirr hstrr
      have hs' : (if revr then 1 - s else s) ∈ Icc (0 : ℝ) 1 := by
        cases revr
        · exact hs
        · exact ⟨by simp only [if_true]; linarith [hs.2], by simp only [if_true]; linarith [hs.1]⟩
      have hYr : Y.strand (hY.ribbon r) = E.strand r := by
        rw [hY.strand_ribbon]
        funext s'
        rw [if_neg hr, add_zero]
      have hYfr : Y.framing (hY.ribbon r) = E.framing r := by
        rw [hY.framing_ribbon]
        funext s'
        rw [if_neg hr, add_zero]
      rw [hYr, hYfr] at hzj
      have hφ : HasDerivAt (fun s' : ℝ => if revr then 1 - s' else s')
          (if revr then -1 else 1) s := by
        cases revr
        · exact hasDerivAt_id' s
        · exact (hasDerivAt_id' s).const_sub 1
      have hε : outward (E.graph.dir r) * (if revr then -1 else 1) =
          1 * outward (G.graph.dir (ι.symm ⟨r, hr⟩).1) := by
        rw [hdirr]
        cases revr <;> simp [outward_not]
      have hzG := jetSet_subset_of_comp (γ₂ := G.strand (ι.symm ⟨r, hr⟩).1)
        (ν₂ := G.framing (ι.symm ⟨r, hr⟩).1) (Eventually.of_forall fun t => (hstrr t).1) hφ
        ((G.strand_contDiff _).differentiable (by simp) _) (hstrr s).2 one_pos hε hzj
      rw [hcolr] at hzG
      exact ⟨_, (ι.symm ⟨r, hr⟩).2.1, (ι.symm ⟨r, hr⟩).2.2, _, hs', hzG⟩

/-- **The finger of a mark is retracted.** Let `c` be a mark of the diagram `W` with a clear
system of tails whose bands, below the bases, do not meet the squares. For every small splicing
width `δ`, every diagram `G` with the ribbons of `W` cut along the tails over the bottom of `W`
and the feet, every site for a cup at the two feet of the mark below the margin of its tail, and
every diagram `E` that is `G` with the cup put in, there is a diagram `Y` without coupons and
annuli, with the tangles of `E` up to isotopy, whose ribbons are ribbons of `G` away from the
continuations of the two legs of the mark after their splices, or the bridge of the mark between
the ends of the two splices. -/
theorem IsMark.exists_retract {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (hm : W.IsMark c x₀ x₁) (hann : ∀ ρ, W.graph.annular ρ = false) (τ : W.TailSystem)
    (hτ : τ.IsClear)
    (hoff : ∀ c₁ c₂ (q : ℝ × ℝ), q ∈ (τ c₁).band → q.2 < 0 →
      (τ c₁).chart q ∉ W.plaque c₂ '' unitSquare)
    (i : Fin (W.graph.legs c false).length) (j : Fin (W.graph.legs c true).length)
    (hB : B.IsCentred) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∀ {A' : Boundary C} (G : Diagram A' B)
      (hG : G.HasStrands W.graph.cut (τ.cutStrand δ) (τ.cutFraming δ))
      (_ : A'.pts = A.pts ∪ τ.feet) (z₀ z₁ d : ℝ),
      z₁ < (τ c).margin →
      G.IsCupSite (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1)
        (hG.ribbon (W.graph.legEnd ⟨c, true, j⟩).1) (W.graph.legEnd ⟨c, false, i⟩).2
        (W.graph.legEnd ⟨c, true, j⟩).2
        (τ.legSpeed ⟨c, false, i⟩ * τ.cutScale (W.graph.legEnd ⟨c, false, i⟩).1)
        (τ.legSpeed ⟨c, true, j⟩ * τ.cutScale (W.graph.legEnd ⟨c, true, j⟩).1)
        ((τ c).shift + τ.legColumn ⟨c, false, i⟩) ((τ c).shift + τ.legColumn ⟨c, true, j⟩)
        z₀ z₁ d →
      ∀ {A'' : Boundary C} (hA'' : A''.IsCentred) (E : Diagram A'' B)
        (hE : G.IsCupJoin (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1)
          (hG.ribbon (W.graph.legEnd ⟨c, true, j⟩).1) (W.graph.legEnd ⟨c, false, i⟩).2
          (W.graph.legEnd ⟨c, true, j⟩).2
          (τ.legSpeed ⟨c, false, i⟩ * τ.cutScale (W.graph.legEnd ⟨c, false, i⟩).1)
          (τ.legSpeed ⟨c, true, j⟩ * τ.cutScale (W.graph.legEnd ⟨c, true, j⟩).1)
          ((τ c).shift + τ.legColumn ⟨c, false, i⟩) ((τ c).shift + τ.legColumn ⟨c, true, j⟩)
          z₀ z₁ d E),
      ∃ (Y : Diagram A'' B) (h0 : Y.graph.coupons = 0),
        Y.tangleClass h0 hA'' hB = E.tangleClass hE.coupons hA'' hB ∧
        (∀ ρ, Y.graph.annular ρ = false) ∧
        ∀ z ∈ Y.figure.1,
          (z ∈ G.figure.1 ∧
            z.1 ∉ τ.cont ⟨c, false, i⟩ '' Ioc (2 * δ) (τ.lead ⟨c, false, i⟩) ∧
            z.1 ∉ τ.cont ⟨c, true, j⟩ '' Ioc (2 * δ) (τ.lead ⟨c, true, j⟩)) ∨
          ∃ η ∈ Icc (2 * δ * τ.legSpeed ⟨c, false, i⟩) (1 - 2 * δ * τ.legSpeed ⟨c, true, j⟩),
            z ∈ τ.bridgeJets δ ⟨c, false, i⟩ ⟨c, true, j⟩ η := by
  have hsp₀ := τ.legSpeed_pos ⟨c, false, i⟩
  have hsp₁ := τ.legSpeed_pos ⟨c, true, j⟩
  have hdt := (τ c).turnSize_pos
  have hh2 := τ.le_turnHeight i
  have hh3 := τ.turnHeight_lt i
  have hx := W.legX_mem_Ioo ⟨c, false, i⟩
  have hx' := W.legX_mem_Ioo ⟨c, true, j⟩
  have hxp : W.legX ⟨c, false, i⟩ < τ.legColumn ⟨c, false, i⟩ := τ.legX_lt_legColumn i rfl
  have hpp := τ.legColumn_bottom_lt_top i j
  have hpm : (τ c).column - (τ c).halfWidth < τ.legColumn ⟨c, false, i⟩ ∧
      τ.legColumn ⟨c, false, i⟩ < (τ c).column + (τ c).halfWidth := τ.legColumn_mem ⟨c, false, i⟩
  have hpm' : (τ c).column - (τ c).halfWidth < τ.legColumn ⟨c, true, j⟩ ∧
      τ.legColumn ⟨c, true, j⟩ < (τ c).column + (τ c).halfWidth := τ.legColumn_mem ⟨c, true, j⟩
  have hT₀ : τ.legTime ⟨c, false, i⟩ = 2 * τ.turnHeight ⟨c, false, i⟩ + (τ c).depth := by
    simp [TailSystem.legTime]
  have hT₁ : τ.legTime ⟨c, true, j⟩ = 1 + (τ c).depth := by
    simp [TailSystem.legTime]
  have hdepth := (τ c).depth_pos
  have hmd := (τ c).margin_lt
  have hcol := (τ c).column_pos
  have hcol' := (τ c).column_lt
  -- the width of the window and the region of the chart swept by the retraction
  obtain ⟨w, hw, hwx, hwx', hwp⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ W.legX ⟨c, false, i⟩ ∧
      w ≤ W.legX ⟨c, true, j⟩ ∧
      τ.legColumn ⟨c, true, j⟩ + w ≤ (τ c).column + (τ c).halfWidth :=
    ⟨min (min (W.legX ⟨c, false, i⟩) (W.legX ⟨c, true, j⟩))
        ((τ c).column + (τ c).halfWidth - τ.legColumn ⟨c, true, j⟩),
      lt_min (lt_min hx.1 hx'.1) (by linarith [hpm'.2]),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      by
        have h := min_le_right (min (W.legX ⟨c, false, i⟩) (W.legX ⟨c, true, j⟩))
          ((τ c).column + (τ c).halfWidth - τ.legColumn ⟨c, true, j⟩)
        linarith⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Set (ℝ × ℝ), R =
      Icc (min (W.legX ⟨c, false, i⟩) (W.legX ⟨c, true, j⟩) - w)
          (max (τ.legColumn ⟨c, true, j⟩ + w) (W.legX ⟨c, true, j⟩)) ×ˢ
        Icc ((τ c).turnSize / 4) (2 / 3) ∪
      Icc (τ.legColumn ⟨c, false, i⟩) (τ.legColumn ⟨c, true, j⟩ + w) ×ˢ
        Icc (-(τ c).depth) (2 / 3) := ⟨_, rfl⟩
  have hRc : IsCompact R := by
    rw [hRdef]
    exact (isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)
  have hR : R ⊆ (τ c).region := by
    rw [hRdef]
    rintro q (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · refine Or.inl ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
      · linarith [le_min hwx hwx']
      · exact h2.trans (max_le (by linarith) hx'.2.le)
    · rcases le_or_gt 0 q.2 with h0 | h0
      · exact Or.inl ⟨⟨by linarith, by linarith⟩, ⟨h0, by linarith⟩⟩
      · exact Or.inr ⟨⟨by linarith, by linarith⟩, ⟨h3, h0.le⟩⟩
  have hR2 : ∀ q ∈ R, q.2 ≤ 2 / 3 := by
    rw [hRdef]
    rintro q (⟨-, -, h4⟩ | ⟨-, -, h4⟩) <;> exact h4
  have hR0 : ∀ q ∈ R, q.2 ≤ 0 → q ∈ (τ c).band := by
    rw [hRdef]
    rintro q (⟨-, h3, -⟩ | ⟨⟨h1, h2⟩, h3, -⟩) h0
    · linarith
    · exact ⟨⟨by linarith, by linarith⟩, ⟨h3, h0⟩⟩
  obtain ⟨δ₁, hδ₁, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hτ.eventually_splice_notMem_image hRc hR hR2 hR0)
  have hδ₁' : (0 : ℝ) < δ₁ := hδ₁
  refine ⟨min δ₁ (min ((τ c).turnSize / (8 * τ.legSpeed ⟨c, false, i⟩))
    (1 / (6 * τ.legSpeed ⟨c, true, j⟩))), lt_min hδ₁' (lt_min (by positivity) (by positivity)),
    ?_⟩
  intro δ hδ A' G hG hpts z₀ z₁ d hz₁ hS A'' hA'' E hE
  have hδ0 : 0 < δ := hδ.1
  have hδa : 2 * δ * τ.legSpeed ⟨c, false, i⟩ < (τ c).turnSize / 4 := by
    have h1 := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hδb : 2 * δ * τ.legSpeed ⟨c, true, j⟩ < 1 / 3 := by
    have h1 := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hsplice : ∀ ℓ : W.graph.Leg, ∀ t ∈ Icc 0 (2 * δ), τ.splice δ ℓ t ∉ (τ c).chart '' R :=
    hev ⟨hδ0, hδ.2.trans_le (min_le_left _ _)⟩
  have hd := hS.d_pos
  have hz₀ := hS.z₀_pos
  have hzd := hS.lt_z₁
  have hc₁ := τ.legTime_lt_mul_cutScale ⟨c, false, i⟩
  have hc₂ := τ.legTime_lt_mul_cutScale ⟨c, true, j⟩
  have hF : IsFinger (τ c).turnSize (W.legX ⟨c, false, i⟩) (τ.legColumn ⟨c, false, i⟩)
      (τ.turnHeight ⟨c, false, i⟩) d (τ.legColumn ⟨c, true, j⟩) (z₀ - (τ c).depth) :=
    { d_pos := hdt
      d_lt := by linarith
      h_lt := hh3
      d₂_pos := hd
      hairpin_neg := by linarith
      x_lt := hxp
      p_lt := hpp
      d₂_le := by
        have := hS.d_le
        linarith }
  have hne : (W.graph.legEnd ⟨c, false, i⟩).1 ≠ (W.graph.legEnd ⟨c, true, j⟩).1 :=
    fun h => hS.ne (congrArg hG.ribbon h)
  have huniq₀ : ∀ ℓ' : W.graph.Leg, ℓ'.coupon = c →
      (W.graph.legEnd ℓ').1 = (W.graph.legEnd ⟨c, false, i⟩).1 → ℓ' = ⟨c, false, i⟩ := by
    intro ℓ' hc' hr'
    rcases hm.leg_eq i j hc' with rfl | rfl
    · rfl
    · exact absurd hr'.symm hne
  have huniq₁ : ∀ ℓ' : W.graph.Leg, ℓ'.coupon = c →
      (W.graph.legEnd ℓ').1 = (W.graph.legEnd ⟨c, true, j⟩).1 → ℓ' = ⟨c, true, j⟩ := by
    intro ℓ' hc' hr'
    rcases hm.leg_eq i j hc' with rfl | rfl
    · exact absurd hr' hne
    · rfl
  -- the two ribbons near their feet, in the chart
  have hlo : ∀ z ≤ τ.legTime ⟨c, false, i⟩ - 2 * δ * τ.legSpeed ⟨c, false, i⟩,
      G.fromBottom (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1) (W.graph.legEnd ⟨c, false, i⟩).2
          (τ.legSpeed ⟨c, false, i⟩ * τ.cutScale (W.graph.legEnd ⟨c, false, i⟩).1) z =
        (τ c).chart (turnCurve (τ c).turnSize (W.legX ⟨c, false, i⟩) (τ.legColumn ⟨c, false, i⟩)
          (τ.turnHeight ⟨c, false, i⟩) (2 * τ.turnHeight ⟨c, false, i⟩ + (τ c).depth - z)) ∧
      G.frameFromBottom (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1)
          (W.graph.legEnd ⟨c, false, i⟩).2
          (τ.legSpeed ⟨c, false, i⟩ * τ.cutScale (W.graph.legEnd ⟨c, false, i⟩).1) z =
        chartNormal (τ c).chart (turnCurve (τ c).turnSize (W.legX ⟨c, false, i⟩)
          (τ.legColumn ⟨c, false, i⟩) (τ.turnHeight ⟨c, false, i⟩)
          (2 * τ.turnHeight ⟨c, false, i⟩ + (τ c).depth - z)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := τ.fromBottom_eq_cont hδ0 hG ⟨c, false, i⟩ hz
    have e : τ.legSpeed ⟨c, false, i⟩ *
        (τ.lead ⟨c, false, i⟩ - z / τ.legSpeed ⟨c, false, i⟩) =
        2 * τ.turnHeight ⟨c, false, i⟩ + (τ c).depth - z := by
      rw [mul_sub, τ.legSpeed_mul_lead, mul_div_cancel₀ _ hsp₀.ne', hT₀]
    rw [h1, h2, TailSystem.cont, TailSystem.contFrame, e, τ.legCurve_bottom i]
    exact ⟨rfl, rfl⟩
  have hhi : ∀ z ≤ τ.legTime ⟨c, true, j⟩ - 2 * δ * τ.legSpeed ⟨c, true, j⟩,
      G.fromBottom (hG.ribbon (W.graph.legEnd ⟨c, true, j⟩).1) (W.graph.legEnd ⟨c, true, j⟩).2
          (τ.legSpeed ⟨c, true, j⟩ * τ.cutScale (W.graph.legEnd ⟨c, true, j⟩).1) z =
        (τ c).chart (shiftCurve (W.legX ⟨c, true, j⟩) (τ.legColumn ⟨c, true, j⟩)
          (1 + (τ c).depth - z)) ∧
      G.frameFromBottom (hG.ribbon (W.graph.legEnd ⟨c, true, j⟩).1)
          (W.graph.legEnd ⟨c, true, j⟩).2
          (τ.legSpeed ⟨c, true, j⟩ * τ.cutScale (W.graph.legEnd ⟨c, true, j⟩).1) z =
        chartNormal (τ c).chart (shiftCurve (W.legX ⟨c, true, j⟩) (τ.legColumn ⟨c, true, j⟩)
          (1 + (τ c).depth - z)) := by
    intro z hz
    obtain ⟨h1, h2⟩ := τ.fromBottom_eq_cont hδ0 hG ⟨c, true, j⟩ hz
    have e : τ.legSpeed ⟨c, true, j⟩ *
        (τ.lead ⟨c, true, j⟩ - z / τ.legSpeed ⟨c, true, j⟩) = 1 + (τ c).depth - z := by
      rw [mul_sub, τ.legSpeed_mul_lead, mul_div_cancel₀ _ hsp₁.ne', hT₁]
    rw [h1, h2, TailSystem.cont, TailSystem.contFrame, e, τ.legCurve_top j]
    exact ⟨rfl, rfl⟩
  have hRb : Icc (min (W.legX ⟨c, false, i⟩) (W.legX ⟨c, true, j⟩) - w)
          (max (τ.legColumn ⟨c, true, j⟩ + w) (W.legX ⟨c, true, j⟩)) ×ˢ
        Icc ((τ c).turnSize / 4) (2 / 3) ∪
      Icc (τ.legColumn ⟨c, false, i⟩) (τ.legColumn ⟨c, true, j⟩ + w) ×ˢ
        Icc (z₀ - (τ c).depth) (2 / 3) ⊆ R := by
    rw [hRdef]
    rintro q (hq | hq)
    · exact Or.inl hq
    · exact Or.inr ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
  have hGann : ∀ r, G.graph.annular r = false := by
    intro r
    obtain ⟨r', rfl⟩ := hG.exists_ribbon_eq r
    exact (annular_cast hG.1 r').trans (hann r')
  have hc₁0 : 0 < τ.legSpeed ⟨c, false, i⟩ * τ.cutScale (W.graph.legEnd ⟨c, false, i⟩).1 :=
    (τ.legTime_pos _).trans hc₁
  have hc₂0 : 0 < τ.legSpeed ⟨c, true, j⟩ * τ.cutScale (W.graph.legEnd ⟨c, true, j⟩).1 :=
    (τ.legTime_pos _).trans hc₂
  have ht₀ : 0 < 2 * δ * τ.legSpeed ⟨c, false, i⟩ := by positivity
  have hu₀ : 0 < 2 * δ * τ.legSpeed ⟨c, true, j⟩ := by positivity
  obtain ⟨Y, h0, hclass, hYann, hjets⟩ := IsCupJoin.exists_retract hS hGann hA'' hB hE (τ c)
    (hτ.injOn_chart_region c (hoff c c)) hF hh2 hw hwx hwx' hx'.2 hpm.1.le hwp rfl rfl hz₁ ht₀ hδa
    hu₀ hδb (by rw [← hT₀]; exact hc₁) (by rw [← hT₁]; exact hc₂)
    (fun z hz => hlo z (by rw [hT₀]; exact hz)) (fun z hz => hhi z (by rw [hT₁]; exact hz))
    (fun z hz0 hzc hmem => by
      have h1 := hτ.lt_of_fromBottom_mem hoff hR hR2 hR0 hδ0 hsplice hG ⟨c, false, i⟩ huniq₀ hz0
        hzc (image_mono hRb hmem)
      rw [hT₀] at h1
      exact h1)
    (fun z hz0 hzc hmem => by
      have h1 := hτ.lt_of_fromBottom_mem hoff hR hR2 hR0 hδ0 hsplice hG ⟨c, true, j⟩ huniq₁ hz0
        hzc (image_mono hRb hmem)
      rw [hT₁] at h1
      exact h1)
    (fun r hr₁ hr₂ u hu hmem => by
      obtain ⟨r', rfl⟩ := hG.exists_ribbon_eq r
      have hs : G.strand (hG.ribbon r') = τ.cutStrand δ r' := hG.strand_ribbon _
      rw [hs] at hmem
      obtain ⟨ℓ, hc, hrℓ, -⟩ := TailSystem.IsClear.exists_leg_of_cutStrand_mem τ hτ hoff hR hR2
        hR0 hδ0 hsplice r' hu (image_mono hRb hmem)
      rcases hm.leg_eq i j hc with rfl | rfl
      · exact hr₁ (congrArg hG.ribbon hrℓ.symm)
      · exact hr₂ (congrArg hG.ribbon hrℓ.symm))
  refine ⟨Y, h0, hclass, hYann, ?_⟩
  intro z hz
  rcases hjets z hz with ⟨r, hr₁, hr₂, u, hu, hzj⟩ | ⟨ζ, hζ, hζc, hzj⟩ | ⟨ζ, hζ, hζc, hzj⟩ |
    ⟨η, hη, hzj⟩
  · left
    refine ⟨G.mem_figure_fst_iff.2 ⟨r, u, hu, hzj⟩, ?_, ?_⟩
    · rw [fst_eq_of_mem_jetSet hzj]
      exact τ.strand_notMem_cont_of_ne hδ0 hG ⟨c, false, i⟩ hr₁ hu
    · rw [fst_eq_of_mem_jetSet hzj]
      exact τ.strand_notMem_cont_of_ne hδ0 hG ⟨c, true, j⟩ hr₂ hu
  · left
    have hζ0 : 0 ≤ ζ := by linarith
    have hu := level_sub_outward_mul_mem (W.graph.legEnd ⟨c, false, i⟩).2 hc₁0 hζ0 hζc
    refine ⟨G.mem_figure_fst_iff.2 ⟨_, _, hu, hzj⟩, ?_, ?_⟩
    · rw [fst_eq_of_mem_jetSet hzj]
      exact τ.fromBottom_notMem_cont hδ0 hG ⟨c, false, i⟩ hζ0 (by rw [hT₀]; exact hζ) hζc
    · rw [fst_eq_of_mem_jetSet hzj]
      exact τ.strand_notMem_cont_of_ne hδ0 hG ⟨c, true, j⟩ hS.ne hu
  · left
    have hζ0 : 0 ≤ ζ := by linarith
    have hu := level_sub_outward_mul_mem (W.graph.legEnd ⟨c, true, j⟩).2 hc₂0 hζ0 hζc
    refine ⟨G.mem_figure_fst_iff.2 ⟨_, _, hu, hzj⟩, ?_, ?_⟩
    · rw [fst_eq_of_mem_jetSet hzj]
      exact τ.strand_notMem_cont_of_ne hδ0 hG ⟨c, false, i⟩ hS.ne.symm hu
    · rw [fst_eq_of_mem_jetSet hzj]
      exact τ.fromBottom_notMem_cont hδ0 hG ⟨c, true, j⟩ hζ0 (by rw [hT₁]; exact hζ) hζc
  · right
    refine ⟨η, ⟨hη.1.le, hη.2.le⟩, ?_⟩
    have hdirG : G.graph.dir (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1) =
        W.graph.dir (W.graph.legEnd ⟨c, false, i⟩).1 := hG.dir_ribbon _
    have hcolG : G.colouring.ribbon (hG.ribbon (W.graph.legEnd ⟨c, false, i⟩).1) =
        W.colouring.ribbon (W.graph.legEnd ⟨c, false, i⟩).1 :=
      τ.colouring_ribbon_legEnd hδ0 hG hpts ⟨c, false, i⟩ (by rw [hT₀]; linarith)
    rw [hdirG, hcolG] at hzj
    have hev : (fun η : ℝ => (τ c).chart
        (chordCol (W.legX ⟨c, false, i⟩) (W.legX ⟨c, true, j⟩) η, η)) =ᶠ[𝓝 η]
        fun t => τ.bridge δ ⟨c, false, i⟩ ⟨c, true, j⟩ (id t) := by
      filter_upwards [Ioo_mem_nhds hη.1 hη.2] with t ht
      exact (τ.bridge_of_mem hδ0 ⟨c, false, i⟩ ⟨c, true, j⟩ ⟨ht.1.le, ht.2.le⟩).symm
    exact jetSet_subset_of_comp (φ := id) hev (hasDerivAt_id η)
      ((τ.contDiff_bridge δ _ _).differentiable (by simp) _)
      (τ.bridgeFrame_of_mem hδ0 ⟨c, false, i⟩ ⟨c, true, j⟩ ⟨hη.1.le, hη.2.le⟩).symm one_pos
      (by rw [mul_one, one_mul]) hzj

end Diagram

end RibbonGraphB

end
