/-
Nested turns in the plane of the centres as ribbon diagrams.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponWord
import Canon.Lemmas.Skein.SLnCounit.EndRow

/-!
# Nested turns

Turns from the places `x i` to the places `1 - x i` of the centre line, with tops that are higher
for the outer turns, form a ribbon diagram with all its ends on the bottom.  It lies in the plane
of the centres, and its tangle reads as a word of caps, one for each turn.

## Main definitions

* `Skein.SLnCounit.IsNestedTurns`: the conditions on the places and on the tops.
* `Skein.SLnCounit.turnDir`, `Skein.SLnCounit.turnPlace`: the directions and places of the ends.
* `Skein.SLnCounit.nestedTurns`: the diagram.

## Main results

* `Skein.SLnCounit.strandFigure_nestedTurns`: its figure.
* `Skein.SLnCounit.exists_isMorseWord_nestedTurns`: its word.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous.WordCat
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

variable {K : ℕ}

/-- Turns of width `d` at increasing places `x` left of the middle with decreasing tops `h`. -/
structure IsNestedTurns (d : ℝ) (x h : Fin K → ℝ) : Prop where
  pos : 0 < d
  low : ∀ i, d < h i
  high : ∀ i, h i < 1
  mem : ∀ i, x i ∈ Ioo (0 : ℝ) (1 / 2)
  mono : StrictMono x
  anti : StrictAnti h

/-- The directions of the ends of nested turns: up on the left, down on the right. -/
def turnDir (K : ℕ) : Fin (K + K) → Bool :=
  Fin.append (fun _ => true) fun _ => false

/-- The places of the ends of nested turns. -/
def turnPlace (x : Fin K → ℝ) : Fin (K + K) → ℝ :=
  Fin.append x fun i => 1 - x i.rev

namespace IsNestedTurns

variable {d : ℝ} {x h : Fin K → ℝ} (hN : IsNestedTurns d x h)

include hN

/-- The ends lie in the interval. -/
theorem turnPlace_mem (p : Fin (K + K)) : turnPlace x p ∈ Ioo (0 : ℝ) 1 := by
  induction p using Fin.addCases with
  | left i =>
    rw [turnPlace, Fin.append_left]
    exact ⟨(hN.mem i).1, by linarith [(hN.mem i).2]⟩
  | right i =>
    rw [turnPlace, Fin.append_right]
    exact ⟨by linarith [(hN.mem i.rev).2], by linarith [(hN.mem i.rev).1]⟩

/-- The ends increase. -/
theorem strictMono_turnPlace : StrictMono (turnPlace x) := by
  intro p q hpq
  induction p using Fin.addCases with
  | left i =>
    induction q using Fin.addCases with
    | left j =>
      simp only [turnPlace, Fin.append_left]
      exact hN.mono (show i.val < j.val from hpq)
    | right j =>
      simp only [turnPlace, Fin.append_left, Fin.append_right]
      linarith [(hN.mem i).2, (hN.mem j.rev).2]
  | right i =>
    induction q using Fin.addCases with
    | left j =>
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hpq
      omega
    | right j =>
      simp only [turnPlace, Fin.append_right]
      have hij : i.val < j.val := Nat.lt_of_add_lt_add_left (show K + i.val < K + j.val from hpq)
      have := hN.mono (Fin.rev_lt_rev.2 (show i < j from hij))
      linarith

/-- The middle of a turn is the only point of it over the middle of the line. -/
theorem turn_fst_eq_half_iff (i : Fin K) {τ : ℝ} :
    (turnCurve d (x i) (1 - x i) (h i) τ).1 = 1 / 2 ↔ τ = h i := by
  have hw : 0 < 1 - 2 * x i := by linarith [(hN.mem i).2]
  constructor
  · intro e
    simp only [turnCurve] at e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := smoothStep_lt_half_of_neg hN.pos (show τ - h i < 0 by linarith)
      nlinarith
    · have := half_lt_smoothStep_of_pos hN.pos (show 0 < τ - h i by linarith)
      nlinarith
  · rintro rfl
    have hm := smoothStep_midpoint (show -d < d by linarith [hN.pos])
    simp only [neg_add_cancel, zero_div] at hm
    simp only [turnCurve, sub_self, hm]
    ring

omit hN in
/-- The top of a turn. -/
theorem turn_snd_top (i : Fin K) : (turnCurve d (x i) (1 - x i) (h i) (h i)).2 = h i := by
  simp [turnCurve]

/-- Turns with different tops and the inner one lower are disjoint. -/
theorem turn_ne_of_lt {i j : Fin K} (hij : i < j) (τ τ' : ℝ) :
    turnCurve d (x i) (1 - x i) (h i) τ ≠ turnCurve d (x j) (1 - x j) (h j) τ' := by
  intro he
  have e1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  have hh := hN.anti hij
  have hx := hN.mono hij
  have hxj := (hN.mem j).2
  have hd := hN.pos
  have hab : -d < d := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = τ - h i := ⟨_, rfl⟩
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = τ' - h j := ⟨_, rfl⟩
  simp only [turnCurve, ← hθ, ← hθ'] at e1 e2
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * smoothStep (-d) d θ - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * smoothStep (-d) d θ' - 1 := ⟨_, rfl⟩
  have hy : (1 - 2 * x i) * a = (1 - 2 * x j) * b := by
    rw [ha, hb]
    linear_combination (2 : ℝ) * e1
  rw [← ha, ← hb] at e2
  have hb0 : 0 ≤ θ' * b := hb ▸ (turn_drop_mem hd θ').1
  have hpos : θ' * b < θ * a := by linarith
  rcases lt_trichotomy θ 0 with hn | hz | hp
  · have ha0 : a < 0 := by linarith [smoothStep_lt_half_of_neg hd hn]
    have hba : b < a := by nlinarith
    have hb1 : b < 0 := by linarith
    have hθθ : θ' < θ := by
      by_contra hc
      have := monotone_smoothStep hab (le_of_not_gt hc)
      linarith
    nlinarith
  · rw [hz, zero_mul] at hpos
    linarith
  · have ha0 : 0 < a := by linarith [half_lt_smoothStep_of_pos hd hp]
    have hba : a < b := by nlinarith
    have hθθ : θ < θ' := by
      by_contra hc
      have := monotone_smoothStep hab (le_of_not_gt hc)
      linarith
    nlinarith

/-- Different turns are disjoint, and a turn is injective. -/
theorem turn_injective {i j : Fin K} {τ τ' : ℝ}
    (he : turnCurve d (x i) (1 - x i) (h i) τ = turnCurve d (x j) (1 - x j) (h j) τ') :
    i = j ∧ τ = τ' := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd he (hN.turn_ne_of_lt hij τ τ')
  · exact ⟨rfl, turnCurve_injective hN.pos (by linarith [(hN.mem i).2]) _ he⟩
  · exact absurd he.symm (hN.turn_ne_of_lt hij τ' τ)

/-- Between its ends a turn is in the open cube. -/
theorem turn_mem_openCube (i : Fin K) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (2 * h i)) :
    ((1 / 2 : ℝ), turnCurve d (x i) (1 - x i) (h i) τ) ∈ openCube := by
  have h1 := turnCurve_fst_mem (d := d) (h := h i) (τ := τ)
    (show x i ≤ 1 - x i by linarith [(hN.mem i).2])
  have h2 := le_turnCurve_snd (x := x i) (p := 1 - x i) (h := h i) (τ := τ) hN.pos
  have h3 := turnCurve_snd_le (x := x i) (p := 1 - x i) (h := h i) (τ := τ) hN.pos
  have h4 : |τ - h i| < h i := abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show (1 / 2 : ℝ) < 1
    norm_num
  all_goals dsimp only
  · linarith [(hN.mem i).1]
  · linarith [(hN.mem i).1]
  · linarith
  · linarith [hN.high i]

end IsNestedTurns

/-- The curve of a turn in the plane of the centres. -/
def turnStrand (d : ℝ) (x h : Fin K → ℝ) (i : Fin K) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, turnCurve d (x i) (1 - x i) (h i) (2 * h i * s))

variable {d : ℝ} {x h : Fin K → ℝ}

/-- The velocity of a turn. -/
theorem hasDerivAt_turnStrand (i : Fin K) (s : ℝ) :
    HasDerivAt (turnStrand d x h i)
      ((0 : ℝ), (2 * h i) • deriv (turnCurve d (x i) (1 - x i) (h i)) (2 * h i * s)) s := by
  have h1 :=
    (hasDerivAt_turnCurve d (x i) (1 - x i) (h i) (2 * h i * s)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun s => 2 * h i * s) (2 * h i) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * h i)
  exact (hasDerivAt_const s (1 / 2 : ℝ)).prodMk (h1.scomp s h2)

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) (hN : IsNestedTurns d x h)

/-- The row of the ends of nested turns. -/
abbrev turnBoundary : Boundary (SLnSkein.VectorCat R n v) :=
  endRow v (turnDir K) (turnPlace x) hN.turnPlace_mem hN.strictMono_turnPlace

/-- The points of the row of the ends. -/
theorem mem_pts_turnBoundary {a : (ℝ × ℝ) × (ℝ × ℝ) × SLnSkein.VectorCat R n v × Bool} :
    a ∈ (turnBoundary v hN).pts ↔
      ∃ i, a = ((1 / 2, x i), (1, 0), colour v, true) ∨
        a = ((1 / 2, 1 - x i), (1, 0), colour v, false) := by
  constructor
  · rintro ⟨p, rfl⟩
    induction p using Fin.addCases with
    | left i => exact ⟨i, Or.inl (by simp [turnPlace, turnDir])⟩
    | right i =>
      exact ⟨i.rev, Or.inr (by simp only [turnPlace, turnDir, Fin.append_right])⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨Fin.castAdd K i, by simp [turnPlace, turnDir]⟩
    · exact ⟨Fin.natAdd K i.rev, by simp only [turnPlace, turnDir, Fin.append_right, Fin.rev_rev]⟩

/-- **Nested turns.** -/
def nestedTurns : Diagram (turnBoundary (R := R) (n := n) v hN) Boundary.empty where
  graph := strands K fun _ => true
  colouring := { ribbon := fun _ => colour v, coupon := fun c => c.elim0 }
  strand := turnStrand d x h
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    cases top
    · obtain ⟨i, rfl | rfl⟩ := (mem_pts_turnBoundary v hN).1 ha
      · refine ⟨(i, false), strands_isFree _ _ _, ?_⟩
        simp only [level, turnStrand, Bool.false_eq_true, if_false, mul_zero,
          turnCurve_of_le hN.pos (show (0 : ℝ) ≤ h i - d by linarith [hN.low i])]
      · refine ⟨(i, true), strands_isFree _ _ _, ?_⟩
        simp only [level, turnStrand, if_true, mul_one, Bool.false_eq_true, if_false,
          turnCurve_of_ge hN.pos (show h i + d ≤ 2 * h i by linarith [hN.low i]), sub_self]
    · exact absurd ha (Set.notMem_empty a)
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun i => contDiff_const.prodMk
    (contDiff_turnCurve d (h i) contDiff_const contDiff_const (contDiff_const.mul contDiff_id))
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun (i : Fin K) s _ => by
    show LinearIndependent ℝ ![deriv (turnStrand d x h i) s, ((1 : ℝ), (0 : ℝ), (0 : ℝ))]
    rw [(hasDerivAt_turnStrand i s).deriv, LinearIndependent.pair_iff]
    intro a b hab
    have hb : b = 0 := by simpa using congrArg Prod.fst hab
    have h2 : (a * (2 * h i)) • deriv (turnCurve d (x i) (1 - x i) (h i)) (2 * h i * s) = 0 := by
      have := congrArg Prod.snd hab
      simpa [hb, smul_smul] using this
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact ⟨(mul_eq_zero.1 h3).resolve_right (by linarith [hN.low i, hN.pos]), hb⟩
    · exact absurd h3 (deriv_turnCurve_ne_zero hN.pos (by linarith [(hN.mem i).2]) _ _)
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r hr => by cases hr
  strand_injective := fun (r r' : Fin K) s s' _ _ he => by
    obtain ⟨e, hs⟩ := hN.turn_injective (congrArg Prod.snd he)
    subst e
    exact ⟨rfl, Or.inl (mul_left_cancel₀ (by linarith [hN.low r, hN.pos]) hs)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun (r : Fin K) s hs hfree => by
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    have hr : 0 < 2 * h r := by linarith [hN.low r, hN.pos]
    exact hN.turn_mem_openCube r ⟨mul_pos hr (lt_of_le_of_ne hs.1 (Ne.symm h0)),
      mul_lt_of_lt_one_right hr (lt_of_le_of_ne hs.2 h1)⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    change Fin K at r
    have hd := hN.pos
    have hl := hN.low r
    have hr : 0 < 2 * h r := by linarith
    refine ⟨false, ?_⟩
    cases e
    · refine ⟨_, (mem_pts_turnBoundary v hN).2 ⟨r, Or.inl rfl⟩, rfl, rfl, ?_, rfl, ?_⟩
      · simp only [level, turnStrand, Bool.false_eq_true, if_false, mul_zero,
          turnCurve_of_le hd (show (0 : ℝ) ≤ h r - d by linarith)]
      · have h' : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), s < (h r - d) / (2 * h r) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (by linarith) hr))
        simp only [level, Bool.false_eq_true, if_false]
        filter_upwards [h'] with s hs
        rw [lt_div_iff₀ hr] at hs
        simp only [turnStrand, turnCurve_of_le hd (show 2 * h r * s ≤ h r - d by linarith),
          and_self]
    · refine ⟨_, (mem_pts_turnBoundary v hN).2 ⟨r, Or.inr rfl⟩, rfl, rfl, ?_, rfl, ?_⟩
      · simp only [level, turnStrand, if_true, mul_one, Bool.false_eq_true, if_false,
          turnCurve_of_ge hd (show h r + d ≤ 2 * h r by linarith), sub_self]
      · have h' : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), (h r + d) / (2 * h r) < s :=
          nhdsWithin_le_nhds (Ioi_mem_nhds ((div_lt_one hr).2 (by linarith)))
        simp only [level, if_true]
        filter_upwards [h'] with s hs
        rw [div_lt_iff₀ hr] at hs
        simp only [turnStrand, turnCurve_of_ge hd (show h r + d ≤ 2 * h r * s by linarith),
          and_self]

/-- **The figure of nested turns.** -/
theorem strandFigure_nestedTurns :
    (nestedTurns (R := R) (n := n) v hN).strandFigure =
      ⋃ i, (curveFigure (fun s => ((1 / 2 : ℝ), turnCurve d (x i) (1 - x i) (h i) (2 * h i * s)))
        (fun _ => (1, 0, 0)) 1 (colour v : SLnSkein.VectorCat R n v)).1 := by
  ext z
  simp only [Diagram.strandFigure, nestedTurns, curveFigure, curveFigureOn, strands, outward,
    mem_iUnion, mem_ofPred_eq, if_true, mul_one]
  rfl

/-- Nested turns have no coupon. -/
theorem couponFigure_nestedTurns : (nestedTurns (R := R) (n := n) v hN).couponFigure = ∅ :=
  eq_empty_of_forall_notMem fun _ hz => by
    obtain ⟨c, -⟩ := hz
    exact c.elim0

/-- Nested turns lie in the plane of the centres. -/
theorem inCentrePlane_nestedTurns : (nestedTurns (R := R) (n := n) v hN).InCentrePlane :=
  fun _ _ _ => ⟨rfl, one_pos⟩

/-! ### The word -/

/-- **The word of nested turns**: one cap for each turn. -/
theorem exists_isMorseWord_nestedTurns
    (h0 : (nestedTurns (R := R) (n := n) v hN).graph.coupons = 0)
    (hA : (turnBoundary (R := R) (n := n) v hN).IsCentred)
    (hB : (Boundary.empty : Boundary (SLnSkein.VectorCat R n v)).IsCentred) :
    ∃ W : List (Slab TangleB.RibbonCat.sig),
      ((nestedTurns v hN).tangle h0 hA hB).toTangleB.IsMorseWord W ∧ W.length = K ∧
        ∀ s ∈ W, ∃ b, s.gen = Gen.cap b := by
  set D := nestedTurns (R := R) (n := n) v hN with hD
  set T := (D.tangle h0 hA hB).toTangleB with hT
  have hann : ∀ r, D.graph.annular r = false := fun _ => rfl
  have hplane := inCentrePlane_nestedTurns (R := R) (n := n) v hN
  have hd := hN.pos
  let q : Fin K → ℝ → ℝ := fun r t => 2 * h r * (1 - t)
  have hq : ∀ r t, HasDerivAt (q r) (-(2 * h r)) t := fun r t => by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul (2 * h r)
  let G : Fin K → ℝ → ℝ := fun r τ => -((2 * smoothStep (-d) d (τ - h r) - 1) +
    (τ - h r) * (2 * deriv (smoothStep (-d) d) (τ - h r)))
  have hz : ∀ r t, HasDerivAt (fun t => (turnCurve d (x r) (1 - x r) (h r) (q r t)).2)
      (G r (q r t) * -(2 * h r)) t := fun r t =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_turnCurve d (x r) (1 - x r) (h r) (q r t))).comp t (hq r t)
  have hy : ∀ r t, HasDerivAt (fun t => (turnCurve d (x r) (1 - x r) (h r) (q r t)).1)
      ((1 - x r - x r) * deriv (smoothStep (-d) d) (q r t - h r) * -(2 * h r)) t := fun r t =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_turnCurve d (x r) (1 - x r) (h r) (q r t))).comp t (hq r t)
  -- the arcs
  have harc : ∀ κ, ∃ r : Fin K, T.comp κ = fun t =>
      ((turnCurve d (x r) (1 - x r) (h r) (q r t)).1, 0,
        (turnCurve d (x r) (1 - x r) (h r) (q r t)).2) := by
    rintro (i | j)
    · refine ⟨(D.graph.arcEquiv i).1, funext fun t => ?_⟩
      show toBox (turnStrand d x h (D.graph.arcEquiv i).1 (dirParam (!true) t)) = _
      simp [toBox, turnStrand, dirParam, q]
    · exact (Diagram.InCentrePlane.isEmpty_circles (D := D) hann).elim j
  have hvel : ∀ (κ) (r : Fin K), (T.comp κ = fun t =>
      ((turnCurve d (x r) (1 - x r) (h r) (q r t)).1, 0,
        (turnCurve d (x r) (1 - x r) (h r) (q r t)).2)) → ∀ t, deriv (T.comp κ) t =
      ((1 - x r - x r) * deriv (smoothStep (-d) d) (q r t - h r) * -(2 * h r), 0,
        G r (q r t) * -(2 * h r)) := fun κ r he t => by
    rw [he]
    exact ((hy r t).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hz r t))).deriv
  -- the critical points
  have hcrit : ∀ (r : Fin K) t, G r (q r t) * -(2 * h r) = 0 → q r t = h r := by
    intro r t e
    rcases mul_eq_zero.1 e with e' | e'
    · by_contra hne
      exact deriv_turnCurve_snd_ne_zero hd hne (neg_eq_zero.1 e')
    · linarith [hN.low r]
  have hsecond : ∀ (κ) (r : Fin K), (T.comp κ = fun t =>
      ((turnCurve d (x r) (1 - x r) (h r) (q r t)).1, 0,
        (turnCurve d (x r) (1 - x r) (h r) (q r t)).2)) → ∀ t, q r t = h r →
      iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t < 0 := by
    intro κ r he t ht
    have e : (fun τ => (T.comp κ τ).2.2) =
        fun τ => (turnCurve d (x r) (1 - x r) (h r) (q r τ)).2 := by rw [he]
    have e' : deriv (fun τ => (turnCurve d (x r) (1 - x r) (h r) (q r τ)).2) =
        fun τ => G r (q r τ) * -(2 * h r) := funext fun τ => (hz r τ).deriv
    have h2 : HasDerivAt (G r) (-(4 * deriv (smoothStep (-d) d) 0)) (q r t) := by
      rw [ht]
      exact hasDerivAt_deriv_turnCurve_snd d (h r)
    have h3 : HasDerivAt (fun τ => G r (q r τ) * -(2 * h r))
        (-(4 * deriv (smoothStep (-d) d) 0) * -(2 * h r) * -(2 * h r)) t :=
      (h2.comp t (hq r t)).mul_const _
    rw [e, iteratedDeriv_succ, iteratedDeriv_one, e', h3.deriv]
    have hp := deriv_smoothStep_midpoint_pos (show -d < d by linarith)
    simp only [neg_add_cancel, zero_div] at hp
    have hh : 0 < h r := by linarith [hN.low r]
    nlinarith [mul_pos hp (mul_pos hh hh)]
  -- the jets
  have hjets : ∀ j ∈ T.jets, ∃ κ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : Fin K,
      (T.comp κ = fun t => ((turnCurve d (x r) (1 - x r) (h r) (q r t)).1, 0,
        (turnCurve d (x r) (1 - x r) (h r) (q r t)).2)) ∧
      j = (T.comp κ t, deriv (T.comp κ) t) := by
    intro j hj
    obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
    obtain ⟨r, hr⟩ := harc κ
    exact ⟨κ, t, ht, r, hr, rfl⟩
  have halone : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, TangleB.proj j'.1 = TangleB.proj j.1 → j'.1 = j.1 :=
    fun j hj j' hj' hp => TangleB.eq_of_proj_eq_of_depth_eq hp
      ((hplane.jets_snd_fst h0 hA hB hann hj').trans (hplane.jets_snd_fst h0 hA hB hann hj).symm)
  have hregular : ∀ j ∈ T.jets, (j.1.1 ≠ 1 / 2 ∨ ∀ k, j.1.2.2 ≠ h k) → j.2.2.2 ≠ 0 := by
    rintro j hj hor
    obtain ⟨κ, t, -, r, hr, rfl⟩ := hjets j hj
    intro e0
    rw [hvel κ r hr] at e0
    have hqt := hcrit r t e0
    simp only [hr, hqt] at hor
    rcases hor with hor | hor
    · exact hor ((hN.turn_fst_eq_half_iff r).2 rfl)
    · exact hor r (IsNestedTurns.turn_snd_top r)
  have hfin : ∀ z, {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite := fun z => by
    refine T.finite_jets_height_eq_of_nondegenerate fun κ t _ _ e0 => ?_
    obtain ⟨r, hr⟩ := harc κ
    rw [hvel κ r hr] at e0
    exact (hsecond κ r hr t (hcrit r t e0)).ne
  -- the layers
  have hlayer : ∀ k : Fin K, ∃ sl : Slab TangleB.RibbonCat.sig, (∃ b, sl.gen = Gen.cap b) ∧
      T.IsLayerAt 0 T.width (h k) sl := by
    intro k
    obtain ⟨κ, hκ⟩ : ∃ κ : Fin D.graph.numArcs ⊕ Fin D.graph.numCircles, T.comp κ = fun t =>
        ((turnCurve d (x k) (1 - x k) (h k) (q k t)).1, 0,
          (turnCurve d (x k) (1 - x k) (h k) (q k t)).2) := by
      refine ⟨Sum.inl (D.graph.arcEquiv.symm ⟨k, rfl⟩), funext fun t => ?_⟩
      show toBox (turnStrand d x h (D.graph.arcEquiv (D.graph.arcEquiv.symm ⟨k, rfl⟩)).1
        (dirParam (!true) t)) = _
      rw [Equiv.apply_symm_apply]
      simp [toBox, turnStrand, dirParam, q]
    have hmid : q k (1 / 2) = h k := by simp only [q]; ring
    have hturn : T.IsTurn (1 / 2, h k) true
        (decide (0 < (deriv (T.comp κ) (1 / 2)).1)) := by
      refine ⟨κ, 1 / 2, ?_, ?_, ?_, ?_, ?_, by simp, fun j hj hp => ?_⟩
      · rcases κ with i | i
        · exact ⟨by norm_num, by norm_num⟩
        · exact (Diagram.InCentrePlane.isEmpty_circles (D := D) hann).elim i
      · simp only [hκ, hmid]
        exact Prod.ext ((hN.turn_fst_eq_half_iff k).2 rfl) (IsNestedTurns.turn_snd_top k)
      · rw [hvel κ k hκ]
        have hm := smoothStep_midpoint (show -d < d by linarith)
        simp only [neg_add_cancel, zero_div] at hm
        show G k (q k (1 / 2)) * -(2 * h k) = 0
        simp only [G, hmid, sub_self, hm]
        ring
      · rw [if_pos rfl]
        exact hsecond κ k hκ _ hmid
      · rw [hvel κ k hκ]
        have hp := deriv_smoothStep_midpoint_pos (show -d < d by linarith)
        simp only [neg_add_cancel, zero_div] at hp
        simp only [hmid, sub_self]
        refine mul_ne_zero (mul_ne_zero ?_ hp.ne') ?_
        · linarith [(hN.mem k).2]
        · linarith [hN.low k]
      · obtain ⟨κ', t, -, r, hr, rfl⟩ := hjets j hj
        have hp1 : (T.comp κ' t).1 = 1 / 2 := congrArg Prod.fst hp
        have hp2 : (T.comp κ' t).2.2 = h k := congrArg Prod.snd hp
        simp only [hr] at hp1 hp2
        have hqt := (hN.turn_fst_eq_half_iff r).1 hp1
        rw [hqt, IsNestedTurns.turn_snd_top] at hp2
        obtain rfl := hN.anti.injective hp2
        simp only [hr, hκ, hqt, hmid]
    obtain ⟨L, hL⟩ := T.exists_isStrandWord_of_alone (x₀ := 0) (x₁ := 1 / 2) (hfin (h k))
      fun j hj => ⟨hregular j hj.1 (Or.inl hj.2.2.2.ne), halone j hj.1⟩
    obtain ⟨R', hR'⟩ := T.exists_isStrandWord_of_alone (x₀ := 1 / 2) (x₁ := T.width) (hfin (h k))
      fun j hj => ⟨hregular j hj.1 (Or.inl hj.2.2.1.ne'), halone j hj.1⟩
    refine ⟨⟨L, Gen.cap _, R'⟩, ⟨_, rfl⟩, T.isClearLevel_zero_width _, 1 / 2, ?_, ?_, hturn,
      hL, hR'⟩
    · norm_num
    · show (1 / 2 : ℝ) < 1
      norm_num
  choose sl hcap hlay using hlayer
  refine ⟨(List.finRange K).reverse.map sl, ⟨(List.finRange K).reverse.map h,
    (List.finRange K).reverse.map fun k => [sl k], ?_, ?_, ?_, ?_, ?_⟩, by simp, ?_⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (List.pairwise_lt_finRange _).imp fun hij => hN.anti hij
  · intro z hz'
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz'
    exact ⟨by linarith [hN.low k], show _ < (1 : ℝ) from hN.high k⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun k _ => Or.inl ⟨by simp, sl k, hlay k, rfl⟩
  · rw [List.flatten_eq_flatMap, List.flatMap_map, List.map_eq_flatMap]
    rfl
  · intro z _ hz'
    refine ⟨hplane.exists_isLevelWord h0 hA hB hann fun j hj hjz =>
      hregular j hj (Or.inr fun k hk => hz' ?_), by simp⟩
    exact List.mem_map.2 ⟨k, List.mem_reverse.2 (List.mem_finRange k), hk.symm.trans hjz⟩
  · intro s hs
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
    exact hcap k

end Skein.SLnCounit

end
