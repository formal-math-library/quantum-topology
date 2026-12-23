/-
The thickening of a blown up fat graph cut into sectors round the corners.
-/
import Canon.Lemmas.Surface.FatGraph.Space
import Mathlib.Topology.Order.ProjIcc

/-!
# Sectors

Every corner of a fat graph, named by the dart after it, has three sectors in the thickening of
the blown up graph, with a place `v ∈ [-1, 1]` across them, `0` at the corner and `±1` at the
middles of the two edges next to it.  The cycle sector runs from the top line of the corner out
to the end of the strips, the vertex sector down to the vertex, or to the circle at a marked
vertex, and the inner sector from the circle into the puncture.  The sectors cover the thickening
and overlap only along their borders, so functions on the sectors which agree along the borders
give functions on the thickening.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

## Main definitions

* `Surface.FatGraph.backDart`: the dart which ends at a corner along its boundary cycle.
* `Surface.FatGraph.cyclePt`, `Surface.FatGraph.vertexPt`, `Surface.FatGraph.innerPt`: the
  sectors.

## Main results

* `Surface.FatGraph.exists_extend_sectors`, `Surface.FatGraph.exists_sector`.
-/

noncomputable section

open Classical unitInterval Set
open scoped NNReal

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The dart whose end is the corner before a dart on its boundary cycle. -/
def backDart (G : FatGraph) (e : G.Dart) : G.Dart :=
  G.τ (G.σ.symm e)

theorem next_backDart (e : G.Dart) : G.next (G.backDart e) = e := by
  simp [next, backDart, G.τ_τ]

theorem backDart_next (e : G.Dart) : G.backDart (G.next e) = e := by
  simp [next, backDart, G.τ_τ]

theorem backDart_σ (e : G.Dart) : G.backDart (G.σ e) = G.τ e := by
  simp [backDart]

theorem symm_σ_mem_marked {e : G.Dart} : G.σ.symm e ∈ G.marked ↔ e ∈ G.marked := by
  rw [← G.σ_mem_marked, Equiv.apply_symm_apply]

/-- The point of a strip at real coordinates, which are clamped. -/
def stripPt (G : FatGraph) (x : G.Dart) (t y : ℝ) : G.Thickening :=
  Thickening.mk x (projIcc 0 1 zero_le_one t) y.toNNReal

theorem stripPt_of_le_zero (x : G.Dart) {t : ℝ} (ht : t ≤ 0) (y : ℝ) :
    G.stripPt x t y = G.stripPt x 0 y := by
  rw [stripPt, stripPt, projIcc_of_le_left _ ht, projIcc_left]

theorem stripPt_of_one_le (x : G.Dart) {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    G.stripPt x t y = G.stripPt x 1 y := by
  rw [stripPt, stripPt, projIcc_of_right_le _ ht, projIcc_right]

theorem stripPt_bottom (x : G.Dart) (t : ℝ) {y : ℝ} (hy : y ≤ 0) :
    G.stripPt x t y = G.stripPt (G.τ x) (1 - t) 0 := by
  rw [stripPt, Real.toNNReal_of_nonpos hy, stripPt, Real.toNNReal_zero]
  refine (Quot.sound (StripGlue.bottom _ _)).trans (congrArg (Thickening.mk _ · 0) ?_)
  ext
  simp only [coe_symm_eq, coe_projIcc]
  rcases le_total t 0 with h | h <;> rcases le_total t 1 with h' | h' <;>
    (simp [h, h']; try linarith)

theorem stripPt_side (x : G.Dart) (y : ℝ) :
    G.stripPt x 1 y = G.stripPt (G.next x) 0 y := by
  rw [stripPt, stripPt, projIcc_right, projIcc_left]
  exact Quot.sound (StripGlue.side x _)

theorem continuous_stripPt (x : G.Dart) : Continuous fun p : ℝ × ℝ => G.stripPt x p.1 p.2 :=
  continuous_quot_mk.comp (continuous_const.prodMk ((continuous_projIcc.comp continuous_fst).prodMk
    (continuous_real_toNNReal.comp continuous_snd)))

/-- The dart of the blown up graph over an edge. -/
def edgeDart (G : FatGraph) (e : G.Dart) : G.blowUp.Dart :=
  .inl e

/-- The dart of the circle outside a puncture at a corner of a marked vertex, or inside it. -/
def circleDart (G : FatGraph) {e : G.Dart} (h : e ∈ G.marked) (b : Bool) : G.blowUp.Dart :=
  .inr (⟨G.σ.symm e, symm_σ_mem_marked.2 h⟩, b)

/-- The point of one of the two edges at a corner, `t` from the corner along it. -/
def halfPt (G : FatGraph) (e : G.Dart) (v t y : ℝ) : G.blowUp.Thickening :=
  if 0 ≤ v then G.blowUp.stripPt (G.edgeDart e) t y
  else G.blowUp.stripPt (G.edgeDart (G.backDart e)) (1 - t) y

/-- The cycle sector, `r` out from the top line. -/
def cyclePt (G : FatGraph) (e : G.Dart) (v r : ℝ) : G.blowUp.Thickening :=
  if h : e ∈ G.marked then
    if |v| ≤ 1 / 2 then G.blowUp.stripPt (G.circleDart h true) (1 / 2 + v) (r + 1)
    else G.halfPt e v (|v| - 1 / 2) (r + 2 - 2 * |v|)
  else G.halfPt e v (|v| / 2) (r + 1 - |v|)

/-- The distance from the circle of a marked vertex in the vertex sector. -/
def outerDepth (s : ℝ) : ℝ :=
  max 0 (min 1 (2 * s - 1))

/-- The vertex sector at the level `s`, from `0` or `1 / 2` up to `1`. -/
def vertexPt (G : FatGraph) (e : G.Dart) (v s : ℝ) : G.blowUp.Thickening :=
  if h : e ∈ G.marked then
    if |v| ≤ 1 - outerDepth s / 2 then
      G.blowUp.stripPt (G.circleDart h true) (1 / 2 + v / (2 - outerDepth s)) (outerDepth s)
    else G.halfPt e v ((outerDepth s - 2 * (1 - |v|)) / 2) (2 * (1 - |v|))
  else G.halfPt e v (|v| * s / 2) ((1 - |v|) * s)

/-- The inner sector of a marked corner, `r` in from the circle. -/
def innerPt (G : FatGraph) {e : G.Dart} (h : e ∈ G.marked) (v r : ℝ) : G.blowUp.Thickening :=
  G.blowUp.stripPt (G.circleDart h false) ((1 - v) / 2) r

/-! ### The boundary cycles of the blown up graph at a corner -/

theorem next_inl_backDart {e : G.Dart} (h : e ∈ G.marked) :
    G.blowUp.next (G.edgeDart (G.backDart e)) = G.circleDart h true := by
  have hb : G.τ (G.backDart e) ∈ G.marked := by
    rwa [backDart, G.τ_τ, symm_σ_mem_marked]
  refine ((dif_pos hb : G.blowUp.σ (.inl (G.τ (G.backDart e))) = _)).trans ?_
  simp [circleDart, backDart, G.τ_τ]
  rfl

theorem next_inl_of_notMem {e : G.Dart} (h : e ∉ G.marked) :
    G.blowUp.next (G.edgeDart (G.backDart e)) = G.edgeDart e := by
  have hb : G.τ (G.backDart e) ∉ G.marked := by
    rwa [backDart, G.τ_τ, symm_σ_mem_marked]
  refine ((dif_neg hb : G.blowUp.σ (.inl (G.τ (G.backDart e))) = _)).trans ?_
  simp [edgeDart, backDart, G.τ_τ]
  rfl

theorem next_circleDart {e : G.Dart} (h : e ∈ G.marked) :
    G.blowUp.next (G.circleDart h true) = G.edgeDart e :=
  congrArg Sum.inl (G.σ.apply_symm_apply e)

theorem next_circleDart_σ {e : G.Dart} (h : e ∈ G.marked) :
    G.blowUp.next (G.circleDart ((G.σ_mem_marked e).2 h) false) = G.circleDart h false := by
  refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
  simp [Equiv.Perm.inv_def]

theorem τ_edgeDart (e : G.Dart) : G.blowUp.τ (G.edgeDart e) = G.edgeDart (G.τ e) := rfl

theorem τ_circleDart {e : G.Dart} (h : e ∈ G.marked) (b : Bool) :
    G.blowUp.τ (G.circleDart h b) = G.circleDart h (!b) := rfl

/-! ### Borders -/

theorem halfPt_zero (e : G.Dart) {v t : ℝ} (hv : v = 0) (ht : t ≤ 0) (y : ℝ)
    (h : e ∉ G.marked) :
    G.halfPt e v t y = G.blowUp.stripPt (G.edgeDart (G.backDart e)) (1 - t) y := by
  rw [halfPt, if_pos hv.ge, stripPt_of_le_zero _ ht, stripPt_of_one_le _ (by linarith : 1 ≤ 1 - t),
    stripPt_side, next_inl_of_notMem h]

theorem cyclePt_one (e : G.Dart) (r : ℝ) :
    G.cyclePt e 1 r = G.blowUp.stripPt (G.edgeDart e) (1 / 2) r := by
  unfold cyclePt halfPt
  norm_num

theorem cyclePt_neg_one (e : G.Dart) (r : ℝ) :
    G.cyclePt e (-1) r = G.blowUp.stripPt (G.edgeDart (G.backDart e)) (1 / 2) r := by
  unfold cyclePt halfPt
  norm_num

/-- Cycle sectors meet along the middles of the edges. -/
theorem cyclePt_next (e : G.Dart) (r : ℝ) : G.cyclePt (G.next e) (-1) r = G.cyclePt e 1 r := by
  rw [cyclePt_one, cyclePt_neg_one, backDart_next]

theorem vertexPt_one (e : G.Dart) (s : ℝ) : G.vertexPt e 1 s =
    G.blowUp.stripPt (G.edgeDart e) (if e ∈ G.marked then outerDepth s / 2 else s / 2) 0 := by
  by_cases h : e ∈ G.marked
  · rw [vertexPt, dif_pos h, if_pos h]
    rcases (le_max_left _ _ : (0 : ℝ) ≤ outerDepth s).eq_or_lt with e0 | e0
    · change 0 = outerDepth s at e0
      rw [if_pos (by rw [← e0]; norm_num), ← e0, show (1 : ℝ) / 2 + 1 / (2 - 0) = 1 by norm_num,
        stripPt_side, next_circleDart, zero_div]
    · change 0 < outerDepth s at e0
      rw [if_neg (by rw [abs_one]; linarith), halfPt, if_pos zero_le_one]
      norm_num
  · rw [vertexPt, dif_neg h, if_neg h, halfPt, if_pos zero_le_one]
    norm_num

theorem vertexPt_neg_one (e : G.Dart) (s : ℝ) : G.vertexPt e (-1) s = G.blowUp.stripPt
    (G.edgeDart (G.backDart e)) (1 - if e ∈ G.marked then outerDepth s / 2 else s / 2) 0 := by
  by_cases h : e ∈ G.marked
  · rw [vertexPt, dif_pos h, if_pos h]
    rcases (le_max_left _ _ : (0 : ℝ) ≤ outerDepth s).eq_or_lt with e0 | e0
    · change 0 = outerDepth s at e0
      rw [if_pos (by rw [← e0]; norm_num), ← e0,
        show (1 : ℝ) / 2 + -1 / (2 - 0) = 0 by norm_num, zero_div, sub_zero, stripPt_side,
        next_inl_backDart h]
    · change 0 < outerDepth s at e0
      rw [if_neg (by rw [abs_neg, abs_one]; linarith), halfPt, if_neg (by norm_num)]
      norm_num
  · rw [vertexPt, dif_neg h, if_neg h, halfPt, if_neg (by norm_num)]
    norm_num

/-- Vertex sectors meet along the edges. -/
theorem vertexPt_σ (e : G.Dart) (s : ℝ) : G.vertexPt (G.σ e) (-1) s = G.vertexPt e 1 s := by
  rw [vertexPt_one, vertexPt_neg_one, backDart_σ,
    stripPt_bottom (G := G.blowUp) (G.edgeDart e) _ le_rfl, τ_edgeDart]
  simp only [G.σ_mem_marked]

theorem innerPt_σ {e : G.Dart} (h : e ∈ G.marked) (r : ℝ) :
    G.innerPt ((G.σ_mem_marked e).2 h) (-1) r = G.innerPt h 1 r := by
  rw [innerPt, innerPt]
  norm_num
  rw [stripPt_side, next_circleDart_σ]

theorem innerPt_zero {e : G.Dart} (h : e ∈ G.marked) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    G.innerPt h v 0 = G.vertexPt e v (1 / 2) := by
  have ho : outerDepth (1 / 2) = 0 := by norm_num [outerDepth]
  rw [vertexPt, dif_pos h, ho, if_pos (by linarith [abs_le.2 hv]), innerPt,
    stripPt_bottom (G := G.blowUp) (G.circleDart h false) _ le_rfl, τ_circleDart, Bool.not_false]
  congr 1
  ring

/-- The cycle sector and the vertex sector meet in the top line. -/
theorem cyclePt_zero (e : G.Dart) (v : ℝ) :
    G.cyclePt e v 0 = G.vertexPt e v 1 := by
  have ho : outerDepth 1 = 1 := by norm_num [outerDepth]
  by_cases he : e ∈ G.marked
  · rw [cyclePt, dif_pos he, vertexPt, dif_pos he, ho, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    split_ifs <;> congr 1 <;> ring
  · rw [cyclePt, dif_neg he, vertexPt, dif_neg he]
    congr 1 <;> ring

/-! ### Continuity -/

theorem continuous_halfPt {X : Type*} [TopologicalSpace X] (e : G.Dart) {v t y : X → ℝ}
    (hv : Continuous v) (ht : Continuous t) (hy : Continuous y)
    (h0 : ∀ x, v x = 0 → t x ≤ 0 ∧ e ∉ G.marked) :
    Continuous fun x => G.halfPt e (v x) (t x) (y x) := by
  refine Continuous.if_le ((G.blowUp.continuous_stripPt _).comp₂ ht hy)
    ((G.blowUp.continuous_stripPt _).comp₂ (continuous_const.sub ht) hy) continuous_const hv
    fun x hx => ?_
  obtain ⟨h1, h2⟩ := h0 x hx.symm
  rw [← halfPt_zero e hx.symm h1 (y x) h2, halfPt, if_pos hx.le]

theorem continuous_halfPt_of_marked {X : Type*} [TopologicalSpace X] {e : G.Dart}
    {v t y : X → ℝ} (hv : Continuous v) (ht : Continuous t) (hy : Continuous y)
    {S : Set X} (h0 : ∀ x ∈ S, v x ≠ 0) :
    ContinuousOn (fun x => G.halfPt e (v x) (t x) (y x)) S := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases (h0 x hx).lt_or_gt with h | h
  · refine ((G.blowUp.continuous_stripPt _).comp₂ (continuous_const.sub ht) hy).continuousAt.congr
      ((hv.continuousAt.eventually (gt_mem_nhds h)).mono fun z hz => (if_neg (not_le.2 hz)).symm)
  · refine ((G.blowUp.continuous_stripPt _).comp₂ ht hy).continuousAt.congr
      ((hv.continuousAt.eventually (lt_mem_nhds h)).mono fun z hz => (if_pos hz.le).symm)

theorem continuous_piece {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    {f g : X → G.blowUp.Thickening} (ha : Continuous a) (hb : Continuous b) (hf : Continuous f)
    (hg : ContinuousOn g {x | b x ≤ a x}) (hfg : ∀ x, a x = b x → f x = g x) :
    Continuous fun x => if a x ≤ b x then f x else g x := by
  refine continuous_if ?_ hf.continuousOn ?_
  · intro x hx
    exact hfg x (frontier_le_subset_eq ha hb hx)
  · exact hg.mono (closure_minimal (fun x hx => (not_le.1 hx).le) (isClosed_le hb ha))

theorem continuous_cyclePt (e : G.Dart) : Continuous fun p : ℝ × ℝ => G.cyclePt e p.1 p.2 := by
  by_cases h : e ∈ G.marked
  · simp only [cyclePt, dif_pos h]
    refine continuous_piece (by fun_prop) (by fun_prop)
      ((G.blowUp.continuous_stripPt _).comp₂ (by fun_prop) (by fun_prop))
      (continuous_halfPt_of_marked (by fun_prop) (by fun_prop) (by fun_prop) fun p hp hp0 => by
        simp [hp0] at hp
        linarith) fun p hp => ?_
    rw [halfPt]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hp with e1 | e1 <;> rw [e1]
    · norm_num
      rw [stripPt_side, next_circleDart]
      congr 1
      ring
    · norm_num
      rw [stripPt_side, next_inl_backDart h]
      congr 1
      ring
  · simp only [cyclePt, dif_neg h]
    exact continuous_halfPt e (by fun_prop) (by fun_prop) (by fun_prop) fun p hp =>
      ⟨by rw [hp]; norm_num, h⟩

theorem continuous_outerDepth : Continuous outerDepth := by
  unfold outerDepth
  fun_prop

theorem outerDepth_mem (s : ℝ) : outerDepth s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_vertexPt (e : G.Dart) : Continuous fun p : ℝ × ℝ => G.vertexPt e p.1 p.2 := by
  by_cases h : e ∈ G.marked
  · simp only [vertexPt, dif_pos h]
    have ha : Continuous fun p : ℝ × ℝ => outerDepth p.2 :=
      continuous_outerDepth.comp continuous_snd
    refine continuous_piece (by fun_prop) (by fun_prop)
      ((G.blowUp.continuous_stripPt _).comp₂ (continuous_const.add
        (continuous_fst.div (continuous_const.sub ha) fun p => ?_)) ha)
      (continuous_halfPt_of_marked (by fun_prop) (by fun_prop) (by fun_prop) fun p hp hp0 => by
        simp [hp0] at hp
        linarith [(outerDepth_mem p.2).2]) fun p hp => ?_
    · exact (by linarith [(outerDepth_mem p.2).2] : (2 : ℝ) - outerDepth p.2 ≠ 0)
    have hne : (2 : ℝ) - outerDepth p.2 ≠ 0 := by linarith [(outerDepth_mem p.2).2]
    rw [halfPt]
    rcases le_or_gt 0 p.1 with h0 | h0
    · rw [if_pos h0]
      rw [abs_of_nonneg h0] at hp ⊢
      rw [hp, show (1 : ℝ) / 2 + (1 - outerDepth p.2 / 2) / (2 - outerDepth p.2) = 1 by
          field_simp; ring, stripPt_side, next_circleDart]
      congr 1 <;> ring
    · rw [if_neg (not_le.2 h0)]
      rw [abs_of_neg h0] at hp ⊢
      rw [hp, show p.1 = -(1 - outerDepth p.2 / 2) by linarith,
        show (1 : ℝ) / 2 + -(1 - outerDepth p.2 / 2) / (2 - outerDepth p.2) = 0 by
          field_simp; ring,
        show (1 : ℝ) - (outerDepth p.2 - 2 * (1 - (1 - outerDepth p.2 / 2))) / 2 = 1 by ring,
        show 2 * (1 - (1 - outerDepth p.2 / 2)) = outerDepth p.2 by ring, stripPt_side,
        next_inl_backDart h]
  · simp only [vertexPt, dif_neg h]
    exact continuous_halfPt e (by fun_prop) (by fun_prop) (by fun_prop) fun p hp =>
      ⟨by rw [hp]; norm_num, h⟩

theorem continuous_innerPt {e : G.Dart} (h : e ∈ G.marked) :
    Continuous fun p : ℝ × ℝ => G.innerPt h p.1 p.2 :=
  (G.blowUp.continuous_stripPt _).comp₂ (by fun_prop) continuous_snd

/-! ### Functions on the sectors -/

variable {α : Type*} (C V J : G.Dart → ℝ → ℝ → α)

/-- The function of an edge point at a corner: `m` from the corner on the side of the sign. -/
def halfFun (e : G.Dart) (sgn m y : ℝ) : α :=
  if y + 2 * m ≤ 1 then
    if e ∈ G.marked then V e (sgn * (1 - y / 2)) ((1 + (y + 2 * m)) / 2)
    else V e (sgn * (2 * m / (y + 2 * m))) (y + 2 * m)
  else C e (sgn * (if e ∈ G.marked then m + 1 / 2 else 2 * m)) (y + 2 * m - 1)

/-- The function on the strips. -/
def stripFun : G.blowUp.Dart × I × ℝ≥0 → α
  | (.inl e, t, y) =>
    if (t : ℝ) ≤ 1 / 2 then halfFun C V e 1 t y else halfFun C V (G.next e) (-1) (1 - t) y
  | (.inr (d, true), t, y) =>
    if (y : ℝ) ≤ 1 then V (G.σ d.1) (((t : ℝ) - 1 / 2) * (2 - y)) ((1 + y) / 2)
    else C (G.σ d.1) ((t : ℝ) - 1 / 2) (y - 1)
  | (.inr (d, false), t, y) => J (G.σ d.1) (1 - 2 * t) y

/-- The conditions along the borders of the sectors. -/
structure IsSectorFun : Prop where
  /-- Cycle sectors agree at the middles of the edges. -/
  cycle_next : ∀ e r, 0 ≤ r → C (G.next e) (-1) r = C e 1 r
  /-- Vertex sectors agree along the edges. -/
  vertex_σ : ∀ e s, s ∈ Icc (0 : ℝ) 1 → V (G.σ e) (-1) s = V e 1 s
  /-- Inner sectors agree at the ends. -/
  inner_σ : ∀ e ∈ G.marked, ∀ r, 0 ≤ r → J (G.σ e) (-1) r = J e 1 r
  /-- Top lines agree. -/
  cycle_zero : ∀ e, ∀ v ∈ Icc (-1 : ℝ) 1, C e v 0 = V e v 1
  /-- Circles agree. -/
  inner_zero : ∀ e ∈ G.marked, ∀ v ∈ Icc (-1 : ℝ) 1, J e v 0 = V e v (1 / 2)
  /-- An unmarked vertex is one point. -/
  vertex_zero : ∀ e ∉ G.marked, ∀ v ∈ Icc (-1 : ℝ) 1, V e v 0 = V e 0 0

variable {C V J}

theorem halfFun_glue (h : IsSectorFun C V J) : ∀ {p q : G.blowUp.Dart × I × ℝ≥0},
    G.blowUp.StripGlue p q → stripFun C V J p = stripFun C V J q := by
  rintro _ _ (⟨x, t⟩ | ⟨x, y⟩)
  · -- bottoms
    rcases x with e | ⟨⟨d, hd⟩, b⟩
    · have key : ∀ e m, m ∈ Icc (0 : ℝ) (1 / 2) →
          halfFun C V e 1 m 0 = halfFun C V (G.σ e) (-1) m 0 := fun e m hm => by
        simp only [halfFun, zero_add, zero_div, sub_zero, G.σ_mem_marked,
          if_pos (by linarith [hm.2] : 2 * m ≤ 1)]
        split_ifs with hmk
        · rw [one_mul, mul_one,
            h.vertex_σ e _ ⟨by linarith [hm.1], by linarith [hm.2]⟩]
        · rcases hm.1.eq_or_lt with rfl | h0
          · simp only [mul_zero, div_zero]
            rw [← h.vertex_zero e hmk 1 ⟨by norm_num, le_rfl⟩, ← h.vertex_zero (G.σ e)
              (by rwa [G.σ_mem_marked]) (-1) ⟨le_rfl, by norm_num⟩,
              h.vertex_σ e 0 ⟨le_rfl, zero_le_one⟩]
          · rw [div_self (by linarith : 2 * m ≠ 0), one_mul, mul_one,
              h.vertex_σ e _ ⟨by linarith, by linarith [hm.2]⟩]
      have hnext : ∀ e, G.next (G.τ e) = G.σ e := fun e => by simp [next, G.τ_τ]
      have ht : ((σ t : I) : ℝ) = 1 - t := coe_symm_eq t
      show stripFun C V J (Sum.inl e, t, 0) = stripFun C V J (Sum.inl (G.τ e), σ t, 0)
      simp only [stripFun, NNReal.coe_zero, ht, hnext, sub_sub_cancel]
      rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
      · rw [if_pos hlt.le, if_neg (by linarith), key e _ ⟨t.2.1, hlt.le⟩]
      · rw [if_pos heq.le, if_pos (by linarith), heq]
        norm_num
        -- both halves end at the middle of the edge
        have h1 : ∀ e, halfFun C V e 1 (1 / 2) 0 = C e 1 0 := fun e => by
          simp only [halfFun]
          norm_num
          exact (h.cycle_zero e 1 ⟨by norm_num, le_rfl⟩).symm
        have h2 : ∀ e, C e 1 0 = V (G.next e) (-1) 1 := fun e => by
          rw [← h.cycle_next e 0 le_rfl, h.cycle_zero _ _ ⟨le_rfl, by norm_num⟩]
        rw [h1, h1, h2 (G.τ e), hnext, h.vertex_σ e 1 ⟨zero_le_one, le_rfl⟩,
          h.cycle_zero e 1 ⟨by norm_num, le_rfl⟩]
      · rw [if_neg (by linarith), if_pos (by linarith)]
        have := key (G.τ e) (1 - t) ⟨by linarith [t.2.2], by linarith⟩
        rw [this]
        rfl
    · have ht : ((σ t : I) : ℝ) = 1 - t := coe_symm_eq t
      have hm := (G.σ_mem_marked d).2 hd
      have hv : 2 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      cases b
      · show stripFun C V J (Sum.inr (⟨d, hd⟩, false), t, 0) =
          stripFun C V J (Sum.inr (⟨d, hd⟩, true), σ t, 0)
        simp only [stripFun, NNReal.coe_zero, ht, if_pos zero_le_one]
        rw [h.inner_zero _ hm _ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩]
        norm_num
        congr 1
        ring
      · show stripFun C V J (Sum.inr (⟨d, hd⟩, true), t, 0) =
          stripFun C V J (Sum.inr (⟨d, hd⟩, false), σ t, 0)
        simp only [stripFun, NNReal.coe_zero, ht]
        rw [show (1 : ℝ) - 2 * (1 - t) = 2 * t - 1 by ring, h.inner_zero _ hm _ hv]
        norm_num
        congr 1
        ring
  · -- sides
    have h0 : ((0 : I) : ℝ) = 0 := rfl
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    rcases x with e | ⟨⟨d, hd⟩, b⟩
    · by_cases hm : G.τ e ∈ G.marked
      · have hn : G.blowUp.next (.inl e) = .inr (⟨G.τ e, hm⟩, true) := by
          exact dif_pos hm
        have hm' : G.next e ∈ G.marked := (G.σ_mem_marked _).2 hm
        show stripFun C V J (Sum.inl e, 1, y) = stripFun C V J (G.blowUp.next (.inl e), 0, y)
        rw [hn]
        simp only [stripFun, h0, h1, halfFun, if_pos hm', if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
          sub_self, mul_zero, add_zero, show G.σ (G.τ e) = G.next e from rfl]
        split_ifs
        · (congr 1; ring)
        · congr 1
          ring
      · have hn : G.blowUp.next (.inl e) = .inl (G.next e) := by
          exact dif_neg hm
        show stripFun C V J (Sum.inl e, 1, y) = stripFun C V J (G.blowUp.next (.inl e), 0, y)
        rw [hn]
        have hm' : G.next e ∉ G.marked := fun h' => hm ((G.σ_mem_marked _).1 h')
        simp only [stripFun, h0, h1, halfFun, if_neg hm', if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2),
          if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
    · cases b
      · have hn : G.blowUp.next (.inr (⟨d, hd⟩, false)) =
            .inr (⟨G.σ.symm d, symm_σ_mem_marked.2 hd⟩, false) :=
          congrArg Sum.inr (Prod.ext (Subtype.ext rfl) rfl)
        show stripFun C V J (Sum.inr (⟨d, hd⟩, false), 1, y) =
          stripFun C V J (G.blowUp.next (.inr (⟨d, hd⟩, false)), 0, y)
        rw [hn]
        simp only [stripFun, h0, h1, Equiv.apply_symm_apply]
        norm_num
        exact h.inner_σ d hd _ y.2
      · have hn : G.blowUp.next (.inr (⟨d, hd⟩, true)) = .inl (G.σ d) := by
          rfl
        show stripFun C V J (Sum.inr (⟨d, hd⟩, true), 1, y) =
          stripFun C V J (G.blowUp.next (.inr (⟨d, hd⟩, true)), 0, y)
        rw [hn]
        simp only [stripFun, h0, h1, halfFun, if_pos ((G.σ_mem_marked d).2 hd),
          if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero, add_zero, one_mul]
        split_ifs
        · congr 1
          ring
        · norm_num

theorem halfPt_stripFun (h : IsSectorFun C V J) (e : G.Dart) {v m y : ℝ} (hm : m ∈ Icc 0 (1 / 2))
    (hy : 0 ≤ y) (hmid : m = 1 / 2 → v < 0 → halfFun C V (G.backDart e) 1 m y =
      halfFun C V e (-1) m y) :
    Quot.lift (stripFun C V J) (fun _ _ => halfFun_glue h) (G.halfPt e v m y) =
      halfFun C V e (if 0 ≤ v then 1 else -1) m y := by
  have hm1 : m ∈ Icc (0 : ℝ) 1 := ⟨hm.1, by linarith [hm.2]⟩
  unfold halfPt
  split_ifs with hv
  · show stripFun C V J (Sum.inl e, _, _) = _
    simp only [stripFun, Real.coe_toNNReal _ hy, projIcc_of_mem _ hm1]
    rw [if_pos hm.2]
  · have hm2 : 1 - m ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
    show stripFun C V J (Sum.inl (G.backDart e), _, _) = _
    simp only [stripFun, Real.coe_toNNReal _ hy, projIcc_of_mem _ hm2, next_backDart,
      sub_sub_cancel]
    split_ifs with hh
    · have : m = 1 / 2 := by linarith [hm.2]
      rw [← hmid this (not_le.1 hv), this]
      norm_num
    · rfl

/-- Functions on the sectors which agree along the borders extend to the thickening. -/
theorem exists_extend_sectors (h : IsSectorFun C V J) : ∃ φ : G.blowUp.Thickening → α,
    (∀ e, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ r, 0 ≤ r → φ (G.cyclePt e v r) = C e v r) ∧
    (∀ e, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (e ∈ G.marked → 1 / 2 ≤ s) →
      φ (G.vertexPt e v s) = V e v s) ∧
    ∀ e (he : e ∈ G.marked), ∀ v ∈ Icc (-1 : ℝ) 1, ∀ r, 0 ≤ r →
      φ (G.innerPt he v r) = J e v r := by
  refine ⟨Quot.lift (stripFun C V J) fun _ _ => halfFun_glue h, fun e v hv r hr => ?_,
    fun e v hv s hs hse => ?_, fun e he v hv r hr => ?_⟩
  · have hv1 := abs_le.2 hv
    have hsgn : (if 0 ≤ v then (1 : ℝ) else -1) * |v| = v := by
      split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · rw [abs_of_neg (not_le.1 h0)]; ring
    have hend : ∀ e, halfFun C V e 1 (1 / 2) r = C e 1 r := fun e => by
      simp only [halfFun]
      rcases hr.eq_or_lt with rfl | hr0
      · norm_num
        exact (h.cycle_zero e 1 ⟨by norm_num, le_rfl⟩).symm
      · rw [if_neg (by linarith)]
        norm_num
    have hneg : halfFun C V e (-1) (1 / 2) r = C e (-1) r := by
      simp only [halfFun]
      rcases hr.eq_or_lt with rfl | hr0
      · norm_num
        exact (h.cycle_zero e (-1) ⟨le_rfl, by norm_num⟩).symm
      · rw [if_neg (by linarith)]
        norm_num
    have hmid : ∀ m, m = 1 / 2 → halfFun C V (G.backDart e) 1 m r = halfFun C V e (-1) m r := by
      rintro m rfl
      rw [hend _, hneg, ← h.cycle_next (G.backDart e) r hr, next_backDart]
    unfold cyclePt
    split_ifs with he hv2
    · show stripFun C V J (Sum.inr (_, true), _, _) = _
      have ht : 1 / 2 + v ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨a, b⟩ := abs_le.1 hv2
        constructor <;> linarith
      simp only [stripFun, Real.coe_toNNReal _ (by linarith : 0 ≤ r + 1), projIcc_of_mem _ ht,
        Equiv.apply_symm_apply, add_sub_cancel_left, add_sub_cancel_right]
      rcases hr.eq_or_lt with rfl | hr0
      · rw [if_pos (by norm_num), h.cycle_zero e v hv]
        norm_num
      · rw [if_neg (by linarith)]
    · rw [halfPt_stripFun h e ⟨by linarith, by linarith⟩ (by linarith)
        (fun hm hneg0 => by
          have hr' : r + 2 - 2 * |v| = r := by linarith
          rw [hr']; exact hmid _ hm)]
      simp only [halfFun, if_pos he, show r + 2 - 2 * |v| + 2 * (|v| - 1 / 2) = r + 1 by ring]
      rcases hr.eq_or_lt with rfl | hr0
      · rw [if_pos (by norm_num), h.cycle_zero e v hv]
        congr 1
        · rw [show (1 : ℝ) - (0 + 2 - 2 * |v|) / 2 = |v| by ring, hsgn]
        · norm_num
      · rw [if_neg (by linarith), sub_add_cancel, hsgn, add_sub_cancel_right]
    · rw [halfPt_stripFun h e ⟨by positivity, by linarith⟩ (by linarith)
        (fun hm hneg0 => by
          have hr' : r + 1 - |v| = r := by linarith
          rw [hr']; exact hmid _ hm)]
      simp only [halfFun, if_neg he, show 2 * (|v| / 2) = |v| by ring]
      rcases hr.eq_or_lt with rfl | hr0
      · have e0 : (0 : ℝ) + 1 - |v| + |v| = 1 := by ring
        rw [e0, if_pos le_rfl, div_one, hsgn, h.cycle_zero e v hv]
      · have e0 : r + 1 - |v| + |v| = r + 1 := by ring
        rw [e0, if_neg (by linarith), add_sub_cancel_right, hsgn]
  · have hv1 := abs_le.2 hv
    have hsgn : (if 0 ≤ v then (1 : ℝ) else -1) * |v| = v := by
      split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · rw [abs_of_neg (not_le.1 h0)]; ring
    unfold vertexPt
    split_ifs with he hv2
    · have ho : outerDepth s = 2 * s - 1 := by
        rw [outerDepth, min_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hse he])]
      rw [ho] at hv2 ⊢
      show stripFun C V J (Sum.inr (_, true), _, _) = _
      have hden : (0 : ℝ) < 2 - (2 * s - 1) := by linarith [hs.2]
      have ht : 1 / 2 + v / (2 - (2 * s - 1)) ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨a, b⟩ := abs_le.1 hv2
        have h1 : v / (2 - (2 * s - 1)) ≤ 1 / 2 := by rw [div_le_iff₀ hden]; linarith
        have h2 : -(1 / 2) ≤ v / (2 - (2 * s - 1)) := by rw [le_div_iff₀ hden]; linarith
        constructor <;> linarith
      simp only [stripFun, Real.coe_toNNReal _ (by linarith [hse he] : 0 ≤ 2 * s - 1),
        projIcc_of_mem _ ht, Equiv.apply_symm_apply, add_sub_cancel_left,
        div_mul_cancel₀ _ hden.ne', if_pos (by linarith [hs.2] : 2 * s - 1 ≤ 1)]
      congr 1
      ring
    · have ho : outerDepth s = 2 * s - 1 := by
        rw [outerDepth, min_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hse he])]
      rw [ho] at hv2 ⊢
      rw [halfPt_stripFun h e ⟨by linarith, by linarith [hs.2]⟩ (by linarith)
        (fun hm hneg0 => by
          have hs1 : s = 1 := by linarith [hs.2]
          have hv' : |v| = 1 := by linarith
          subst hs1
          rw [hm, hv']
          simp only [halfFun]
          norm_num
          rw [← h.cycle_zero _ 1 ⟨by norm_num, le_rfl⟩, ← h.cycle_zero _ (-1) ⟨le_rfl, by norm_num⟩,
            ← h.cycle_next (G.backDart e) 0 le_rfl, next_backDart])]
      simp only [halfFun, if_pos he, show 2 * (1 - |v|) + 2 * ((2 * s - 1 - 2 * (1 - |v|)) / 2) =
        2 * s - 1 by ring, if_pos (by linarith [hs.2] : 2 * s - 1 ≤ 1)]
      congr 1
      · rw [show (1 : ℝ) - 2 * (1 - |v|) / 2 = |v| by ring, hsgn]
      · ring
    · have hsum : (1 - |v|) * s + 2 * (|v| * s / 2) = s := by ring
      rw [halfPt_stripFun h e ⟨by have := hs.1; positivity, by
          linarith [mul_le_mul hv1 hs.2 hs.1 zero_le_one]⟩
        (mul_nonneg (by linarith) hs.1) (fun hm hneg0 => by
          have hp : |v| * s = 1 := by linarith
          have hs1 : s = 1 := le_antisymm hs.2 (hp ▸ mul_le_of_le_one_left hs.1 hv1)
          subst hs1
          have hv' : |v| = 1 := by linarith
          rw [hm, hv', sub_self, zero_mul]
          simp only [halfFun]
          norm_num
          rw [← h.cycle_zero _ 1 ⟨by norm_num, le_rfl⟩, ← h.cycle_zero _ (-1) ⟨le_rfl, by norm_num⟩,
            ← h.cycle_next (G.backDart e) 0 le_rfl, next_backDart])]
      simp only [halfFun, if_neg he, hsum, if_pos hs.2]
      rcases hs.1.eq_or_lt with rfl | h0
      · simp only [div_zero, mul_zero, h.vertex_zero e he v hv]
      · rw [show 2 * (|v| * s / 2) / s = |v| by field_simp, hsgn]
  · show stripFun C V J (Sum.inr (_, false), _, _) = _
    have ht : (1 - v) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    simp only [stripFun, Real.coe_toNNReal _ hr, projIcc_of_mem _ ht, Equiv.apply_symm_apply]
    congr 1
    ring

/-- The sectors cover the thickening. -/
theorem exists_sector (z : G.blowUp.Thickening) :
    (∃ e, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ r, 0 ≤ r ∧ G.cyclePt e v r = z) ∨
    (∃ e, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, (e ∈ G.marked → 1 / 2 ≤ s) ∧
      G.vertexPt e v s = z) ∨
    ∃ e, ∃ he : e ∈ G.marked, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ r, 0 ≤ r ∧ G.innerPt he v r = z := by
  induction z using Quot.ind with
  | mk p =>
  obtain ⟨x, t, y⟩ := p
  have hy : (0 : ℝ) ≤ y := y.2
  rcases x with e | ⟨⟨d, hd⟩, b⟩
  · -- a half edge at the corner `c` with its sign
    have key : ∀ c m, m ∈ Icc (0 : ℝ) (1 / 2) → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
        (sgn = -1 → m = 0 → c ∈ G.marked) →
        (∃ e, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ r, 0 ≤ r ∧ G.cyclePt e v r =
          G.halfPt c sgn m y) ∨
        ∃ e, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, (e ∈ G.marked → 1 / 2 ≤ s) ∧
          G.vertexPt e v s = G.halfPt c sgn m y := by
      intro c m hm sgn hsgn hzero
      -- the signed place with the right absolute value
      have habs : ∀ a : ℝ, 0 ≤ a → |sgn * a| = a := fun a ha => by
        rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg ha]
      have hmem : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → sgn * a ∈ Icc (-1 : ℝ) 1 := fun a ha ha' =>
        abs_le.1 ((habs a ha).trans_le ha')
      have hhalf : ∀ a t y : ℝ, 0 ≤ a → (sgn = -1 → a ≠ 0) →
          G.halfPt c (sgn * a) t y = G.halfPt c sgn t y := fun a t y ha ha0 => by
        rcases hsgn with rfl | rfl
        · simp [halfPt, ha]
        · have : 0 < a := lt_of_le_of_ne ha (Ne.symm (ha0 rfl))
          simp [halfPt, not_le.2 this, show ¬ (0 : ℝ) ≤ -1 by norm_num]
      by_cases hc : c ∈ G.marked
      · rcases le_or_gt ((y : ℝ) + 2 * m) 1 with hle | hlt
        · refine .inr ⟨c, _, hmem (1 - y / 2) (by linarith [hm.1]) (by linarith),
            (1 + (y + 2 * m)) / 2, ⟨by linarith [hm.1], by linarith⟩,
            fun _ => by linarith [hm.1], ?_⟩
          have ho : outerDepth ((1 + (y + 2 * m)) / 2) = y + 2 * m := by
            rw [outerDepth, min_eq_right (by linarith), max_eq_right (by linarith [hm.1])]
            ring
          rw [vertexPt, dif_pos hc, ho, habs _ (by linarith [hm.1])]
          rcases hm.1.eq_or_lt with rfl | hm0
          · rw [if_pos (by linarith), halfPt]
            have hne : (2 : ℝ) - y ≠ 0 := by linarith
            have e2 : (1 - (y : ℝ) / 2) / (2 - y) = 1 / 2 := by field_simp
            rcases hsgn with rfl | rfl
            · rw [if_pos zero_le_one, mul_zero, add_zero, one_mul, e2, add_halves, stripPt_side,
                next_circleDart]
            · rw [if_neg (by norm_num), mul_zero, add_zero, neg_one_mul, neg_div, e2,
                add_neg_cancel, sub_zero, stripPt_side, next_inl_backDart hc]
          · rw [if_neg (by linarith), hhalf _ _ _ (by linarith) (fun _ => by linarith)]
            congr 1 <;> ring
        · refine .inl ⟨c, _, hmem (m + 1 / 2) (by linarith [hm.1]) (by linarith [hm.2]),
            y + 2 * m - 1, by linarith, ?_⟩
          rw [cyclePt, dif_pos hc, habs _ (by linarith [hm.1])]
          rcases hm.1.eq_or_lt with rfl | hm0
          · rw [if_pos (by norm_num), halfPt]
            rcases hsgn with rfl | rfl
            · rw [if_pos zero_le_one]
              norm_num
              rw [stripPt_side, next_circleDart]
            · rw [if_neg (by norm_num)]
              norm_num
              rw [stripPt_side, next_inl_backDart hc]
          · rw [if_neg (by linarith), hhalf _ _ _ (by linarith) (fun _ => by linarith)]
            congr 1 <;> ring
      · rcases le_or_gt ((y : ℝ) + 2 * m) 1 with hle | hlt
        · rcases (add_nonneg hy (by linarith [hm.1] : (0 : ℝ) ≤ 2 * m)).eq_or_lt with h0 | h0
          · have hm0 : m = 0 := by linarith [hm.1]
            have hy0 : (y : ℝ) = 0 := by linarith [hm.1]
            rcases hsgn with rfl | rfl
            · refine .inr ⟨c, 0, ⟨by norm_num, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩,
                fun h => absurd h hc, ?_⟩
              simp [vertexPt, dif_neg hc, halfPt, hm0, hy0]
            · exact absurd (hzero rfl hm0) hc
          · refine .inr ⟨c, _, hmem (2 * m / (y + 2 * m)) (div_nonneg (by linarith [hm.1]) h0.le)
              ((div_le_one h0).2 (by linarith)), y + 2 * m, ⟨h0.le, hle⟩, fun h => absurd h hc, ?_⟩
            rw [vertexPt, dif_neg hc, habs _ (div_nonneg (by linarith [hm.1]) h0.le), hhalf _ _ _
              (div_nonneg (by linarith [hm.1]) h0.le) (fun hs0 h' => hc (hzero hs0 (by
                have := (div_eq_zero_iff.1 h').resolve_right h0.ne'; linarith)))]
            congr 1 <;> field_simp; ring
        · refine .inl ⟨c, _, hmem (2 * m) (by linarith [hm.1]) (by linarith [hm.2]),
            y + 2 * m - 1, by linarith, ?_⟩
          rw [cyclePt, dif_neg hc, habs _ (by linarith [hm.1]),
            hhalf _ _ _ (by linarith [hm.1]) (fun hs0 h' => hc (hzero hs0 (by linarith)))]
          congr 1 <;> ring
    have out : ∀ w : G.Dart × ℝ × ℝ, G.halfPt w.1 w.2.1 w.2.2 y = Quot.mk _ (Sum.inl e, t, y) →
        w.2.2 ∈ Icc (0 : ℝ) (1 / 2) → (w.2.1 = 1 ∨ w.2.1 = -1) →
        (w.2.1 = -1 → w.2.2 = 0 → w.1 ∈ G.marked) →
        (∃ a, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ r, 0 ≤ r ∧
          G.cyclePt a v r = Quot.mk _ (Sum.inl e, t, y)) ∨
        (∃ a, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, (a ∈ G.marked → 1 / 2 ≤ s) ∧
          G.vertexPt a v s = Quot.mk _ (Sum.inl e, t, y)) := fun w he h1 h2 h3 =>
      (key w.1 w.2.2 h1 w.2.1 h2 h3).imp
        (fun ⟨a, b, c, d, f, g⟩ => ⟨a, b, c, d, f, g.trans he⟩)
        (fun ⟨a, b, c, d, f, g, k⟩ => ⟨a, b, c, d, f, g, k.trans he⟩)
    refine (?_ : _ ∨ _).imp id Or.inl
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · refine out (e, 1, t) ?_ ⟨t.2.1, ht⟩ (.inl rfl) (fun h => absurd h (by norm_num))
      simp [halfPt, stripPt, projIcc_val, Thickening.mk]
      rfl
    by_cases hedge : (t : ℝ) = 1 ∧ G.next e ∉ G.marked
    · -- the end of an edge at an unmarked corner is the start of the next edge
      have h1 : t = 1 := Subtype.ext hedge.1
      refine out (G.next e, 1, 0) ?_ ⟨le_rfl, by norm_num⟩ (.inl rfl)
        (fun h => absurd h (by norm_num))
      have hn : G.blowUp.next (G.edgeDart e) = G.edgeDart (G.next e) := by
        have := next_inl_of_notMem (G := G) hedge.2
        rwa [backDart_next] at this
      rw [halfPt, if_pos zero_le_one, ← hn, ← stripPt_side, h1]
      simp [stripPt, edgeDart, Thickening.mk]
      rfl
    · refine out (G.next e, -1, 1 - t) ?_ ⟨by linarith [t.2.2], by linarith⟩ (.inr rfl)
        (fun _ h => by by_contra h'; exact hedge ⟨by linarith, h'⟩)
      simp [halfPt, stripPt, backDart_next, projIcc_val, Thickening.mk,
        not_le.2 (zero_lt_one' ℝ)]
      rfl
  · cases b
    · refine .inr (.inr ⟨G.σ d, (G.σ_mem_marked d).2 hd, 1 - 2 * t,
        ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, y, hy, ?_⟩)
      simp [innerPt, stripPt, circleDart, projIcc_val, Thickening.mk]
      rfl
    · have hm := (G.σ_mem_marked d).2 hd
      rcases le_or_gt (y : ℝ) 1 with hy1 | hy1
      · refine .inr (.inl ⟨G.σ d, ((t : ℝ) - 1 / 2) * (2 - y), abs_le.1 ?_, (1 + y) / 2,
          ⟨by linarith, by linarith⟩, fun _ => by linarith, ?_⟩)
        · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 - y)]
          calc |(t : ℝ) - 1 / 2| * (2 - y) ≤ 1 / 2 * 2 := mul_le_mul (abs_le.2
                ⟨by linarith [t.2.1], by linarith [t.2.2]⟩) (by linarith) (by linarith)
                (by norm_num)
            _ = 1 := by norm_num
        have ho : outerDepth ((1 + (y : ℝ)) / 2) = y := by
          rw [outerDepth, min_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        rw [vertexPt, dif_pos hm, ho, if_pos]
        · rw [mul_div_cancel_right₀ _ (by linarith : (2 : ℝ) - y ≠ 0)]
          simp [stripPt, circleDart, projIcc_val, Thickening.mk]
          rfl
        · rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 - y)]
          calc |(t : ℝ) - 1 / 2| * (2 - y) ≤ 1 / 2 * (2 - y) := mul_le_mul_of_nonneg_right
                (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩) (by linarith)
            _ = 1 - y / 2 := by ring
      · have habs : |(t : ℝ) - 1 / 2| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        refine .inl ⟨G.σ d, (t : ℝ) - 1 / 2, abs_le.1 (habs.trans (by norm_num)), y - 1,
          by linarith, ?_⟩
        rw [cyclePt, dif_pos hm, if_pos habs]
        simp [stripPt, circleDart, projIcc_val, Thickening.mk]
        rfl

end FatGraph

end Surface

end
