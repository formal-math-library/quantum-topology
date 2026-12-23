import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.JordanLevel
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Model
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Window
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Loops
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The Seifert circles of a projection as curves

In each window the oriented smoothing is the pair of curves `p = ± width q`; outside the windows
the circles follow the shadow. They are disjoint simply embedded closed curves, one for each cycle
of `seifertNext` and one for each component without a crossing.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter

namespace Canon.LinkDiagram.ProjectionFrame

variable {D : LinkDiagram} {L : Link} (F : ProjectionFrame D L)

/-- The piece of a Seifert circle in the window of a crossing that leaves by the strand `v`. -/
def arc (v : Fin D.numCrossings × Bool) (q : ℝ) : ℝ × ℝ :=
  F.chart v.1 (branchSign v.2 * SeifertBand.width q, q)

lemma arc_of_one_le (v : Fin D.numCrossings × Bool) {q : ℝ} (hq : 1 ≤ q) :
    F.arc v q = L.shadow (F.strand v).1 ((F.strand v).2 + F.size * q) := by
  rw [arc, SeifertBand.width_eq_abs (by nlinarith), abs_of_pos (by linarith), F.chart_branch]

lemma arc_of_le_neg_one (v : Fin D.numCrossings × Bool) {q : ℝ} (hq : q ≤ -1) :
    F.arc v q = L.shadow (F.strand (v.1, !v.2)).1 ((F.strand (v.1, !v.2)).2 + F.size * q) := by
  rw [arc, SeifertBand.width_eq_abs (by nlinarith), abs_of_neg (by linarith),
    show branchSign v.2 * -q = branchSign (!v.2) * q by rw [branchSign_not]; ring, F.chart_branch]

lemma contDiff_arc (v : Fin D.numCrossings × Bool) : ContDiff ℝ ∞ (F.arc v) :=
  (F.contDiff_chart v.1).comp
    ((contDiff_const.mul SeifertBand.contDiff_width).prodMk contDiff_id)

lemma window_mem {b : Bool} {q : ℝ} (hq : |q| ≤ 2) :
    (branchSign b * SeifertBand.width q, q) ∈ openSquare 3 := by
  have h2 : SeifertBand.width q < 3 := by
    rw [SeifertBand.width, Real.sqrt_lt' three_pos]
    nlinarith [SeifertBand.gap_lt_half q, sq_abs q, abs_nonneg q]
  rw [mem_openSquare]
  exact ⟨by rw [branchSign_mul_abs, abs_of_pos (SeifertBand.width_pos q)]; exact h2,
    by simp only; linarith⟩

/-- The step that takes the edge from a crossing to the next. -/
def step (u : ℝ) : ℝ := Real.smoothTransition ((u - 3 / 8) * 4)

/-- The parameter of the link along the edge that leaves by `v`, at the parameter `u` of a
piece. -/
def travel (v : Fin D.numCrossings × Bool) (u : ℝ) : ℝ :=
  8 * F.size * u + (F.gap v - 8 * F.size) * step u

lemma travel_of_le (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : u ≤ 3 / 8) :
    F.travel v u = F.size * (8 * u) := by
  simp [travel, step, Real.smoothTransition.zero_of_nonpos (x := (u - 3 / 8) * 4) (by linarith)]
  ring

lemma travel_of_ge (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : 5 / 8 ≤ u) :
    F.travel v u = F.gap v + F.size * (8 * (u - 1)) := by
  simp [travel, step, Real.smoothTransition.one_of_one_le (x := (u - 3 / 8) * 4) (by linarith)]
  ring

lemma contDiff_travel (v : Fin D.numCrossings × Bool) : ContDiff ℝ ∞ (F.travel v) :=
  (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma strictMono_travel (v : Fin D.numCrossings × Bool) : StrictMono (F.travel v) := by
  intro a b hab
  have h₁ : step a ≤ step b := Real.smoothTransition.monotone (by linarith)
  have := F.size_lt_gap v
  have := F.size_pos
  unfold travel
  nlinarith

lemma deriv_travel_pos (v : Fin D.numCrossings × Bool) (u : ℝ) : 0 < deriv (F.travel v) u := by
  have hd : DifferentiableAt ℝ step u :=
    (Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const) |>.differentiable one_ne_zero u
  have hmono : Monotone step := fun a b hab => Real.smoothTransition.monotone (by linarith)
  have h0 : 0 ≤ deriv step u := hmono.deriv_nonneg
  have h : HasDerivAt (F.travel v)
      (8 * F.size * 1 + (F.gap v - 8 * F.size) * deriv step u) u :=
    ((hasDerivAt_id u).const_mul (8 * F.size)).add (hd.hasDerivAt.const_mul _)
  rw [h.deriv]
  have := F.size_lt_gap v
  have := F.size_pos
  nlinarith

lemma travel_mem_Icc (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    F.travel v u ∈ Icc (2 * F.size) (F.gap v - 2 * F.size) := by
  have h₁ := (F.strictMono_travel v).monotone hu.1
  have h₂ := (F.strictMono_travel v).monotone hu.2
  rw [F.travel_of_le v (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8)] at h₁
  rw [F.travel_of_ge v (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)] at h₂
  exact ⟨by linarith, by linarith⟩

lemma exists_travel_eq (v : Fin D.numCrossings × Bool) {a : ℝ}
    (ha : a ∈ Icc (2 * F.size) (F.gap v - 2 * F.size)) :
    ∃ u ∈ Icc (1 / 4 : ℝ) (3 / 4), F.travel v u = a := by
  refine intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    (F.contDiff_travel v).continuous.continuousOn ?_
  rw [F.travel_of_le v (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8),
    F.travel_of_ge v (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4)]
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- The shadow along the edge that leaves by `v`. -/
def edgeShadow (v : Fin D.numCrossings × Bool) (u : ℝ) : ℝ × ℝ :=
  L.shadow (F.strand v).1 ((F.strand v).2 + F.travel v u)

lemma contDiff_edgeShadow (v : Fin D.numCrossings × Bool) : ContDiff ℝ ∞ (F.edgeShadow v) :=
  (L.contDiff_shadow_infty _).comp (contDiff_const.add (F.contDiff_travel v))

lemma edgeShadow_eq_arc (v : Fin D.numCrossings × Bool) {u : ℝ} (h₁ : 1 / 8 ≤ u)
    (h₂ : u ≤ 3 / 8) : F.edgeShadow v u = F.arc v (8 * u) := by
  rw [edgeShadow, F.arc_of_one_le v (by linarith), F.travel_of_le v h₂]

lemma edgeShadow_eq_arc_next (v : Fin D.numCrossings × Bool) {u : ℝ} (h₁ : 5 / 8 ≤ u)
    (h₂ : u ≤ 7 / 8) : F.edgeShadow v u = F.arc (D.seifertNext v) (8 * (u - 1)) := by
  obtain ⟨k, hk⟩ := F.next_snd v
  rw [edgeShadow, F.arc_of_le_neg_one _ (by linarith), F.travel_of_ge v h₁, F.next_fst v,
    show (F.strand v).2 + (F.gap v + F.size * (8 * (u - 1))) =
      (F.strand ((D.seifertNext v).1, !(D.seifertNext v).2)).2 + F.size * (8 * (u - 1)) + k by
      linarith, L.shadow_add_int]

/-- A piece of a Seifert circle: from the middle of the corner at one crossing to the middle of
the corner at the next. -/
def piece (v : Fin D.numCrossings × Bool) (u : ℝ) : ℝ × ℝ :=
  if u < 1 / 4 then F.arc v (8 * u)
  else if u < 3 / 4 then F.edgeShadow v u else F.arc (D.seifertNext v) (8 * (u - 1))

lemma piece_of_lt (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : u < 1 / 4) :
    F.piece v u = F.arc v (8 * u) := if_pos hu

lemma piece_of_mem (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : u ∈ Ico (1 / 4 : ℝ) (3 / 4)) :
    F.piece v u = F.edgeShadow v u := by
  rw [piece, if_neg (not_lt.2 hu.1), if_pos hu.2]

lemma piece_of_ge (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : 3 / 4 ≤ u) :
    F.piece v u = F.arc (D.seifertNext v) (8 * (u - 1)) := by
  rw [piece, if_neg (by linarith), if_neg (by linarith)]

lemma piece_one_add (v : Fin D.numCrossings × Bool) {x : ℝ} (hx : |x| < 1 / 4) :
    F.piece v (1 + x) = F.piece (D.seifertNext v) x := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
  rw [F.piece_of_ge v (by linarith), F.piece_of_lt _ h₂, add_sub_cancel_left]

lemma contDiff_piece (v : Fin D.numCrossings × Bool) : ContDiff ℝ ∞ (F.piece v) := by
  refine contDiff_ite_lt (η := 1 / 8) (by norm_num) ((F.contDiff_arc v).comp (by fun_prop))
    (contDiff_ite_lt (η := 1 / 8) (by norm_num) (F.contDiff_edgeShadow v)
      ((F.contDiff_arc _).comp (by fun_prop)) fun x hx => ?_) fun x hx => ?_
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    exact F.edgeShadow_eq_arc_next v (by linarith) (by linarith)
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    show F.arc v (8 * x) = _
    rw [if_pos (by linarith), F.edgeShadow_eq_arc v (by linarith) (by linarith)]

lemma deriv_piece_ne_zero (v : Fin D.numCrossings × Bool) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    deriv (F.piece v) u ≠ 0 := by
  have hw : Differentiable ℝ SeifertBand.width :=
    SeifertBand.contDiff_width.differentiable (by simp)
  have harc : ∀ (w : Fin D.numCrossings × Bool) (g : ℝ → ℝ), HasDerivAt g 8 u → |g u| ≤ 2 →
      F.piece v =ᶠ[𝓝 u] F.arc w ∘ g → deriv (F.piece v) u ≠ 0 := by
    intro w g hg hmem heq
    have h1 := ((F.hasFDerivAt_chart w.1 _).comp_hasDerivAt _
      (((hw (g u)).hasDerivAt.const_mul (branchSign w.2)).prodMk (hasDerivAt_id (g u)))).scomp u hg
    rw [(h1.congr_of_eventuallyEq heq).deriv, smul_ne_zero_iff]
    refine ⟨by norm_num, fun h0 => ?_⟩
    have := F.injective_chartDeriv w.1 (window_mem hmem) (h0.trans (map_zero _).symm)
    simpa using congrArg Prod.snd this
  rcases lt_or_ge u (1 / 4) with h | h
  · refine harc v (fun x => 8 * x) (by simpa using (hasDerivAt_id u).const_mul (8 : ℝ))
      (abs_le.2 ⟨by linarith [hu.1], by linarith⟩) ?_
    filter_upwards [eventually_lt_nhds h] with x hx using F.piece_of_lt v hx
  rcases lt_or_ge (3 / 4) u with h' | h'
  · refine harc (D.seifertNext v) (fun x => 8 * (x - 1))
      (by simpa using ((hasDerivAt_id u).sub_const 1).const_mul (8 : ℝ))
      (abs_le.2 ⟨by linarith, by linarith [hu.2]⟩) ?_
    filter_upwards [eventually_gt_nhds h'] with x hx using F.piece_of_ge v hx.le
  · have heq : F.piece v =ᶠ[𝓝 u] F.edgeShadow v := by
      filter_upwards [eventually_gt_nhds (show 1 / 8 < u by linarith),
        eventually_lt_nhds (show u < 7 / 8 by linarith)] with x hx₁ hx₂
      rcases lt_or_ge x (1 / 4) with hx | hx
      · rw [F.piece_of_lt v hx, F.edgeShadow_eq_arc v hx₁.le (by linarith)]
      rcases lt_or_ge x (3 / 4) with hx' | hx'
      · exact F.piece_of_mem v ⟨hx, hx'⟩
      · rw [F.piece_of_ge v hx', F.edgeShadow_eq_arc_next v (by linarith) hx₂.le]
    have h1 := (((L.contDiff_shadow_infty (F.strand v).1).differentiable (by simp)
      ((F.strand v).2 + F.travel v u)).hasDerivAt).scomp u
      (((F.contDiff_travel v).differentiable (by simp) u).hasDerivAt.const_add (F.strand v).2)
    rw [(h1.congr_of_eventuallyEq heq).deriv, smul_ne_zero_iff]
    exact ⟨(F.deriv_travel_pos v u).ne', F.isGeneric.immersed _ _⟩

/-- The middle of an edge carries no double point, and neither does any point near it. -/
lemma not_isDoublePoint_middle (v : Fin D.numCrossings × Bool) {a : ℝ}
    (ha : a ∈ Ioo 0 (F.gap v)) (k : ℤ) :
    ¬ L.IsDoublePoint ((F.strand v).1, (F.strand v).2 + a + k) := by
  rw [L.isDoublePoint_iff_of_eq_add_int]
  exact F.not_isDoublePoint v _ ⟨by linarith [ha.1], by linarith [ha.2]⟩

/-- The middle of an edge is outside the middle of every window. -/
lemma shadow_ne_chart (v : Fin D.numCrossings × Bool) {a : ℝ}
    (ha : a ∈ Icc (2 * F.size) (F.gap v - 2 * F.size)) (c : Fin D.numCrossings) {w : ℝ × ℝ}
    (hw : w ∈ openSquare 3) (hw2 : |w.2| < 2) :
    L.shadow (F.strand v).1 ((F.strand v).2 + a) ≠ F.chart c w := by
  intro he
  obtain ⟨b, hb⟩ : ∃ b, SameParam ((F.strand v).1, (F.strand v).2 + a)
      ((F.strand (c, b)).1, (F.strand (c, b)).2 + F.size * w.2) := by
    rcases F.eq_axis c w hw ((F.strand v).1, (F.strand v).2 + a) he with ⟨-, h⟩ | ⟨-, h⟩
    exacts [⟨true, h⟩, ⟨false, h⟩]
  obtain ⟨h1, k, hk⟩ := hb
  simp only at h1 hk
  have hs := F.size_pos
  obtain ⟨h2, h3⟩ := abs_lt.1 hw2
  refine F.not_isDoublePoint_middle v (a := a - F.size * w.2)
    ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩ k ?_
  rw [h1, show (F.strand v).2 + (a - F.size * w.2) + k = (F.strand (c, b)).2 by linarith]
  exact F.isDoublePoint_strand (c, b)

/-- A point of the shadow that is no double point has one parameter. -/
lemma sameParam_of_shadow_eq {x y : Fin L.numComponents × ℝ} (hx : ¬ L.IsDoublePoint x)
    (h : L.shadow x.1 x.2 = L.shadow y.1 y.2) : SameParam x y := by
  by_contra hne
  refine hx ⟨(y.1, Int.fract y.2), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
  · rintro ⟨hi, k, hk⟩
    refine hne ⟨hi.symm, ⌊y.2⌋ - k, ?_⟩
    simp only at hk
    push_cast
    linarith [Int.fract_add_floor y.2]
  · exact (L.shadow_eq_of_sameParam (L.sameParam_fract' y)).symm.trans h.symm

/-- Two parameters in the middles of edges agree only if the edges do. -/
lemma eq_of_middle {v v' : Fin D.numCrossings × Bool} {a a' : ℝ} (ha : a ∈ Ioo 0 (F.gap v))
    (ha' : a' ∈ Ioo 0 (F.gap v'))
    (h : SameParam ((F.strand v).1, (F.strand v).2 + a) ((F.strand v').1, (F.strand v').2 + a')) :
    v = v' ∧ a = a' := by
  wlog hle : a' ≤ a generalizing v v' a a'
  · exact (this ha' ha h.symm (le_of_not_ge hle)).imp Eq.symm Eq.symm
  obtain ⟨h1, k, hk⟩ := h
  simp only at h1 hk
  rcases hle.eq_or_lt with rfl | hlt
  · refine ⟨F.isVia.1 (L.eq_of_sameParam_of_mem (F.strand_mem_Ico v) (F.strand_mem_Ico v')
      ⟨h1, k, by linarith⟩), rfl⟩
  · refine absurd (F.isDoublePoint_strand v') ?_
    have := F.not_isDoublePoint_middle v (a := a - a') ⟨by linarith, by linarith [ha.2, ha'.1]⟩ k
    rwa [h1, show (F.strand v).2 + (a - a') + k = (F.strand v').2 by linarith] at this

/-- A point of a corner determines it. -/
lemma arc_injective {v v' : Fin D.numCrossings × Bool} {q q' : ℝ} (hq : |q| ≤ 2) (hq' : |q'| ≤ 2)
    (h : F.arc v q = F.arc v' q') : v = v' ∧ q = q' := by
  obtain ⟨c, b⟩ := v
  obtain ⟨c', b'⟩ := v'
  have hc : c = c' := by
    by_contra hne
    exact disjoint_left.1 (F.disjoint_window c c' hne) ⟨_, window_mem hq, rfl⟩
      ⟨_, window_mem hq', h.symm⟩
  subst hc
  obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (F.injOn_window c (window_mem hq) (window_mem hq') h)
  simp only at h1
  exact ⟨by rw [branchSign_injective (mul_right_cancel₀ (SeifertBand.width_pos q).ne' h1)], rfl⟩

/-- The middle of an edge is on no corner. -/
lemma edgeShadow_ne_arc {v v' : Fin D.numCrossings × Bool} {u q : ℝ}
    (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hq : |q| < 2) : F.edgeShadow v u ≠ F.arc v' q :=
  F.shadow_ne_chart v (F.travel_mem_Icc v hu) v'.1 (window_mem hq.le) hq

/-- A point of a piece determines the piece and its parameter. -/
lemma piece_injective {v v' : Fin D.numCrossings × Bool} {u u' : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hu' : u' ∈ Ico (0 : ℝ) 1) (h : F.piece v u = F.piece v' u') : v = v' ∧ u = u' := by
  have cases3 : ∀ x ∈ Ico (0 : ℝ) 1, ∀ w,
      (x < 1 / 4 ∧ F.piece w x = F.arc w (8 * x) ∧ |8 * x| < 2) ∨
      (x ∈ Ico (1 / 4 : ℝ) (3 / 4) ∧ F.piece w x = F.edgeShadow w x) ∨
      (3 / 4 ≤ x ∧ F.piece w x = F.arc (D.seifertNext w) (8 * (x - 1)) ∧
        -2 ≤ 8 * (x - 1) ∧ 8 * (x - 1) < 0) := by
    intro x hx w
    rcases lt_or_ge x (1 / 4) with h1 | h1
    · exact Or.inl ⟨h1, F.piece_of_lt w h1, abs_lt.2 ⟨by linarith [hx.1], by linarith⟩⟩
    rcases lt_or_ge x (3 / 4) with h2 | h2
    · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, F.piece_of_mem w ⟨h1, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨h2, F.piece_of_ge w h2, by linarith, by linarith [hx.2]⟩)
  have hmid : ∀ x ∈ Ico (1 / 4 : ℝ) (3 / 4), ∀ (w : Fin D.numCrossings × Bool) (y : ℝ),
      -2 ≤ y → y < 2 → ∀ z, F.edgeShadow z x = F.arc w y → y = -2 := by
    intro x hx w y hy₁ hy₂ z he
    by_contra hne
    exact F.edgeShadow_ne_arc ⟨hx.1, hx.2.le⟩ (abs_lt.2 ⟨lt_of_le_of_ne hy₁ (Ne.symm hne), hy₂⟩) he
  have hend : ∀ x ∈ Ico (1 / 4 : ℝ) (3 / 4), ∀ w z, F.edgeShadow z x ≠ F.arc w (-2) := by
    intro x hx w z he
    obtain ⟨v₀, hv₀⟩ := D.seifertNext.surjective w
    have h34 : F.edgeShadow v₀ (3 / 4) = F.arc w (-2) := by
      rw [← hv₀, F.edgeShadow_eq_arc_next v₀ (by norm_num) (by norm_num)]
      norm_num
    have hm := F.travel_mem_Icc z (Ico_subset_Icc_self hx)
    have hm' := F.travel_mem_Icc v₀ (u := 3 / 4) ⟨by norm_num, le_rfl⟩
    have hs := F.size_pos
    obtain ⟨rfl, heq⟩ := F.eq_of_middle ⟨by linarith [hm.1], by linarith [hm.2]⟩
      ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
      (sameParam_of_shadow_eq (F.not_isDoublePoint z _
        ⟨by linarith [hm.1], by linarith [hm.2]⟩) (he.trans h34.symm))
    exact hx.2.ne ((F.strictMono_travel z).injective heq)
  rcases cases3 u hu v with ⟨h1, e, ha⟩ | ⟨h1, e⟩ | ⟨h1, e, ha, hb⟩ <;>
    rcases cases3 u' hu' v' with ⟨h1', e', ha'⟩ | ⟨h1', e'⟩ | ⟨h1', e', ha', hb'⟩ <;>
    rw [e, e'] at h
  · obtain ⟨rfl, hq⟩ := F.arc_injective ha.le ha'.le h
    exact ⟨rfl, by linarith⟩
  · exact absurd h.symm (F.edgeShadow_ne_arc ⟨h1'.1, h1'.2.le⟩ ha)
  · obtain ⟨-, hq⟩ := F.arc_injective ha.le (abs_le.2 ⟨ha', by linarith⟩) h
    linarith [hu.1]
  · exact absurd h (F.edgeShadow_ne_arc ⟨h1.1, h1.2.le⟩ ha')
  · have hm := F.travel_mem_Icc v (Ico_subset_Icc_self h1)
    have hm' := F.travel_mem_Icc v' (Ico_subset_Icc_self h1')
    have hs := F.size_pos
    obtain ⟨rfl, heq⟩ := F.eq_of_middle ⟨by linarith [hm.1], by linarith [hm.2]⟩
      ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
      (sameParam_of_shadow_eq (F.not_isDoublePoint v _
        ⟨by linarith [hm.1], by linarith [hm.2]⟩) h)
    exact ⟨rfl, (F.strictMono_travel v).injective heq⟩
  · rw [hmid u h1 _ _ ha' (by linarith) v h] at h
    exact absurd h (hend u h1 _ _)
  · obtain ⟨-, hq⟩ := F.arc_injective (abs_le.2 ⟨ha, by linarith⟩) ha'.le h
    linarith [hu'.1]
  · rw [hmid u' h1' _ _ ha (by linarith) v' h.symm] at h
    exact absurd h.symm (hend u' h1' _ _)
  · obtain ⟨hv, hq⟩ := F.arc_injective (abs_le.2 ⟨ha, by linarith⟩)
      (abs_le.2 ⟨ha', by linarith⟩) h
    exact ⟨D.seifertNext.injective hv, by linarith⟩

end Canon.LinkDiagram.ProjectionFrame
