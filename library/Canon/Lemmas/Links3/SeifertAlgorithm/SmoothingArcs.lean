/-
The Seifert circles of a plane diagram as closed chains of arcs.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.Layout
import Canon.Lemmas.Links3.SeifertAlgorithm.Window
import Canon.Lemmas.Surface.ChainSystem
import Canon.Published3.SeifertAlgorithm.Picture

/-!
# The arcs of a Seifert state

Between two crossings that follow each other on a component, an oriented plane diagram runs from the
window of the first one to the window of the second one.  These pieces and the arcs of the
smoothings are joined to closed chains, which are the Seifert circles.

## Main results

* `Published3.Branches.exists_isClosedChain`: the circles of a Seifert state are closed chains which
  contain the arcs of the smoothings, run upwards.
-/

open Set Diagram
open Diagram.PlaneDiagram (square)
open Knot.SeifertAlgorithm (E2 BandModel yParam paramArc abs_yParam_le exists_yParam_eq)

noncomputable section

namespace Published3

/-- The point at the height `y` of one of the two diagonals of the square. -/
def diag (b : Bool) (y : ℝ) : ℝ × ℝ := (bif b then y else -y, y)

variable {n : ℕ}

/-- The branches of a plane diagram through its crossings, in disjoint windows which the diagram
meets in its diagonals: `(x, b)` is the branch along the diagonal `b` of the window of `x`.  The
maps `φ x` of the windows need only be continuous on the diagonals. -/
structure Branches (P : PlaneDiagram n) (φ : P.crossings → ℝ × ℝ → E2) where
  /-- The component of a branch. -/
  comp : P.crossings × Bool → Fin n
  /-- The parameter of a branch at a height. -/
  par : P.crossings × Bool → ℝ → ℝ
  strictMonoOn : ∀ q, StrictMonoOn (par q) (Icc (-1) 1)
  continuousOn : ∀ q, ContinuousOn (par q) (Icc (-1) 1)
  apply_par : ∀ q, ∀ y ∈ Icc (-1 : ℝ) 1, P (comp q) (par q y) = φ q.1 (diag q.2 y)
  injOn : ∀ x, InjOn (φ x) square
  center : ∀ x, φ x (0, 0) = x
  disjoint : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square)
  inter : ∀ x, (⋃ i, range (P i)) ∩ φ x '' square = φ x '' {p ∈ square | |p.1| = |p.2|}

/-- The points of the diagonals lie in the square. -/
theorem diag_mem (b : Bool) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : diag b y ∈ square := by
  cases b
  exacts [⟨⟨neg_le_neg hy.2, neg_le.1 hy.1⟩, hy⟩, ⟨hy, hy⟩]

/-- The point at the height `y` of the arc of the smoothing that begins on the diagonal `b`. -/
def smoothing (M : BandModel) (b : Bool) (y : ℝ) : ℝ × ℝ := (bif b then -M.ρ y else M.ρ y, y)

/-- The arcs of the smoothing lie in the square. -/
theorem smoothing_mem (M : BandModel) (b : Bool) {y : ℝ} (hy : |y| ≤ 3 / 4) :
    smoothing M b y ∈ square := by
  have h1 := M.ρ_pos y
  have h2 := M.ρ_le _ hy
  have h3 : y ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hy.trans (by norm_num))
  cases b
  exacts [⟨⟨by change -1 ≤ M.ρ _; linarith, by change M.ρ _ ≤ 1; linarith⟩, h3⟩,
    ⟨⟨by change -1 ≤ -M.ρ _; linarith, by change -M.ρ _ ≤ 1; linarith⟩, h3⟩]

/-- The arcs of the smoothing begin and end on the diagonals. -/
theorem smoothing_eq_diag (M : BandModel) (b : Bool) :
    smoothing M b (-(3 / 4)) = diag b (-(3 / 4)) ∧ smoothing M b (3 / 4) = diag (!b) (3 / 4) := by
  have h1 : M.ρ (3 / 4) = 3 / 4 := by rw [M.ρ_eq _ (by norm_num [abs_of_pos])]; norm_num
  have h2 : M.ρ (-(3 / 4)) = 3 / 4 := by rw [M.ρ_eq _ (by norm_num [abs_of_pos])]; norm_num
  cases b <;> simp [smoothing, diag, h1, h2]

namespace Branches

variable {P : PlaneDiagram n} {φ : P.crossings → ℝ × ℝ → E2} (B : Branches P φ)
  {q r : P.crossings × Bool}

include B

/-- A point lies in one window at most, and its coordinates are determined. -/
theorem eq_of_apply_eq {x x' : P.crossings} {p p' : ℝ × ℝ} (hp : p ∈ square) (hp' : p' ∈ square)
    (h : φ x p = φ x' p') : x = x' ∧ p = p' := by
  obtain rfl : x = x' := by
    by_contra hne
    exact disjoint_left.1 (B.disjoint hne) ⟨p, hp, rfl⟩ ⟨p', hp', h.symm⟩
  exact ⟨rfl, B.injOn x hp hp' h⟩

/-- The branches have no parameter in common. -/
theorem eq_of_sameParam {y z : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1)
    (h : SameParam (B.comp q) (B.comp r) (B.par q y) (B.par r z)) : q = r ∧ y = z := by
  have hn : ∀ x, ¬ SameParam (B.comp (x, true)) (B.comp (x, false)) (B.par (x, true) 0)
      (B.par (x, false) 0) := fun x =>
    Window.not_sameParam (B.injOn x) (B.strictMonoOn _) (B.strictMonoOn _) (B.continuousOn _)
      (B.continuousOn _) fun y hy => ⟨B.apply_par (x, true) y hy, B.apply_par (x, false) y hy⟩
  obtain ⟨x, b⟩ := q
  obtain ⟨x', b'⟩ := r
  have e := P.apply_eq_of_sameParam h
  rw [B.apply_par _ y hy, B.apply_par _ z hz] at e
  obtain ⟨rfl, e⟩ := B.eq_of_apply_eq (diag_mem _ hy) (diag_mem _ hz) e
  obtain rfl : y = z := congrArg Prod.snd e
  have e1 := congrArg Prod.fst e
  cases b <;> cases b'
  · exact ⟨rfl, rfl⟩
  · obtain rfl : y = 0 := by change -y = y at e1; linarith
    exact absurd h.symm (hn x)
  · obtain rfl : y = 0 := by change y = -y at e1; linarith
    exact absurd h (hn x)
  · exact ⟨rfl, rfl⟩

/-- A branch passes through a crossing only at height zero. -/
theorem mem_crossings_iff {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    P (B.comp q) (B.par q y) ∈ P.crossings ↔ y = 0 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hd : diag q.2 0 = (0, 0) := by cases q.2 <;> simp [diag]
  constructor
  · intro h
    have e : φ ⟨_, h⟩ (diag q.2 0) = φ q.1 (diag q.2 y) := by
      rw [hd, B.center]
      exact B.apply_par q y hy
    exact (congrArg Prod.snd (B.eq_of_apply_eq (diag_mem _ h0) (diag_mem _ hy) e).2).symm
  · rintro rfl
    rw [B.apply_par q 0 h0, hd, B.center]
    exact q.1.2

/-- One of the two branches through a crossing passes through a given parameter. -/
theorem exists_sameParam_zero {i : Fin n} {t : ℝ} (h : P i t ∈ P.crossings) :
    ∃ q : P.crossings × Bool, q.1 = P i t ∧ SameParam i (B.comp q) t (B.par q 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have e : ∀ b, P (B.comp (⟨_, h⟩, b)) (B.par (⟨_, h⟩, b) 0) = P i t := fun b => by
    rw [B.apply_par _ 0 h0, show diag b 0 = (0, 0) by cases b <;> simp [diag], B.center]
  rcases P.no_triple (e true).symm ((e true).trans (e false).symm) with h1 | h1 | h1
  · exact ⟨_, rfl, h1⟩
  · exact absurd (congrArg Prod.snd (B.eq_of_sameParam h0 h0 h1).1) (by simp)
  · exact ⟨_, rfl, h1⟩

/-- In a window the diagram consists of the two branches. -/
theorem exists_sameParam {i : Fin n} {t : ℝ} {x : P.crossings} (h : P i t ∈ φ x '' square) :
    ∃ b, ∃ y ∈ Icc (-1 : ℝ) 1, SameParam i (B.comp (x, b)) t (B.par (x, b) y) := by
  obtain ⟨p, ⟨hp, hp'⟩, e⟩ := (B.inter x).subset ⟨mem_iUnion.2 ⟨i, t, rfl⟩, h⟩
  obtain ⟨b, hb⟩ : ∃ b, diag b p.2 = p := by
    rcases abs_eq_abs.1 hp' with h | h
    exacts [⟨true, Prod.ext h.symm rfl⟩, ⟨false, Prod.ext h.symm rfl⟩]
  have e' : P i t = P (B.comp (x, b)) (B.par (x, b) p.2) := by
    rw [B.apply_par _ _ hp.2, hb, e]
  by_cases hs : SameParam i (B.comp (x, b)) t (B.par (x, b) p.2)
  · exact ⟨b, _, hp.2, hs⟩
  have hc := P.mem_crossings e' hs
  obtain ⟨q, hq, hq'⟩ := B.exists_sameParam_zero hc
  obtain rfl : q.1 = x := (B.eq_of_apply_eq (p := (0, 0)) (by norm_num [square]) hp
    ((B.center _).trans (hq.trans e.symm))).1
  exact ⟨q.2, 0, by norm_num, hq'⟩

/-- Every branch is followed by another one on its component. -/
theorem exists_next (q : P.crossings × Bool) : ∃ (r : P.crossings × Bool) (δ : ℝ), 0 < δ ∧
    SameParam (B.comp r) (B.comp q) (B.par r 0) (B.par q 0 + δ) ∧
      ∀ θ ∈ Ioo 0 δ, P (B.comp q) (B.par q 0 + θ) ∉ P.crossings := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hlt := B.strictMonoOn q h0 h1 one_pos
  have hfree : ∀ θ, 0 < θ → θ ≤ B.par q 1 - B.par q 0 →
      P (B.comp q) (B.par q 0 + θ) ∉ P.crossings := fun θ h h' hc => by
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc zero_le_one
      ((B.continuousOn q).mono (Icc_subset_Icc_left (by norm_num)))
      (show B.par q 0 + θ ∈ _ from ⟨by linarith, by linarith⟩)
    rw [← e] at hc
    rw [(B.mem_crossings_iff ⟨by linarith [hy.1], hy.2⟩).1 hc] at e
    linarith
  have h2π : P (B.comp q) (B.par q 0 + 2 * Real.pi) ∈ P.crossings := by
    rw [P.periodic]
    exact (B.mem_crossings_iff h0).2 rfl
  obtain ⟨δ, ⟨hδ, hδc⟩, hmin⟩ := (isCompact_Icc.inter_right (P.finite_crossings.isClosed.preimage
    ((P.contDiff (B.comp q)).continuous.comp (continuous_const_add (B.par q 0))))).exists_isLeast
    ⟨2 * Real.pi, ⟨not_lt.1 fun h => hfree _ Real.two_pi_pos h.le h2π, le_rfl⟩, h2π⟩
  obtain ⟨r, -, hr⟩ := B.exists_sameParam_zero hδc
  refine ⟨r, δ, by linarith [hδ.1], hr.symm, fun θ hθ hc => ?_⟩
  rcases le_total θ (B.par q 1 - B.par q 0) with h | h
  · exact hfree θ hθ.1 h hc
  · exact absurd (hmin ⟨⟨h, by linarith [hθ.2, hδ.2]⟩, hc⟩) (not_le.2 hθ.2)

/-- The next branch on the component of a branch. -/
def next (q : P.crossings × Bool) : P.crossings × Bool := (B.exists_next q).choose

/-- The difference of the parameters of a branch and the next one. -/
def step (q : P.crossings × Bool) : ℝ := (B.exists_next q).choose_spec.choose

/-- The next branch and the way to it. -/
theorem next_spec (q : P.crossings × Bool) : 0 < B.step q ∧
    SameParam (B.comp (B.next q)) (B.comp q) (B.par (B.next q) 0) (B.par q 0 + B.step q) ∧
      ∀ θ ∈ Ioo 0 (B.step q), P (B.comp q) (B.par q 0 + θ) ∉ P.crossings :=
  (B.exists_next q).choose_spec.choose_spec

/-- A parameter lies behind one branch only. -/
theorem eq_of_sameParam_add {θ ϑ : ℝ} (hθ : θ ∈ Ioc 0 (B.step q)) (hϑ : ϑ ∈ Ioc 0 (B.step r))
    (h : SameParam (B.comp q) (B.comp r) (B.par q 0 + θ) (B.par r 0 + ϑ)) : q = r ∧ θ = ϑ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  wlog hle : θ ≤ ϑ generalizing q r θ ϑ
  · exact (this hϑ hθ h.symm (le_of_not_ge hle)).imp Eq.symm Eq.symm
  obtain ⟨h1, k, hk⟩ := h
  have h2 : SameParam (B.comp q) (B.comp r) (B.par q 0) (B.par r 0 + (ϑ - θ)) :=
    ⟨h1, k, by linarith⟩
  rcases hle.eq_or_lt with rfl | hlt
  · rw [sub_self, add_zero] at h2
    exact ⟨(B.eq_of_sameParam h0 h0 h2).1, rfl⟩
  · refine absurd ?_ ((B.next_spec r).2.2 (ϑ - θ) ⟨by linarith, by linarith [hθ.1, hϑ.2]⟩)
    rw [← P.apply_eq_of_sameParam h2]
    exact (B.mem_crossings_iff h0).2 rfl

/-- The order of the branches along the components. -/
def nextPerm : Equiv.Perm (P.crossings × Bool) :=
  have := P.finite_crossings.to_subtype
  .ofBijective B.next (Finite.injective_iff_bijective.1 fun q r h => by
    obtain ⟨hq, hq', -⟩ := B.next_spec q
    obtain ⟨hr, hr', -⟩ := B.next_spec r
    rw [← h] at hr'
    exact (B.eq_of_sameParam_add ⟨hq, le_rfl⟩ ⟨hr, le_rfl⟩ (hq'.symm.trans hr')).1)

/-- The upper half of a branch lies before the next one. -/
theorem sub_mem_Ioo {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    B.par q y - B.par q 0 ∈ Ioo 0 (B.step q) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hy' : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨hq, hq', -⟩ := B.next_spec q
  refine ⟨sub_pos.2 (B.strictMonoOn q h0 hy' hy.1), lt_of_not_ge fun h => ?_⟩
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc hy.1.le
    ((B.continuousOn q).mono (Icc_subset_Icc (by norm_num) hy.2))
    (show B.par q 0 + B.step q ∈ _ from ⟨by linarith, by linarith⟩)
  rw [← e] at hq'
  rw [← (B.eq_of_sameParam h0 ⟨by linarith [hz.1], hz.2.trans hy.2⟩ hq').2] at e
  linarith

/-- The lower half of the next branch lies behind a branch. -/
theorem sub_next_mem_Ioo {y : ℝ} (hy : y ∈ Ico (-1 : ℝ) 0) :
    B.par (B.next q) 0 - B.par (B.next q) y ∈ Ioo 0 (B.step q) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hy' : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
  obtain ⟨hq, ⟨hc, k, hk⟩, -⟩ := B.next_spec q
  refine ⟨sub_pos.2 (B.strictMonoOn _ hy' h0 hy.2), lt_of_not_ge fun h => ?_⟩
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc hy.2.le
    ((B.continuousOn (B.next q)).mono (Icc_subset_Icc hy.1 (by norm_num)))
    (show B.par (B.next q) 0 - B.step q ∈ _ from ⟨by linarith, by linarith⟩)
  have h1 : SameParam (B.comp (B.next q)) (B.comp q) (B.par (B.next q) z) (B.par q 0) :=
    ⟨hc, k, by linarith⟩
  rw [(B.eq_of_sameParam ⟨hy.1.trans hz.1, by linarith [hz.2]⟩ h0 h1).2] at e
  linarith

/-- The difference of the parameters at which the free arc behind a branch begins and of the
branch. -/
def leave (q : P.crossings × Bool) : ℝ := B.par q (3 / 4) - B.par q 0

/-- The difference of the parameters at which the free arc behind a branch ends and of the
branch. -/
def arrive (q : P.crossings × Bool) : ℝ :=
  B.step q - (B.par (B.next q) 0 - B.par (B.next q) (-(3 / 4)))

/-- A free arc begins behind its branch and ends before the next one. -/
theorem leave_lt_arrive : 0 < B.leave q ∧ B.leave q < B.arrive q ∧ B.arrive q < B.step q := by
  have h1 := B.sub_mem_Ioo (q := q) (y := 3 / 4) (by norm_num)
  have h2 := B.sub_next_mem_Ioo (q := q) (y := -(3 / 4)) (by norm_num)
  refine ⟨h1.1, lt_of_not_ge fun h => ?_, by unfold arrive; linarith [h2.1]⟩
  unfold leave arrive at h
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4)
    ((B.continuousOn q).mono (Icc_subset_Icc (by norm_num) (by norm_num)))
    (show B.par q 0 + B.arrive q ∈ _ from
      ⟨by unfold arrive; linarith [h2.2], by unfold arrive; linarith⟩)
  obtain ⟨-, ⟨hc, k, hk⟩, -⟩ := B.next_spec q
  have h3 : SameParam (B.comp (B.next q)) (B.comp q) (B.par (B.next q) (-(3 / 4))) (B.par q z) :=
    ⟨hc, k, by rw [e]; unfold arrive; linarith⟩
  have := (B.eq_of_sameParam (by norm_num) ⟨by linarith [hz.1], by linarith [hz.2]⟩ h3).2
  linarith [hz.1]

/-- The free arc behind a branch: the part of the diagram between the middle parts of the window of
the branch and of the next window. -/
def freeArc (q : P.crossings × Bool) : C(unitInterval, E2) :=
  paramArc (P (B.comp q)) (P.contDiff _).continuous (B.par q 0 + B.leave q) (B.par q 0 + B.arrive q)

/-- The points of a free arc. -/
theorem freeArc_apply (q : P.crossings × Bool) (s : unitInterval) :
    ∃ θ ∈ Icc (B.leave q) (B.arrive q), B.freeArc q s = P (B.comp q) (B.par q 0 + θ) ∧
      θ = B.leave q + s * (B.arrive q - B.leave q) := by
  have h := B.leave_lt_arrive (q := q)
  refine ⟨_, ⟨?_, ?_⟩, ?_, rfl⟩
  · nlinarith [s.2.1]
  · nlinarith [s.2.2]
  · show P (B.comp q) _ = _
    congr 1
    ring

/-- Where a free arc meets a branch. -/
theorem of_sameParam_freeArc {θ y : ℝ} (hθ : θ ∈ Icc (B.leave q) (B.arrive q))
    (hy : y ∈ Icc (-1 : ℝ) 1) (h : SameParam (B.comp q) (B.comp r) (B.par q 0 + θ) (B.par r y)) :
    (q = r ∧ 3 / 4 ≤ y ∧ θ = B.par q y - B.par q 0) ∨
      (r = B.next q ∧ y ≤ -(3 / 4) ∧ θ = B.step q - (B.par r 0 - B.par r y)) := by
  obtain ⟨h1, h2, h3⟩ := B.leave_lt_arrive (q := q)
  have hθ' : θ ∈ Ioo 0 (B.step q) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rcases lt_trichotomy y 0 with h0 | rfl | h0
  · right
    obtain ⟨p, rfl⟩ := B.nextPerm.surjective r
    change SameParam (B.comp q) (B.comp (B.next p)) _ (B.par (B.next p) y) at h
    have h4 := B.sub_next_mem_Ioo (q := p) ⟨hy.1, h0⟩
    obtain ⟨-, ⟨hc, k, hk⟩, -⟩ := B.next_spec p
    obtain ⟨rfl, rfl⟩ := B.eq_of_sameParam_add (q := q) (r := p) ⟨hθ'.1, hθ'.2.le⟩
      (ϑ := B.step p - (B.par (B.next p) 0 - B.par (B.next p) y)) ⟨by linarith [h4.2],
        by linarith [h4.1]⟩ (h.trans ⟨hc, k, by linarith⟩)
    refine ⟨rfl, ((B.strictMonoOn (B.next q)).le_iff_le hy (by norm_num)).1 ?_, rfl⟩
    have := hθ.2
    unfold arrive at this
    linarith
  · refine absurd ?_ ((B.next_spec q).2.2 θ hθ')
    rw [P.apply_eq_of_sameParam h]
    exact (B.mem_crossings_iff hy).2 rfl
  · left
    have h4 := B.sub_mem_Ioo (q := r) ⟨h0, hy.2⟩
    obtain ⟨rfl, rfl⟩ := B.eq_of_sameParam_add (q := q) (r := r) ⟨hθ'.1, hθ'.2.le⟩
      (ϑ := B.par r y - B.par r 0) ⟨h4.1, h4.2.le⟩ (by rwa [add_sub_cancel])
    refine ⟨rfl, ((B.strictMonoOn q).le_iff_le (by norm_num) hy).1 ?_, rfl⟩
    have := hθ.1
    unfold leave at this
    linarith

/-- A parameter of a component with crossings lies behind a branch. -/
theorem exists_behind {i : Fin n} {t t₀ : ℝ} (h₀ : P i t₀ ∈ P.crossings)
    (h : P i t ∉ P.crossings) : ∃ q, ∃ θ ∈ Ioo 0 (B.step q),
      SameParam i (B.comp q) t (B.par q 0 + θ) := by
  have hs : ∀ θ, P i (t - θ) ∈ P.crossings → ∃ q, SameParam i (B.comp q) t (B.par q 0 + θ) :=
    fun θ hθ => by
      obtain ⟨q, -, hc, k, hk⟩ := B.exists_sameParam_zero hθ
      exact ⟨q, hc, k, by linarith⟩
  have hne : t - toIcoMod Real.two_pi_pos 0 (t - t₀) =
      t₀ + toIcoDiv Real.two_pi_pos 0 (t - t₀) * (2 * Real.pi) := by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (t - t₀)
    rw [zsmul_eq_mul] at this
    linarith
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (t - t₀)
  rw [zero_add] at hmem
  obtain ⟨θ, ⟨hθ, hθc⟩, hmin⟩ := (isCompact_Icc.inter_right (P.finite_crossings.isClosed.preimage
    ((P.contDiff i).continuous.comp (continuous_sub_left t)))).exists_isLeast
      ⟨toIcoMod Real.two_pi_pos 0 (t - t₀), ⟨hmem.1, hmem.2.le⟩, by
        change P i (t - toIcoMod Real.two_pi_pos 0 (t - t₀)) ∈ P.crossings
        rw [hne, (P.periodic i).int_mul]
        exact h₀⟩
  change P i (t - θ) ∈ P.crossings at hθc
  obtain ⟨q, hq⟩ := hs θ hθc
  have hθ0 : θ ≠ 0 := fun h0 => h (by rwa [h0, sub_zero] at hθc)
  refine ⟨q, θ, ⟨hθ.1.lt_of_ne hθ0.symm, lt_of_not_ge fun hle => ?_⟩, hq⟩
  obtain ⟨h1, h2, -⟩ := B.next_spec q
  obtain ⟨hc, k, hk⟩ := hq
  have h3 : SameParam i (B.comp q) (t - (θ - B.step q)) (B.par q 0 + B.step q) :=
    ⟨hc, k, by linarith⟩
  have := hmin ⟨⟨by linarith, by linarith [hθ.2]⟩, show P i (t - (θ - B.step q)) ∈ P.crossings by
    rw [P.apply_eq_of_sameParam (h3.trans h2.symm)]
    exact (B.mem_crossings_iff (by norm_num)).2 rfl⟩
  linarith

/-- A point of the diagram between two branches lies on the free arc or in the middle part of a
window. -/
theorem mem_range_freeArc {θ : ℝ} (hθ : θ ∈ Ioo 0 (B.step q))
    (h : ∀ x, ∀ p ∈ square, |p.2| < 3 / 4 → φ x p ≠ P (B.comp q) (B.par q 0 + θ)) :
    P (B.comp q) (B.par q 0 + θ) ∈ range (B.freeArc q) := by
  obtain ⟨h1, h2, h3⟩ := B.leave_lt_arrive (q := q)
  have hl : B.leave q ≤ θ := by
    by_contra! hlt
    unfold leave at hlt
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4)
      ((B.continuousOn q).mono (Icc_subset_Icc (by norm_num) (by norm_num)))
      (show B.par q 0 + θ ∈ _ from ⟨by linarith [hθ.1], by linarith⟩)
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hne : z ≠ 3 / 4 := by
      rintro rfl
      linarith
    refine h q.1 (diag q.2 z) (diag_mem _ hz') ?_ (by rw [← e, B.apply_par q z hz'])
    exact abs_lt.2 ⟨show -(3 / 4) < z by linarith [hz.1], hz.2.lt_of_ne hne⟩
  have ha : θ ≤ B.arrive q := by
    by_contra! hlt
    unfold arrive at hlt
    obtain ⟨z, hz, e⟩ := intermediate_value_Icc (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      ((B.continuousOn (B.next q)).mono (Icc_subset_Icc (by norm_num) (by norm_num)))
      (show B.par (B.next q) 0 - (B.step q - θ) ∈ _ from ⟨by linarith, by linarith [hθ.2]⟩)
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hne : z ≠ -(3 / 4) := by
      rintro rfl
      linarith
    obtain ⟨-, ⟨hc, k, hk⟩, -⟩ := B.next_spec q
    refine h (B.next q).1 (diag (B.next q).2 z) (diag_mem _ hz') ?_ ?_
    · exact abs_lt.2 ⟨hz.1.lt_of_ne hne.symm, show z < 3 / 4 by linarith [hz.2]⟩
    · rw [← B.apply_par _ z hz']
      exact P.apply_eq_of_sameParam ⟨hc, k, by linarith⟩
  refine ⟨⟨(θ - B.leave q) / (B.arrive q - B.leave q), div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
  show P (B.comp q) _ = _
  congr 1
  have : B.arrive q - B.leave q ≠ 0 := by linarith
  simp only [add_sub_add_left_eq_sub, div_mul_cancel₀ _ this]
  ring

/-- Different free arcs are disjoint, and a free arc has no double point. -/
theorem freeArc_eq_iff {s t : unitInterval} : B.freeArc q s = B.freeArc r t ↔ q = r ∧ s = t := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨θ, hθ, hs, hθs⟩ := B.freeArc_apply q s
  obtain ⟨ϑ, hϑ, ht, hϑt⟩ := B.freeArc_apply r t
  have h1 := B.leave_lt_arrive (q := q)
  have h2 := B.leave_lt_arrive (q := r)
  rw [hs, ht] at e
  have h3 : SameParam (B.comp q) (B.comp r) (B.par q 0 + θ) (B.par r 0 + ϑ) := by
    by_contra h
    exact (B.next_spec q).2.2 θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (P.mem_crossings e h)
  obtain ⟨rfl, rfl⟩ := B.eq_of_sameParam_add ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    ⟨by linarith [hϑ.1], by linarith [hϑ.2]⟩ h3
  refine ⟨rfl, Subtype.ext ?_⟩
  have h4 : ((s : ℝ) - t) * (B.arrive q - B.leave q) = 0 := by linarith
  linarith [(mul_eq_zero.1 h4).resolve_right (by linarith)]

/-- The order of the arcs of a Seifert state: the free arc `(q, false)` behind the branch `q` is
followed by the arc `(r, true)` of the smoothing that begins on the next branch `r`, and this one by
the free arc behind the other branch through the same crossing. -/
def arcPerm : Equiv.Perm ((P.crossings × Bool) × Bool) where
  toFun a := bif a.2 then ((a.1.1, !a.1.2), false) else (B.nextPerm a.1, true)
  invFun a := bif a.2 then (B.nextPerm.symm a.1, false) else ((a.1.1, !a.1.2), true)
  left_inv := by rintro ⟨⟨x, b⟩, _ | _⟩ <;> simp
  right_inv := by rintro ⟨⟨x, b⟩, _ | _⟩ <;> simp

variable {ι : Type*} {C : ι → Set E2} (M : BandModel)

/-- Different arcs of the smoothings are disjoint, and an arc has no double point. -/
theorem eq_of_smoothing_eq {y z : ℝ} (hy : |y| ≤ 3 / 4) (hz : |z| ≤ 3 / 4)
    (e : φ q.1 (smoothing M q.2 y) = φ r.1 (smoothing M r.2 z)) : q = r ∧ y = z := by
  obtain ⟨h1, h2⟩ := B.eq_of_apply_eq (smoothing_mem M _ hy) (smoothing_mem M _ hz) e
  obtain rfl : y = z := congrArg Prod.snd h2
  have h4 := congrArg Prod.fst h2
  have h5 := M.ρ_pos y
  refine ⟨Prod.ext h1 ?_, rfl⟩
  cases hq : q.2 <;> cases hr : r.2 <;> simp [smoothing, hq, hr] at h4 ⊢ <;> linarith

/-- Where a free arc meets an arc of a smoothing. -/
theorem freeArc_eq_smoothing {s : unitInterval} {y : ℝ} (hy : |y| ≤ 3 / 4)
    (e : B.freeArc q s = φ r.1 (smoothing M r.2 y)) :
    (r = B.next q ∧ s = 1 ∧ y = -(3 / 4)) ∨ (q = (r.1, !r.2) ∧ s = 0 ∧ y = 3 / 4) := by
  obtain ⟨θ, hθ, hs, hθs⟩ := B.freeArc_apply q s
  have h1 := B.leave_lt_arrive (q := q)
  rw [hs] at e
  obtain ⟨b, z, hz, h⟩ := B.exists_sameParam ⟨_, smoothing_mem M r.2 hy, e.symm⟩
  have e' := P.apply_eq_of_sameParam h
  rw [e, B.apply_par _ z hz] at e'
  have e2 := B.injOn r.1 (smoothing_mem M r.2 hy) (diag_mem b hz) e'
  obtain rfl : y = z := congrArg Prod.snd e2
  rcases B.of_sameParam_freeArc hθ hz h with ⟨rfl, h2, h3⟩ | ⟨h2, h3, h4⟩
  · obtain rfl : y = 3 / 4 := le_antisymm (abs_le.1 hy).2 h2
    rw [(smoothing_eq_diag M r.2).2] at e2
    refine Or.inr ⟨Prod.ext rfl ?_, Subtype.ext ?_, rfl⟩
    · have := congrArg Prod.fst e2
      cases b <;> cases h : r.2 <;> simp [diag, h] at this ⊢ <;> linarith
    · have h4 : (s : ℝ) * (B.arrive (r.1, b) - B.leave (r.1, b)) = 0 := by
        unfold leave at hθs ⊢
        linarith
      exact (mul_eq_zero.1 h4).resolve_right (by linarith)
  · obtain rfl : y = -(3 / 4) := le_antisymm h3 (abs_le.1 hy).1
    rw [(smoothing_eq_diag M r.2).1] at e2
    refine Or.inl ⟨h2 ▸ Prod.ext rfl ?_, Subtype.ext ?_, rfl⟩
    · have := congrArg Prod.fst e2
      cases b <;> cases h : r.2 <;> simp [diag, h] at this ⊢ <;> linarith
    · have h5 : θ = B.arrive q := by rw [h4, h2]; rfl
      have h6 : ((s : ℝ) - 1) * (B.arrive q - B.leave q) = 0 := by linarith
      have := (mul_eq_zero.1 h6).resolve_right (by linarith)
      change (s : ℝ) = 1
      linarith

/-- **The Seifert circles as closed chains.**  Let disjoint simple closed curves make up the diagram
off the windows and the two arcs of a model in each window.  They are the unions of closed chains of
arcs, and the arcs `w q` of the smoothings, run upwards, are among them. -/
theorem exists_isClosedChain
    (hC : ∀ i, ∃ γ : Circle → E2, Continuous γ ∧ Function.Injective γ ∧ range γ = C i)
    (hoff : (⋃ i, C i) \ ⋃ x, φ x '' square = (⋃ i, range (P i)) \ ⋃ x, φ x '' square)
    (hin : ∀ x, (⋃ i, C i) ∩ φ x '' square = φ x '' {p ∈ square | |p.1| = M.ρ p.2})
    (w : P.crossings × Bool → C(unitInterval, E2))
    (hw : ∀ q s, w q s = φ q.1 (smoothing M q.2 (yParam s))) :
    ∃ l : ι → List C(unitInterval, E2),
      (∀ i, Surface.IsClosedChain (l i) ∧ ⋃ c ∈ l i, range c = C i) ∧ ∀ q, ∃ i, w q ∈ l i := by
  have := P.finite_crossings.to_subtype
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hsq : ∀ b s, smoothing M b (yParam s) ∈ square := fun b s =>
    smoothing_mem M b (abs_yParam_le s)
  -- components without crossings do not enter the windows
  have hno : ∀ i t, (∀ t, P i t ∉ P.crossings) → ∀ x, P i t ∉ φ x '' square := fun i t h x hx => by
    obtain ⟨b, y, -, rfl, -⟩ := B.exists_sameParam hx
    exact h _ ((B.mem_crossings_iff h0).2 rfl)
  have hyi : ∀ s t, yParam s = yParam t → s = t := fun s t h => by
    unfold yParam at h
    exact Subtype.ext (by linarith)
  have hy0 : ∀ {s}, yParam s = -(3 / 4) → s = 0 := fun h => hyi _ 0 (by rw [h]; simp [yParam])
  have hy1 : ∀ {s}, yParam s = 3 / 4 → s = 1 := fun h => hyi _ 1 (by rw [h]; norm_num [yParam])
  have hww : ∀ q r s t, w q s = w r t → q = r ∧ s = t := fun q r s t e =>
    (B.eq_of_smoothing_eq M (abs_yParam_le s) (abs_yParam_le t)
      ((hw q s).symm.trans (e.trans (hw r t)))).imp_right (hyi s t)
  let arc : (P.crossings × Bool) × Bool → C(unitInterval, E2) := fun a =>
    bif a.2 then w a.1 else B.freeArc a.1
  refine (Surface.exists_isClosedChain_of_arcs B.arcPerm arc ?_ ?_ ?_
    (W := ⋃ i ∈ {i | ∀ t, P i t ∉ P.crossings}, range (P i))
    ((toFinite _).isClosed_biUnion fun i _ => ((P.periodic i).compact_of_continuous
      Real.two_pi_pos.ne' (P.contDiff i).continuous).isClosed) ?_ hC ?_).imp
    fun l hl => ⟨hl.1, fun q => hl.2 (q, true)⟩
  · rintro ⟨q, _ | _⟩ s t e
    · exact (B.freeArc_eq_iff.1 e).2
    · exact (hww _ _ _ _ e).2
  · rintro ⟨q, _ | _⟩
    · obtain ⟨-, ⟨hc, k, hk⟩, -⟩ := B.next_spec q
      change B.freeArc q 1 = w (B.next q) 0
      rw [hw, show yParam 0 = -(3 / 4) by simp [yParam], (smoothing_eq_diag M _).1,
        ← B.apply_par _ _ (by norm_num)]
      exact P.apply_eq_of_sameParam (SameParam.symm ⟨hc, k, by
        simp only [arrive, Icc.coe_one]
        linarith⟩)
    · change w q 1 = B.freeArc (q.1, !q.2) 0
      rw [hw, show yParam 1 = 3 / 4 by norm_num [yParam], (smoothing_eq_diag M _).2,
        ← B.apply_par (q.1, !q.2) _ (by norm_num)]
      exact congrArg _ (by simp [leave])
  · rintro ⟨q, _ | _⟩ ⟨r, _ | _⟩ s t hne e
    · exact absurd (congrArg (·, false) (B.freeArc_eq_iff.1 e).1) hne
    · rcases B.freeArc_eq_smoothing M (abs_yParam_le t) (e.trans (hw r t)) with
        ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
      · exact Or.inl ⟨rfl, rfl, hy0 h⟩
      · exact Or.inr ⟨rfl, rfl, hy1 h⟩
    · rcases B.freeArc_eq_smoothing M (abs_yParam_le s) (e.symm.trans (hw q s)) with
        ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
      · exact Or.inr ⟨rfl, hy0 h, rfl⟩
      · exact Or.inl ⟨rfl, hy1 h, rfl⟩
    · exact absurd (congrArg (·, true) (hww _ _ _ _ e).1) hne
  · rintro ⟨q, _ | _⟩ <;> refine disjoint_iUnion₂_right.2 fun i hi => disjoint_left.2 ?_
    · rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      obtain ⟨θ, -, hs, -⟩ := B.freeArc_apply q s
      refine hi t ?_
      by_contra hc
      by_cases h : SameParam i (B.comp q) t (B.par q 0 + θ)
      · obtain ⟨rfl, -⟩ := h
        exact hi _ ((B.mem_crossings_iff h0).2 rfl)
      · exact hc (P.mem_crossings (e.trans hs) h)
    · rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      exact hno i t hi q.1 ⟨_, hsq _ _, (hw q s).symm.trans e.symm⟩
  -- the points of the diagram off the middle parts of the windows
  have hmem : ∀ i t, (∀ x, ∀ p ∈ square, |p.2| < 3 / 4 → φ x p ≠ P i t) → P i t ∈ ⋃ i, C i := by
    intro i t h
    by_cases hz : P i t ∈ ⋃ x, φ x '' square
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hz
      obtain ⟨p, ⟨hp, hp'⟩, e⟩ := (B.inter x).subset ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hx⟩
      have h1 := not_lt.1 fun h' => h x p hp h' e
      rw [← e]
      exact ((hin x).superset ⟨p, ⟨hp, hp'.trans (M.ρ_eq _ (by linarith)).symm⟩, rfl⟩).1
    · exact (hoff.superset ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hz⟩).1
  have hcov : ∀ i t, (∀ x, ∀ p ∈ square, |p.2| < 3 / 4 → φ x p ≠ P i t) →
      P i t ∈ (⋃ a, range (arc a)) ∪ ⋃ i ∈ {i | ∀ t, P i t ∉ P.crossings}, range (P i) := by
    intro i t h
    by_cases hi : ∀ t, P i t ∉ P.crossings
    · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, t, rfl⟩)
    · push Not at hi
      obtain ⟨t₀, ht₀⟩ := hi
      obtain ⟨q, θ, hθ, hs⟩ := B.exists_behind ht₀ fun hc =>
        h ⟨_, hc⟩ (0, 0) (by norm_num [square]) (by norm_num) (B.center _)
      rw [P.apply_eq_of_sameParam hs] at h ⊢
      exact Or.inl (mem_iUnion.2 ⟨(q, false), B.mem_range_freeArc hθ h⟩)
  ext z
  constructor
  · intro hz
    by_cases hz' : z ∈ ⋃ x, φ x '' square
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hz'
      obtain ⟨p, ⟨hp, hp'⟩, rfl⟩ := (hin x).subset ⟨hz, hx⟩
      rcases le_or_gt |p.2| (3 / 4) with h | h
      · obtain ⟨s, hs⟩ := exists_yParam_eq h
        obtain ⟨b, hb⟩ : ∃ b, smoothing M b p.2 = p := by
          rcases (abs_eq (M.ρ_pos _).le).1 hp' with h | h
          exacts [⟨false, Prod.ext h.symm rfl⟩, ⟨true, Prod.ext h.symm rfl⟩]
        exact Or.inl (mem_iUnion.2 ⟨((x, b), true), s, (hw (x, b) s).trans (by rw [hs, hb])⟩)
      · obtain ⟨⟨_, ⟨i, rfl⟩, t, e⟩, -⟩ := (B.inter x).superset
          ⟨p, ⟨hp, hp'.trans (M.ρ_eq _ (by linarith))⟩, rfl⟩
        rw [← e]
        refine hcov i t fun x' p' hp'' h' e' => ?_
        rw [← (B.eq_of_apply_eq hp'' hp (e'.trans e)).2] at h
        exact lt_asymm h h'
    · obtain ⟨⟨_, ⟨i, rfl⟩, t, rfl⟩, -⟩ := hoff.subset ⟨hz, hz'⟩
      exact hcov i t fun x p hp _ e => hz' (mem_iUnion.2 ⟨x, p, hp, e⟩)
  · rintro (hz | hz)
    · obtain ⟨⟨q, _ | _⟩, s, rfl⟩ := mem_iUnion.1 hz
      · obtain ⟨θ, hθ, hs, -⟩ := B.freeArc_apply q s
        change B.freeArc q s ∈ _
        rw [hs]
        refine hmem _ _ fun x p hp h e => ?_
        obtain ⟨b, y, hy, h'⟩ := B.exists_sameParam ⟨p, hp, e⟩
        have e' := e.trans (P.apply_eq_of_sameParam h')
        rw [B.apply_par _ y hy] at e'
        obtain rfl : p.2 = y := congrArg Prod.snd (B.injOn x hp (diag_mem _ hy) e')
        have h2 := abs_lt.1 h
        rcases B.of_sameParam_freeArc hθ hy h' with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> linarith
      · change w q s ∈ _
        rw [hw]
        refine ((hin q.1).superset ⟨_, ⟨hsq _ _, ?_⟩, rfl⟩).1
        cases q.2 <;> simp [smoothing, abs_of_pos (M.ρ_pos _)]
    · obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hz
      exact hmem i t fun x p hp _ e => hno i t hi x ⟨p, hp, e⟩

/-- A simple closed curve made up of arcs of smoothings and parts of the diagram leaves the middle
parts of the windows. -/
theorem exists_notMem {γ : Circle → E2} (hγ : Continuous γ) (hi : Function.Injective γ)
    (hin : ∀ x, ∀ p ∈ square, φ x p ∈ range γ → |p.1| = M.ρ p.2)
    (w : P.crossings × Bool → C(unitInterval, E2))
    (hw : ∀ q s, w q s = φ q.1 (smoothing M q.2 (yParam s))) :
    ∃ z, ∀ x, ∀ p ∈ square, |p.2| < 3 / 4 → φ x p ≠ γ z := by
  by_contra! h
  have := P.finite_crossings.to_subtype
  have hyi : ∀ s t, yParam s = yParam t → s = t := fun s t h => by
    unfold yParam at h
    exact Subtype.ext (by linarith)
  have hww : ∀ q r s t, w q s = w r t → q = r ∧ s = t := fun q r s t e =>
    (B.eq_of_smoothing_eq M (abs_yParam_le s) (abs_yParam_le t)
      ((hw q s).symm.trans (e.trans (hw r t)))).imp_right (hyi s t)
  obtain ⟨q, hq⟩ := TangleB.exists_subset_of_isPreconnected (isPreconnected_range hγ)
    (range_nonempty γ) (fun q => (isCompact_range (w q).continuous).isClosed) (fun q r hne => by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, e⟩
      exact hne (hww _ _ _ _ e.symm).1) (show range γ ⊆ ⋃ q, range (w q) by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, p, hp, hp', e⟩ := h z
    obtain ⟨s, hs⟩ := exists_yParam_eq hp'.le
    obtain ⟨b, hb⟩ : ∃ b, smoothing M b p.2 = p := by
      rcases (abs_eq (M.ρ_pos _).le).1 (hin x p hp (e ▸ mem_range_self z)) with h | h
      exacts [⟨false, Prod.ext h.symm rfl⟩, ⟨true, Prod.ext h.symm rfl⟩]
    exact mem_iUnion.2 ⟨(x, b), s, (hw (x, b) s).trans (by rw [hs, hb, e])⟩)
  let e := ((w q).continuous.isClosedEmbedding fun s t h => (hww _ _ _ _ h).2).isEmbedding
    |>.toHomeomorph
  refine Circle.not_injective_of_continuous
    (f := fun z => (e.symm ⟨γ z, hq (mem_range_self z)⟩ : ℝ)) (by fun_prop) fun z z' h => ?_
  exact hi (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))

end Branches

/-- The branches of a diagram with a Seifert state. -/
theorem IsSeifertState.nonempty_branches {ι : Type*} {P : PlaneDiagram n}
    {φ : P.crossings → ℝ × ℝ → E2} {C : ι → Set E2} (h : IsSeifertState P φ C) :
    Nonempty (Branches P φ) := by
  choose v hv using h.1
  choose i j σ τ hσ hτ cσ cτ hu using fun x => (hv x).2.2.2.2.1
  exact ⟨{
    comp := fun q => bif q.2 then i q.1 else j q.1
    par := fun q => bif q.2 then σ q.1 else τ q.1
    strictMonoOn := by rintro ⟨x, _ | _⟩; exacts [hτ x, hσ x]
    continuousOn := by rintro ⟨x, _ | _⟩; exacts [cτ x, cσ x]
    apply_par := by rintro ⟨x, _ | _⟩ y hy; exacts [(hu x y hy).2, (hu x y hy).1]
    injOn := fun x => (hv x).2.1
    center := fun x => (hv x).2.2.1
    disjoint := h.2.1
    inter := fun x => (hv x).2.2.2.1 }⟩

end Published3
