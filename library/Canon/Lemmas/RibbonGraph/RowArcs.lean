/-
A box in which a ribbon diagram shows a row of straight ribbons, some of them cut by squares.
-/
import Canon.Lemmas.RibbonGraph.AnnulusShift
import Canon.Lemmas.RibbonGraph.Replace
import Canon.Lemmas.RibbonGraph.RoundGraph

/-!
# Rows of straight ribbons in a box

A diagram shows in a box, and a little below and above it, the straight ribbons over the points
of a boundary on the middle line of the square, some of them cut by small upright squares.  Each
uncut segment in the box is an arc of one ribbon, whose base point can be taken off it.

## Main definitions

* `RibbonGraphB.boxColumn`, `RibbonGraphB.rowSquare`, `RibbonGraphB.linePt`.
* `RibbonGraphB.Diagram.HasRow`: the diagram shows the row in the box.

## Main results

* `RibbonGraphB.Diagram.HasRow.exists_arc`: the arc of an uncut segment.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace RibbonGraphB

/-- The column over the square that reaches half a unit below and above the cube. -/
def boxColumn : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (-(1 / 2) : ℝ) (3 / 2)}

theorem closedCube_subset_boxColumn : closedCube ⊆ boxColumn :=
  fun _ h => ⟨h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

variable {C : Type u}

/-- The point at height `t` over the point `a` of a face, in a box. -/
def linePt (o : ℝ × ℝ × ℝ) (ε : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  boxMap o ε (a.1.1, a.1.2, t)

/-- The upright square of width `w` about the segment over `a` in a box. -/
def rowSquare (o : ℝ × ℝ × ℝ) (ε w : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (q : ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  boxMap o ε (1 / 2, a.1.2 + w * (q.1 - 1 / 2), q.2)

theorem contDiff_rowSquare (o : ℝ × ℝ × ℝ) (ε w : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    ContDiff ℝ ∞ (rowSquare o ε w a) :=
  contDiff_boxMap.comp (contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul
    (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd))

theorem fderiv_rowSquare (o : ℝ × ℝ × ℝ) (ε w : ℝ) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)
    (q v : ℝ × ℝ) : fderiv ℝ (rowSquare o ε w a) q v = ε • ((0 : ℝ), w * v.1, v.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), a.1.2 + w * (q.1 - 1 / 2), q.2))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk
      ((((hasFDerivAt_fst).sub_const (1 / 2 : ℝ)).const_mul w |>.const_add a.1.2).prodMk
        hasFDerivAt_snd)
  show fderiv ℝ (fun q : ℝ × ℝ =>
    boxMap o ε ((1 / 2 : ℝ), a.1.2 + w * (q.1 - 1 / 2), q.2)) q v = _
  rw [fderiv_boxMap_comp h.differentiableAt, h.fderiv]
  simp

namespace Diagram

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- In the box of corner `o` and size `ε` the diagram is the row of straight ribbons over the
points of `P`, those of `Q` without their middle segments, which squares of width `w` replace. -/
structure HasRow (D : Diagram A B) (o : ℝ × ℝ × ℝ) (ε w : ℝ) (P : Boundary C)
    (Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) : Prop where
  /-- The box has positive size. -/
  ε_pos : 0 < ε
  /-- The squares have positive width. -/
  w_pos : 0 < w
  /-- The points are on the middle line, framed by the first coordinate direction. -/
  middle : ∀ a ∈ P.pts, a.1.1 = 1 / 2 ∧ a.2.1 = (1, 0)
  /-- The squares lie over the square. -/
  margin : ∀ a ∈ P.pts, w / 2 < a.1.2 ∧ a.1.2 < 1 - w / 2
  /-- The squares are apart. -/
  apart : ∀ a ∈ P.pts, ∀ b ∈ P.pts, a ≠ b → w < |a.1.2 - b.1.2|
  /-- The cut segments are segments of the row. -/
  subset : Q ⊆ P.pts
  /-- The box lies in the cube. -/
  mem_openCube : ∀ p ∈ boxColumn, boxMap o ε p ∈ openCube
  /-- The cut segments carry squares. -/
  squares : ∀ a ∈ Q, ∃ x ∈ D.figure.2, x.1 = unitSquare.domRestrict (rowSquare o ε w a)
  /-- Other coupons avoid the box. -/
  coupons : ∀ x ∈ D.figure.2, ∀ q, x.1 q ∈ boxMap o ε '' boxColumn →
    ∃ a ∈ Q, x.1 = unitSquare.domRestrict (rowSquare o ε w a)
  /-- The ribbons in the box are the straight ones. -/
  ribbons : ∀ z, (z ∈ D.figure.1 ∧ z.1 ∈ boxMap o ε '' boxColumn) ↔
    ∃ a ∈ P.pts, ∃ t ∈ Icc (-(1 / 2) : ℝ) (3 / 2), (a ∈ Q → t ∉ Ioo (0 : ℝ) 1) ∧
      ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
        z = (linePt o ε a t, (0, 0, x * outward a.2.2.2), (y, 0, k), a.2.2.1)

namespace HasRow

variable {D : Diagram A B} {o : ℝ × ℝ × ℝ} {ε w : ℝ} {P : Boundary C}
  {Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)}

/-- The row depends only on the figure. -/
theorem congr (h : D.HasRow o ε w P Q) {D' : Diagram A B} (hf : D'.figure = D.figure) :
    D'.HasRow o ε w P Q where
  ε_pos := h.ε_pos
  w_pos := h.w_pos
  middle := h.middle
  margin := h.margin
  apart := h.apart
  subset := h.subset
  mem_openCube := h.mem_openCube
  squares := hf ▸ h.squares
  coupons := hf ▸ h.coupons
  ribbons := hf ▸ h.ribbons

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_boxColumn {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (3 / 2)) :
    (a.1.1, a.1.2, t) ∈ boxColumn :=
  ⟨⟨Ioo_subset_Icc_self (P.mem_openSquare a ha).1, Ioo_subset_Icc_self (P.mem_openSquare a ha).2⟩,
    ht⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem linePt_mem {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (3 / 2)) :
    linePt o ε a t ∈ boxMap o ε '' boxColumn :=
  mem_image_of_mem _ (mem_boxColumn ha ht)

theorem linePt_inj (h : D.HasRow o ε w P Q) {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) (hb : b ∈ P.pts) {t u : ℝ} (he : linePt o ε a t = linePt o ε b u) :
    a = b ∧ t = u := by
  have e := boxMap_injective h.ε_pos.ne' he
  simp only [Prod.mk.injEq] at e
  exact ⟨P.position_injective a ha b hb (Prod.ext e.1 e.2.1), e.2.2⟩

theorem square_mem_boxColumn (h : D.HasRow o ε w P Q) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((1 / 2 : ℝ), a.1.2 + w * (q.1 - 1 / 2), q.2) ∈ closedCube := by
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
  obtain ⟨m1, m2⟩ := h.margin a ha
  have hw := h.w_pos
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, q3, q4⟩ <;> simp only <;> nlinarith

/-- A square meets a segment only if it is about that segment, and then at its middle. -/
theorem rowSquare_eq_linePt (h : D.HasRow o ε w P Q) {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) (hb : b ∈ P.pts) {q : ℝ × ℝ} (hq : q ∈ unitSquare) {t : ℝ}
    (he : rowSquare o ε w a q = linePt o ε b t) : a = b ∧ q = (1 / 2, t) := by
  have e := boxMap_injective h.ε_pos.ne' he
  simp only [Prod.mk.injEq] at e
  obtain rfl : a = b := by
    by_contra hne
    have h1 := h.apart a ha b hb hne
    have h2 : |a.1.2 - b.1.2| = w * |q.1 - 1 / 2| := by
      rw [show a.1.2 - b.1.2 = -(w * (q.1 - 1 / 2)) by linarith [e.2.1], abs_neg, abs_mul,
        abs_of_pos h.w_pos]
    have h3 : |q.1 - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hq.1.1, hq.1.2]
    nlinarith [h.w_pos]
  have : q.1 - 1 / 2 = 0 := by
    rcases mul_eq_zero.1 (by linarith [e.2.1] : w * (q.1 - 1 / 2) = 0) with h' | h'
    · exact absurd h' h.w_pos.ne'
    · exact h'
  exact ⟨rfl, Prod.ext (by simp only; linarith) e.2.2⟩

/-- What a parameter of a ribbon at a point of the box shows. -/
theorem exists_line (h : D.HasRow o ε w P Q) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : D.graph.annular r = false → s ∈ Icc (0 : ℝ) 1)
    (hb : D.strand r s ∈ boxMap o ε '' boxColumn) :
    ∃ a ∈ P.pts, ∃ t ∈ Icc (-(1 / 2) : ℝ) (3 / 2), (a ∈ Q → t ∉ Ioo (0 : ℝ) 1) ∧
      D.strand r s = linePt o ε a t ∧ D.colouring.ribbon r = a.2.2.1 ∧
      (∃ x > (0 : ℝ), outward (D.graph.dir r) • deriv (D.strand r) s =
        (0, 0, x * outward a.2.2.2)) ∧
      ∃ β > (0 : ℝ), ∃ κ : ℝ,
        D.framing r s = β • ((1, 0, 0) : ℝ × ℝ × ℝ) + κ • deriv (D.strand r) s := by
  obtain ⟨n, hn, hst, hder, hfr⟩ : ∃ n : ℤ, s + n ∈ Icc (0 : ℝ) 1 ∧
      D.strand r (s + n) = D.strand r s ∧ deriv (D.strand r) (s + n) = deriv (D.strand r) s ∧
      D.framing r (s + n) = D.framing r s := by
    cases hr : D.graph.annular r
    · exact ⟨0, by simpa using hs hr, by simp, by simp, by simp⟩
    · obtain ⟨n, hn⟩ := exists_fract_eq s
      exact ⟨n, ⟨hn.1, hn.2.le⟩, D.strand_add_intCast hr s n,
        D.deriv_strand_add_intCast hr s n, D.framing_add_intCast hr s n⟩
  obtain ⟨a, ha, t, ht, hQ, x, hx, y, hy, k, e⟩ := (h.ribbons (D.strand r (s + n),
    (1 * outward (D.graph.dir r)) • deriv (D.strand r) (s + n),
    (1 : ℝ) • D.framing r (s + n) + (0 : ℝ) • deriv (D.strand r) (s + n),
    D.colouring.ribbon r)).1 ⟨⟨r, _, hn, 1, one_pos, 1, one_pos, 0, rfl⟩, by rwa [hst]⟩
  rw [hst, hder, hfr] at e
  simp only [Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨a, ha, t, ht, hQ, e1, e4, ⟨x, hx, e2⟩, y, hy, k / (outward (D.graph.dir r) * x *
    outward a.2.2.2), ?_⟩
  have hd : deriv (D.strand r) s = outward (D.graph.dir r) • ((0 : ℝ), (0 : ℝ),
      x * outward a.2.2.2) := by
    rw [← e2, smul_smul, outward_mul_self, one_smul]
  rw [e3, hd]
  have h1 := outward_ne_zero (D.graph.dir r)
  have h2 := outward_ne_zero a.2.2.2
  ext <;> simp
  field_simp

/-- Every point of an uncut segment is on a ribbon. -/
theorem exists_strand_eq (h : D.HasRow o ε w P Q) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (3 / 2))
    (hQ : a ∈ Q → t ∉ Ioo (0 : ℝ) 1) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = linePt o ε a t := by
  obtain ⟨⟨r, s, hs, x, -, y, -, k, e⟩, -⟩ := (h.ribbons (linePt o ε a t,
    (0, 0, 1 * outward a.2.2.2), (1, 0, 0), a.2.2.1)).2
      ⟨a, ha, t, ht, hQ, 1, one_pos, 1, one_pos, 0, rfl⟩
  exact ⟨r, s, hs, (congrArg Prod.fst e).symm⟩

/-- Along a ribbon in a segment the height grows or falls as the direction of its point says. -/
theorem height_deriv_pos (h : D.HasRow o ε w P Q) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) {r : Fin D.graph.ribbons} {s t : ℝ}
    (hs : D.graph.annular r = false → s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-(1 / 2) : ℝ) (3 / 2)) (he : D.strand r s = linePt o ε a t) :
    0 < outward (D.graph.dir r == a.2.2.2) * (deriv (D.strand r) s).2.2 ∧
      (deriv (D.strand r) s).1 = 0 ∧ (deriv (D.strand r) s).2.1 = 0 := by
  obtain ⟨b, hb, u, -, -, e, -, ⟨x, hx, hd⟩, -⟩ := h.exists_line hs (he ▸ linePt_mem ha ht)
  obtain ⟨rfl, -⟩ := h.linePt_inj ha hb (he.symm.trans e)
  have hd' : deriv (D.strand r) s = outward (D.graph.dir r) • ((0 : ℝ), (0 : ℝ),
      x * outward a.2.2.2) := by
    rw [← hd, smul_smul, outward_mul_self, one_smul]
  rw [hd']
  cases D.graph.dir r <;> cases a.2.2.2 <;> simp [outward, hx]

/-- After moving the base point of an annulus, a ribbon through an uncut segment has its ends
off it. -/
theorem exists_avoiding (h : D.HasRow o ε w P Q) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) (haQ : a ∉ Q) :
    ∃ D' : Diagram A B, D'.figure = D.figure ∧ ∃ r, (∃ s ∈ Icc (0 : ℝ) 1,
      D'.strand r s ∈ linePt o ε a '' Icc 0 1) ∧
      ∀ e, D'.strand r (level e) ∉ linePt o ε a '' Icc 0 1 := by
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-(1 / 2) : ℝ) (3 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨r, s, hs, he⟩ := h.exists_strand_eq ha (hI 0 ⟨le_rfl, zero_le_one⟩)
    fun h' => absurd h' haQ
  cases hr : D.graph.annular r
  · refine ⟨D, rfl, r, ⟨s, hs, 0, ⟨le_rfl, zero_le_one⟩, he.symm⟩, fun e => ?_⟩
    rintro ⟨t, ht, hte⟩
    by_cases hfree : D.graph.IsFree (r, e)
    · obtain ⟨top, b, -, -, -, hv, -⟩ := D.free_end (r, e) hfree
      have hc := h.mem_openCube _ (mem_boxColumn ha (hI t ht))
      rw [show boxMap o ε (a.1.1, a.1.2, t) = _ from hte.trans hv] at hc
      cases top <;> simp [level, openCube] at hc
    · simp only [IsFree, hr, true_and, not_forall, not_not] at hfree
      obtain ⟨c, top, hmem⟩ := hfree
      obtain ⟨xs, -, hxs, hall⟩ := D.legs_attached c top
      obtain ⟨i, hi⟩ := List.get_of_mem hmem
      have hi' : i.1 < xs.length := hall.length_eq ▸ i.2
      have hleg := (hall.get i.2 hi').1
      have hq : (xs.get ⟨i.1, hi'⟩, level top) ∈ unitSquare :=
        ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), level_mem_Icc top⟩
      rw [show (D.graph.legs c top).get ⟨i.1, i.2⟩ = (r, e) from hi] at hleg
      have hpl : linePt o ε a t = D.plaque c (xs.get ⟨i.1, hi'⟩, level top) := hte.trans hleg
      obtain ⟨b, hb, hbe⟩ := h.coupons _ ⟨c, rfl⟩ ⟨_, hq⟩ (by
        show D.plaque c _ ∈ _
        rw [← hpl]
        exact linePt_mem ha (hI t ht))
      have h1 : D.plaque c (xs.get ⟨i.1, hi'⟩, level top) =
          rowSquare o ε w b (xs.get ⟨i.1, hi'⟩, level top) := congrFun hbe ⟨_, hq⟩
      obtain ⟨rfl, -⟩ := h.rowSquare_eq_linePt (h.subset hb) ha hq (h1.symm.trans hpl.symm)
      exact haQ hb
  · -- an annulus is not contained in a segment
    obtain ⟨σ, hσ⟩ : ∃ σ, D.strand r σ ∉ linePt o ε a '' Icc 0 1 := by
      by_contra hall
      push Not at hall
      set g : ℝ → ℝ := fun u => outward (D.graph.dir r == a.2.2.2) * (D.strand r u).2.2 with hg
      have hd : ∀ u, HasDerivAt g
          (outward (D.graph.dir r == a.2.2.2) * (deriv (D.strand r) u).2.2) u := fun u =>
        ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
          |>.comp_hasDerivAt u ((D.strand_contDiff r).differentiable (by simp) u).hasDerivAt))
          |>.const_mul _
      have hmono : StrictMono g := strictMono_of_deriv_pos fun u => by
        obtain ⟨t, ht, hte⟩ := hall u
        rw [(hd u).deriv]
        exact (h.height_deriv_pos ha (fun h' => by simp [hr] at h') (hI t ht) hte.symm).1
      have := hmono (zero_lt_one (α := ℝ))
      simp only [hg, (D.annular_periodic r hr).1.eq] at this
      exact lt_irrefl _ this
    refine ⟨D.shiftAnnulus r hr σ, D.figure_shiftAnnulus r hr σ, r, ?_, fun e => ?_⟩
    · obtain ⟨n, hn⟩ := exists_fract_eq (s - σ)
      refine ⟨s - σ + n, ⟨hn.1, hn.2.le⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      show _ = D.strand r (if r = r then s - σ + n + σ else s - σ + n)
      rw [if_pos rfl, show s - σ + n + σ = s + n by ring, D.strand_add_intCast hr, he]
    · show D.strand r (if r = r then level e + σ else level e) ∉ _
      rw [if_pos rfl]
      cases e
      · simpa [level] using hσ
      · rw [level, if_pos rfl, add_comm, (D.annular_periodic r hr).1 σ]
        exact hσ

/-- **The arc of an uncut segment.** -/
theorem exists_arc (h : D.HasRow o ε w P Q) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ P.pts) (haQ : a ∉ Q) {r : Fin D.graph.ribbons}
    (hin : ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ linePt o ε a '' Icc 0 1)
    (hout : ∀ e, D.strand r (level e) ∉ linePt o ε a '' Icc 0 1) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < 1 ∧
      D.strand r lo = linePt o ε a (level (!(D.graph.dir r == a.2.2.2))) ∧
      D.strand r hi = linePt o ε a (level (D.graph.dir r == a.2.2.2)) ∧
      D.strand r '' Icc lo hi = linePt o ε a '' Icc 0 1 ∧
      D.strand r '' Ioo lo hi = linePt o ε a '' Ioo 0 1 ∧
      ∀ r' s, s ∈ Icc (0 : ℝ) 1 → D.strand r' s ∈ linePt o ε a '' Icc 0 1 →
        r' = r ∧ s ∈ Icc lo hi := by
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (-(1 / 2) : ℝ) (3 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlc : Continuous (linePt o ε a) :=
    contDiff_boxMap.continuous.comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))
  set L := linePt o ε a '' Icc 0 1 with hL
  -- one ribbon only
  have hone : ∀ r' s, s ∈ Icc (0 : ℝ) 1 → D.strand r' s ∈ L → r' = r := by
    intro r' s hs hsL
    by_contra hne
    obtain ⟨s₀, hs₀, hs₀L⟩ := hin
    have hcl : ∀ r'', IsClosed (D.strand r'' '' Icc 0 1) := fun r'' =>
      (isCompact_Icc.image (D.strand_contDiff r'').continuous).isClosed
    obtain ⟨p, hpL, hp, hp'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc.image _ hlc.continuousOn) _ (⋃ r'' : {r'' // r'' ≠ r},
        D.strand r''.1 '' Icc 0 1) (hcl r) (isClosed_iUnion_of_finite fun r'' => hcl r''.1)
      (fun p hp => by
        obtain ⟨t, ht, rfl⟩ := hp
        obtain ⟨r'', u, hu, hue⟩ := h.exists_strand_eq ha (hI t ht) fun h' => absurd h' haQ
        by_cases hr'' : r'' = r
        · exact Or.inl ⟨u, hu, hr'' ▸ hue⟩
        · exact Or.inr (mem_iUnion.2 ⟨⟨r'', hr''⟩, u, hu, hue⟩))
      ⟨_, hs₀L, s₀, hs₀, rfl⟩ ⟨_, hsL, mem_iUnion.2 ⟨⟨r', hne⟩, s, hs, rfl⟩⟩
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨⟨r'', hr''⟩, u', hu', e⟩ := mem_iUnion.1 hp'
    exact hr'' (D.strand_injective r'' r u' u hu' hu e).1
  -- the parameters of the segment
  set T : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ D.strand r s ∈ L} with hT
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter ((isCompact_Icc.image hlc).isClosed.preimage
      (D.strand_contDiff r).continuous)) fun s hs => hs.1
  set ht : ℝ → ℝ := fun s => ((D.strand r s).2.2 - o.2.2) / ε with hht
  have hhtc : Continuous ht :=
    ((continuous_snd.comp (continuous_snd.comp (D.strand_contDiff r).continuous)).sub
      continuous_const).div_const _
  have hheight : ∀ s ∈ T, ht s ∈ Icc (0 : ℝ) 1 ∧ D.strand r s = linePt o ε a (ht s) := by
    rintro s ⟨-, u, hu, e⟩
    have : ht s = u := by
      simp only [hht, ← e, linePt, boxMap]
      simp [h.ε_pos.ne']
    rw [this]
    exact ⟨hu, e.symm⟩
  have hne : ∀ s ∈ T, s ≠ 0 ∧ s ≠ 1 := fun s hs => ⟨fun h0 => hout false (by
    simpa [level, ← h0] using hs.2), fun h1 => hout true (by simpa [level, ← h1] using hs.2)⟩
  let φ : T → Icc (0 : ℝ) 1 := fun s => ⟨ht s, (hheight s s.2).1⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun s s' e => ?_, fun t => ?_⟩
    · have e' : ht s = ht s' := congrArg Subtype.val e
      obtain ⟨-, e'' | ⟨-, e''⟩⟩ := D.strand_injective r r s s' s.2.1 s'.2.1
        (by rw [(hheight s s.2).2, (hheight s' s'.2).2, e'])
      · exact Subtype.ext e''
      · rcases abs_eq (zero_le_one' ℝ) |>.1 e'' with e'' | e''
        · exact absurd (by linarith [s.2.1.2, s'.2.1.1] : (s : ℝ) = 1) (hne s s.2).2
        · exact absurd (by linarith [s.2.1.1, s'.2.1.2] : (s : ℝ) = 0) (hne s s.2).1
    · obtain ⟨r', s, hs, e⟩ := h.exists_strand_eq ha (hI t t.2) fun h' => absurd h' haQ
      obtain rfl := hone r' s hs (e ▸ ⟨t, t.2, rfl⟩)
      have hs' : s ∈ T := ⟨hs, e ▸ ⟨t, t.2, rfl⟩⟩
      exact ⟨⟨s, hs'⟩, Subtype.ext (h.linePt_inj ha ha ((hheight s hs').2.symm.trans e)).2⟩
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc
  let Φ : T ≃ₜ Icc (0 : ℝ) 1 := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)
    ((hhtc.comp continuous_subtype_val).subtype_mk _)
  have hTp : _root_.IsPreconnected T := by
    have e : T = range fun t => ((Φ.symm t : T) : ℝ) := by
      ext s
      exact ⟨fun hs => ⟨Φ ⟨s, hs⟩, by simp⟩, fun ⟨t, e⟩ => e ▸ (Φ.symm t).2⟩
    rw [e]
    exact isPreconnected_range (continuous_subtype_val.comp Φ.symm.continuous)
  obtain ⟨s₀, hs₀⟩ : T.Nonempty := let ⟨s, hs, hsL⟩ := hin; ⟨s, hs, hsL⟩
  have hIcc : T = Icc (sInf T) (sSup T) := eq_Icc_of_connected_compact ⟨⟨s₀, hs₀⟩, hTp⟩ hTc
  set lo := sInf T
  set hi := sSup T
  have hle : lo ≤ hi := le_trans (hIcc ▸ hs₀).1 (hIcc ▸ hs₀).2
  have hlo : lo ∈ T := hIcc ▸ left_mem_Icc.2 hle
  have hhi : hi ∈ T := hIcc ▸ right_mem_Icc.2 hle
  set up := D.graph.dir r == a.2.2.2 with hup
  have hmono : StrictMonoOn (fun s => outward up * ht s) T := by
    rw [hIcc]
    refine strictMonoOn_of_deriv_pos (convex_Icc lo hi)
      (continuous_const.mul hhtc).continuousOn fun s hs => ?_
    have hsT : s ∈ T := hIcc ▸ interior_subset hs
    have hz : HasDerivAt (fun s => (D.strand r s).2.2) (deriv (D.strand r) s).2.2 s :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
        |>.comp_hasDerivAt s ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt
    have hd : HasDerivAt (fun s => outward up * ht s)
        (outward up * ((deriv (D.strand r) s).2.2 / ε)) s :=
      ((hz.sub_const o.2.2).div_const ε).const_mul _
    rw [hd.deriv, ← mul_div_assoc]
    exact div_pos (h.height_deriv_pos ha (fun _ => hsT.1) (hI _ (hheight s hsT).1)
      (hheight s hsT).2).1 h.ε_pos
  -- the ends of the arc
  clear_value up
  have hsurj : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ T, ht s = t := fun t htm => by
    obtain ⟨s, e⟩ := hφ.2 ⟨t, htm⟩
    exact ⟨s, s.2, congrArg Subtype.val e⟩
  have hends : ht lo = level (!up) ∧ ht hi = level up := by
    have h0 := hheight lo hlo
    have h1 := hheight hi hhi
    obtain ⟨u, hu, hu'⟩ := hsurj (level (!up)) (level_mem_Icc _)
    obtain ⟨v, hv, hv'⟩ := hsurj (level up) (level_mem_Icc _)
    have h2 := hmono.monotoneOn hlo hu (hIcc ▸ hu : u ∈ Icc lo hi).1
    have h3 := hmono.monotoneOn hv hhi (hIcc ▸ hv : v ∈ Icc lo hi).2
    rw [hu'] at h2
    rw [hv'] at h3
    cases hu0 : up <;> simp [hu0, outward, level] at h2 h3 ⊢ <;>
      constructor <;> linarith [h0.1.1, h0.1.2, h1.1.1, h1.1.2]
  have hlt : lo < hi := by
    refine lt_of_le_of_ne hle fun e => ?_
    have := hends.1.symm.trans (e ▸ hends.2)
    cases up <;> simp [level] at this
  refine ⟨lo, hi, lt_of_le_of_ne hlo.1.1 (hne lo hlo).1.symm, hlt,
    lt_of_le_of_ne hhi.1.2 (hne hi hhi).2, by rw [(hheight lo hlo).2, hends.1],
    by rw [(hheight hi hhi).2, hends.2], ?_, ?_, fun r' s hs hsL => ?_⟩
  · refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨s, hs, rfl⟩ := hp
      exact (hIcc ▸ hs : s ∈ T).2
    · obtain ⟨t, htm, rfl⟩ := hp
      obtain ⟨s, hs, e⟩ := hsurj t htm
      exact ⟨s, hIcc ▸ hs, by rw [(hheight s hs).2, e]⟩
  · refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨s, hs, rfl⟩ := hp
      have hsT : s ∈ T := hIcc ▸ Ioo_subset_Icc_self hs
      have h1 := hmono hlo hsT hs.1
      have h2 := hmono hsT hhi hs.2
      simp only [hends.1, hends.2] at h1 h2
      refine ⟨ht s, ?_, (hheight s hsT).2.symm⟩
      cases hu0 : up <;> simp [hu0, outward, level] at h1 h2 <;> constructor <;> linarith
    · obtain ⟨t, htm, rfl⟩ := hp
      obtain ⟨s, hs, e⟩ := hsurj t (Ioo_subset_Icc_self htm)
      have hs' : s ∈ Icc lo hi := hIcc ▸ hs
      refine ⟨s, ⟨lt_of_le_of_ne hs'.1 ?_, lt_of_le_of_ne hs'.2 ?_⟩, by rw [(hheight s hs).2, e]⟩
      · intro e'
        rw [← e', hends.1] at e
        cases up <;> simp [level] at e <;> linarith [htm.1, htm.2]
      · intro e'
        rw [e', hends.2] at e
        cases up <;> simp [level] at e <;> linarith [htm.1, htm.2]
  · obtain rfl := hone r' s hs hsL
    exact ⟨rfl, hIcc ▸ (⟨hs, hsL⟩ : s ∈ T)⟩

end HasRow

end Diagram

end RibbonGraphB

end
