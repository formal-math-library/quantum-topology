/-
The plane diagram of a tangle, its arcs being closed outside the box.
-/
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Diagram.Layout.Held.Closing
import Canon.Lemmas.Diagram.Layout.Held.Region
import Canon.Lemmas.Tangle.SameCode.Margin
import Canon.Lemmas.Tangle.SameCode.Marks

/-!
# Drawing a tangle with closed arcs

The projection of a tangle with a margin lies in a rectangle, except for the end pieces of its arcs,
which run straight to the bottom and the top of the box.  There the arcs are closed to circles,
outside the rectangle.  Tangles with the same end points are closed by the same curves.

## Main definitions and results

* `TangleB.picture`, `TangleB.picHeight`: the projection of a tangle and its height.
* `TangleB.IsClosing`, `TangleB.exists_isClosing`: curves that close the arcs outside the rectangle.
* `TangleB.IsDrawn`, `TangleB.exists_isDrawn`: the closed projection with its height.
-/

open Set Filter Topology Diagram Diagram.Layout
open scoped ContDiff

noncomputable section

namespace TangleB

variable {k l : ℕ} {S R : TangleB k l} {δ : ℝ}

/-- The projection of a component of the tangle to the plane. -/
def picture (S : TangleB k l) (x : Fin k ⊕ Fin l) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(S.curve x t).1, (S.curve x t).2.2]

/-- The height of a component over the plane, the front of the box being up. -/
def picHeight (S : TangleB k l) (x : Fin k ⊕ Fin l) (t : ℝ) : ℝ := -(S.curve x t).2.1

/-- The components of a tangle are smooth. -/
theorem contDiff_curve (S : TangleB k l) : ∀ x, ContDiff ℝ ∞ (S.curve x)
  | Sum.inl i => S.arc_contDiff i
  | Sum.inr j => S.circle_contDiff j

/-- The projection is smooth. -/
theorem contDiff_picture (S : TangleB k l) (x : Fin k ⊕ Fin l) : ContDiff ℝ ∞ (S.picture x) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (S.contDiff_curve x).fst
  · exact (S.contDiff_curve x).snd.snd

/-- The height is smooth. -/
theorem contDiff_picHeight (S : TangleB k l) (x : Fin k ⊕ Fin l) : ContDiff ℝ ∞ (S.picHeight x) :=
  (S.contDiff_curve x).snd.fst.neg

/-- The parameters on a component that are at distance more than `r` from the ends. -/
def body (r : ℝ) (x : Fin k ⊕ Fin l) : Set ℝ := Sum.elim (fun _ => Ioo r (1 - r)) (fun _ => univ) x

/-- These parameters form an open set. -/
theorem isOpen_body (r : ℝ) : ∀ x : Fin k ⊕ Fin l, IsOpen (body r x)
  | Sum.inl _ => isOpen_Ioo
  | Sum.inr _ => isOpen_univ

/-- They are parameters of points of the tangle. -/
theorem body_subset_familyDomain {r : ℝ} (hr : 0 ≤ r) : ∀ x : Fin k ⊕ Fin l,
    body r x ⊆ familyDomain x
  | Sum.inl _ => fun _ ht => ⟨hr.trans ht.1.le, by linarith [ht.2]⟩
  | Sum.inr _ => fun _ _ => mem_univ _

/-- A larger distance leaves fewer parameters. -/
theorem body_mono {r r' : ℝ} (h : r ≤ r') : ∀ x : Fin k ⊕ Fin l, body r' x ⊆ body r x
  | Sum.inl _ => fun _ ht => ⟨h.trans_lt ht.1, by linarith [ht.2]⟩
  | Sum.inr _ => fun _ _ => mem_univ _

/-- The part of the plane outside the rectangle at distance `r` from the sides of the box. -/
abbrev boxOutside (S : TangleB k l) (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  outside r (S.width - r) r (S.height - r)

namespace HasMargin

/-- The points of an end piece lie outside the rectangle. -/
theorem picture_mem (hS : S.HasMargin δ) (e : Fin k × Bool) {τ r : ℝ} (hτ : |τ| ≤ 2 * δ)
    (hr : τ ≤ r) : S.picture (Sum.inl e.1) (if e.2 then 1 - τ else τ) ∈ S.boxOutside r := by
  refine Or.inr ?_
  show (S.arc e.1 (if e.2 then 1 - τ else τ)).2.2 ∉ _
  rw [hS.ends e τ hτ]
  simp only
  split_ifs
  · exact fun h => absurd h.1 (not_lt.2 hr)
  · exact fun h => by linarith [h.2]

/-- The other points lie inside the rectangle. -/
theorem picture_notMem (hS : S.HasMargin δ) {r : ℝ} (hr : r ≤ δ) {x : Fin k ⊕ Fin l} {t : ℝ}
    (hr0 : 0 < r) (ht : t ∈ body r x) : S.picture x t ∉ S.boxOutside r := by
  have h1 := (hS.side x t (body_subset_familyDomain hr0.le x ht)).1
  have h2 : (S.curve x t).2.2 ∈ Ioo r (S.height - r) := by
    rcases x with i | j
    · have hH := hS.arc_level i (1 / 2) ⟨by linarith [hS.lt], by linarith [hS.lt]⟩
      have hend : ∀ e : Fin k × Bool, ∀ τ, r < τ → τ ≤ δ →
          (S.arc e.1 (if e.2 then 1 - τ else τ)).2.2 ∈ Ioo r (S.height - r) := by
        intro e τ h1 h2
        rw [hS.ends e τ (by rw [abs_of_pos (hr0.trans h1)]; linarith [hS.pos])]
        simp only
        split_ifs
        · exact ⟨h1, by linarith [hH.1, hH.2]⟩
        · exact ⟨by linarith [hH.1, hH.2], by linarith⟩
      show (S.arc i t).2.2 ∈ _
      by_cases c1 : t ≤ δ
      · exact hend (i, false) t ht.1 c1
      by_cases c2 : 1 - t ≤ δ
      · have := hend (i, true) (1 - t) (by linarith [ht.2]) c2
        simpa using this
      · have := hS.arc_level i t ⟨by linarith, by linarith⟩
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := hS.circle_level j t
      show (S.circle j t).2.2 ∈ _
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  rintro (h | h)
  · exact h (show (S.curve x t).1 ∈ _ from ⟨by linarith [h1.1], by linarith [h1.2]⟩)
  · exact h h2

/-- Tangles with margins and the same end points agree near the ends of the arcs. -/
theorem arc_eq (hS : S.HasMargin δ) (hR : R.HasMargin δ) (hE : R.endPoint = S.endPoint)
    (hH : R.height = S.height) {i : Fin k} {t : ℝ} (ht : |t| ≤ 2 * δ ∨ |1 - t| ≤ 2 * δ) :
    R.arc i t = S.arc i t := by
  have key : ∀ (e : Fin k × Bool) τ, |τ| ≤ 2 * δ → R.arc e.1 (if e.2 then 1 - τ else τ) =
      S.arc e.1 (if e.2 then 1 - τ else τ) := fun e τ hτ => by
    rw [hS.ends e τ hτ, hR.ends e τ hτ, hE, hH]
  rcases ht with ht | ht
  · exact key (i, false) t ht
  · have := key (i, true) (1 - t) ht
    simpa using this

/-- Near the ends of the arcs the height vanishes. -/
theorem picHeight_eq (hS : S.HasMargin δ) {i : Fin k} {t : ℝ} (ht : |t| ≤ 2 * δ ∨ |1 - t| ≤ 2 * δ) :
    S.picHeight (Sum.inl i) t = 0 := by
  have key : ∀ (e : Fin k × Bool) τ, |τ| ≤ 2 * δ →
      (S.arc e.1 (if e.2 then 1 - τ else τ)).2.1 = 0 := fun e τ hτ => by
    rw [hS.ends e τ hτ]
  refine neg_eq_zero.2 ?_
  show (S.arc i t).2.1 = 0
  rcases ht with ht | ht
  · exact key (i, false) t ht
  · have := key (i, true) (1 - t) ht
    simpa using this

end HasMargin

/-- The curves `c` close the arcs of the tangle outside the box: each follows its arc up to the last
piece of length `δ / 2`, runs outside a rectangle, and comes back to the first piece of the arc. -/
structure IsClosing (S : TangleB k l) (δ : ℝ) (c : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) :
    Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  /-- Before, the curve is the arc. -/
  before : ∀ i t, t ≤ 1 - δ / 2 → c i t = S.picture (Sum.inl i) t
  /-- Afterwards, it is the arc again. -/
  after : ∀ i t, 1 + δ / 2 ≤ t → c i t = S.picture (Sum.inl i) (t - 1)
  /-- In between it is outside. -/
  mem : ∀ i, ∀ t ∈ Icc (1 - δ / 2) (1 + δ / 2), c i t ∈ S.boxOutside (δ / 2)

/-- The arcs of a tangle with a margin can be closed outside the box. -/
theorem HasMargin.exists_isClosing (hS : S.HasMargin δ) : ∃ c, S.IsClosing δ c := by
  have h0 := hS.pos
  have hlast : ∀ i, ∀ t ∈ Icc (1 - δ / 2) (1 + δ / 2),
      S.picture (Sum.inl i) t ∈ S.boxOutside (δ / 2) := by
    intro i t ht
    have := hS.picture_mem (i, true) (τ := 1 - t) (r := δ / 2)
      (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]) (by linarith [ht.1])
    simpa using this
  have hfirst : ∀ i, ∀ t ∈ Icc (1 - δ / 2) (1 + δ / 2),
      S.picture (Sum.inl i) (t - 1) ∈ S.boxOutside (δ / 2) := fun i t ht =>
    hS.picture_mem (i, false) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by linarith [ht.2])
  have := fun i => exists_splice (S.contDiff_picture (Sum.inl i))
    ((S.contDiff_picture (Sum.inl i)).comp (contDiff_id.sub contDiff_const))
    (show 1 - δ / 2 < 1 + δ / 2 by linarith) (hlast i) (hfirst i)
    (smoothlyJoinedIn_outside (hlast i (1 + δ / 2) ⟨by linarith, le_rfl⟩)
      (hfirst i (1 - δ / 2) ⟨le_rfl, by linarith⟩))
  choose c h1 h2 h3 h4 using this
  exact ⟨c, h1, h2, h3, h4⟩

/-- The projection `p` with the height `z` is that of the tangle `R`, with the arcs closed by the
curves `c`. -/
structure IsDrawn (R : TangleB k l) (δ : ℝ) (c : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (p : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin (k + l) → ℝ → ℝ) : Prop where
  /-- The projection is smooth. -/
  contDiff_proj : ∀ n, ContDiff ℝ ∞ (p n)
  /-- The height is smooth. -/
  contDiff_height : ∀ n, ContDiff ℝ ∞ (z n)
  /-- The projection is periodic. -/
  periodic_proj : ∀ n, Function.Periodic (p n) (2 * Real.pi)
  /-- The height is periodic. -/
  periodic_height : ∀ n, Function.Periodic (z n) (2 * Real.pi)
  /-- The projection and the height are those of the tangle. -/
  eq_body : ∀ x, ∀ t ∈ body (δ / 2) x, p (circleOf x) (2 * Real.pi * t) = R.picture x t ∧
    z (circleOf x) (2 * Real.pi * t) = R.picHeight x t
  /-- The arcs are closed by the curves, at the height zero. -/
  eq_closing : ∀ i, ∀ t ∈ Ioo (1 - 2 * δ) (1 + 2 * δ),
    p (circleOf (Sum.inl i)) (2 * Real.pi * t) = c i t ∧
      z (circleOf (Sum.inl i)) (2 * Real.pi * t) = 0

/-- **Drawing a tangle with closed arcs.**  A tangle with a margin and the end points of `S` is
drawn with the curves that close the arcs of `S`. -/
theorem HasMargin.exists_isDrawn (hS : S.HasMargin δ) (hR : R.HasMargin δ)
    (hE : R.endPoint = S.endPoint) (hH : R.height = S.height)
    {c : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} (hc : S.IsClosing δ c) :
    ∃ p z, R.IsDrawn δ c p z := by
  have h0 := hS.pos
  have hlt := hS.lt
  have hpic : ∀ {i : Fin k} {t : ℝ}, |t| ≤ 2 * δ ∨ |1 - t| ≤ 2 * δ →
      R.picture (Sum.inl i) t = S.picture (Sum.inl i) t := fun {i t} ht => by
    show !₂[(R.arc i t).1, (R.arc i t).2.2] = !₂[(S.arc i t).1, (S.arc i t).2.2]
    rw [hS.arc_eq hR hE hH ht]
  have harc : ∀ i, ∃ p : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ p ∧
      Function.Periodic p (2 * Real.pi) ∧
      (∀ t ∈ Ioo (δ / 2) (1 - δ / 2), p (2 * Real.pi * t) = R.picture (Sum.inl i) t) ∧
        ∀ t ∈ Ioo (1 - 2 * δ) (1 + 2 * δ), p (2 * Real.pi * t) = c i t := fun i =>
    exists_closed_curve (R.contDiff_picture _) (hc.contDiff i) h0 hlt
      (fun t ht => by
        rw [hc.before i t ht.2.le]
        exact hpic (Or.inr (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)))
      fun t ht => by
        rw [hc.after i _ (by linarith [ht.1]), add_sub_cancel_right]
        exact (hpic (Or.inl (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩))).symm
  have harc' : ∀ i, ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ Function.Periodic p (2 * Real.pi) ∧
      (∀ t ∈ Ioo (δ / 2) (1 - δ / 2), p (2 * Real.pi * t) = R.picHeight (Sum.inl i) t) ∧
        ∀ t ∈ Ioo (1 - 2 * δ) (1 + 2 * δ), p (2 * Real.pi * t) = 0 := fun i =>
    exists_closed_curve (g := fun _ => 0) (R.contDiff_picHeight _) contDiff_const h0 hlt
      (fun t ht => hR.picHeight_eq (Or.inr (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)))
      fun t ht => (hR.picHeight_eq (Or.inl (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩))).symm
  choose p hp1 hp2 hp3 hp4 using harc
  choose z hz1 hz2 hz3 hz4 using harc'
  have hpi := Real.two_pi_pos.ne'
  -- the closed components
  have hper : ∀ {E : Type} (f : ℝ × ℝ × ℝ → E) (j : Fin l),
      Function.Periodic (fun u => f (R.circle j (u / (2 * Real.pi)))) (2 * Real.pi) := by
    intro E f j u
    simp only
    rw [add_div, div_self hpi, R.circle_periodic j]
  let P : Fin k ⊕ Fin l → ℝ → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim p fun j u => R.picture (Sum.inr j) (u / (2 * Real.pi))
  let Z : Fin k ⊕ Fin l → ℝ → ℝ := Sum.elim z fun j u => R.picHeight (Sum.inr j) (u / (2 * Real.pi))
  have hP1 : ∀ x, ContDiff ℝ ∞ (P x) := by
    rintro (i | j)
    · exact hp1 i
    · exact (R.contDiff_picture _).comp (contDiff_id.div_const _)
  have hZ1 : ∀ x, ContDiff ℝ ∞ (Z x) := by
    rintro (i | j)
    · exact hz1 i
    · exact (R.contDiff_picHeight _).comp (contDiff_id.div_const _)
  have hP2 : ∀ x, Function.Periodic (P x) (2 * Real.pi) := by
    rintro (i | j)
    · exact hp2 i
    · exact hper (fun q => !₂[q.1, q.2.2]) j
  have hZ2 : ∀ x, Function.Periodic (Z x) (2 * Real.pi) := by
    rintro (i | j)
    · exact hz2 i
    · exact hper (fun q => -q.2.1) j
  have hcirc : ∀ x : Fin k ⊕ Fin l, finSumFinEquiv.symm (circleOf x) = x := fun x =>
    finSumFinEquiv.symm_apply_apply x
  refine ⟨fun n => P (finSumFinEquiv.symm n), fun n => Z (finSumFinEquiv.symm n), fun n => hP1 _,
    fun n => hZ1 _, fun n => hP2 _, fun n => hZ2 _, fun x t ht => ?_, fun i t ht => ?_⟩
  · simp only [hcirc]
    rcases x with i | j
    · exact ⟨hp3 i t ht, hz3 i t ht⟩
    · simp only [P, Z, Sum.elim_inr, mul_div_cancel_left₀ t hpi, and_self]
  · simp only [hcirc]
    exact ⟨hp4 i t ht, hz4 i t ht⟩

end TangleB
