/-
The edges of a free group that separate two elements, along the segment of their orbit points.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.FreeColouring
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Separating edges along segments

A free group acts on a hyperbolic geodesic space with finitely many orbit points in each ball, and
segments between orbit points stay near the orbit.  The edges of the tree that separate two
elements then lie near the segment of their orbit points, and conversely every point of the
segment is near such an edge.

## Main results

* `LowDimensionalTopology.exists_near_of_cone_ne`
* `LowDimensionalTopology.exists_cone_ne_near`
-/

open FreeGroup

namespace LowDimensionalTopology

variable {α : Type*} [DecidableEq α]

/-- The edges that separate an element from a translate of it start in a finite set. -/
theorem exists_finite_of_cone_ne (w : FreeGroup α) :
    ∃ P : Set (FreeGroup α), P.Finite ∧
      ∀ g e, cone e g ≠ cone e (g * w) → ∃ v ∈ P, e.1 = g * v := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨∅, Set.finite_empty, fun g e h => absurd (by rw [mul_one]) h⟩
  | of a =>
    refine ⟨{1}, Set.finite_singleton _, fun g e h => ⟨1, rfl, ?_⟩⟩
    by_contra hne
    exact h (cone_mul_of fun he => hne (by rw [he, mul_one])).symm
  | inv_of a _ =>
    refine ⟨{(of a)⁻¹}, Set.finite_singleton _, fun g e h => ⟨_, rfl, ?_⟩⟩
    by_contra hne
    refine h ?_
    conv_lhs => rw [← inv_mul_cancel_right g (of a)]
    exact cone_mul_of fun he => hne (by rw [he])
  | mul x z hx hz =>
    obtain ⟨P, hP, hx⟩ := hx
    obtain ⟨Q, hQ, hz⟩ := hz
    refine ⟨P ∪ (x * ·) '' Q, hP.union (hQ.image _), fun g e h => ?_⟩
    by_cases h1 : cone e g = cone e (g * x)
    · rw [h1, ← mul_assoc] at h
      obtain ⟨v, hv, he⟩ := hz (g * x) e h
      exact ⟨x * v, Or.inr ⟨v, hv, rfl⟩, by rw [he, mul_assoc]⟩
    · obtain ⟨v, hv, he⟩ := hx g e h1
      exact ⟨v, Or.inl hv, he⟩

/-- The first edge of a reduced word separates its ends. -/
theorem exists_first_edge {g w : FreeGroup α} {a : α} {b : Bool} {L : List (α × Bool)}
    (hw : w.toWord = (a, b) :: L) :
    ∃ e : FreeGroup α × α, cone e g ≠ cone e (g * w) ∧
      (e.1 = g ∧ e.1 * of e.2 = g * mk [(a, b)] ∨ e.1 = g * mk [(a, b)] ∧ e.1 * of e.2 = g) := by
  cases b with
  | true =>
    refine ⟨(g, a), ?_, Or.inl ⟨rfl, rfl⟩⟩
    simp [cone, hw]
  | false =>
    refine ⟨(g * mk [(a, false)], a), ?_, Or.inr ⟨rfl, ?_⟩⟩
    · have hred : IsReduced ((a, false) :: L) := hw ▸ isReduced_toWord
      have hL : (FreeGroup.mk [(a, false)])⁻¹ * w = mk L := by
        rw [← mk_toWord (x := w), hw, inv_mul_eq_iff_eq_mul, mul_mk, List.singleton_append]
      have hrL : (FreeGroup.mk L).toWord = L := by
        rw [toWord_mk]
        exact (IsReduced.infix hred (List.suffix_cons _ _).isInfix).reduce_eq
      have h1 : (g * FreeGroup.mk [(a, false)])⁻¹ * g = of a := by
        simp [FreeGroup.of, mul_inv_rev, inv_mk, FreeGroup.invRev]
      have h2 : (g * FreeGroup.mk [(a, false)])⁻¹ * (g * w) = mk L := by
        rw [← hL, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      simp only [cone, h1, h2, hrL, toWord_of, List.head?_cons, if_true]
      rw [if_neg]
      · exact one_ne_zero
      · intro hc
        obtain ⟨L', rfl⟩ : ∃ L', L = (a, true) :: L' := by
          cases L with
          | nil => simp at hc
          | cons c L' =>
            simp only [List.head?_cons, Option.some.injEq] at hc
            exact ⟨L', by rw [hc]⟩
        have := (isReduced_cons_cons.1 hred).1 rfl
        simp at this
    · show g * FreeGroup.mk [(a, false)] * of a = g
      rw [show FreeGroup.mk [(a, false)] = (of a)⁻¹ by rw [FreeGroup.of, inv_mk]; rfl,
        inv_mul_cancel_right]

/-- A colouring that differs at two elements changes across an edge that separates them. -/
theorem exists_cone_ne_and_ne {β : Type*} (f : FreeGroup α → β) {g h : FreeGroup α}
    (hf : f g ≠ f h) : ∃ e, cone e g ≠ cone e h ∧ f (e.1 * of e.2) ≠ f e.1 := by
  suffices ∀ L : List (α × Bool), ∀ g w : FreeGroup α, w.toWord = L → f g ≠ f (g * w) →
      ∃ e, cone e g ≠ cone e (g * w) ∧ f (e.1 * of e.2) ≠ f e.1 by
    simpa using this _ g (g⁻¹ * h) rfl (by simpa using hf)
  intro L
  induction L with
  | nil =>
    intro g w hw hne
    rw [toWord_eq_nil_iff.1 hw, mul_one] at hne
    exact absurd rfl hne
  | cons c L ih =>
    obtain ⟨a, b⟩ := c
    intro g w hw hne
    obtain ⟨e, he, hend⟩ := exists_first_edge (g := g) hw
    by_cases hfirst : f (e.1 * of e.2) ≠ f e.1
    · exact ⟨e, he, hfirst⟩
    rw [not_not] at hfirst
    have hstep : f (g * mk [(a, b)]) = f g := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2, hfirst, h1]
      · rw [← h1, ← hfirst, h2]
    have hw' : ((mk [(a, b)])⁻¹ * w).toWord = L := by
      have hred : IsReduced ((a, b) :: L) := hw ▸ isReduced_toWord
      rw [show w = mk [(a, b)] * mk L by rw [mul_mk, List.singleton_append, ← hw, mk_toWord],
        inv_mul_cancel_left, toWord_mk]
      exact (IsReduced.infix hred (List.suffix_cons _ _).isInfix).reduce_eq
    have hmul : g * mk [(a, b)] * ((mk [(a, b)])⁻¹ * w) = g * w := by
        rw [mul_assoc, mul_inv_cancel_left]
    obtain ⟨e', he', hne'⟩ := ih (g * mk [(a, b)]) _ hw' (by rwa [hmul, hstep])
    rw [hmul] at he'
    refine ⟨e', fun heq => ?_, hne'⟩
    have hee : e' ≠ e := fun h0 => hne' (h0 ▸ hfirst)
    refine he' (Eq.trans ?_ heq)
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2, cone_mul_of fun h0 => hee h0, h1]
    · rw [← h1, ← h2, cone_mul_of fun h0 => hee h0]

variable [Finite α] {X : Type*} [MetricSpace X] {φ : FreeGroup α →* X ≃ᵢ X} {o : X}

omit [DecidableEq α] [Finite α] in
/-- Orbit points are moved like the elements. -/
theorem dist_orbit (g h : FreeGroup α) : dist (φ g o) (φ h o) = dist o (φ (g⁻¹ * h) o) := by
  conv_lhs => rw [← mul_inv_cancel_left g h, map_mul φ]
  exact (φ g).isometry.dist_eq _ _

omit [Finite α] in
/-- **Separating edges are near the segment.** -/
theorem exists_near_of_cone_ne (hfin : ∀ C, {g | dist o (φ g o) ≤ C}.Finite)
    (hgeo : ∀ a b : X, ∃ γ : ℝ → X, Isometry γ ∧ γ 0 = a ∧ γ (dist a b) = b) {R : ℝ}
    (hR : ∀ g h x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) →
      ∃ u, dist x (φ u o) ≤ R) :
    ∃ D, ∀ e g h, cone e g ≠ cone e h →
      ∃ x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) ∧ dist x (φ e.1 o) ≤ D := by
  classical
  choose P hP hPe using exists_finite_of_cone_ne (α := α)
  set W := {g | dist o (φ g o) ≤ 2 * R + 1}
  obtain ⟨C, hC⟩ := (((hfin (2 * R + 1)).biUnion fun w _ => hP w).image
    fun v => dist o (φ v o)).bddAbove
  refine ⟨R + C, fun e g h hgh => ?_⟩
  obtain ⟨γ, hγ, h0, h1⟩ := hgeo (φ g o) (φ h o)
  set l := dist (φ g o) (φ h o) with hl
  set n := ⌈l⌉₊ + 1
  have hn : (0 : ℝ) < n := by positivity
  have hln : l / n ≤ 1 := by
    rw [div_le_one hn]
    push_cast [n]
    linarith [Nat.le_ceil l]
  have hl0 : 0 ≤ l := dist_nonneg
  let p : ℕ → X := fun i => γ (i * (l / n))
  have hp : ∀ i ≤ n, dist (φ g o) (p i) + dist (p i) (φ h o) = l := by
    intro i hi
    have hle : (i : ℝ) * (l / n) ≤ l := by
      calc (i : ℝ) * (l / n) ≤ n * (l / n) := by gcongr
        _ = l := by field_simp
    rw [← h0, ← h1, hγ.dist_eq, hγ.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (by simp only [zero_sub, Left.neg_nonpos_iff]; positivity),
      abs_of_nonpos (by linarith)]
    ring
  have hR0 : 0 ≤ R := by
    obtain ⟨u, hu⟩ := hR g g (φ g o) (by simp)
    exact dist_nonneg.trans hu
  let u : ℕ → FreeGroup α := fun i =>
    if i = 0 then g else if i = n then h else
      if hi : i ≤ n then Classical.choose (hR g h (p i) (hp i hi)) else g
  have hu : ∀ i ≤ n, dist (p i) (φ (u i) o) ≤ R := by
    intro i hi
    simp only [u]
    split_ifs with h2 h3
    · subst h2
      simpa [p, h0] using hR0
    · subst h3
      have : (n : ℝ) * (l / n) = l := by field_simp
      simpa [p, this, h1] using hR0
    · exact Classical.choose_spec (hR g h (p i) (hp i hi))
  obtain ⟨i, hi, hchange⟩ : ∃ i < n, cone e (u i) ≠ cone e (u (i + 1)) := by
    by_contra hcon
    push Not at hcon
    have : ∀ i ≤ n, cone e (u i) = cone e (u 0) := fun i hi => by
      induction i with
      | zero => rfl
      | succ i ih => rw [← hcon i hi, ih (Nat.le_of_succ_le hi)]
    refine hgh ?_
    have hun := this n le_rfl
    simp only [u, if_true] at hun
    exact hun.symm
  refine ⟨p i, hp i hi.le, ?_⟩
  set w := (u i)⁻¹ * u (i + 1) with hw
  have hstep : dist (p i) (p (i + 1)) ≤ 1 := by
    rw [hγ.dist_eq, Real.dist_eq, show (i : ℝ) * (l / n) - ((i + 1 : ℕ) : ℝ) * (l / n) =
      -(l / n) by push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
    exact hln
  have hwW : w ∈ W := by
    show dist o (φ w o) ≤ _
    rw [hw, ← dist_orbit]
    have t1 := dist_triangle (φ (u i) o) (p i) (φ (u (i + 1)) o)
    have t2 := dist_triangle (p i) (p (i + 1)) (φ (u (i + 1)) o)
    linarith [hu i hi.le, hu (i + 1) hi, dist_comm (p i) (φ (u i) o)]
  rw [← mul_inv_cancel_left (u i) (u (i + 1))] at hchange
  obtain ⟨v, hv, he⟩ := hPe w (u i) e hchange
  have hvC : dist o (φ v o) ≤ C := hC ⟨v, Set.mem_biUnion hwW hv, rfl⟩
  calc dist (p i) (φ e.1 o) ≤ dist (p i) (φ (u i) o) + dist (φ (u i) o) (φ e.1 o) :=
        dist_triangle _ _ _
    _ ≤ R + C := by
        gcongr
        · exact hu i hi.le
        · rw [he, dist_orbit, inv_mul_cancel_left]
          exact hvC

/-- **Every point of a segment is near a separating edge.** -/
theorem exists_cone_ne_near {δ : ℝ}
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    (hfin : ∀ C, {g | dist o (φ g o) ≤ C}.Finite)
    (hgeo : ∀ a b : X, ∃ γ : ℝ → X, Isometry γ ∧ γ 0 = a ∧ γ (dist a b) = b) {R : ℝ}
    (hR : ∀ g h x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) →
      ∃ u, dist x (φ u o) ≤ R) :
    ∃ D, ∀ g h x, dist (φ g o) x + dist x (φ h o) = dist (φ g o) (φ h o) → x ≠ φ h o →
      ∃ e, cone e g ≠ cone e h ∧ dist x (φ e.1 o) ≤ D := by
  classical
  obtain ⟨D, hD⟩ := exists_near_of_cone_ne hfin hgeo hR
  obtain ⟨M, hM⟩ := (Set.finite_range fun a : α => dist o (φ (of a) o)).bddAbove
  refine ⟨M + 2 * D + δ, fun g h x hx hne => ?_⟩
  set T := dist (φ g o) x
  have hlt : T < dist (φ g o) (φ h o) := by
    rw [← hx]
    linarith [dist_pos.2 hne]
  let f : FreeGroup α → Prop := fun v => dist (φ g o) (φ v o) ≤ T
  have hfgh : f g ≠ f h := fun he => by
    have : f h := he ▸ (show f g by simp [f, T, dist_nonneg])
    exact absurd this (not_le.2 hlt)
  obtain ⟨e, he, hchange⟩ := exists_cone_ne_and_ne f hfgh
  obtain ⟨y, hy, hye⟩ := hD e g h he
  refine ⟨e, he, ?_⟩
  have hMe : dist (φ (e.1 * of e.2) o) (φ e.1 o) ≤ M := by
    rw [dist_comm, dist_orbit, inv_mul_cancel_left]
    exact hM ⟨e.2, rfl⟩
  have hT : |dist (φ g o) (φ e.1 o) - T| ≤ M := by
    have h1 := abs_dist_sub_le (φ (e.1 * of e.2) o) (φ e.1 o) (φ g o)
    rw [abs_le] at h1 ⊢
    rw [dist_comm _ (φ g o), dist_comm (φ e.1 o) (φ g o)] at h1
    simp only [f, ne_eq, eq_iff_iff] at hchange
    by_cases hle : dist (φ g o) (φ e.1 o) ≤ T
    · have := not_le.1 fun h2 => hchange ⟨fun _ => hle, fun _ => h2⟩
      constructor <;> linarith
    · have := not_not.1 fun h2 : ¬ dist (φ g o) (φ (e.1 * of e.2) o) ≤ T =>
        hchange ⟨fun h3 => absurd h3 h2, fun h3 => absurd h3 hle⟩
      rw [not_le] at hle
      constructor <;> linarith
  have hs : |dist (φ g o) y - T| ≤ M + D := by
    have h1 := abs_dist_sub_le y (φ e.1 o) (φ g o)
    rw [dist_comm y (φ g o), dist_comm (φ e.1 o) (φ g o)] at h1
    rw [abs_le] at h1 hT ⊢
    constructor <;> linarith
  rw [abs_le] at hs
  have h4 := hδ (φ g o) x (φ h o) y
  have hxy : dist x y ≤ M + D + δ := by
    rcases max_choice (dist (φ g o) x + dist (φ h o) y) (dist (φ g o) y + dist x (φ h o))
      with hm | hm <;> rw [hm] at h4 <;>
      linarith [dist_comm y (φ h o)]
  calc dist x (φ e.1 o) ≤ dist x y + dist y (φ e.1 o) := dist_triangle _ _ _
    _ ≤ M + 2 * D + δ := by linarith

end LowDimensionalTopology
