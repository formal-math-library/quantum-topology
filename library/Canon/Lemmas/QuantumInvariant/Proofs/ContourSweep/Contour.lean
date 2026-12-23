/-
Closed curves in the plane that are monotone between the events of their height are swept.
-/
import Canon.Bridge.Proofs.Hennings.SweepRuns
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contours

Closed curves in the plane are cut at finitely many events into edges along which the height is
strictly monotone.  If the edges meet only at events, and every event is a passage of a crossing or
an extremum, the events are swept from the bottom.  The curves need not be smooth: closed polygons
are an example.

## Main definitions

* `Canon.BeadCalculus.Sweep.Contour`: closed curves with their events and edges.
* `Canon.BeadCalculus.Sweep.Contour.Left`: one edge lies to the left of another.

## Main results

* `Canon.BeadCalculus.Sweep.Contour.exists_steps`: the sweep of all events.
-/

noncomputable section

open Set

namespace Canon.BeadCalculus.Sweep

variable {n : ℕ}

/-- Closed curves in the plane, each with the period `1`, cut into edges at events: the edge with
the number of an event runs from it to the next one, and the height, the second coordinate, is
strictly monotone along it.  No inner point of an edge lies on another edge. -/
structure Contour (N : Fin n → ℕ) where
  /-- The curves. -/
  curve : Fin n → ℝ → ℝ × ℝ
  continuous_curve : ∀ i, Continuous (curve i)
  curve_add_int : ∀ i t (z : ℤ), curve i (t + z) = curve i t
  /-- The parameter of an event. -/
  time : Ev N → ℝ
  /-- The parameter of the following event. -/
  next : Ev N → ℝ
  lt_next : ∀ e, time e < next e
  next_eq : ∀ e, ∃ z : ℤ, next e = time (succEv e) + z
  /-- The edge points upwards. -/
  up : Ev N → Bool
  monotone : ∀ e, if up e then StrictMonoOn (fun t => (curve e.1 t).2) (Icc (time e) (next e))
    else StrictAntiOn (fun t => (curve e.1 t).2) (Icc (time e) (next e))
  simple : ∀ a b, a ≠ b → ∀ s ∈ Ioo (time a) (next a), ∀ u ∈ Icc (time b) (next b),
    curve a.1 s ≠ curve b.1 u

namespace Contour

variable {N : Fin n → ℕ} (E : Contour N)

/-- The point of an event. -/
def point (e : Ev N) : ℝ × ℝ := E.curve e.1 (E.time e)

/-- An edge is to the left of another: at some height of both, it is. -/
def Left (a b : Ev N) : Prop :=
  ∃ s ∈ Icc (E.time a) (E.next a), ∃ u ∈ Icc (E.time b) (E.next b),
    (E.curve a.1 s).2 = (E.curve b.1 u).2 ∧ (E.curve a.1 s).1 < (E.curve b.1 u).1

/-- The points of an edge. -/
def edge (e : Ev N) : Set (ℝ × ℝ) := E.curve e.1 '' Icc (E.time e) (E.next e)

variable {E} {a b e e' : Ev N} {p q : ℝ × ℝ}

theorem left_iff : E.Left a b ↔ ∃ p ∈ E.edge a, ∃ q ∈ E.edge b, p.2 = q.2 ∧ p.1 < q.1 := by
  simp only [edge, exists_mem_image]
  rfl

theorem point_mem_edge : E.point e ∈ E.edge e :=
  mem_image_of_mem _ (left_mem_Icc.2 (E.lt_next e).le)

/-- The end of an edge has the point of the following event. -/
theorem curve_next : E.curve e.1 (E.next e) = E.point (succEv e) := by
  obtain ⟨z, hz⟩ := E.next_eq e
  rw [hz, E.curve_add_int]
  rfl

theorem point_succEv_mem_edge : E.point (succEv e) ∈ E.edge e :=
  curve_next (E := E) ▸ mem_image_of_mem _ (right_mem_Icc.2 (E.lt_next e).le)

/-- Two points of an edge have different heights. -/
theorem eq_of_snd_eq (hp : p ∈ E.edge e) (hq : q ∈ E.edge e) (h : p.2 = q.2) : p = q := by
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨u, hu, rfl⟩ := hq
  have h1 := E.monotone e
  split at h1
  exacts [congrArg _ (h1.injOn hs hu h), congrArg _ (h1.injOn hs hu h)]

/-- The heights of an edge lie between the ones of its ends. -/
theorem snd_mem_uIcc (hp : p ∈ E.edge e) :
    p.2 ∈ uIcc (E.point e).2 (E.point (succEv e)).2 := by
  obtain ⟨s, hs, rfl⟩ := hp
  rw [← curve_next]
  have h1 := E.monotone e
  have hl := left_mem_Icc.2 (E.lt_next e).le
  have hr := right_mem_Icc.2 (E.lt_next e).le
  split at h1
  · exact Icc_subset_uIcc ⟨h1.monotoneOn hl hs hs.1, h1.monotoneOn hs hr hs.2⟩
  · exact Icc_subset_uIcc' ⟨h1.antitoneOn hs hr hs.2, h1.antitoneOn hl hs hs.1⟩

/-- An edge has a point at every height between two of its heights. -/
theorem exists_mem_edge (hp : p ∈ E.edge e) (hq : q ∈ E.edge e) {z : ℝ} (hz : z ∈ uIcc p.2 q.2) :
    ∃ r ∈ E.edge e, r.2 = z :=
  ((isPreconnected_Icc.image _ (E.continuous_curve e.1).continuousOn).image _
    continuous_snd.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem _ hp)
      (mem_image_of_mem _ hq) hz

/-- A common point of two edges is an end of the first one. -/
theorem eq_or_eq_of_mem_edge (hab : a ≠ b) (ha : p ∈ E.edge a) (hb : p ∈ E.edge b) :
    p = E.point a ∨ p = E.point (succEv a) := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨u, hu, h⟩ := hb
  rcases eq_or_lt_of_le hs.1 with rfl | h1
  · exact .inl rfl
  rcases eq_or_lt_of_le hs.2 with rfl | h2
  · exact .inr curve_next
  · exact absurd h.symm (E.simple a b hab s ⟨h1, h2⟩ u hu)

/-- The point of an event on an edge is an end of the edge. -/
theorem point_eq_or_eq (h : E.point e' ∈ E.edge e) :
    E.point e' = E.point e ∨ E.point e' = E.point (succEv e) := by
  rcases eq_or_ne e e' with rfl | hne
  · exact .inl rfl
  · exact eq_or_eq_of_mem_edge hne h point_mem_edge

theorem Left.asymm (h : E.Left a b) : ¬ E.Left b a := by
  intro h'
  obtain ⟨p, hp, q, hq, hpq, hlt⟩ := left_iff.1 h
  obtain ⟨q', hq', p', hp', hpq', hlt'⟩ := left_iff.1 h'
  have hab : a ≠ b := by
    rintro rfl
    exact hlt.ne (congrArg Prod.fst (eq_of_snd_eq hp hq hpq))
  have hc (a b : Ev N) : IsClosed ((fun x : (ℝ × ℝ) × ℝ × ℝ => x.1.2) ''
      (E.edge a ×ˢ E.edge b ∩ {x | x.1.2 = x.2.2 ∧ x.1.1 ≤ x.2.1})) := by
    refine (((((isCompact_Icc.image (E.continuous_curve a.1)).prod
      (isCompact_Icc.image (E.continuous_curve b.1))).inter_right
        (.and (isClosed_eq ?_ ?_) (isClosed_le ?_ ?_)))).image ?_).isClosed <;> fun_prop
  obtain ⟨z, hz, ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, h1, h2⟩, rfl⟩, ⟨y', x'⟩, ⟨⟨hy', hx'⟩, h3, h4⟩, h5⟩ :=
    isPreconnected_closed_iff.1 (isPreconnected_uIcc (a := p.2) (b := p'.2)) _ _ (hc a b) (hc b a)
      (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := exists_mem_edge hp hp' hz
        obtain ⟨y, hy, hyx⟩ := exists_mem_edge hq hq' (hpq ▸ hpq' ▸ hz)
        rcases le_total x.1 y.1 with h | h
        · exact .inl ⟨(x, y), ⟨⟨hx, hy⟩, hyx.symm, h⟩, rfl⟩
        · exact .inr ⟨(y, x), ⟨⟨hy, hx⟩, hyx, h⟩, hyx⟩)
      ⟨_, left_mem_uIcc, (p, q), ⟨⟨hp, hq⟩, hpq, hlt.le⟩, rfl⟩
      ⟨_, right_mem_uIcc, (q', p'), ⟨⟨hq', hp'⟩, hpq', hlt'.le⟩, hpq'⟩
  -- the edges meet at `x`
  simp only at h1 h2 h3 h4 h5
  obtain rfl := eq_of_snd_eq hx hx' (h5.symm.trans h3)
  obtain rfl := eq_of_snd_eq hy hy' (h1.symm.trans h5.symm)
  obtain rfl : x = y := Prod.ext (h2.antisymm h4) h1
  have hxp : x.2 ≠ p.2 := fun h => hlt.ne <| by
    rw [← eq_of_snd_eq hx hp h, ← eq_of_snd_eq hy hq (h.trans hpq)]
  have hxp' : x.2 ≠ p'.2 := fun h => hlt'.ne <| by
    rw [← eq_of_snd_eq hx hp' h, ← eq_of_snd_eq hy hq' (h.trans hpq'.symm)]
  have hI := snd_mem_uIcc hp
  have hI' := snd_mem_uIcc hp'
  rw [mem_uIcc] at hz hI hI'
  rcases eq_or_eq_of_mem_edge hab hx hy with h | h <;> rw [← h] at hI hI' <;> grind

/-- A line of edges, ordered from left to right, is split by a point at a height of all of them. -/
theorem exists_split {L : List (Ev N)} (hL : L.Pairwise E.Left)
    (hp : ∀ e ∈ L, ∃ q ∈ E.edge e, q.2 = p.2) :
    ∃ A R : List (Ev N),
      (∀ M : List (Ev N), M.Pairwise E.Left → (∀ e ∈ M, p ∈ E.edge e) →
        (A ++ M ++ R).Pairwise E.Left) ∧
      ∀ M : List (Ev N), M.Pairwise E.Left → (∀ e, e ∈ M ↔ e ∈ L ∧ p ∈ E.edge e) →
        L = A ++ M ++ R := by
  classical
  have hA : ∀ e, e ∈ L.filter (fun e => ∃ q ∈ E.edge e, q.2 = p.2 ∧ q.1 < p.1) ↔
      e ∈ L ∧ ∃ q ∈ E.edge e, q.2 = p.2 ∧ q.1 < p.1 := by simp
  have hR : ∀ e, e ∈ L.filter (fun e => ∃ q ∈ E.edge e, q.2 = p.2 ∧ p.1 < q.1) ↔
      e ∈ L ∧ ∃ q ∈ E.edge e, q.2 = p.2 ∧ p.1 < q.1 := by simp
  have hM (M : List (Ev N)) (hM : M.Pairwise E.Left) (hMp : ∀ e ∈ M, p ∈ E.edge e) :
      (L.filter (fun e => ∃ q ∈ E.edge e, q.2 = p.2 ∧ q.1 < p.1) ++ M ++
        L.filter (fun e => ∃ q ∈ E.edge e, q.2 = p.2 ∧ p.1 < q.1)).Pairwise E.Left := by
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hL.filter _, hM, fun a ha b hb => ?_⟩,
      hL.filter _, fun a ha b hb => ?_⟩
    · obtain ⟨-, q, hq, h1, h2⟩ := (hA a).1 ha
      exact left_iff.2 ⟨q, hq, p, hMp b hb, h1, h2⟩
    · obtain ⟨-, q', hq', h3, h4⟩ := (hR b).1 hb
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨-, q, hq, h1, h2⟩ := (hA a).1 ha
        exact left_iff.2 ⟨q, hq, q', hq', h1.trans h3.symm, h2.trans h4⟩
      · exact left_iff.2 ⟨p, hMp a ha, q', hq', h3.symm, h4⟩
  refine ⟨_, _, hM, fun M hM' hMp => ?_⟩
  have h := hM M hM' fun e he => ((hMp e).1 he).2
  have hnd {L : List (Ev N)} (h : L.Pairwise E.Left) : L.Nodup :=
    h.imp fun {a b} h => by
      rintro rfl
      exact h.asymm h
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd h' h.asymm) hL h
    ((List.perm_ext_iff_of_nodup (hnd hL) (hnd h)).2 fun e => ?_)
  rw [List.mem_append, List.mem_append, hA, hR, hMp, ← and_or_left, ← and_or_left]
  refine ⟨fun he => ⟨he, ?_⟩, And.left⟩
  obtain ⟨q, hq, h1⟩ := hp e he
  rcases lt_trichotomy q.1 p.1 with h2 | h2 | h2
  · exact .inl (.inl ⟨q, hq, h1, h2⟩)
  · exact .inl (.inr (Prod.ext h2 h1 ▸ hq))
  · exact .inr ⟨q, hq, h1, h2⟩

/-- The two ends of an edge. -/
theorem lower_upper {C : Type} {P : Picture N C} (hup : P.up = E.up) (e : Ev N) :
    (E.point (P.lower e)).2 < (E.point (P.upper e)).2 ∧
      (P.lower e = e ∧ P.upper e = succEv e ∨ P.lower e = succEv e ∧ P.upper e = e) := by
  have h1 := E.monotone e
  have hl := left_mem_Icc.2 (E.lt_next e).le
  have hr := right_mem_Icc.2 (E.lt_next e).le
  rw [Picture.lower, Picture.upper, hup]
  split at h1 <;> rename_i h2
  · rw [if_pos h2, if_pos h2, ← curve_next]
    exact ⟨h1 hl hr (E.lt_next e), .inl ⟨rfl, rfl⟩⟩
  · rw [if_neg h2, if_neg h2, ← curve_next]
    exact ⟨h1 hl hr (E.lt_next e), .inr ⟨rfl, rfl⟩⟩

variable (E) in
/-- The order of the points: by the height, then from left to right. -/
def key (e : Ev N) : ℝ ×ₗ ℝ := toLex ((E.point e).2, (E.point e).1)

theorem key_eq_iff : E.key e = E.key e' ↔ E.point e = E.point e' := by
  simp [key, Prod.ext_iff, and_comm]

theorem key_lt_of_snd_lt (h : (E.point e).2 < (E.point e').2) : E.key e < E.key e' :=
  Prod.Lex.toLex_lt_toLex.2 (.inl h)

theorem snd_le_of_key_le (h : E.key e ≤ E.key e') : (E.point e).2 ≤ (E.point e').2 :=
  (Prod.Lex.toLex_le_toLex.1 h).elim le_of_lt fun h => h.1.le

/-- **The events of a contour are swept.**  Let the picture `P` have the directions of the contour.
Let the passages of each crossing `c` be the event `l c`, on the strand from the lower left to the
upper right, and the event `r c`, and let no other two events have the same point.  Let the
direction change exactly at the other events, where the turn is `1` for a minimum and `-1` for a
maximum run from left to right and `0` for the others. -/
theorem exists_steps {C : Type} [Fintype C] [DecidableEq C] {P : Picture N C} (hup : P.up = E.up)
    {l r : C → Ev N} (hne : ∀ c, l c ≠ r c)
    (hl : ∀ c, P.kind (l c) = some (c, P.leftOver c))
    (hr : ∀ c, P.kind (r c) = some (c, !P.leftOver c))
    (hlr : ∀ c, E.point (l c) = E.point (r c))
    (hpoint : ∀ e e', e ≠ e' → E.point e = E.point e' →
      ∃ c, e = l c ∧ e' = r c ∨ e = r c ∧ e' = l c)
    (hkind : ∀ e c o, P.kind e = some (c, o) → e = l c ∨ e = r c)
    (hpass : ∀ e, P.kind (succEv e) ≠ none → E.up (succEv e) = E.up e)
    (hbelow : ∀ c a b, P.upper a = l c → P.upper b = r c → E.Left a b)
    (habove : ∀ c a b, P.lower a = l c → P.lower b = r c → E.Left b a)
    (hturn : ∀ e, P.kind (succEv e) = none → E.up (succEv e) = (!E.up e) ∧
      (E.Left e (succEv e) ∧ P.turn (succEv e) = (if E.up (succEv e) then 1 else -1) ∨
        E.Left (succEv e) e ∧ P.turn (succEv e) = 0)) :
    ∃ w, Steps P w [] Finset.univ Finset.univ := by
  classical
  -- the sweep of a set of events that is closed downwards
  suffices H : ∀ B : Finset (Ev N), (∀ e ∈ B, ∀ e', E.key e' ≤ E.key e → e' ∈ B) →
      ∃ w L, Steps P w L B (Finset.univ.filter fun c => l c ∈ B) ∧ L.Pairwise E.Left by
    obtain ⟨w, L, h, -⟩ := H Finset.univ fun _ _ _ _ => Finset.mem_univ _
    obtain ⟨-, hL⟩ := h.nodup_and_mem_line_iff
    obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.2 fun e he =>
      ((hL e).1 he).2 (Finset.mem_univ _)
    exact ⟨w, by simpa using h⟩
  intro B
  induction B using Finset.strongInduction with | H B ih => ?_
  intro hB
  obtain rfl | hB0 := B.eq_empty_or_nonempty
  · exact ⟨[], [], by simpa using Steps.nil, .nil⟩
  obtain ⟨p, hpB, hmax⟩ := B.exists_max_image E.key hB0
  -- the events below the highest point
  set B' := B.filter fun e => E.key e < E.key p with hB'
  have hmem (e) : e ∈ B' ↔ E.key e < E.key p := by
    simp only [hB', Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => hB p hpB e h.le
  have hmemB (e) : e ∈ B ↔ e ∈ B' ∨ E.point e = E.point p := by
    rw [hmem, ← key_eq_iff, ← le_iff_lt_or_eq]
    exact ⟨hmax e, hB p hpB e⟩
  obtain ⟨w, L, hw, hL⟩ := ih B' (Finset.filter_ssubset.2 ⟨p, hpB, lt_irrefl _⟩)
    fun e he e' h => (hmem _).2 (h.trans_lt ((hmem _).1 he))
  have hiff (e) : e ∈ L ↔ E.key (P.lower e) < E.key p ∧ E.key p ≤ E.key (P.upper e) := by
    rw [hw.nodup_and_mem_line_iff.2, hmem, hmem, not_lt]
  have hlow (e) : E.point (P.lower e) ∈ E.edge e := by
    rcases (lower_upper hup e).2 with h | h <;> rw [h.1]
    exacts [point_mem_edge, point_succEv_mem_edge]
  have hupp (e) : E.point (P.upper e) ∈ E.edge e := by
    rcases (lower_upper hup e).2 with h | h <;> rw [h.2]
    exacts [point_succEv_mem_edge, point_mem_edge]
  have hlt (e) : P.lower e ≠ P.upper e := fun h =>
    (lower_upper hup e).1.ne (congrArg (fun e => (E.point e).2) h)
  obtain ⟨A, R, hline, hsplit⟩ := exists_split hL (p := E.point p) fun e he =>
    exists_mem_edge (hlow e) (hupp e) (Icc_subset_uIcc
      ⟨snd_le_of_key_le ((hiff e).1 he).1.le, snd_le_of_key_le ((hiff e).1 he).2⟩)
  replace hline (M : List (Ev N)) (hM : M.Pairwise E.Left)
      (h : ∀ e ∈ M, E.point (P.lower e) = E.point p) : (A ++ M ++ R).Pairwise E.Left :=
    hline M hM fun e he => h e he ▸ hlow e
  replace hsplit (M : List (Ev N)) (hM : M.Pairwise E.Left)
      (h : ∀ e, e ∈ M ↔ E.point (P.upper e) = E.point p) : L = A ++ M ++ R := by
    refine hsplit M hM fun e => (h e).trans ⟨fun he => ⟨(hiff e).2 ⟨?_, ?_⟩, he ▸ hupp e⟩, ?_⟩
    · exact (key_lt_of_snd_lt (lower_upper hup e).1).trans_eq (key_eq_iff.2 he)
    · exact (key_eq_iff.2 he).ge
    · rintro ⟨he, hpe⟩
      have h1 : E.point p ≠ E.point (P.lower e) := fun h =>
        ((hiff e).1 he).1.ne (key_eq_iff.2 h.symm)
      rcases (lower_upper hup e).2 with h2 | h2 <;> rw [h2.1] at h1 <;> rw [h2.2]
      exacts [((point_eq_or_eq hpe).resolve_left h1).symm,
        ((point_eq_or_eq hpe).resolve_right h1).symm]
  -- an edge that starts at the point ends above it
  have hnot (e) (h : E.point (P.lower e) = E.point p) : P.upper e ∉ B := fun he =>
    (hmax _ he).not_gt ((key_eq_iff.2 h).symm.trans_lt (key_lt_of_snd_lt (lower_upper hup e).1))
  have hnot' (e) (h : E.point e = E.point p) : e ∉ B' := fun he =>
    ((hmem e).1 he).ne (key_eq_iff.2 h)
  have hsucc (e : Ev N) : ∃ e', succEv e' = e :=
    Finite.surjective_of_injective succEv_injective e
  rcases hk : P.kind p with _ | ⟨c, o⟩
  · -- an extremum
    obtain ⟨q, rfl⟩ := hsucc p
    obtain ⟨hrev, hturn⟩ := hturn q hk
    have honly (e) : E.point e = E.point (succEv q) ↔ e = succEv q := by
      refine ⟨fun h => by_contra fun hne => ?_, fun h => h ▸ rfl⟩
      obtain ⟨c, h | h⟩ := hpoint e _ hne h
      · exact absurd (hr c) (by simp [← h.2, hk])
      · exact absurd (hl c) (by simp [← h.2, hk])
    have hBnew : insert (succEv q) B' = B := by
      ext e
      rw [Finset.mem_insert, hmemB, honly, or_comm]
    have hDnew : (Finset.univ.filter fun c => l c ∈ B') = Finset.univ.filter fun c => l c ∈ B := by
      refine Finset.filter_congr fun c _ => ?_
      rw [hmemB, honly, or_iff_left]
      exact fun h => absurd (hl c) (by simp [h, hk])
    -- the two edges at the extremum, from left to right
    obtain ⟨a, b, hab, hends, hab', ht⟩ : ∃ a b, E.Left a b ∧
        (a = q ∧ b = succEv q ∨ a = succEv q ∧ b = q) ∧ P.up b = (!P.up a) ∧
        P.turn (succEv q) = if E.up (succEv q) then (if P.up a then 0 else 1)
          else (if P.up a then -1 else 0) := by
      rw [hup]
      rcases hturn with ⟨h, ht⟩ | ⟨h, ht⟩
      · refine ⟨q, succEv q, h, .inl ⟨rfl, rfl⟩, hrev, ht.trans ?_⟩
        cases h : E.up q <;> simp [hrev, h]
      · refine ⟨succEv q, q, h, .inr ⟨rfl, rfl⟩, by simp [hrev], ht.trans ?_⟩
        cases h : E.up q <;> simp [hrev, h]
    have hne : a ≠ b := by
      rintro rfl
      exact hab.asymm hab
    cases h : E.up (succEv q)
    · -- a maximum
      have hua : P.upper a = succEv q ∧ P.upper b = succEv q := by
        have : E.up q = true := by simpa [h] using hrev
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Picture.upper, hup, h, this]
      have hL' := hsplit [a, b] (by simp [hab]) fun e => by
        rw [honly]
        refine ⟨?_, fun he => ?_⟩
        · rintro (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
          exacts [hua.1, hua.2]
        · simpa using Picture.eq_or_eq_of_ends hne (.inl he) (.inl hua.1) (.inl hua.2)
      rw [hL', List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at hw
      have hstep := hw.cap (by rw [hua.1]; exact hnot' _ rfl) (hua.2.trans hua.1.symm) hab'
        (by rw [hua.1, hk]) (by rw [hua.1, ht, h]; rfl)
      rw [hua.1, hBnew, hDnew] at hstep
      exact ⟨_, _, hstep, by simpa using hline [] .nil (by simp)⟩
    · -- a minimum
      have hla : P.lower a = succEv q ∧ P.lower b = succEv q := by
        have : E.up q = false := by simpa [h] using hrev
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Picture.lower, hup, h, this]
      have hL' := hsplit [] .nil fun e => by
        rw [honly]
        refine ⟨fun h => absurd h List.not_mem_nil, fun he => ?_⟩
        rcases Picture.eq_or_eq_of_ends hne (.inl he) (.inr hla.1) (.inr hla.2) with rfl | rfl
        exacts [absurd (hla.1.trans he.symm) (hlt _), absurd (hla.2.trans he.symm) (hlt _)]
      rw [hL', List.append_nil] at hw
      have hstep := hw.cup (a := a) (b := b) (by rw [hla.1]; exact hnot' _ rfl)
        (hla.2.trans hla.1.symm) hab' (by rw [hla.1, hk]) (by rw [hla.1, ht, h]; rfl)
        (by rw [hla.1, hBnew]; exact hnot a (by rw [hla.1]))
        (by rw [hla.1, hBnew]; exact hnot b (by rw [hla.2]))
      rw [hla.1, hBnew, hDnew] at hstep
      exact ⟨_, _, hstep, by simpa using hline [a, b] (by simp [hab]) (by simp [hla])⟩
  · -- a crossing
    have hpl : E.point (l c) = E.point p := by
      rcases hkind p c o hk with rfl | rfl
      exacts [rfl, hlr c]
    have hpr : E.point (r c) = E.point p := (hlr c).symm.trans hpl
    have honly (e) : E.point e = E.point p ↔ e = l c ∨ e = r c := by
      refine ⟨fun h => or_iff_not_imp_left.2 fun hne => ?_, ?_⟩
      · obtain ⟨c', h | h⟩ := hpoint e _ hne (h.trans hpl.symm)
        · have := (hl c).symm.trans (h.2 ▸ hr c')
          grind
        · have := (hl c).symm.trans (h.2 ▸ hl c')
          grind
      · rintro (rfl | rfl)
        exacts [hpl, hpr]
    have hBnew : insert (l c) (insert (r c) B') = B := by
      ext e
      rw [Finset.mem_insert, Finset.mem_insert, hmemB, honly]
      tauto
    have hDnew : insert c (Finset.univ.filter fun c => l c ∈ B') =
        Finset.univ.filter fun c => l c ∈ B := by
      ext c'
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hmemB, honly]
      refine ⟨?_, ?_⟩
      · rintro (rfl | h)
        exacts [.inr (.inl rfl), .inl h]
      · rintro (h | h | h)
        · exact .inr h
        · have := (hl c').symm.trans (h ▸ hl c)
          grind
        · have := (hl c').symm.trans (h ▸ hr c)
          grind
    -- the edges below and above the crossing on one strand
    have hstrand (e) (he : P.kind e ≠ none) :
        ∃ a a', P.upper a = e ∧ P.lower a' = e ∧ P.up a' = P.up a := by
      obtain ⟨q, rfl⟩ := hsucc e
      have h := hpass q he
      cases h1 : E.up q
      · exact ⟨succEv q, q, by simp [Picture.upper, Picture.lower, hup, h, h1]⟩
      · exact ⟨q, succEv q, by simp [Picture.upper, Picture.lower, hup, h, h1]⟩
    obtain ⟨a, a', hua, hla, hupa⟩ := hstrand (l c) (by simp [hl])
    obtain ⟨b, b', hub, hlb, hupb⟩ := hstrand (r c) (by simp [hr])
    have hL' := hsplit [a, b] (by simpa using hbelow c a b hua hub) fun e => by
      rw [honly]
      refine ⟨?_, ?_⟩
      · rintro (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
        exacts [.inl hua, .inr hub]
      · rintro (h | h)
        · rw [Picture.eq_of_upper_eq_lower (hla.trans hua.symm) (hlt a) (h.trans hua.symm)
            fun h => hlt a' (hla.trans (h.trans hua).symm)]
          simp
        · rw [Picture.eq_of_upper_eq_lower (hlb.trans hub.symm) (hlt b) (h.trans hub.symm)
            fun h => hlt b' (hlb.trans (h.trans hub).symm)]
          simp
    rw [hL', List.append_assoc, List.cons_append, List.cons_append, List.nil_append] at hw
    have hstep := hw.cross (a' := a') (b' := b') (c := c) (by rw [hua]; exact hnot' _ hpl)
      (by rw [hub]; exact hnot' _ hpr) (by rw [hua, hub]; exact hne c)
      (by simpa using hnot' _ hpl) (by rw [hua, hl]) (by rw [hub, hr]) (hla.trans hua.symm)
      (hlb.trans hub.symm) hupa hupb (by rw [hua, hub, hBnew]; exact hnot a' (by rw [hla, hpl]))
      (by rw [hua, hub, hBnew]; exact hnot b' (by rw [hlb, hpr]))
    rw [hua, hub, hBnew, hDnew] at hstep
    have h := hline [b', a'] (by simpa using habove c a' b' hla hlb) (by simp [hla, hlb, hpl, hpr])
    exact ⟨_, _, hstep, by simpa using h⟩

end Contour

end Canon.BeadCalculus.Sweep

end
