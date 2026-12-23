/-
Every tangle in generic position has a diagram code.
-/
import Canon.Lemmas.Tangle.Raw.Basic
import Canon.Lemmas.Diagram.Raw.Existence
import Canon.Lemmas.Tangle.IsolatedCrossings
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.WordExamples
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Every tangle in generic position has a code

A tangle `T` whose projection to the `(x, z)`-plane is generic has finitely many crossings, and
the combinatorial structure of its diagram is recorded by a code `TangleB.RawPD a b`, where `a` and
`b` are the numbers of end points of `T` on the bottom and on the top face.  This file builds
such a code, with an orientation and with a placement of its darts on `T`, and proves that the
placement has all the properties that make it the code of the diagram of `T`.

The construction marks finitely many points on the components of `T`: the two points over each
crossing, and one point on each arc, which stands for its two end points, the arc being closed up
to a circle of length `1` for this purpose.  The marked points of a component follow each other
in the direction of the parametrisation, which gives a permutation `σ` of the marked points
(`Diagram.RawPD.exists_next_perm`).  The darts of the code are the ways of leaving or of arriving
at a marked point, and an arc of the code joins the dart that leaves a marked point `q` with the
dart that arrives at `σ q`.  The end points of each face are numbered from left to right.

## Main definitions

* `TangleB.RawPD.ofNext`, `TangleB.RawPD.ofNextOrientation`: the code, and its orientation, given by
  a permutation of the marked points.

## Main results

* `TangleB.HasGenericProjection.exists_positive_branches`: over a crossing lie two points of the
  tangle whose projected velocities, in a suitable order, form a positive pair.
* `TangleB.exists_marking`: every tangle in generic position has a code, an orientation of it and
  a placement of its darts on the tangle.
* `TangleB.card_ends_eq_length_words`, `TangleB.card_ends_of_range_endPoint`: the numbers of end
  points on the two faces of a tangle are the lengths of its two words of signs; they are `j₀`
  and `j₁` if the end points are the integer points `1, …, j₀` and `1, …, j₁` of the bottom and
  top lines.
-/

open Set Filter
open scoped Topology

namespace TangleB

variable {k l : ℕ}

/-! ### The crossings of a tangle in generic position -/

/-- Over a crossing of a tangle in generic position lie two points of the tangle, at parameters
of `[0, 1)` of two components, strictly positive on arcs, and the projected velocities at these
two points, in this order, form a positive pair. -/
theorem HasGenericProjection.exists_positive_branches {T : TangleB k l}
    (hT : T.HasGenericProjection) {x : ℝ × ℝ} (hx : x ∈ T.crossings) :
    ∃ (κ κ' : Fin k ⊕ Fin l) (s s' : ℝ), s ∈ Ico (0 : ℝ) 1 ∧ s' ∈ Ico (0 : ℝ) 1 ∧
      (∀ i, κ = Sum.inl i → 0 < s) ∧ (∀ i, κ' = Sum.inl i → 0 < s') ∧
      T.comp κ s ≠ T.comp κ' s' ∧ proj (T.comp κ s) = x ∧ proj (T.comp κ' s') = x ∧
      0 < det2 (proj (deriv (T.comp κ) s)) (proj (deriv (T.comp κ') s')) := by
  -- a point of the tangle over which lies another point has a parameter of this kind
  have norm : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p ≠ q → proj p = proj q →
      ∃ (κ : Fin k ⊕ Fin l) (s : ℝ), s ∈ Ico (0 : ℝ) 1 ∧ (∀ i, κ = Sum.inl i → 0 < s) ∧
        T.comp κ s = p := by
    intro p hp q hq hne hpq
    obtain ⟨κ, t, ht, rfl⟩ := T.mem_carrier_iff_comp.1 hp
    rcases κ with i | j
    · have h := T.mem_Ioo_of_proj_arc_eq ht hq hne hpq
      exact ⟨Sum.inl i, t, ⟨h.1.le, h.2⟩, fun _ _ => h.1, rfl⟩
    · exact ⟨Sum.inr j, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
        fun i hi => (Sum.inr_ne_inl hi).elim, T.circle_fract j t⟩
  obtain ⟨p, hp, q, hq, hpq, hpx, hqx⟩ := hx
  obtain ⟨κ, s, hs, hpos, rfl⟩ := norm p hp q hq hpq (hpx.trans hqx.symm)
  obtain ⟨κ', s', hs', hpos', rfl⟩ := norm q hq _ hp (Ne.symm hpq) (hqx.trans hpx.symm)
  have hj : (T.comp κ s, deriv (T.comp κ) s) ∈ T.jets :=
    T.mem_jets_iff_comp.2 ⟨κ, s, ⟨hs.1, hs.2.le⟩, rfl⟩
  have hj' : (T.comp κ' s', deriv (T.comp κ') s') ∈ T.jets :=
    T.mem_jets_iff_comp.2 ⟨κ', s', ⟨hs'.1, hs'.2.le⟩, rfl⟩
  have hdet := hT.2.1 _ hj _ hj' hpq (hpx.trans hqx.symm)
  rcases lt_or_gt_of_ne hdet with h | h
  · refine ⟨κ', κ, s', s, hs', hs, hpos', hpos, Ne.symm hpq, hqx, hpx, ?_⟩
    unfold det2 at h ⊢
    linarith
  · exact ⟨κ, κ', s, s', hs, hs', hpos, hpos', hpq, hpx, hqx, h⟩

/-- If a point of a component is the point of a component at a parameter of `[0, 1]`, the two
components are the same and the parameters differ by an integer, which is zero on an arc. -/
theorem comp_eq_imp (T : TangleB k l) {κ κ' : Fin k ⊕ Fin l} {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : ∀ i, κ = Sum.inl i → t ∈ Icc (0 : ℝ) 1) (h : T.comp κ t = T.comp κ' s) :
    κ' = κ ∧ ∃ m : ℤ, s - t = m := by
  rcases κ with i | j <;> rcases κ' with i' | j'
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t (ht i rfl) s hs h
    exact ⟨rfl, 0, by simp⟩
  · exact absurd h (T.arc_ne_circle i j' t (ht i rfl) s)
  · exact absurd h.symm (T.arc_ne_circle i' j s hs t)
  · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
    exact ⟨rfl, -n, by push_cast; linarith⟩

/-! ### Numbering the end points from left to right -/

/-- A finite set of points with distinct real coordinates can be numbered in the increasing order
of their coordinates. -/
theorem exists_equiv_strictMono {B : Type*} [Finite B] (f : B → ℝ) (hf : Function.Injective f)
    {a : ℕ} (ha : Nat.card B = a) : ∃ e : Fin a ≃ B, StrictMono (f ∘ e) := by
  classical
  cases nonempty_fintype B
  let _ : LinearOrder B := LinearOrder.lift' f hf
  have hc : Fintype.card B = a := by rw [← ha, Nat.card_eq_fintype_card]
  refine ⟨(Fintype.orderIsoFinOfCardEq B hc).toEquiv, fun i j hij => ?_⟩
  exact (Fintype.orderIsoFinOfCardEq B hc).strictMono hij

/-! ### The code of a tangle with marked points -/

namespace RawPD

open Diagram.RawPD (dartStrand dartLeaves passageDart)

variable {a b k n : ℕ}

/-- The marked point of a dart and whether the tangle leaves it there.  The marked points are the
passages `(c, s)` of a strand `s` through a crossing `c` and one point on every arc, which stands
for its two end points: the arc leaves it at its initial point and arrives at it at its final
point.  The end points are matched with the end point darts by `F`. -/
def dartPoint (F : Fin a ⊕ Fin b ≃ Fin k × Bool) :
    (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → ((Fin n × Bool) ⊕ Fin k) × Bool
  | Sum.inl d => (Sum.inl (d.1, dartStrand d.2), dartLeaves d.2)
  | Sum.inr x => (Sum.inr (F x).1, !(F x).2)

/-- The dart at a marked point along which the tangle leaves it (`out` true) or arrives at it. -/
def pointDart (F : Fin a ⊕ Fin b ≃ Fin k × Bool) :
    ((Fin n × Bool) ⊕ Fin k) × Bool → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)
  | (Sum.inl q, out) => Sum.inl (passageDart q out)
  | (Sum.inr i, out) => Sum.inr (F.symm (i, !out))

/-- The dart at the marked point of a dart, on the same side of it, is this dart. -/
theorem pointDart_dartPoint (F : Fin a ⊕ Fin b ≃ Fin k × Bool)
    (d : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) : pointDart F (dartPoint F d) = d := by
  rcases d with d | x
  · exact congrArg Sum.inl (Diagram.RawPD.passageDart_passage d)
  · show Sum.inr (F.symm ((F x).1, !!(F x).2)) = Sum.inr x
    rw [Bool.not_not, Prod.mk.eta, Equiv.symm_apply_apply]

/-- The dart on a given side of a marked point lies at this marked point, on this side. -/
theorem dartPoint_pointDart (F : Fin a ⊕ Fin b ≃ Fin k × Bool)
    (p : ((Fin n × Bool) ⊕ Fin k) × Bool) : dartPoint F (pointDart F p) = p := by
  obtain ⟨q | i, out⟩ := p
  · show (Sum.inl ((passageDart q out).1, dartStrand (passageDart q out).2),
      dartLeaves (passageDart q out).2) = (Sum.inl q, out)
    rw [Diagram.RawPD.passage_passageDart, Diagram.RawPD.dartLeaves_passageDart]
  · show (Sum.inr (F (F.symm (i, !out))).1, !(F (F.symm (i, !out))).2) = (Sum.inr i, out)
    rw [Equiv.apply_symm_apply, Bool.not_not]

/-- Along the tangle from a marked point that it leaves to the next one, at which it arrives, and
back. -/
def nextPoint {Q : Type*} (σ : Equiv.Perm Q) (p : Q × Bool) : Q × Bool :=
  if p.2 then (σ p.1, false) else (σ.symm p.1, true)

/-- Going along the tangle to the next marked point and back returns to the start. -/
theorem nextPoint_nextPoint {Q : Type*} (σ : Equiv.Perm Q) (p : Q × Bool) :
    nextPoint σ (nextPoint σ p) = p := by
  obtain ⟨q, out⟩ := p
  cases out
  · show nextPoint σ (σ.symm q, true) = (q, false)
    show (σ (σ.symm q), false) = (q, false)
    rw [Equiv.apply_symm_apply]
  · show nextPoint σ (σ q, false) = (q, true)
    show (σ.symm (σ q), true) = (q, true)
    rw [Equiv.symm_apply_apply]

/-- The tangle arrives at the marked point to which it runs after leaving another one, and
conversely. -/
theorem nextPoint_snd {Q : Type*} (σ : Equiv.Perm Q) (p : Q × Bool) :
    (nextPoint σ p).2 = !p.2 := by
  obtain ⟨q, out⟩ := p
  cases out <;> rfl

/-- The code with `n` crossings built from a permutation `σ` of the marked points: an arc of the
code leads from the dart at which the tangle leaves a marked point `q` to the dart at which it
arrives at the marked point `σ q`.  The strand through the darts `1`, `3` of the crossing `c` is
in front when `ovr c` is true. -/
def ofNext (F : Fin a ⊕ Fin b ≃ Fin k × Bool) (σ : Equiv.Perm ((Fin n × Bool) ⊕ Fin k))
    (ovr : Fin n → Bool) (loops : ℕ) : RawPD a b where
  numCrossings := n
  edge d := pointDart F (nextPoint σ (dartPoint F d))
  edge_edge d := by
    rw [dartPoint_pointDart, nextPoint_nextPoint, pointDart_dartPoint]
  edge_ne d := by
    intro h
    have h1 := congrArg (fun x => (dartPoint F x).2) h
    simp only [dartPoint_pointDart, nextPoint_snd] at h1
    cases hd : (dartPoint F d).2 <;> rw [hd] at h1 <;> exact Bool.noConfusion h1
  oddOver := ovr
  loops := loops

/-- The orientation of the code `TangleB.RawPD.ofNext F σ ovr loops` in which `out` holds at the
darts along which the tangle leaves its marked point. -/
def ofNextOrientation (F : Fin a ⊕ Fin b ≃ Fin k × Bool)
    (σ : Equiv.Perm ((Fin n × Bool) ⊕ Fin k)) (ovr : Fin n → Bool) (loops : ℕ) :
    (ofNext F σ ovr loops).Orientation where
  out d := (dartPoint F d).2
  out_edge d := by
    show (dartPoint F (pointDart F (nextPoint σ (dartPoint F d)))).2 = !(dartPoint F d).2
    rw [dartPoint_pointDart]
    exact nextPoint_snd σ _
  out_opp x := by
    show dartLeaves (x.2 + 2) = !dartLeaves x.2
    exact Diagram.RawPD.dartLeaves_add_two x.2
  loopDir _ := false

end RawPD

/-! ### Every tangle in generic position has a code -/

open RawPD in
open Diagram.RawPD (dartStrand dartLeaves dartStrand_add_two) in
/-- **Every tangle in generic position has a code.**  Let `T` be a tangle in generic position with
`a` end points on the bottom face and `b` end points on the top face.  Then there are a code `P`
with `a` bottom and `b` top end points, an orientation `o` of `P`, and functions `comp` and `par`
that place the darts of `P` on `T`, the dart `d` at the point of parameter `par d` of the
component `comp d`, such that, in this order:

* the two darts of a strand through a crossing of `P` sit at the same point, and every dart sits
  at a parameter of `[0, 1]`;
* the darts `(c, 0)` and `(c, 1)` sit at two different points of `T` over one point of the plane;
* the strand through `(c, 1)` is in front in `P` exactly when its point is in front;
* the darts `(c, 0)` and `(c, 1)` are directed alike exactly when the projected velocities at
  their points form a positive pair;
* the crossings of `P` correspond bijectively to the crossings of `T`;
* the bottom end points of `P`, in their order, sit at the end points of `T` on the bottom face,
  from left to right, and all of these are reached; likewise on the top face;
* along a dart `d` directed away from its crossing or end point, the tangle next meets the point
  of the dart `P.edge d`, and no crossing before;
* the loops of `P` are as many as the closed components of `T` that pass through no crossing.

These are the conditions of the definition `TangleB.RawPD.IsMarking`, written out. -/
theorem exists_marking (T : TangleB k l) (hT : T.HasGenericProjection) {a b : ℕ}
    (ha : Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = 0} = a)
    (hb : Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = T.height} = b) :
    ∃ (P : RawPD a b) (o : P.Orientation) (comp : P.Dart → Fin k ⊕ Fin l) (par : P.Dart → ℝ),
      (∀ x, comp (Sum.inl (P.opp x)) = comp (Sum.inl x) ∧
        par (Sum.inl (P.opp x)) = par (Sum.inl x)) ∧
      (∀ d, par d ∈ Icc (0 : ℝ) 1) ∧
      (∀ c, T.comp (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))) ≠
          T.comp (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))) ∧
        proj (T.comp (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0)))) =
          proj (T.comp (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))) ∧
      (∀ c, P.oddOver c = true ↔
        InFront (T.comp (comp (Sum.inl (c, 1))) (par (Sum.inl (c, 1))))
          (T.comp (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) ∧
      (∀ c, o.out (Sum.inl (c, 0)) = o.out (Sum.inl (c, 1)) ↔
        0 < det2 (proj (deriv (T.comp (comp (Sum.inl (c, 0)))) (par (Sum.inl (c, 0)))))
          (proj (deriv (T.comp (comp (Sum.inl (c, 1)))) (par (Sum.inl (c, 1)))))) ∧
      BijOn (fun c => proj (T.comp (comp (Sum.inl (c, 0))) (par (Sum.inl (c, 0))))) univ
        T.crossings ∧
      (∀ i : Fin a, ∃ e : Fin k × Bool, comp (Sum.inr (Sum.inl i)) = Sum.inl e.1 ∧
        par (Sum.inr (Sum.inl i)) = (if e.2 then 1 else 0) ∧
        o.out (Sum.inr (Sum.inl i)) = !e.2 ∧ (T.endPoint e).2.2 = 0) ∧
      StrictMono (fun i : Fin a =>
        (T.comp (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1) ∧
      (∀ e, (T.endPoint e).2.2 = 0 → ∃ i : Fin a,
        T.comp (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) = T.endPoint e) ∧
      (∀ i : Fin b, ∃ e : Fin k × Bool, comp (Sum.inr (Sum.inr i)) = Sum.inl e.1 ∧
        par (Sum.inr (Sum.inr i)) = (if e.2 then 1 else 0) ∧
        o.out (Sum.inr (Sum.inr i)) = !e.2 ∧ (T.endPoint e).2.2 = T.height) ∧
      StrictMono (fun i : Fin b =>
        (T.comp (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1) ∧
      (∀ e, (T.endPoint e).2.2 = T.height → ∃ i : Fin b,
        T.comp (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))) = T.endPoint e) ∧
      (∀ d, o.out d = true → ∃ δ > 0, comp (P.edge d) = comp d ∧
        Sum.elim (fun _ => par (P.edge d) = par d + δ)
          (fun _ => ∃ z : ℤ, par (P.edge d) - (par d + δ) = z) (comp d) ∧
          ∀ θ ∈ Ioo 0 δ, proj (T.comp (comp d) (par d + θ)) ∉ T.crossings) ∧
      P.loops = Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings} := by
  classical
  have : Finite T.crossings := (finite_crossings_of_hasGenericProjection hT).to_subtype
  -- number the crossings and choose the two branches through each of them
  obtain ⟨n, ⟨x⟩⟩ : ∃ n, Nonempty (Fin n ≃ T.crossings) :=
    ⟨Nat.card T.crossings, ⟨(Finite.equivFin _).symm⟩⟩
  choose κa κb sa sb hsa hsb hposa hposb hne hA hB hdet using
    fun c : Fin n => hT.exists_positive_branches (x c).2
  -- the marked points: the two passages through each crossing, and one point on each arc
  obtain ⟨compQ, hcA, hcB, hcE⟩ : ∃ f : (Fin n × Bool) ⊕ Fin k → Fin k ⊕ Fin l,
      (∀ c, f (Sum.inl (c, false)) = κa c) ∧ (∀ c, f (Sum.inl (c, true)) = κb c) ∧
        ∀ i, f (Sum.inr i) = Sum.inl i :=
    ⟨Sum.elim (fun q => if q.2 then κb q.1 else κa q.1) Sum.inl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  obtain ⟨parQ, hpA, hpB, hpE⟩ : ∃ f : (Fin n × Bool) ⊕ Fin k → ℝ,
      (∀ c, f (Sum.inl (c, false)) = sa c) ∧ (∀ c, f (Sum.inl (c, true)) = sb c) ∧
        ∀ i, f (Sum.inr i) = 0 :=
    ⟨Sum.elim (fun q => if q.2 then sb q.1 else sa q.1) (fun _ => 0), fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have hval : ∀ q : Fin n × Bool,
      proj (T.comp (compQ (Sum.inl q)) (parQ (Sum.inl q))) = x q.1 := by
    rintro ⟨c, s⟩
    cases s
    · rw [hcA, hpA]
      exact hA c
    · rw [hcB, hpB]
      exact hB c
  have hIco : ∀ q, parQ q ∈ Ico (0 : ℝ) 1 := by
    rintro (⟨c, s⟩ | i)
    · cases s
      · rw [hpA]
        exact hsa c
      · rw [hpB]
        exact hsb c
    · rw [hpE]
      exact ⟨le_rfl, one_pos⟩
  have hpos : ∀ (q : Fin n × Bool) (i : Fin k), compQ (Sum.inl q) = Sum.inl i →
      0 < parQ (Sum.inl q) := by
    rintro ⟨c, s⟩ i h
    cases s
    · rw [hcA] at h
      rw [hpA]
      exact hposa c i h
    · rw [hcB] at h
      rw [hpB]
      exact hposb c i h
  have hneQ : ∀ c, T.comp (compQ (Sum.inl (c, false))) (parQ (Sum.inl (c, false))) ≠
      T.comp (compQ (Sum.inl (c, true))) (parQ (Sum.inl (c, true))) := by
    intro c
    rw [hcA, hcB, hpA, hpB]
    exact hne c
  have hinj : ∀ q q', compQ q = compQ q' → (∃ m : ℤ, parQ q - parQ q' = m * 1) → q = q' := by
    rintro q q' hc ⟨m, hm⟩
    rw [mul_one] at hm
    have h1 := hIco q
    have h2 := hIco q'
    have e1 : (-1 : ℝ) < m := by
      rw [← hm]
      linarith [h1.1, h2.2]
    have e2 : (m : ℝ) < 1 := by
      rw [← hm]
      linarith [h1.2, h2.1]
    have e3 : -1 < m := by exact_mod_cast e1
    have e4 : m < 1 := by exact_mod_cast e2
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, sub_eq_zero] at hm
    rcases q with ⟨c, s⟩ | i <;> rcases q' with ⟨c', s'⟩ | i'
    · have hv : x c = x c' := by
        apply Subtype.ext
        rw [← hval (c, s), ← hval (c', s'), hc, hm]
      have hcc : c = c' := x.injective hv
      subst hcc
      cases s <;> cases s'
      · rfl
      · exact absurd (by rw [hc, hm]) (hneQ c)
      · exact absurd (by rw [hc, hm]) (hneQ c)
      · rfl
    · have h3 := hpos (c, s) i' (hc.trans (hcE i'))
      rw [hm, hpE] at h3
      exact absurd h3 (lt_irrefl _)
    · have h3 := hpos (c', s') i (hc.symm.trans (hcE i))
      rw [← hm, hpE] at h3
      exact absurd h3 (lt_irrefl _)
    · rw [hcE, hcE] at hc
      rw [Sum.inl.inj hc]
  have hmem : ∀ q : Fin n × Bool, T.comp (compQ (Sum.inl q)) (parQ (Sum.inl q)) ∈ T.carrier :=
    fun q => T.comp_mem_carrier fun _ _ => Ico_subset_Icc_self (hIco _)
  -- every point of the tangle over a crossing is a passage
  have hsurj : ∀ (κ : Fin k ⊕ Fin l) (t : ℝ), (∀ i, κ = Sum.inl i → t ∈ Icc (0 : ℝ) 1) →
      proj (T.comp κ t) ∈ T.crossings →
      ∃ q : Fin n × Bool, compQ (Sum.inl q) = κ ∧ ∃ m : ℤ, parQ (Sum.inl q) - t = m := by
    intro κ t ht hcr
    obtain ⟨c, hc⟩ := x.surjective ⟨_, hcr⟩
    have hc' : (x c : ℝ × ℝ) = proj (T.comp κ t) := congrArg Subtype.val hc
    rcases hT.2.2 _ (hmem (c, false)) _ (hmem (c, true)) _ (T.comp_mem_carrier ht)
      ((hval (c, false)).trans (hval (c, true)).symm) ((hval (c, true)).trans hc') with h | h | h
    · exact absurd h (hneQ c)
    · obtain ⟨h1, m, hm⟩ := T.comp_eq_imp (Ico_subset_Icc_self (hIco _)) ht h.symm
      exact ⟨(c, true), h1, m, hm⟩
    · obtain ⟨h1, m, hm⟩ := T.comp_eq_imp (Ico_subset_Icc_self (hIco _)) ht h.symm
      exact ⟨(c, false), h1, m, hm⟩
  -- the next marked point along the components
  obtain ⟨σ, hσ⟩ := Diagram.RawPD.exists_next_perm one_pos compQ parQ hinj
  -- the end points of each face, from left to right
  have hxinj : ∀ z : ℝ, Function.Injective
      fun e : {e : Fin k × Bool // (T.endPoint e).2.2 = z} => (T.endPoint e.1).1 := by
    intro z e e' h
    have h1 := T.endPoint_mem_endLines e.1
    have h2 := T.endPoint_mem_endLines e'.1
    exact Subtype.ext (T.endPoint_injective
      (Prod.ext h (Prod.ext (h1.2.2.1.trans h2.2.2.1.symm) (e.2.trans e'.2.symm))))
  obtain ⟨eB, heB⟩ := exists_equiv_strictMono _ (hxinj 0) ha
  obtain ⟨eT, heT⟩ := exists_equiv_strictMono _ (hxinj T.height) hb
  obtain ⟨F, hFB, hFT⟩ : ∃ F : Fin a ⊕ Fin b ≃ Fin k × Bool,
      (∀ i, F (Sum.inl i) = (eB i).1) ∧ ∀ j, F (Sum.inr j) = (eT j).1 := by
    refine ⟨Equiv.ofBijective (Sum.elim (fun i => (eB i).1) fun j => (eT j).1) ⟨?_, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · rintro (i | j) (i' | j') h
      · exact congrArg Sum.inl (eB.injective (Subtype.ext h))
      · have h1 : (T.endPoint (eB i).1).2.2 = (T.endPoint (eT j').1).2.2 :=
          congrArg (fun e => (T.endPoint e).2.2) h
        rw [(eB i).2, (eT j').2] at h1
        exact absurd h1 T.height_pos.ne
      · have h1 : (T.endPoint (eT j).1).2.2 = (T.endPoint (eB i').1).2.2 :=
          congrArg (fun e => (T.endPoint e).2.2) h
        rw [(eB i').2, (eT j).2] at h1
        exact absurd h1.symm T.height_pos.ne
      · exact congrArg Sum.inr (eT.injective (Subtype.ext h))
    · intro e
      rcases (T.endPoint_mem_endLines e).2.2.2 with h | h
      · exact ⟨Sum.inl (eB.symm ⟨e, h⟩), by simp⟩
      · exact ⟨Sum.inr (eT.symm ⟨e, h⟩), by simp⟩
  -- the strand in front, and the parameters of the darts
  obtain ⟨ovr, hover⟩ : ∃ f : Fin n → Bool, ∀ c, f c = true ↔
      InFront (T.comp (κb c) (sb c)) (T.comp (κa c) (sa c)) :=
    ⟨fun c => decide (InFront (T.comp (κb c) (sb c)) (T.comp (κa c) (sa c))),
      fun c => decide_eq_true_iff⟩
  obtain ⟨parD, hDin, hDout, hDend⟩ : ∃ f : ((Fin n × Bool) ⊕ Fin k) × Bool → ℝ,
      (∀ q out, f (Sum.inl q, out) = parQ (Sum.inl q)) ∧ (∀ q, f (q, true) = parQ q) ∧
        ∀ i, f (Sum.inr i, false) = 1 := by
    refine ⟨fun p => Sum.elim (fun q => parQ (Sum.inl q)) (fun _ => if p.2 then 0 else 1) p.1,
      fun _ _ => rfl, ?_, fun _ => rfl⟩
    rintro (q | i)
    · rfl
    · exact (hpE i).symm
  have e0 : dartStrand 0 = false := by decide
  have e1 : dartStrand 1 = true := by decide
  have l0 : dartLeaves 0 = true := by decide
  have l1 : dartLeaves 1 = true := by decide
  have hparD : ∀ p, parD p ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨q | i, out⟩
    · rw [hDin]
      exact Ico_subset_Icc_self (hIco _)
    · cases out
      · rw [hDend]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [hDout, hpE]
        exact ⟨le_rfl, zero_le_one⟩
  -- the dart of an end point sits at this end point
  have hend : ∀ y : Fin a ⊕ Fin b, compQ (dartPoint (n := n) F (Sum.inr y)).1 = Sum.inl (F y).1 ∧
      parD (dartPoint (n := n) F (Sum.inr y)) = (if (F y).2 then 1 else 0) ∧
      T.comp (compQ (dartPoint (n := n) F (Sum.inr y)).1)
        (parD (dartPoint (n := n) F (Sum.inr y))) = T.endPoint (F y) := by
    intro y
    have hdp : dartPoint (n := n) F (Sum.inr y) = (Sum.inr (F y).1, !(F y).2) := rfl
    rw [hdp]
    obtain ⟨i, s⟩ := F y
    cases s
    · show compQ (Sum.inr i) = Sum.inl i ∧ parD (Sum.inr i, true) = 0 ∧
        T.comp (compQ (Sum.inr i)) (parD (Sum.inr i, true)) = T.endPoint (i, false)
      rw [hcE, hDout, hpE, endPoint_false]
      exact ⟨rfl, rfl, rfl⟩
    · show compQ (Sum.inr i) = Sum.inl i ∧ parD (Sum.inr i, false) = 1 ∧
        T.comp (compQ (Sum.inr i)) (parD (Sum.inr i, false)) = T.endPoint (i, true)
      rw [hcE, hDend, endPoint_true]
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨ofNext F σ ovr (Nat.card {j : Fin l // ∀ t, proj (T.circle j t) ∉ T.crossings}),
    ofNextOrientation F σ ovr _, fun d => compQ (dartPoint F d).1, fun d => parD (dartPoint F d),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro (d : Fin n × ZMod 4)
    show compQ (Sum.inl (d.1, dartStrand (d.2 + 2))) = compQ (Sum.inl (d.1, dartStrand d.2)) ∧
      parD (Sum.inl (d.1, dartStrand (d.2 + 2)), dartLeaves (d.2 + 2)) =
        parD (Sum.inl (d.1, dartStrand d.2), dartLeaves d.2)
    rw [dartStrand_add_two, hDin, hDin]
    exact ⟨rfl, rfl⟩
  · exact fun d => hparD _
  · intro (c : Fin n)
    show T.comp (compQ (Sum.inl (c, dartStrand 0)))
          (parD (Sum.inl (c, dartStrand 0), dartLeaves 0)) ≠
        T.comp (compQ (Sum.inl (c, dartStrand 1)))
          (parD (Sum.inl (c, dartStrand 1), dartLeaves 1)) ∧
      proj (T.comp (compQ (Sum.inl (c, dartStrand 0)))
          (parD (Sum.inl (c, dartStrand 0), dartLeaves 0))) =
        proj (T.comp (compQ (Sum.inl (c, dartStrand 1)))
          (parD (Sum.inl (c, dartStrand 1), dartLeaves 1)))
    rw [e0, e1, hDin, hDin]
    exact ⟨hneQ c, (hval (c, false)).trans (hval (c, true)).symm⟩
  · intro (c : Fin n)
    show ovr c = true ↔
      InFront (T.comp (compQ (Sum.inl (c, dartStrand 1)))
          (parD (Sum.inl (c, dartStrand 1), dartLeaves 1)))
        (T.comp (compQ (Sum.inl (c, dartStrand 0)))
          (parD (Sum.inl (c, dartStrand 0), dartLeaves 0)))
    rw [e0, e1, hDin, hDin, hcA, hcB, hpA, hpB]
    exact hover c
  · intro (c : Fin n)
    show dartLeaves 0 = dartLeaves 1 ↔
      0 < det2 (proj (deriv (T.comp (compQ (Sum.inl (c, dartStrand 0))))
          (parD (Sum.inl (c, dartStrand 0), dartLeaves 0))))
        (proj (deriv (T.comp (compQ (Sum.inl (c, dartStrand 1))))
          (parD (Sum.inl (c, dartStrand 1), dartLeaves 1))))
    rw [e0, e1, hDin, hDin, hcA, hcB, hpA, hpB, l0, l1]
    exact ⟨fun _ => hdet c, fun _ => rfl⟩
  · show BijOn (fun c : Fin n => proj (T.comp (compQ (Sum.inl (c, dartStrand 0)))
      (parD (Sum.inl (c, dartStrand 0), dartLeaves 0)))) univ T.crossings
    rw [e0]
    refine ⟨fun (c : Fin n) _ => ?_, fun (c : Fin n) _ (c' : Fin n) _ h => ?_, fun p hp => ?_⟩
    · show proj (T.comp (compQ (Sum.inl (c, false))) (parD (Sum.inl (c, false), dartLeaves 0))) ∈
        T.crossings
      rw [hDin, hval]
      exact (x c).2
    · have h' : proj (T.comp (compQ (Sum.inl (c, false)))
          (parD (Sum.inl (c, false), dartLeaves 0))) =
          proj (T.comp (compQ (Sum.inl (c', false)))
            (parD (Sum.inl (c', false), dartLeaves 0))) := h
      rw [hDin, hDin, hval, hval] at h'
      exact x.injective (Subtype.ext h')
    · obtain ⟨c, hc⟩ := x.surjective ⟨p, hp⟩
      refine ⟨c, mem_univ _, ?_⟩
      show proj (T.comp (compQ (Sum.inl (c, false))) (parD (Sum.inl (c, false), dartLeaves 0))) = p
      rw [hDin, hval, hc]
  · intro i
    refine ⟨F (Sum.inl i), (hend _).1, (hend _).2.1, rfl, ?_⟩
    rw [hFB]
    exact (eB i).2
  · intro i j hij
    show (T.comp (compQ (dartPoint (n := n) F (Sum.inr (Sum.inl i))).1)
        (parD (dartPoint (n := n) F (Sum.inr (Sum.inl i))))).1 <
      (T.comp (compQ (dartPoint (n := n) F (Sum.inr (Sum.inl j))).1)
        (parD (dartPoint (n := n) F (Sum.inr (Sum.inl j))))).1
    rw [(hend _).2.2, (hend _).2.2, hFB, hFB]
    exact heB hij
  · intro e he
    refine ⟨eB.symm ⟨e, he⟩, ?_⟩
    show T.comp (compQ (dartPoint (n := n) F (Sum.inr (Sum.inl (eB.symm ⟨e, he⟩)))).1)
        (parD (dartPoint (n := n) F (Sum.inr (Sum.inl (eB.symm ⟨e, he⟩))))) = T.endPoint e
    rw [(hend _).2.2, hFB, Equiv.apply_symm_apply]
  · intro i
    refine ⟨F (Sum.inr i), (hend _).1, (hend _).2.1, rfl, ?_⟩
    rw [hFT]
    exact (eT i).2
  · intro i j hij
    show (T.comp (compQ (dartPoint (n := n) F (Sum.inr (Sum.inr i))).1)
        (parD (dartPoint (n := n) F (Sum.inr (Sum.inr i))))).1 <
      (T.comp (compQ (dartPoint (n := n) F (Sum.inr (Sum.inr j))).1)
        (parD (dartPoint (n := n) F (Sum.inr (Sum.inr j))))).1
    rw [(hend _).2.2, (hend _).2.2, hFT, hFT]
    exact heT hij
  · intro e he
    refine ⟨eT.symm ⟨e, he⟩, ?_⟩
    show T.comp (compQ (dartPoint (n := n) F (Sum.inr (Sum.inr (eT.symm ⟨e, he⟩)))).1)
        (parD (dartPoint (n := n) F (Sum.inr (Sum.inr (eT.symm ⟨e, he⟩))))) = T.endPoint e
    rw [(hend _).2.2, hFT, Equiv.apply_symm_apply]
  · intro (d : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) hd
    have hd' : (dartPoint F d).2 = true := hd
    obtain ⟨q, hq⟩ : ∃ q, dartPoint F d = (q, true) := ⟨(dartPoint F d).1, Prod.ext rfl hd'⟩
    have hedge : dartPoint F (pointDart F (nextPoint σ (dartPoint F d))) = (σ q, false) := by
      rw [dartPoint_pointDart, hq]
      rfl
    obtain ⟨hc, δ, hδ, ⟨m, hm⟩, hfree⟩ := hσ q
    rw [mul_one] at hm
    -- on an arc the next marked point is reached before the end
    have harc : ∀ i, compQ q = Sum.inl i → parQ q + δ ≤ 1 := by
      intro i hi
      by_contra hlt
      rw [not_le] at hlt
      refine hfree (1 - parQ q) ⟨by linarith [(hIco q).2], by linarith⟩ (Sum.inr i)
        ((hcE i).trans hi.symm) ⟨-1, ?_⟩
      rw [hpE]
      push_cast
      ring
    have hfree' : ∀ θ ∈ Ioo 0 δ, proj (T.comp (compQ q) (parQ q + θ)) ∉ T.crossings := by
      intro θ hθ hcr
      obtain ⟨q', hq', m', hm'⟩ := hsurj (compQ q) (parQ q + θ)
        (fun i hi => ⟨by linarith [(hIco q).1, hθ.1], by linarith [harc i hi, hθ.2]⟩) hcr
      exact hfree θ hθ (Sum.inl q') hq' ⟨m', by rw [mul_one]; exact hm'⟩
    refine ⟨δ, hδ, ?_, ?_, ?_⟩
    · show compQ (dartPoint F (pointDart F (nextPoint σ (dartPoint F d)))).1 =
        compQ (dartPoint F d).1
      rw [hedge, hq]
      exact hc
    · show Sum.elim
        (fun _ => parD (dartPoint F (pointDart F (nextPoint σ (dartPoint F d)))) =
          parD (dartPoint F d) + δ)
        (fun _ => ∃ z : ℤ, parD (dartPoint F (pointDart F (nextPoint σ (dartPoint F d)))) -
          (parD (dartPoint F d) + δ) = z) (compQ (dartPoint F d).1)
      rw [hedge, hq, hDout]
      show Sum.elim (fun _ => parD (σ q, false) = parQ q + δ)
        (fun _ => ∃ z : ℤ, parD (σ q, false) - (parQ q + δ) = z) (compQ q)
      rcases hcq : compQ q with i | j
      · show parD (σ q, false) = parQ q + δ
        rcases hσq : σ q with q' | i'
        · rw [hDin]
          rw [hσq] at hm hc
          have h1 := hIco (Sum.inl q')
          have h2 := hpos q' i (hc.trans hcq)
          have h3 := harc i hcq
          have h4 := (hIco q).1
          have e1 : (-1 : ℝ) < m := by
            rw [← hm]
            linarith
          have e2 : (m : ℝ) < 1 := by
            rw [← hm]
            linarith [h1.2]
          have e3 : -1 < m := by exact_mod_cast e1
          have e4 : m < 1 := by exact_mod_cast e2
          have hm0 : m = 0 := by omega
          rw [hm0, Int.cast_zero] at hm
          linarith
        · rw [hDend]
          rw [hσq, hpE] at hm
          have h3 := harc i hcq
          have h4 := (hIco q).1
          have e1 : (-2 : ℝ) < m := by
            rw [← hm]
            linarith
          have e2 : (m : ℝ) < 0 := by
            rw [← hm]
            linarith
          have e3 : -2 < m := by exact_mod_cast e1
          have e4 : m < 0 := by exact_mod_cast e2
          have hm0 : m = -1 := by omega
          rw [hm0] at hm
          push_cast at hm
          linarith
      · show ∃ z : ℤ, parD (σ q, false) - (parQ q + δ) = z
        rcases hσq : σ q with q' | i'
        · rw [hDin]
          rw [hσq] at hm
          exact ⟨m, hm⟩
        · rw [hσq, hcE, hcq] at hc
          exact absurd hc Sum.inl_ne_inr
    · intro θ hθ
      show proj (T.comp (compQ (dartPoint F d).1) (parD (dartPoint F d) + θ)) ∉ T.crossings
      rw [hq, hDout]
      exact hfree' θ hθ

/-! ### The number of end points on a face -/

/-- The end points of a tangle on the bottom face are as many as the letters of its bottom word,
and those on the top face as many as the letters of its top word. -/
theorem card_ends_eq_length_words (T : TangleB k l) :
    Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = 0} = T.botWord.length ∧
      Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = T.height} = T.topWord.length := by
  classical
  constructor
  · rw [botWord, length_faceWord, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun e _ => ⟨fun h => ?_, fun h => ?_⟩)
    · refine ⟨fun ht => ?_, fun hf => Bool.noConfusion hf⟩
      have ht' : (T.endPoint e).2.2 = T.height := ht
      rw [h] at ht'
      exact absurd ht' T.height_pos.ne
    · rcases (T.endPoint_mem_endLines e).2.2.2 with h0 | h1
      · exact h0
      · exact Bool.noConfusion (h.1 h1)
  · rw [topWord, length_faceWord, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun e _ =>
      ⟨fun h => ⟨fun _ => rfl, fun _ => h⟩, fun h => h.2 rfl⟩)

/-- A tangle of height `1` whose end points are the integer points `1, …, j₀` of the bottom line
and `1, …, j₁` of the top line has `j₀` end points on the bottom face and `j₁` end points on the
top face. -/
theorem card_ends_of_range_endPoint (T : TangleB k l) (hh : T.height = 1) {j₀ j₁ : ℕ}
    (h : range T.endPoint =
      (fun i : ℕ => ((i : ℝ), (0 : ℝ), (0 : ℝ))) '' Icc 1 j₀ ∪
        (fun i : ℕ => ((i : ℝ), (0 : ℝ), (1 : ℝ))) '' Icc 1 j₁) :
    Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = 0} = j₀ ∧
      Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = T.height} = j₁ := by
  have key : ∀ (z : ℝ) (j : ℕ), T.endPoint '' {e | (T.endPoint e).2.2 = z} =
      (fun i : ℕ => ((i : ℝ), (0 : ℝ), z)) '' Icc 1 j →
      Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = z} = j := by
    intro z j hz
    have h1 : Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = z} =
        {e : Fin k × Bool | (T.endPoint e).2.2 = z}.ncard := Nat.card_coe_set_eq _
    have hinj : Function.Injective fun i : ℕ => ((i : ℝ), (0 : ℝ), z) := fun i i' hi =>
      Nat.cast_injective (congrArg Prod.fst hi)
    rw [h1, ← ncard_image_of_injective _ T.endPoint_injective, hz,
      ncard_image_of_injective _ hinj, ← Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc]
    omega
  constructor
  · apply key
    ext q
    constructor
    · rintro ⟨e, he, rfl⟩
      have hmem : T.endPoint e ∈ range T.endPoint := mem_range_self e
      rw [h] at hmem
      rcases hmem with hq | ⟨i, -, hi⟩
      · exact hq
      · rw [mem_ofPred_eq, ← hi] at he
        exact absurd he one_ne_zero
    · intro hq
      have hmem : q ∈ range T.endPoint := by
        rw [h]
        exact Or.inl hq
      obtain ⟨e, rfl⟩ := hmem
      obtain ⟨i, -, hi⟩ := hq
      exact ⟨e, by rw [mem_ofPred_eq, ← hi], rfl⟩
  · rw [hh]
    apply key
    ext q
    constructor
    · rintro ⟨e, he, rfl⟩
      have hmem : T.endPoint e ∈ range T.endPoint := mem_range_self e
      rw [h] at hmem
      rcases hmem with ⟨i, -, hi⟩ | hq
      · rw [mem_ofPred_eq, ← hi] at he
        exact absurd he zero_ne_one
      · exact hq
    · intro hq
      have hmem : q ∈ range T.endPoint := by
        rw [h]
        exact Or.inr hq
      obtain ⟨e, rfl⟩ := hmem
      obtain ⟨i, -, hi⟩ := hq
      exact ⟨e, by rw [mem_ofPred_eq, ← hi], rfl⟩

end TangleB
