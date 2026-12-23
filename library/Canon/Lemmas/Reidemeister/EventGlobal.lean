/-
Persistence of the crossing pattern of a polygonal configuration near a configuration that is
regular except for a few pairs of edges.
-/
import Canon.Lemmas.Reidemeister.EdgeStability

/-!
# Persistence of the crossing pattern away from an event

At the finitely many times of a slide at which the projection of the moving polygon is not
regular, only a few pairs of edges are involved in the failure.  This file records what happens
to all the other pairs.

* `Reidemeister.PairStable`: a pair of edges is in one of the positions that persist under small
  motions: the two edges cross, or have disjoint projections, or they are one edge that is not
  vertical, or consecutive edges that do not fold back.
* `Reidemeister.eventually_persist`: near a configuration all of whose pairs of edges outside a
  set of exceptional pairs are stable, and which has no two crossings at the same place of an
  edge, the crossings of the non-exceptional pairs, their order along each edge, their upper
  strands and their signs are those of that configuration.
-/

open Set Filter Topology Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

/-- The pair of edges `a`, `b` is in a position that persists under small motions of the
configuration: the projected edges cross, or they are disjoint, or `a = b` is one edge that is
not vertical, or the two edges are consecutive and do not fold back onto each other. -/
def PairStable (next : ι → ι) (v : ι → E) (a b : ι) : Prop :=
  Crosses π next v a b ∨ ProjDisjoint π next v a b ∨ (a = b ∧ pdir π next v a ≠ 0) ∨
    (next a = b ∧ NoFold π next v a) ∨ (next b = a ∧ NoFold π next v b)

variable {π z} {next : ι → ι}

/-- A stable pair is a regular pair. -/
theorem PairStable.pairRegular {v : ι → E} {a b : ι} (h : PairStable π next v a b) :
    PairRegular π next v a b := by
  rcases h with h | h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact h.pairRegular
  · exact h.pairRegular
  · exact pairRegular_self h
  · exact h.pairRegular
  · exact h.pairRegular.symm

/-- Every pair of edges of a configuration with regular projection is stable. -/
theorem ProjRegular.pairStable {v : ι → E} (hnext : Function.Injective next)
    (h : ProjRegular π next v) (a b : ι) : PairStable π next v a b := by
  by_cases hab : a = b
  · exact Or.inr (Or.inr (Or.inl ⟨hab, h.pdir_ne_zero a⟩))
  by_cases h1 : next a = b
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h.noFold a⟩)))
  by_cases h2 : next b = a
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h.noFold b⟩)))
  rcases h.crosses_or_projDisjoint hnext hab h1 h2 with hc | hd
  · exact Or.inl hc
  · exact Or.inr (Or.inl hd)

section Family

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- A stable pair of edges stays stable, and crosses or not as before, in all nearby
configurations of a continuous family. -/
theorem PairStable.eventually (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a b : ι}
    (h : PairStable π next (v x₀) a b) :
    ∀ᶠ x in 𝓝 x₀, PairStable π next (v x) a b ∧
      (Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) := by
  rcases h with hc | hd | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · filter_upwards [hc.eventually hv] with x hx
    exact ⟨Or.inl hx, iff_of_true hx hc⟩
  · filter_upwards [hd.eventually hv] with x hx
    exact ⟨Or.inr (Or.inl hx), iff_of_false hx.not_crosses hd.not_crosses⟩
  · filter_upwards [eventually_pdir_ne_zero hv h] with x hx
    exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)),
      iff_of_false (not_crosses_self _ _) (not_crosses_self _ _)⟩
  · filter_upwards [h.eventually hv] with x hx
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))),
      iff_of_false (not_crosses_next _ _) (not_crosses_next _ _)⟩
  · filter_upwards [h.eventually hv] with x hx
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩))),
      iff_of_false (fun hc => not_crosses_next _ _ hc.symm)
        (fun hc => not_crosses_next _ _ hc.symm)⟩

/-- **Persistence away from an event.**  Let `v x₀` be an embedded configuration of a continuous
family in which every pair of edges outside a set `Exc` of exceptional pairs is stable, and in
which no two crossings lie at the same place of an edge.  Then in all configurations `v x` near
`v x₀`:

* the non-exceptional pairs are stable and cross exactly when they cross in `v x₀`;
* two crossings of `v x₀` on one edge keep their order;
* every crossing of `v x₀` keeps its upper strand and its sign. -/
theorem eventually_persist [Finite ι] (hv : ∀ a, ContinuousAt (fun x => v x a) x₀)
    (hπz : ∀ x y : E, π x = π y → z x = z y → x = y) (hemb : IsEmbedded next (v x₀))
    (Exc : ι → ι → Prop) (hst : ∀ a b, ¬ Exc a b → PairStable π next (v x₀) a b)
    (htr : ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c → b ≠ c →
      xParam π next (v x₀) a b ≠ xParam π next (v x₀) a c) :
    ∀ᶠ x in 𝓝 x₀,
      (∀ a b, ¬ Exc a b → PairStable π next (v x) a b ∧
        (Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b)) ∧
      (∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
        (xParam π next (v x) a b < xParam π next (v x) a c ↔
          xParam π next (v x₀) a b < xParam π next (v x₀) a c)) ∧
      (∀ a b, Crosses π next (v x₀) a b →
        (0 < gap π z next (v x) a b ↔ 0 < gap π z next (v x₀) a b)) ∧
      ∀ a b, Crosses π next (v x₀) a b →
        (0 < planeDet (pdir π next (v x) a) (pdir π next (v x) b) ↔
          0 < planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b)) := by
  have e1 : ∀ᶠ x in 𝓝 x₀, ∀ a b, ¬ Exc a b → PairStable π next (v x) a b ∧
      (Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hE : Exc a b
    · exact Eventually.of_forall fun x hE' => absurd hE hE'
    · filter_upwards [(hst a b hE).eventually hv] with x hx _
      exact hx
  have e2 : ∀ᶠ x in 𝓝 x₀, ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
      (xParam π next (v x) a b < xParam π next (v x) a c ↔
        xParam π next (v x₀) a b < xParam π next (v x₀) a c) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun c => ?_
    by_cases hb : Crosses π next (v x₀) a b
    swap
    · exact Eventually.of_forall fun x hb' => absurd hb' hb
    by_cases hc : Crosses π next (v x₀) a c
    swap
    · exact Eventually.of_forall fun x _ hc' => absurd hc' hc
    by_cases hbc : b = c
    · subst hbc
      exact Eventually.of_forall fun x _ _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
    rcases (htr a b c hb hc hbc).lt_or_gt with hlt | hgt
    · filter_upwards [eventually_xParam_lt hv hb.1 hc.1 hlt] with x hx _ _
      exact iff_of_true hx hlt
    · filter_upwards [eventually_xParam_lt hv hc.1 hb.1 hgt] with x hx _ _
      exact iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hgt.le)
  have e3 : ∀ᶠ x in 𝓝 x₀, ∀ a b, Crosses π next (v x₀) a b →
      (0 < gap π z next (v x) a b ↔ 0 < gap π z next (v x₀) a b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : Crosses π next (v x₀) a b
    · filter_upwards [eventually_pos_iff_of_ne_zero (continuousAt_gap hv hc.1)
        (hc.gap_ne_zero hπz hemb)] with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have e4 : ∀ᶠ x in 𝓝 x₀, ∀ a b, Crosses π next (v x₀) a b →
      (0 < planeDet (pdir π next (v x) a) (pdir π next (v x) b) ↔
        0 < planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b)) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : Crosses π next (v x₀) a b
    · filter_upwards [eventually_pos_iff_of_ne_zero (continuousAt_planeDet_pdir hv a b) hc.1]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Family

end Reidemeister
