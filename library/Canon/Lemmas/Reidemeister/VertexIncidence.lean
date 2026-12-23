/-
A projected polygonal configuration with exactly one vertex on an edge.
-/
import Canon.Lemmas.Reidemeister.EventVertexNear
import Canon.Lemmas.Reidemeister.IncidenceStable

/-!
# Configurations with a single vertex on an edge

A slide in general position (`Reidemeister.NiceSlide`) meets finitely many times at which the
projected configuration has exactly one incidence.  This file treats the times at which the
incidence is a projected vertex on a projected edge (`Reidemeister.IsVertexEvent`): the vertex
`next u`, at which the edge `u` arrives and the edge `next u` leaves, projects onto the edge `h`.
The edge `h` may be adjacent to one of the two edges at the vertex; these are the cases in which
two consecutive edges fold onto each other.  From the uniqueness of the incidence the file
derives, in all cases:

* no edge is vertical (`Reidemeister.IsVertexEvent.pdir_ne_zero`);
* the vertex lies in the interior of the edge (`Reidemeister.IsVertexEvent.exists_param`);
* a neighbour of the vertex that is not an end point of `h` does not lie on the line of `h`
  (`Reidemeister.IsVertexEvent.lineSide_ne_zero_in`,
  `Reidemeister.IsVertexEvent.lineSide_ne_zero_out`);
* all pairs of edges not involved in the event are stable
  (`Reidemeister.IsVertexEvent.pairStable`);
* two crossings lie at the same place of an edge only if `h` and one of the two edges at the
  vertex are involved (`Reidemeister.IsVertexEvent.of_xParam_eq`);
* along a slide that does not keep the incidence, the vertex passes from one side of the line of
  `h` to the other (`Reidemeister.IsVertexEvent.lineSide_mul_neg`).

The last point rests on the affine dependence on the time of the side of a projected vertex with
respect to a projected line along a slide (`Reidemeister.exists_lineSide_slideAt_eq`,
`Reidemeister.lineSide_slideAt_mul_neg`).
-/

open Set Filter Topology Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2))

/-- The configuration `v` is at a vertex event: it is embedded, the projected vertex `next u`
lies on the projected edge `h`, of which it is not an end point, this is the only incidence of a
projected vertex with a projected edge, and every point common to three projected edges lies on
`h` and on one of the two edges at the vertex. -/
structure IsVertexEvent (next : ι → ι) (v : ι → E) (u h : ι) : Prop where
  /-- The configuration is embedded. -/
  emb : IsEmbedded next v
  /-- The projected vertex lies on the projected edge. -/
  inc : VertexOnEdge next (fun a => π (v a)) (next u) h
  /-- There is no other incidence of a vertex with an edge. -/
  uniq : ∀ c e, VertexOnEdge next (fun a => π (v a)) c e → c = next u ∧ e = h
  /-- Every triple point involves the edge and one of the two edges at the vertex. -/
  triple : ∀ a b d, TriplePoint next (fun a => π (v a)) a b d → (a = h ∨ b = h ∨ d = h) ∧
    (a = next u ∨ next a = next u ∨ b = next u ∨ next b = next u ∨ d = next u ∨
      next d = next u)

variable {π} {next : ι → ι}

namespace IsVertexEvent

variable {v : ι → E} {u h : ι}

/-- At a vertex event no edge is a loop on one vertex. -/
theorem next_ne (hev : IsVertexEvent π next v u h) (a : ι) : next a ≠ a := fun e =>
  hev.emb.ne_next a (congrArg v e).symm

/-- At a vertex event no edge is vertical: a vertical edge would put each of its two end points
on a neighbouring edge. -/
theorem pdir_ne_zero (hev : IsVertexEvent π next v u h) (a : ι) : pdir π next v a ≠ 0 := by
  intro h0
  have e : π (v (next a)) = π (v a) := sub_eq_zero.mp h0
  have hv1 : VertexOnEdge next (fun a => π (v a)) a (next a) := by
    refine ⟨(hev.next_ne a).symm, (hev.emb.next_next_ne a).symm, ?_⟩
    show π (v a) ∈ segment ℝ (π (v (next a))) (π (v (next (next a))))
    rw [e]
    exact left_mem_segment ℝ _ _
  obtain ⟨rfl, -⟩ := hev.uniq _ _ hv1
  have hv2 : VertexOnEdge next (fun a => π (v a)) (next (next u)) u := by
    refine ⟨hev.emb.next_next_ne u, hev.next_ne (next u), ?_⟩
    show π (v (next (next u))) ∈ segment ℝ (π (v u)) (π (v (next u)))
    rw [e]
    exact right_mem_segment ℝ _ _
  exact hev.next_ne (next u) (hev.uniq _ _ hv2).1

/-- At a vertex event the vertex does not project to the start of the edge. -/
theorem map_ne_start [Finite ι] (hnext : Function.Injective next)
    (hev : IsVertexEvent π next v u h) : π (v (next u)) ≠ π (v h) := by
  intro e
  by_cases hh : h = next (next u)
  · exact hev.pdir_ne_zero (next u) (by rw [pdir, ← hh, e, sub_self])
  obtain ⟨e', he'⟩ := (Finite.injective_iff_surjective.mp hnext) h
  have hv : VertexOnEdge next (fun a => π (v a)) (next u) e' := by
    refine ⟨fun e1 => hh ?_, by rw [he']; exact hev.inc.1, ?_⟩
    · rw [e1, he']
    · show π (v (next u)) ∈ segment ℝ (π (v e')) (π (v (next e')))
      rw [he', e]
      exact right_mem_segment ℝ _ _
  have := (hev.uniq _ _ hv).2
  rw [this] at he'
  exact hev.next_ne h he'

/-- At a vertex event the vertex does not project to the end of the edge. -/
theorem map_ne_end (hnext : Function.Injective next) (hev : IsVertexEvent π next v u h) :
    π (v (next u)) ≠ π (v (next h)) := by
  intro e
  by_cases hh : next h = u
  · exact hev.pdir_ne_zero u (by rw [pdir, e, hh, sub_self])
  have hv : VertexOnEdge next (fun a => π (v a)) (next u) (next h) := by
    refine ⟨hev.inc.2.1, fun e1 => hh (hnext e1).symm, ?_⟩
    show π (v (next u)) ∈ segment ℝ (π (v (next h))) (π (v (next (next h))))
    rw [e]
    exact left_mem_segment ℝ _ _
  exact hev.next_ne h (hev.uniq _ _ hv).2

/-- At a vertex event the vertex projects to an interior point of the edge. -/
theorem exists_param [Finite ι] (hnext : Function.Injective next)
    (hev : IsVertexEvent π next v u h) :
    ∃ s ∈ Ioo (0 : ℝ) 1, π (v (next u)) = π (edgePoint next v h s) := by
  obtain ⟨s, hs, hs'⟩ := exists_map_edgePoint_eq_of_mem_segment v h hev.inc.2.2
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hs'.symm⟩
  · rintro rfl
    rw [edgePoint_zero] at hs'
    exact hev.map_ne_start hnext hs'.symm
  · rintro rfl
    rw [edgePoint_one] at hs'
    exact hev.map_ne_end hnext hs'.symm

/-- At a vertex event the start of the edge arriving at the vertex does not project onto the
line of the edge `h`, unless it is the end of `h`. -/
theorem lineSide_ne_zero_in [Finite ι] (hnext : Function.Injective next)
    (hev : IsVertexEvent π next v u h) (hin : next h ≠ u) : lineSide π next v h u ≠ 0 := by
  obtain ⟨s, hs, hm⟩ := hev.exists_param hnext
  rw [map_edgePoint] at hm
  have hc1 := hev.inc.1
  have hc2 := hev.inc.2.1
  have hd : pdir π next v h ≠ 0 := hev.pdir_ne_zero h
  have hnh : π (v (next h)) = π (v h) + pdir π next v h := by
    rw [pdir]
    abel
  intro h0
  obtain ⟨r, hr⟩ := exists_smul_eq_of_planeDet_eq_zero hd h0
  have hu : π (v u) = π (v h) + r • pdir π next v h := by
    rw [← hr]
    abel
  rcases segment_trichotomy (π (v h)) (pdir π next v h) hs r with h1 | h1 | h1
  · have hv : VertexOnEdge next (fun a => π (v a)) u h := by
      refine ⟨fun e => hc2 (congrArg next e), fun e => hin e.symm, ?_⟩
      show π (v u) ∈ segment ℝ (π (v h)) (π (v (next h)))
      rw [hu, hnh]
      exact h1
    exact hev.next_ne u (hev.uniq _ _ hv).1.symm
  · have hv : VertexOnEdge next (fun a => π (v a)) h u := by
      refine ⟨fun e => hc2 (congrArg next e).symm, hc1.symm, ?_⟩
      show π (v h) ∈ segment ℝ (π (v u)) (π (v (next u)))
      rw [hu, hm, segment_symm]
      exact h1
    exact hc1 (hev.uniq _ _ hv).1.symm
  · have hv : VertexOnEdge next (fun a => π (v a)) (next h) u := by
      refine ⟨hin, hc2.symm, ?_⟩
      show π (v (next h)) ∈ segment ℝ (π (v u)) (π (v (next u)))
      rw [hu, hm, hnh, segment_symm]
      exact h1
    exact hc2 (hev.uniq _ _ hv).1.symm

/-- At a vertex event the end of the edge leaving the vertex does not project onto the line of
the edge `h`, unless it is the start of `h`. -/
theorem lineSide_ne_zero_out [Finite ι] (hnext : Function.Injective next)
    (hev : IsVertexEvent π next v u h) (hout : h ≠ next (next u)) :
    lineSide π next v h (next (next u)) ≠ 0 := by
  obtain ⟨s, hs, hm⟩ := hev.exists_param hnext
  rw [map_edgePoint] at hm
  have hc1 := hev.inc.1
  have hc2 := hev.inc.2.1
  have hd : pdir π next v h ≠ 0 := hev.pdir_ne_zero h
  have hnh : π (v (next h)) = π (v h) + pdir π next v h := by
    rw [pdir]
    abel
  intro h0
  obtain ⟨r, hr⟩ := exists_smul_eq_of_planeDet_eq_zero hd h0
  have hw : π (v (next (next u))) = π (v h) + r • pdir π next v h := by
    rw [← hr]
    abel
  rcases segment_trichotomy (π (v h)) (pdir π next v h) hs r with h1 | h1 | h1
  · have hv : VertexOnEdge next (fun a => π (v a)) (next (next u)) h := by
      refine ⟨hout.symm, fun e => hc1 (hnext e), ?_⟩
      show π (v (next (next u))) ∈ segment ℝ (π (v h)) (π (v (next h)))
      rw [hw, hnh]
      exact h1
    exact hev.next_ne (next u) (hev.uniq _ _ hv).1
  · have hv : VertexOnEdge next (fun a => π (v a)) h (next u) := by
      refine ⟨hc1.symm, hout, ?_⟩
      show π (v h) ∈ segment ℝ (π (v (next u))) (π (v (next (next u))))
      rw [hw, hm]
      exact h1
    exact hc1 (hev.uniq _ _ hv).1.symm
  · have hv : VertexOnEdge next (fun a => π (v a)) (next h) (next u) := by
      refine ⟨hc2.symm, fun e => hc1 (hnext e).symm, ?_⟩
      show π (v (next h)) ∈ segment ℝ (π (v (next u))) (π (v (next (next u))))
      rw [hw, hm, hnh]
      exact h1
    exact hc2 (hev.uniq _ _ hv).1.symm

/-- At a vertex event every pair of edges not involved in the event is stable. -/
theorem pairStable (hnext : Function.Injective next) (hev : IsVertexEvent π next v u h)
    {a b : ι} (hE : ¬ VertexExc next u h a b) : PairStable π next v a b := by
  refine pairStable_of_not_vertexOnEdge hnext hev.emb (hev.pdir_ne_zero a) (hev.pdir_ne_zero b)
    (fun hv => ?_) (fun hv => ?_) (fun hv => ?_) (fun hv => ?_)
  · obtain ⟨e1, e2⟩ := hev.uniq _ _ hv
    exact hE (Or.inr (Or.inr (Or.inl ⟨e1, e2⟩)))
  · obtain ⟨e1, e2⟩ := hev.uniq _ _ hv
    exact hE (Or.inl ⟨hnext e1, e2⟩)
  · obtain ⟨e1, e2⟩ := hev.uniq _ _ hv
    exact hE (Or.inr (Or.inr (Or.inr ⟨e2, e1⟩)))
  · obtain ⟨e1, e2⟩ := hev.uniq _ _ hv
    exact hE (Or.inr (Or.inl ⟨e2, hnext e1⟩))

/-- At a vertex event two crossings lie at the same place of an edge only if the three edges
involved are the edge `h`, one of the two edges at the vertex, and a third edge. -/
theorem of_xParam_eq (hnext : Function.Injective next) (hev : IsVertexEvent π next v u h)
    {a b c : ι} (hb : Crosses π next v a b) (hc : Crosses π next v a c) (hbc : b ≠ c)
    (heq : xParam π next v a b = xParam π next v a c) :
    (a = h ∨ b = h ∨ c = h) ∧
      (a = u ∨ a = next u ∨ b = u ∨ b = next u ∨ c = u ∨ c = next u) := by
  obtain ⟨hh, hcu⟩ := hev.triple a b c (triplePoint_of_xParam_eq hb hc hbc heq)
  refine ⟨hh, ?_⟩
  rcases hcu with e | e | e | e | e | e
  · exact Or.inr (Or.inl e)
  · exact Or.inl (hnext e)
  · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  · exact Or.inr (Or.inr (Or.inl (hnext e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hnext e)))))

end IsVertexEvent

/-! ### Slides: affine dependence on the time -/

/-- The projection of a vertex of a slide at time `τ`: the moving vertex has moved by `τ` times
the projected displacement, the other vertices have not moved. -/
theorem map_slideAt [DecidableEq ι] (v : ι → E) (m : ι) (p : E) (τ : ℝ) (a : ι) :
    π (slideAt v m p τ a) = π (v a) + (τ * if a = m then 1 else 0) • (π p - π (v m)) := by
  by_cases h : a = m
  · subst h
    rw [slideAt_self, if_pos rfl, mul_one, map_add, map_smul, map_smul, sub_smul, one_smul,
      smul_sub]
    abel
  · rw [slideAt_of_ne v h, if_neg h, mul_zero, zero_smul, add_zero]

/-- Every vertex of a slide depends continuously on the time. -/
theorem continuous_slideAt [DecidableEq ι] (v : ι → E) (m : ι) (p : E) (a : ι) :
    Continuous fun τ : ℝ => slideAt v m p τ a := by
  by_cases h : a = m
  · subst h
    simp only [slideAt_self]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  · simp only [slideAt_of_ne v h]
    exact continuous_const

/-- Along a slide the side of a projected vertex with respect to the line of a projected edge is
an affine function of the time. -/
theorem exists_lineSide_slideAt_eq [DecidableEq ι] (v : ι → E) (m : ι) (p : E) (h c : ι) :
    ∃ α β : ℝ, ∀ τ, lineSide π next (slideAt v m p τ) h c = α + β * τ := by
  set D := π p - π (v m) with hD
  set b : ι → ℝ := fun a => if a = m then 1 else 0 with hb
  refine ⟨lineSide π next v h c, (b c - b h) * planeDet (pdir π next v h) D +
    (b (next h) - b h) * planeDet D (π (v c) - π (v h)), fun τ => ?_⟩
  have e1 : pdir π next (slideAt v m p τ) h =
      pdir π next v h + (τ * (b (next h) - b h)) • D := by
    rw [pdir, map_slideAt, map_slideAt, pdir, mul_sub, sub_smul]
    abel
  have e2 : π (slideAt v m p τ c) - π (slideAt v m p τ h) =
      (π (v c) - π (v h)) + (τ * (b c - b h)) • D := by
    rw [map_slideAt, map_slideAt, mul_sub, sub_smul]
    abel
  rw [lineSide, e1, e2, planeDet_add_left, planeDet_add_right, planeDet_add_right,
    planeDet_smul_left, planeDet_smul_left, planeDet_smul_right, planeDet_smul_right,
    planeDet_self, lineSide]
  ring

/-- An affine function of the time that vanishes at the time `e` and has nonzero slope takes
values of opposite signs before and after `e`. -/
theorem affine_mul_neg {α β e : ℝ} (h0 : α + β * e = 0) (hβ : β ≠ 0) {s t : ℝ} (hs : s < e)
    (ht : e < t) : (α + β * s) * (α + β * t) < 0 := by
  have hα : α = -β * e := by linarith
  have e1 : (α + β * s) * (α + β * t) = β ^ 2 * ((s - e) * (t - e)) := by
    rw [hα]
    ring
  rw [e1]
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos (by linarith) (by linarith))

/-- If the side of a projected vertex with respect to a projected line vanishes at the time `e` of
a slide and does not vanish at some other time, then it has opposite signs at any two times
before and after `e`. -/
theorem lineSide_slideAt_mul_neg [DecidableEq ι] (v : ι → E) (m : ι) (p : E) (h c : ι) {e τ₁ : ℝ}
    (h0 : lineSide π next (slideAt v m p e) h c = 0)
    (h1 : lineSide π next (slideAt v m p τ₁) h c ≠ 0) {s t : ℝ} (hs : s < e) (ht : e < t) :
    lineSide π next (slideAt v m p s) h c * lineSide π next (slideAt v m p t) h c < 0 := by
  obtain ⟨α, β, hf⟩ := exists_lineSide_slideAt_eq (π := π) (next := next) v m p h c
  rw [hf] at h0 h1
  rw [hf, hf]
  refine affine_mul_neg h0 ?_ hs ht
  rintro rfl
  apply h1
  linarith

/-- Near a configuration in which the vertex `c` projects to an interior point of the projected
edge `h`, whenever this vertex projects onto the line of `h` it projects onto the edge `h`
itself. -/
theorem eventually_mem_segment_of_lineSide_eq_zero {X : Type*} [TopologicalSpace X]
    {v : X → ι → E} {x₀ : X} (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {c h : ι} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hm : π (v x₀ c) = π (edgePoint next (v x₀) h s))
    (hd : pdir π next (v x₀) h ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, lineSide π next (v x) h c = 0 →
      π (v x c) ∈ segment ℝ (π (v x h)) (π (v x (next h))) := by
  have hN0 : planeDot (pdir π next (v x₀) h) (pdir π next (v x₀) h) ≠ 0 := fun h0 =>
    hd (planeDot_self_eq_zero h0)
  have cd : ContinuousAt (fun x => pdir π next (v x) h) x₀ := continuousAt_pdir hv h
  have cq : ContinuousAt (fun x => π (v x c) - π (v x h)) x₀ :=
    (π.continuous.continuousAt.comp (hv c)).sub (π.continuous.continuousAt.comp (hv h))
  have cN := continuousAt_planeDot_comp cd cd
  have cρ : ContinuousAt (fun x => planeDot (π (v x c) - π (v x h)) (pdir π next (v x) h) /
      planeDot (pdir π next (v x) h) (pdir π next (v x) h)) x₀ :=
    (continuousAt_planeDot_comp cq cd).div cN hN0
  have hρ0 : planeDot (π (v x₀ c) - π (v x₀ h)) (pdir π next (v x₀) h) /
      planeDot (pdir π next (v x₀) h) (pdir π next (v x₀) h) = s := by
    rw [hm, map_edgePoint, add_sub_cancel_left, planeDot_smul_left, mul_div_assoc,
      div_self hN0, mul_one]
  have E1 := cρ.eventually (isOpen_Ioo.mem_nhds (by beta_reduce; rw [hρ0]; exact hs))
  have E2 := cN.eventually_ne hN0
  filter_upwards [E1, E2] with x h1 h2 h0
  have hdx : pdir π next (v x) h ≠ 0 := by
    intro h3
    apply h2
    rw [h3]
    simp [planeDot]
  obtain ⟨r, hr⟩ := exists_smul_eq_of_planeDet_eq_zero hdx h0
  have h1' : r ∈ Ioo (0 : ℝ) 1 := by
    have e : planeDot (π (v x c) - π (v x h)) (pdir π next (v x) h) /
        planeDot (pdir π next (v x) h) (pdir π next (v x) h) = r := by
      rw [hr, planeDot_smul_left, mul_div_assoc, div_self h2, mul_one]
    rw [← e]
    exact h1
  have e : π (v x c) = π (edgePoint next (v x) h r) := by
    rw [map_edgePoint, ← hr]
    abel
  rw [e]
  exact map_edgePoint_mem_segment (v x) h ⟨h1'.1.le, h1'.2.le⟩

/-- Suppose that at the time `τ₀` of a slide the configuration is at a vertex event, and that at
times arbitrarily close to `τ₀` the vertex does not project onto the edge.  Then at any two times
before and after `τ₀` the projected vertex lies on opposite sides of the line of the projected
edge. -/
theorem IsVertexEvent.lineSide_mul_neg [DecidableEq ι] [Finite ι]
    (hnext : Function.Injective next) (v : ι → E) (m : ι) (p : E) {τ₀ : ℝ} {u h : ι}
    (hev : IsVertexEvent π next (slideAt v m p τ₀) u h)
    (hfree : ∃ᶠ τ in 𝓝 τ₀, ¬ VertexOnEdge next (fun a => π (slideAt v m p τ a)) (next u) h)
    {s t : ℝ} (hs : s < τ₀) (ht : τ₀ < t) :
    lineSide π next (slideAt v m p s) h (next u) *
      lineSide π next (slideAt v m p t) h (next u) < 0 := by
  obtain ⟨s₀, hs₀, hm⟩ := hev.exists_param hnext
  have hv : ∀ a, ContinuousAt (fun τ => slideAt v m p τ a) τ₀ := fun a =>
    (continuous_slideAt v m p a).continuousAt
  have EV := eventually_mem_segment_of_lineSide_eq_zero hv hs₀ hm (hev.pdir_ne_zero h)
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := (hfree.and_eventually EV).exists
  have hne : lineSide π next (slideAt v m p τ₁) h (next u) ≠ 0 := fun h0 =>
    hτ₁ ⟨hev.inc.1, hev.inc.2.1, hτ₁' h0⟩
  have h0 : lineSide π next (slideAt v m p τ₀) h (next u) = 0 := (lineSide_of_end _ hm).1
  exact lineSide_slideAt_mul_neg v m p h (next u) h0 hne hs ht

/-- A property that holds at all times of the unit interval outside a finite set holds at times
arbitrarily close to any interior time. -/
theorem frequently_of_forall_notMem_finset {P : ℝ → Prop} (T : Finset ℝ) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) (h : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T → P τ) : ∃ᶠ τ in 𝓝 τ₀, P τ := by
  have hT : ∀ᶠ τ in 𝓝[≠] τ₀, τ ∉ T := by
    have hfin : ((T : Set ℝ) \ {τ₀}).Finite := T.finite_toSet.subset Set.sdiff_subset
    have hmem : ((T : Set ℝ) \ {τ₀})ᶜ ∈ 𝓝 τ₀ := hfin.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with τ h1 h2 hτ
    exact h1 ⟨hτ, h2⟩
  have hI : ∀ᶠ τ in 𝓝[≠] τ₀, τ ∈ Icc (0 : ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hτ₀.1 hτ₀.2)
  exact ((hI.and hT).mono fun τ hτ => h τ hτ.1 hτ.2).frequently.filter_mono nhdsWithin_le_nhds

end Reidemeister
