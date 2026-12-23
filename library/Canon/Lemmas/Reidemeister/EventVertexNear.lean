/-
The vertex event of a moving polygon, with the whole crossing pattern: what all configurations
near the event have in common.
-/
import Canon.Lemmas.Reidemeister.EventGlobal
import Canon.Lemmas.Reidemeister.EventVertex

/-!
# The crossing pattern near a vertex event

Let `v x₀` be a configuration of a continuous family in which the vertex `next u` projects to an
interior point of the projected edge `h`, and which is otherwise in general position.  The
structure `Reidemeister.VertexNear` lists what a configuration `w` near `v x₀` satisfies:

* all pairs of edges other than `(u, h)` and `(next u, h)` cross exactly when they cross in
  `v x₀`, with the same order along each edge, the same upper strands and the same signs;
* the edge `u` crosses `h` exactly when the vertex lies on the side of the line of `h` opposite
  to the start of `u`, and the edge `next u` crosses `h` exactly when the vertex lies on the side
  opposite to the end of `next u`;
* such a crossing is the last one on `u`, respectively the first one on `next u`, and on `h` it
  takes, among the other crossings of `h`, the place of the vertex;
* the upper strand and the sign of such a crossing are determined by `v x₀`.

`Reidemeister.eventually_vertexNear` proves that all configurations of the family near `v x₀`
satisfy this.  Comparing two such configurations with the vertex on different sides of the line
of `h` gives the change of the pattern at the event: two crossings with the same upper strand
and opposite signs appear next to each other, or one crossing passes from the edge `u` to the
edge `next u`.
-/

open Set Filter Topology Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

/-- The ordered pairs of edges involved in the event in which the vertex `next u` passes through
the edge `h`: the pairs `(u, h)` and `(next u, h)` and their transposes. -/
def VertexExc (next : ι → ι) (u h a b : ι) : Prop :=
  (a = u ∧ b = h) ∨ (a = h ∧ b = u) ∨ (a = next u ∧ b = h) ∨ (a = h ∧ b = next u)

/-- The configuration `w` is near the configuration `v₀`, in which the vertex `next u` projects
to the point of parameter `s` of the projected edge `h`: the crossing pattern of `w` is that of
`v₀` except for the pairs `(u, h)` and `(next u, h)`, whose crossings are governed by the side of
the vertex with respect to the line of `h`. -/
structure VertexNear (next : ι → ι) (v₀ w : ι → E) (u h : ι) (s : ℝ) : Prop where
  /-- The pairs not involved in the event are stable. -/
  stable : ∀ a b, ¬ VertexExc next u h a b → PairStable π next w a b
  /-- The pairs not involved in the event cross as in `v₀`. -/
  cross : ∀ a b, ¬ VertexExc next u h a b → (Crosses π next w a b ↔ Crosses π next v₀ a b)
  /-- The crossings of `v₀` keep their order along each edge. -/
  before : ∀ a b c, Crosses π next v₀ a b → Crosses π next v₀ a c →
    (xParam π next w a b < xParam π next w a c ↔ xParam π next v₀ a b < xParam π next v₀ a c)
  /-- The crossings of `v₀` keep their upper strands. -/
  over : ∀ a b, Crosses π next v₀ a b → (0 < gap π z next w a b ↔ 0 < gap π z next v₀ a b)
  /-- The crossings of `v₀` keep their signs. -/
  left : ∀ a b, Crosses π next v₀ a b →
    (0 < planeDet (pdir π next w a) (pdir π next w b) ↔
      0 < planeDet (pdir π next v₀ a) (pdir π next v₀ b))
  /-- The edge arriving at the vertex crosses `h` when the vertex is beyond the line of `h`. -/
  cross_in : Crosses π next w u h ↔ lineSide π next v₀ h u * lineSide π next w h (next u) < 0
  /-- The edge leaving the vertex crosses `h` when the vertex is beyond the line of `h`. -/
  cross_out : Crosses π next w (next u) h ↔
    lineSide π next w h (next u) * lineSide π next v₀ h (next (next u)) < 0
  /-- The side of the start of the arriving edge is that of `v₀`. -/
  side_in : 0 < lineSide π next w h u * lineSide π next v₀ h u
  /-- The side of the end of the leaving edge is that of `v₀`. -/
  side_out : 0 < lineSide π next w h (next (next u)) * lineSide π next v₀ h (next (next u))
  /-- The crossing with `h` comes last on the arriving edge. -/
  last : ∀ d, Crosses π next v₀ u d → xParam π next w u d < xParam π next w u h
  /-- The crossing with `h` comes first on the leaving edge. -/
  first : ∀ d, Crosses π next v₀ (next u) d →
    xParam π next w (next u) h < xParam π next w (next u) d
  /-- On `h`, the crossing with the arriving edge lies where the vertex was. -/
  place_in : ∀ d, Crosses π next v₀ h d →
    (xParam π next w h d < xParam π next w h u ↔ xParam π next v₀ h d < s) ∧
      (xParam π next w h u < xParam π next w h d ↔ s < xParam π next v₀ h d)
  /-- On `h`, the crossing with the leaving edge lies where the vertex was. -/
  place_out : ∀ d, Crosses π next v₀ h d →
    (xParam π next w h d < xParam π next w h (next u) ↔ xParam π next v₀ h d < s) ∧
      (xParam π next w h (next u) < xParam π next w h d ↔ s < xParam π next v₀ h d)
  /-- The upper strand of the crossing of the arriving edge with `h`. -/
  over_in : 0 < gap π z next w u h * (z (v₀ (next u)) - z (edgePoint next v₀ h s))
  /-- The upper strand of the crossing of the leaving edge with `h`. -/
  over_out : 0 < gap π z next w (next u) h * (z (v₀ (next u)) - z (edgePoint next v₀ h s))
  /-- The sign of the crossing of the arriving edge with `h`. -/
  left_in : 0 < planeDet (pdir π next w u) (pdir π next w h) * lineSide π next v₀ h u
  /-- The sign of the crossing of the leaving edge with `h`. -/
  left_out : planeDet (pdir π next w (next u)) (pdir π next w h) *
    lineSide π next v₀ h (next (next u)) < 0

variable {π z} {next : ι → ι}

/-- If the vertex `m` projects to the point of parameter `s` of the projected edge `h`, and the
edge leaving `m` forms a regular pair with an edge `d` that crosses `h`, then `d` does not cross
`h` at the parameter `s`. -/
theorem xParam_ne_of_pairRegular {v : ι → E} {m h d : ι} {s : ℝ}
    (hm : π (v m) = π (edgePoint next v h s)) (hc : Crosses π next v h d)
    (hreg : PairRegular π next v m d) : xParam π next v h d ≠ s := by
  intro heq
  have e := hc.map_edgePoint_eq
  rw [heq] at e
  have e' : π (edgePoint next v m 0) = π (edgePoint next v d (xParam π next v d h)) := by
    rw [edgePoint_zero, hm, e]
  rcases hreg 0 ⟨le_rfl, zero_lt_one⟩ _ ⟨hc.2.2.1.le, hc.2.2.2⟩ e' with ⟨-, h0⟩ | hcr
  · exact hc.2.2.1.ne h0
  · have := (xParam_of_map_edgePoint_eq hcr.1 e').1
    exact hcr.2.1.1.ne this

/-- If a vertex `next u` projects to an interior point of the projected edge `h` and the start of
the edge `u` does not project onto the line of `h`, then `h` is neither `u` nor `next u`. -/
theorem ne_of_vertex_on_edge {v : ι → E} {u h : ι} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next u)) = π (edgePoint next v h s)) (hu : lineSide π next v h u ≠ 0) :
    h ≠ u ∧ h ≠ next u := by
  constructor
  · rintro rfl
    exact hu (lineSide_self v h)
  · rintro rfl
    rw [map_edgePoint] at hm
    have h0 : s • pdir π next v (next u) = 0 := by
      have := hm
      nth_rewrite 1 [← add_zero (π (v (next u)))] at this
      exact (add_left_cancel this).symm
    have h1 : pdir π next v (next u) = 0 := (smul_eq_zero.mp h0).resolve_left hs.1.ne'
    apply hu
    rw [lineSide, h1, planeDet_zero_left]

section Family

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- **The crossing pattern near a vertex event.**  Let `v x₀` be an embedded configuration of a
continuous family in which the vertex `next u` projects to an interior point of the projected
edge `h`, the other end points of the two edges at this vertex do not project onto the line of
`h`, every pair of edges other than `(u, h)` and `(next u, h)` is stable, and no two crossings
lie at the same place of an edge.  Then all configurations of the family near `v x₀` are near it
in the sense of `Reidemeister.VertexNear`. -/
theorem eventually_vertexNear [Finite ι] (hv : ∀ a, ContinuousAt (fun x => v x a) x₀)
    (hπz : ∀ x y : E, π x = π y → z x = z y → x = y) (hemb : IsEmbedded next (v x₀))
    {u h : ι} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm : π (v x₀ (next u)) = π (edgePoint next (v x₀) h s))
    (hu : lineSide π next (v x₀) h u ≠ 0)
    (hw : lineSide π next (v x₀) h (next (next u)) ≠ 0)
    (hst : ∀ a b, ¬ VertexExc next u h a b → PairStable π next (v x₀) a b)
    (htr : ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c → b ≠ c →
      xParam π next (v x₀) a b ≠ xParam π next (v x₀) a c) :
    ∀ᶠ x in 𝓝 x₀, VertexNear π z next (v x₀) (v x) u h s := by
  obtain ⟨hhu, hhm⟩ := ne_of_vertex_on_edge hs hm hu
  obtain ⟨dIn, pIn1, pIn2⟩ := xParam_of_end (v x₀) hm hu
  obtain ⟨dOut, pOut1, pOut2⟩ := xParam_of_start (v x₀) hm hw
  have hdIn : planeDet (pdir π next (v x₀) u) (pdir π next (v x₀) h) ≠ 0 := by
    rw [dIn]; exact hu
  have hdOut : planeDet (pdir π next (v x₀) (next u)) (pdir π next (v x₀) h) ≠ 0 := by
    rw [dOut]; exact neg_ne_zero.mpr hw
  have hdIn' : planeDet (pdir π next (v x₀) h) (pdir π next (v x₀) u) ≠ 0 := by
    rw [planeDet_swap]; exact neg_ne_zero.mpr hdIn
  have hdOut' : planeDet (pdir π next (v x₀) h) (pdir π next (v x₀) (next u)) ≠ 0 := by
    rw [planeDet_swap]; exact neg_ne_zero.mpr hdOut
  have hg : z (v x₀ (next u)) - z (edgePoint next (v x₀) h s) ≠ 0 :=
    sub_ne_zero.mpr (height_ne_of_isEmbedded hπz hemb hs hm)
  -- the pairs not involved in the event
  have P := eventually_persist (z := z) hv hπz hemb (VertexExc next u h) hst htr
  -- the two edges at the vertex
  have C1 := eventually_crosses_iff_of_end hv hs hm hu
  have C2 := eventually_crosses_iff_of_start hv hs hm hw
  have S1 : ∀ᶠ x in 𝓝 x₀, 0 < lineSide π next (v x) h u * lineSide π next (v x₀) h u :=
    ((continuousAt_lineSide (π := π) (next := next) hv h u).mul continuousAt_const).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hu))
  have S2 : ∀ᶠ x in 𝓝 x₀, 0 < lineSide π next (v x) h (next (next u)) *
      lineSide π next (v x₀) h (next (next u)) :=
    ((continuousAt_lineSide (π := π) (next := next) hv h (next (next u))).mul
      continuousAt_const).eventually (Ioi_mem_nhds (mul_self_pos.mpr hw))
  have L1 : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) u d →
      xParam π next (v x) u d < xParam π next (v x) u h := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) u d
    · filter_upwards [eventually_xParam_lt hv hc.1 hdIn (by rw [pIn1]; exact hc.2.1.2)]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have F1 : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) (next u) d →
      xParam π next (v x) (next u) h < xParam π next (v x) (next u) d := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) (next u) d
    · filter_upwards [eventually_xParam_lt hv hdOut hc.1 (by rw [pOut1]; exact hc.2.1.1)]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  -- a crossing of `h` with another edge does not lie at the vertex
  have hne : ∀ d, Crosses π next (v x₀) h d → xParam π next (v x₀) h d ≠ s := by
    intro d hc
    refine xParam_ne_of_pairRegular hm hc (hst (next u) d ?_).pairRegular
    have hdh : d ≠ h := fun e => not_crosses_self (v x₀) h (e ▸ hc)
    rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩)
    · exact hdh e
    · exact hhm e.symm
    · exact hdh e
    · exact hhm e.symm
  have A1 : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) h d →
      (xParam π next (v x) h d < xParam π next (v x) h u ↔ xParam π next (v x₀) h d < s) ∧
        (xParam π next (v x) h u < xParam π next (v x) h d ↔ s < xParam π next (v x₀) h d) := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) h d
    · rcases (hne d hc).lt_or_gt with hlt | hgt
      · filter_upwards [eventually_xParam_lt hv hc.1 hdIn' (by rw [pIn2]; exact hlt)] with x hx _
        exact ⟨iff_of_true hx hlt, iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hlt.le)⟩
      · filter_upwards [eventually_xParam_lt hv hdIn' hc.1 (by rw [pIn2]; exact hgt)] with x hx _
        exact ⟨iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hgt.le), iff_of_true hx hgt⟩
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have A2 : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) h d →
      (xParam π next (v x) h d < xParam π next (v x) h (next u) ↔
          xParam π next (v x₀) h d < s) ∧
        (xParam π next (v x) h (next u) < xParam π next (v x) h d ↔
          s < xParam π next (v x₀) h d) := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) h d
    · rcases (hne d hc).lt_or_gt with hlt | hgt
      · filter_upwards [eventually_xParam_lt hv hc.1 hdOut' (by rw [pOut2]; exact hlt)]
          with x hx _
        exact ⟨iff_of_true hx hlt, iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hlt.le)⟩
      · filter_upwards [eventually_xParam_lt hv hdOut' hc.1 (by rw [pOut2]; exact hgt)]
          with x hx _
        exact ⟨iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hgt.le), iff_of_true hx hgt⟩
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have O1 : ∀ᶠ x in 𝓝 x₀, 0 < gap π z next (v x) u h *
      (z (v x₀ (next u)) - z (edgePoint next (v x₀) h s)) :=
    ((tendsto_gap_of_end (z := z) hv hm hu).mul_const _).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hg))
  have O2 : ∀ᶠ x in 𝓝 x₀, 0 < gap π z next (v x) (next u) h *
      (z (v x₀ (next u)) - z (edgePoint next (v x₀) h s)) :=
    ((tendsto_gap_of_start (z := z) hv hm hw).mul_const _).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hg))
  have D1 : ∀ᶠ x in 𝓝 x₀, 0 < planeDet (pdir π next (v x) u) (pdir π next (v x) h) *
      lineSide π next (v x₀) h u := by
    have hc : ContinuousAt (fun x => planeDet (pdir π next (v x) u) (pdir π next (v x) h) *
        lineSide π next (v x₀) h u) x₀ :=
      (continuousAt_planeDet_pdir (π := π) (next := next) hv u h).mul continuousAt_const
    refine hc.eventually (Ioi_mem_nhds ?_)
    beta_reduce
    rw [dIn]
    exact mul_self_pos.mpr hu
  have D2 : ∀ᶠ x in 𝓝 x₀, planeDet (pdir π next (v x) (next u)) (pdir π next (v x) h) *
      lineSide π next (v x₀) h (next (next u)) < 0 := by
    have hc : ContinuousAt (fun x =>
        planeDet (pdir π next (v x) (next u)) (pdir π next (v x) h) *
          lineSide π next (v x₀) h (next (next u))) x₀ :=
      (continuousAt_planeDet_pdir (π := π) (next := next) hv (next u) h).mul continuousAt_const
    refine hc.eventually (Iio_mem_nhds ?_)
    beta_reduce
    rw [dOut]
    have := mul_self_pos.mpr hw
    linarith
  filter_upwards [P, C1, C2, S1, S2, L1, F1, A1, A2, O1, O2, D1, D2]
    with x hP hC1 hC2 hS1 hS2 hL1 hF1 hA1 hA2 hO1 hO2 hD1 hD2
  refine ⟨fun a b hab => (hP.1 a b hab).1, fun a b hab => (hP.1 a b hab).2, hP.2.1, hP.2.2.1,
    hP.2.2.2, ?_, ?_, hS1, hS2, hL1, hF1, hA1, hA2, hO1, hO2, hD1, hD2⟩
  · rw [hC1, ← mul_neg_iff_mul_neg_of_mul_pos hS1, mul_comm]
  · rw [hC2]
    have := mul_neg_iff_mul_neg_of_mul_pos (l := lineSide π next (v x) h (next u))
      (by rw [mul_comm]; exact hS2 : 0 < lineSide π next (v x₀) h (next (next u)) *
        lineSide π next (v x) h (next (next u)))
    rw [this, mul_comm]

end Family

end Reidemeister
