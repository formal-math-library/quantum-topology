/-
The order of the open boundaries along the free boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Sides
import Canon.Lemmas.StatementNotions.OpenModuli.MarkedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Basic

/-!
# The next open boundary

The free boundary of a surface runs from each open boundary to the next one.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.next`: the next open boundary.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.next_eq_iff`: it has a side in common.
-/

open ChainFactorization Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

section Ends

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} {R : ℝ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {e : ι → EuclideanHalfSpace 2 → S}

/-- The points of the edge of an end on one side belong to one part of the boundary. -/
theorem IsEnds.mk_edge_eq_mk_edge (h : IsEnds R o e) (i : ι) {u v : ℝ} {x y : (𝓡∂ 2).boundary S}
    (hx : e i (edgePoint u) = x) (hy : e i (edgePoint v) = y)
    (huv : ∀ w ∈ uIcc u v, 1 < |w| ∧ |w| < R) :
    ConnectedComponents.mk x = .mk y := by
  refine mk_eq_mk_of_isPreconnected (A := e i '' (edgePoint '' uIcc u v))
    ((isPreconnected_uIcc.image _ continuous_edgePoint.continuousOn).image _ ?_) ?_
    ⟨_, ⟨u, left_mem_uIcc, rfl⟩, hx⟩ ⟨_, ⟨v, right_mem_uIcc, rfl⟩, hy⟩
  · rintro _ ⟨w, hw, rfl⟩
    have := huv w hw
    rw [← norm_edgePoint] at this
    exact (h.isLocalDiffeomorphAt i _ this.1 this.2).contMDiffAt.continuousAt.continuousWithinAt
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact h.edge_mem_boundary i (huv w hw).1 (huv w hw).2

end Ends

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ} {X Y : SurfaceFamily α β n}

/-- A point of the collar of an open boundary that lies on a given side. -/
theorem exists_mk_eq_side (X : SurfaceFamily α β n) (b : ExtendedSimplex n)
    (e : Fin α.numOpen ⊕ Fin β.numOpen) (s : Bool) : ∃ (z : halfAnnulus)
      (x : (𝓡∂ 2).boundary X.carrier), (X.collarStrip b e).toFun z = x ∧
        (z.1.1 1 < 0 ↔ s = false) ∧ ConnectedComponents.mk x = X.side e s := by
  have hc := isEmbeddingFamily_collarStrip (X := X) e
  cases s
  · exact ⟨_, ⟨_, (hc.mem_boundary_iff b).2 middleArc.2.2⟩, rfl, by simp [middleArc, middlePoint],
      (mk_eq_side rfl).trans (congrArg _ (by simp [middleArc, middlePoint]))⟩
  · exact ⟨_, ⟨_, (hc.mem_boundary_iff b).2 middleArc.2.1⟩, rfl, by simp [middleArc, middlePoint],
      (mk_eq_side rfl).trans (congrArg _ (by simp [middleArc, middlePoint]))⟩

/-- The label of a part of the free boundary next to an open boundary. -/
theorem label_eq_of_mk_eq_side {e : Fin α.numOpen ⊕ Fin β.numOpen} {s : Bool}
    {x : (𝓡∂ 2).boundary X.carrier} (h : ConnectedComponents.mk x = X.side e s) :
    X.label x = e.elim (if s then α.tgt else α.src) (if s then β.tgt else β.src) := by
  obtain ⟨z, y, hy, hz, h'⟩ := X.exists_mk_eq_side ((ExtendedSimplex.chart n).symm 0) e s
  have h1 : X.label x = X.label y := X.isLocallyConstant_label.apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 (h'.trans h.symm))
  rw [h1]
  rcases e with k | k
  · rw [X.label_incoming k _ z y hy.symm, if_congr hz rfl rfl]
    cases s <;> rfl
  · rw [X.label_outgoing k _ z y hy.symm, if_congr hz rfl rfl]
    cases s <;> rfl

/-- The sides of an open boundary in terms of the ends of the surface. -/
theorem mk_ends_edgePoint {b : ExtendedSimplex n} {e : Fin α.numOpen ⊕ Fin β.numOpen} {u : ℝ}
    (hu : 1 < |u|) (hu' : |u| < 8) {x : (𝓡∂ 2).boundary X.carrier}
    (hx : X.ends b e (edgePoint u) = x) :
    ConnectedComponents.mk x = X.side e (if 0 < u then e.isLeft else e.isRight) := by
  rw [← norm_edgePoint] at hu hu'
  rcases e with k | k
  · rw [mk_eq_side (b := b) (e := .inl k) hx, coe_toHalfAnnulus ⟨hu, hu'⟩]
    split_ifs with h <;> simp [edgePoint_val, h]
  · have h1 : (halfTurn (edgePoint u)).1 1 = -8 / u := by
      have h2 : toComplex (edgePoint u).1 = (u : ℂ) := by
        rw [toComplex_apply]
        apply Complex.ext <;> simp [edgePoint_val]
      have h3 := congrArg Complex.re (toComplex_halfTurn (edgePoint u))
      rwa [h2, show (-8 : ℂ) / u = ((-8 / u : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at h3
    rw [mk_eq_side (b := b) (e := .inr k) hx, comp_apply, coe_toHalfAnnulus (halfTurn_mem hu hu'),
      h1]
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [norm_edgePoint, abs_zero] at hu
      linarith
    rcases hu0.lt_or_gt with h | h
    · simp [h.not_gt, div_pos_of_neg_of_neg (by norm_num : (-8 : ℝ) < 0) h]
    · simp [h, (div_neg_of_neg_of_pos (by norm_num : (-8 : ℝ) < 0) h).not_gt]

variable (X) in
/-- The free boundary runs from each open boundary to one other. -/
theorem exists_next : ∃ f : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen),
    ∀ e e', f e = e' ↔ X.side e e.isRight = X.side e' e'.isLeft := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨o, ho⟩ := X.exists_isComplexOrientation b
  have he := isEnds ho
  have h1 : (1 : ℝ) < 3 / 2 := by norm_num
  have h2 : (3 / 2 : ℝ) < 2 := by norm_num
  obtain ⟨M, j, hj, hji, -, hr, hje⟩ := he.exists_cappedSurface h1 h2
  have h3 : |(3 / 2 : ℝ)| = 3 / 2 := by norm_num
  have h4 : |(-(3 / 2) : ℝ)| = 3 / 2 := by norm_num
  have hj' : ∀ u : ℝ, |u| = 3 / 2 → ∀ e, j (X.ends b e (edgePoint u)) = M.cap e (edgePoint u) :=
    fun u hu e => hje e _ (by rwa [norm_edgePoint, hu]) (by rw [norm_edgePoint, hu])
  refine ⟨M.arcs.succ, fun e e' => ?_⟩
  have h5 := he.edge_mem_boundary e (h1.trans_eq h4.symm) (h4.trans_lt h2)
  have h6 := he.edge_mem_boundary e' (h1.trans_eq h3.symm) (h3.trans_lt h2)
  rw [CappedSurface.succ_eq_iff hj hji hr h1.le (hj' _ h4 e) (hj' _ h3 e'),
    mem_connectedComponentIn_iff (x := ⟨_, h5⟩) (y := ⟨_, h6⟩),
    mk_ends_edgePoint (h1.trans_eq h4.symm) (by rw [h4]; norm_num) rfl,
    mk_ends_edgePoint (h1.trans_eq h3.symm) (by rw [h3]; norm_num) rfl, if_neg (by norm_num),
    if_pos (by norm_num)]

variable (X) in
/-- The open boundary to which the free boundary runs from a given one. -/
def next : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen) := X.exists_next.choose

/-- The next open boundary has a side in common with the given one. -/
theorem next_eq_iff {e e' : Fin α.numOpen ⊕ Fin β.numOpen} :
    X.next e = e' ↔ X.side e e.isRight = X.side e' e'.isLeft :=
  X.exists_next.choose_spec e e'

/-- The common side of an open boundary and the next one. -/
theorem side_next (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    X.side (X.next e) (X.next e).isLeft = X.side e e.isRight :=
  (next_eq_iff.1 rfl).symm

variable (X) in
/-- The order of the open boundaries does not depend on the parameter. -/
theorem next_comap (θ : Fin (m + 1) → Fin (n + 1)) : (X.comap θ).next = X.next :=
  Equiv.ext fun e => next_eq_iff.2 (by rw [side_comap, side_comap, side_next])

/-- Isomorphisms respect the order of the open boundaries. -/
theorem IsSmoothIso.next_eq {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    (h : IsSmoothIso X Y φ) : Y.next = X.next :=
  Equiv.ext fun e => next_eq_iff.2 (by rw [← h.mapParts_side, ← h.mapParts_side, side_next])

end SurfaceFamily

end StatementNotions.OpenModuli
