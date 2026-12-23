/-
Tests for triangulations of compact 3-manifolds.
-/
import Canon.NormalSurfaces.Triangulation
import Canon.Lemmas.NormalSurfaces.Counting.NoReversedEdge
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Closed
import Canon.Topology.PiecewiseLinear.PartialGluing.Sanity
import Canon.Models.DoubledTetrahedron
import Mathlib.Tactic

/-!
# Tests: triangulations of compact 3-manifolds

* A free tetrahedron triangulates a manifold with boundary, the ball.
* A gluing of all faces whose space is a closed 3-manifold triangulates it; so the doubled
  tetrahedron triangulates the 3-sphere.
* Two free tetrahedra triangulate a manifold, so connectedness is not asked.
* The tetrahedron whose edge `01` is glued to itself reversed triangulates no manifold.
* Nor does the tetrahedron whose face `0` is glued to the face `1` by a turn: it reverses no edge,
  and the link of its corner `3` is a Möbius band.
* The gluing is a triangulation exactly when its space is compact and is a topological
  3-manifold with boundary.
-/

namespace NormalSurfaces.TriangulationSanity

open Metric
open Canon.Models.DoubledTetrahedron (doubleGluing kHomeoSphere)
open PartialGluing.Sanity (free)

/-- A gluing is a triangulation exactly when its space is compact and is a topological
3-manifold with boundary. -/
theorem isCompactManifoldTriangulation_iff {n : ℕ} (G : PartialGluing n) :
    IsCompactManifoldTriangulation G ↔
      CompactSpace G.space ∧ TopManifold.IsTopologicalManifold 3 G.space := by
  constructor
  · rintro ⟨hc, ht, ⟨hch⟩⟩
    exact ⟨hc, TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩⟩
  · rintro ⟨hc, hm⟩
    exact ⟨hc, (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hm).2⟩

/-- A free tetrahedron triangulates the ball. -/
theorem isCompactManifoldTriangulation_free : IsCompactManifoldTriangulation (free 1) := by
  obtain ⟨⟨e⟩, -⟩ := PartialGluing.Sanity.free_one
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact (isCompactManifoldTriangulation_iff _).2
    ⟨e.symm.compactSpace, TopManifold.isTopologicalManifold_closedBall.of_homeomorph e.symm⟩

/-- A tetrahedron all of whose faces are free triangulates a manifold with boundary. -/
theorem isCompactManifoldTriangulation_of_forall_free :
    ∀ G : PartialGluing 1, (∀ f, G.pairing f = none) → IsCompactManifoldTriangulation G := by
  rintro ⟨q, hs, hne, ho⟩ h
  obtain rfl : q = fun _ => none := funext h
  exact isCompactManifoldTriangulation_free

/-- A gluing of all faces of a closed 3-manifold triangulates it. -/
theorem isCompactManifoldTriangulation_of_isClosedManifold {n : ℕ}
    (g : TetrahedralGluing (Fin n)) (h : TopManifold.IsClosedManifold 3 g.space) :
    IsCompactManifoldTriangulation g.toPartialGluing := by
  obtain ⟨e⟩ := PartialGluing.Sanity.nonempty_toPartialGluing_homeomorph g
  obtain ⟨hm, hc, -⟩ := TopManifold.isClosedManifold_iff_isTopologicalManifold.1 h
  exact (isCompactManifoldTriangulation_iff _).2 ⟨e.symm.compactSpace, hm.of_homeomorph e.symm⟩

/-- The doubled tetrahedron triangulates the 3-sphere. -/
theorem isCompactManifoldTriangulation_double :
    IsCompactManifoldTriangulation doubleGluing.toPartialGluing :=
  isCompactManifoldTriangulation_of_isClosedManifold _
    ((TopManifold.isClosedManifold_sphere 3).of_homeomorph kHomeoSphere.symm)

/-- One tetrahedron with the edge `01` glued to itself reversed, by gluing the two faces at it. -/
def reversed : PartialGluing 1 where
  pairing f := if f.2 = 2 ∨ f.2 = 3 then
    some ((0, Equiv.swap 2 3 f.2), Equiv.swap 0 1 * Equiv.swap 2 3) else none
  pairing_symm := by
    intro f g σ h
    obtain ⟨t, a⟩ := f
    obtain rfl : t = 0 := Subsingleton.elim _ _
    fin_cases a <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide
  pairing_ne := by
    intro f g σ h
    obtain ⟨t, a⟩ := f
    obtain rfl : t = 0 := Subsingleton.elim _ _
    fin_cases a <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide
  pairing_opposite := by
    intro f g σ h
    obtain ⟨t, a⟩ := f
    obtain rfl : t = 0 := Subsingleton.elim _ _
    fin_cases a <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide

/-- A gluing that reverses an edge triangulates no manifold. -/
theorem not_isCompactManifoldTriangulation_reversed :
    ¬ IsCompactManifoldTriangulation reversed := by
  intro h
  obtain ⟨-, -, ⟨hch⟩⟩ := h
  refine hasNoReversedEdge_mirrorDouble reversed (0, false) 0 1 (by decide) ?_
  refine Quot.sound ⟨3, by decide, by decide, ?_⟩
  decide

/-- Not every gluing of one tetrahedron triangulates a manifold. -/
theorem exists_not_isCompactManifoldTriangulation :
    ∃ G : PartialGluing 1, ¬ IsCompactManifoldTriangulation G :=
  ⟨reversed, not_isCompactManifoldTriangulation_reversed⟩

/-- Two free tetrahedra triangulate a manifold that is not connected. -/
theorem exists_not_connectedSpace :
    ∃ G : PartialGluing 2, IsCompactManifoldTriangulation G ∧ ¬ ConnectedSpace G.space := by
  obtain ⟨e⟩ := PartialGluing.Sanity.nonempty_free_homeomorph 2
  obtain ⟨b⟩ := SimplexBall.nonempty_homeomorph_closedBall 3
  obtain ⟨-, -, ⟨hb⟩⟩ := TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1
    ((TopManifold.isTopologicalManifold_closedBall (n := 3)).of_homeomorph b.symm)
  have : CompactSpace (free 2).space := e.symm.compactSpace
  have : T2Space (free 2).space := e.symm.t2Space
  have hemb : ∀ i, Topology.IsOpenEmbedding fun y : stdSimplex ℝ (Fin 4) => e.symm ⟨i, y⟩ :=
    fun i => e.symm.isOpenEmbedding.comp
      (Topology.IsOpenEmbedding.sigmaMk (σ := fun _ : Fin 2 => stdSimplex ℝ (Fin 4)) (i := i))
  refine ⟨free 2, (isCompactManifoldTriangulation_iff _).2 ⟨‹_›,
    TopManifold.isTopologicalManifold_of_compactSpace fun z => ?_⟩, fun hc => ?_⟩
  · obtain ⟨⟨i, y⟩, rfl⟩ := e.symm.surjective z
    have : Nonempty (stdSimplex ℝ (Fin 4)) := ⟨y⟩
    refine ⟨((hemb i).toOpenPartialHomeomorph _).symm.trans (chartAt _ y), ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by simp, ?_⟩
    rw [Set.mem_preimage, (hemb i).toOpenPartialHomeomorph_left_inv]
    exact mem_chart_source _ y
  · have hconst := PreconnectedSpace.constant hc.toPreconnectedSpace
      (f := fun z : (free 2).space => (e z).1)
      ((continuous_sigma fun _ => continuous_const).comp e.continuous)
      (x := e.symm ⟨0, stdSimplex.vertex 0⟩) (y := e.symm ⟨1, stdSimplex.vertex 0⟩)
    simp at hconst

/-- The turn `0 ↦ 1 ↦ 2 ↦ 0` of the corners. -/
def turn : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- One tetrahedron with the face `0` glued to the face `1` by the turn, which fixes the corner
`3` and winds its link into a Möbius band. -/
def twisted : PartialGluing 1 where
  pairing f := if f.2 = 0 then some ((0, 1), turn) else
    if f.2 = 1 then some ((0, 0), turn⁻¹) else none
  pairing_symm := by
    intro f g σ h
    obtain ⟨t, a⟩ := f
    obtain rfl : t = 0 := Subsingleton.elim _ _
    fin_cases a <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide
  pairing_ne := by
    intro f g σ h
    obtain ⟨t, a⟩ := f
    obtain rfl : t = 0 := Subsingleton.elim _ _
    fin_cases a <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide
  pairing_opposite := by
    intro f g σ h
    obtain ⟨t, a⟩ := f
    obtain rfl : t = 0 := Subsingleton.elim _ _
    fin_cases a <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide

/-- A direction on the edges that the gluing and its mirror double keep. -/
def direction (i j : Fin 4) : Bool :=
  decide ((i, j) ∈ [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)])

/-- The twisted tetrahedron reverses no edge. -/
theorem hasNoReversedEdge_twisted : (mirrorDouble twisted).HasNoReversedEdge := by
  intro t i j hij h
  have key : ∀ x y, (mirrorDouble twisted).PairGlued x y →
      direction x.2.1 x.2.2 = direction y.2.1 y.2.2 := by
    rintro ⟨t, i, j⟩ y ⟨a, hi, hj, rfl⟩
    revert t i j a
    decide
  have h' := congrArg (Quot.lift (fun x => direction x.2.1 x.2.2) key) h
  change direction i j = direction j i at h'
  clear h
  revert i j
  decide

/-- A vector that the turn negates on the glued face and that vanishes only at the corner `3`. -/
def twistVector (y : stdSimplex ℝ (Fin 4)) : Fin 3 → ℝ :=
  ![y 0 + y 1 - y 2, y 2 * (y 1 - y 0), y 0 * y 1]

/-- The twist vector vanishes at the corner `3` alone. -/
theorem eq_vertex_of_twistVector_eq_zero {y : stdSimplex ℝ (Fin 4)} (h : twistVector y = 0) :
    y = stdSimplex.vertex 3 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [twistVector] at h0 h1 h2
  have hy : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 := by grind
  have hs : ∑ c, y c = 1 := stdSimplex.sum_eq_one y
  rw [Fin.sum_univ_four, hy.1, hy.2.1, hy.2.2] at hs
  ext c
  fin_cases c <;> simp [hy]
  linarith

/-- The twist vector is continuous. -/
theorem continuous_twistVector : Continuous twistVector := by
  have hc : ∀ c : Fin 4, Continuous fun y : stdSimplex ℝ (Fin 4) => y c := fun c =>
    (continuous_apply c).comp continuous_subtype_val
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact ((hc 0).add (hc 1)).sub (hc 2)
  · exact (hc 2).mul ((hc 1).sub (hc 0))
  · exact (hc 0).mul (hc 1)

/-- A gluing whose only fault is at a vertex triangulates no manifold: on the punctured star of
the corner `3` the line of the twist vector is defined, and it turns over along a small loop, so
no small neighbourhood stays simply connected without that point. -/
theorem not_isCompactManifoldTriangulation_twisted :
    ¬ IsCompactManifoldTriangulation twisted := by
  rintro ⟨-, ht, ⟨hch⟩⟩
  let Q : twisted.space → Fin 3 → Fin 3 → ℝ :=
    Quot.lift (fun x k l => twistVector x.2 k * twistVector x.2 l) fun x y ⟨a, g, σ, hp, ha, hg,
        hy⟩ => by
      have key : twistVector y.2 = -twistVector x.2 := by
        fin_cases a <;> simp [twisted] at hp <;> obtain ⟨rfl, rfl⟩ := hp
        all_goals
          have h0 := hy 0
          have h1 := hy 1
          have h2 := hy 2
          simp [turn, Equiv.swap_apply_def] at h0 h1 h2 ha
          ext k
          fin_cases k <;> simp [twistVector, h0, h1, h2, ha, mul_comm]
      simp [key]
  have hQ : ∀ k l, Continuous fun z => Q z k l := fun k l =>
    isQuotientMap_quot_mk.continuous_iff.2 (continuous_sigma fun t => by
      exact ((continuous_apply k).comp continuous_twistVector).mul
        ((continuous_apply l).comp continuous_twistVector))
  let p : twisted.space := Quot.mk twisted.Glued ⟨0, stdSimplex.vertex 3⟩
  obtain ⟨N, hN, hpN, -, hsc, hlp⟩ :=
    exists_puncturedNeighbourhood (m := p) isOpen_univ (Set.mem_univ p)
  obtain ⟨dev, hdev, hdevQ⟩ := exists_continuous_root (B := ↥(N \ {p}))
    (Q := fun z => Q z.1) (fun k l => (hQ k l).comp continuous_subtype_val) fun z => by
      obtain ⟨⟨t, y⟩, e⟩ := Quot.exists_rep z.1
      refine ⟨twistVector y, fun h0 => z.2.2 ?_, fun k l => by rw [← e]⟩
      rw [Set.mem_singleton_iff, ← e, eq_vertex_of_twistVector_eq_zero h0, Subsingleton.elim t 0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hN.preimage (continuous_quot_mk.comp
    (continuous_sigmaMk (σ := fun _ : Fin 1 => stdSimplex ℝ (Fin 4)) (i := 0))))
      (stdSimplex.vertex 3) hpN
  obtain ⟨s, hs, hs4, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 4 ∧ 2 * s < ε :=
    ⟨min (1 / 4) (ε / 4), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 4) (ε / 4)]⟩
  let γ : unitInterval → stdSimplex ℝ (Fin 4) := fun u =>
    ⟨![s * u, s * (1 - u), s, 1 - 2 * s], fun c => by
      fin_cases c <;> simp <;> nlinarith [u.2.1, u.2.2], by
      simp [Fin.sum_univ_four]; ring⟩
  have hγc : ∀ u c, γ u c = ![s * (u : ℝ), s * (1 - u), s, 1 - 2 * s] c := fun _ _ => rfl
  have hne : ∀ u, twistVector (γ u) ≠ 0 := fun u h0 => by
    have := congrArg (fun y : stdSimplex ℝ (Fin 4) => y 2) (eq_vertex_of_twistVector_eq_zero h0)
    simp [hγc] at this
    linarith
  have hmem : ∀ u, Quot.mk twisted.Glued ⟨0, γ u⟩ ∈ N \ {p} := fun u => by
    refine ⟨hball ?_, fun e => hne u ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, dist_pi_lt_iff hε]
      intro c
      fin_cases c <;> simp [γ, abs_of_pos hs, abs_of_nonneg u.2.1,
        abs_of_nonneg (sub_nonneg.2 u.2.2)]
        <;> nlinarith [u.2.1, u.2.2]
    · have := congrArg Q e
      funext k
      have := congrFun (congrFun this k) k
      fin_cases k <;> simpa [Q, p, twistVector, hγc] using this
  let f : unitInterval → ℝ := fun u => ∑ k, dev ⟨_, hmem u⟩ k * twistVector (γ u) k
  have hf : Continuous f := by
    have hγ : Continuous γ := by
      refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
      fin_cases c <;> simp <;> fun_prop
    have hγq : Continuous fun u => (⟨_, hmem u⟩ : ↥(N \ {p})) :=
      (continuous_quot_mk.comp ((continuous_sigmaMk (σ := fun _ : Fin 1 => stdSimplex ℝ (Fin 4))
        (i := 0)).comp hγ)).subtype_mk _
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_apply k).comp (hdev.comp hγq)).mul
      ((continuous_apply k).comp (continuous_twistVector.comp hγ))
  have hf0 : ∀ u, f u ≠ 0 := fun u h0 => hne u <| funext fun k => by
    have hsq : ∑ k, twistVector (γ u) k * twistVector (γ u) k = 0 := by
      rcases eq_or_eq_neg_of_mul_eq fun k l => (hdevQ ⟨_, hmem u⟩ k l).symm with e | e <;>
        simpa [f, e] using h0
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg _).1 hsq k (Finset.mem_univ k))
  have hloop : (Quot.mk twisted.Glued ⟨0, γ 0⟩) = Quot.mk twisted.Glued ⟨0, γ 1⟩ := by
    refine Quot.sound ⟨0, (0, 1), turn, rfl, by simp [hγc], rfl, fun c => ?_⟩
    fin_cases c <;> simp [hγc, turn, Equiv.swap_apply_def]
  have hneg : f 1 = -f 0 := by
    have e : (⟨_, hmem 0⟩ : ↥(N \ {p})) = ⟨_, hmem 1⟩ := Subtype.ext hloop
    simp only [f, e, Fin.sum_univ_three]
    simp [twistVector, hγc]
  rcases le_or_gt (f 0) 0 with h | h
  · obtain ⟨u, hu⟩ := intermediate_value_univ 0 1 hf ⟨h, by linarith⟩
    exact hf0 u hu
  · obtain ⟨u, hu⟩ := intermediate_value_univ 1 0 hf ⟨by linarith, h.le⟩
    exact hf0 u hu

/-- With no edge reversed a gluing may still triangulate no manifold. -/
theorem not_isCompactManifoldTriangulation_of_twist :
    ∀ G : PartialGluing 1, (∀ f, G.pairing f =
      if f.2 = 0 then some ((0, 1), Equiv.swap 0 1 * Equiv.swap 1 2) else
        if f.2 = 1 then some ((0, 0), (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹) else none) →
      ¬ IsCompactManifoldTriangulation G := by
  rintro ⟨q, hs, hne, ho⟩ h
  obtain rfl : q = twisted.pairing := funext h
  exact not_isCompactManifoldTriangulation_twisted

end NormalSurfaces.TriangulationSanity
