/-
The compact piece and the end annuli of a surface cut at regular levels, as bordisms.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Skein.FiniteGeneration.EndPiece
import Canon.Lemmas.Skein.FiniteGeneration.LevelCollarRestrict

/-!
# The piece and the end annuli as bordisms

Let `F` be an oriented surface without boundary with finitely many ends, `f` a function on `F`
and `c` a level in the ends (`Surface.IsEndLevel`) with a bicollar `D : Surface.LevelCollar o f c`.
The compact piece `Surface.endPiece e f c` is bounded by the circles of the level which cut off
the punctures, and the bicollar enters it for nonpositive times.  Hence the piece is a bordism
from the empty manifold to these circles (`BordismB.exists_of_bicollars`).  In the same way the
annulus `Surface.endAnnulus (e j) f c c'` of an end between two such levels is a bordism from the
circle to the circle, whose collars are the bicollars of the two levels.

## Main results

* `Surface.IsEndLevel.exists_bordism_endPiece`: the piece cut off at a bicollared level is the
  image of a bordism from the empty manifold.
* `Surface.IsEndLevel.exists_bordism_endAnnulus_of_isParam`,
  `Surface.IsEndLevel.exists_bordism_endAnnulus`: the annulus of an end between two bicollared
  levels is the image of a bordism from the circle to the circle, with underlying space
  `Circle × [0, 1]`, whose collars follow the bicollars of the two levels; in the first form
  the parametrisations of the two level circles are given.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface.IsEndLevel

variable {F : Type} [TopologicalSpace F] [T2Space F] [LocallyCompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [BoundarylessManifold (𝓡∂ 2) F] {o : Manifold.Orientation (𝓡∂ 2) F} {f : F → ℝ} {c : ℝ}
  {ι : Type*} [Finite ι] {e : ι → OpenPartialHomeomorph ℂ F}

/-- **The piece cut off at a bicollared level is a bordism.**  At a level in the ends with a
bicollar, the compact piece `Surface.endPiece e f c` is the image of a bordism `W` from the empty
manifold to a closed one-manifold (the circles that cut off the punctures) under a smooth
injective map, which is an orientation-preserving local diffeomorphism at the interior points of
`W` and maps them onto the interior of the piece. -/
theorem exists_bordism_endPiece (h : IsEndLevel e f c) (D : LevelCollar o f c) :
    ∃ (L : BordismB.ClosedOrientedManifold 1)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 1) L) (j : W.carrier → F),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧ Function.Injective j ∧ Set.range j = endPiece e f c ∧
      (∀ w ∈ (𝓡∂ 2).interior W.carrier,
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w ∧ W.orientation.PreservesAt o j w) ∧
      j '' (𝓡∂ 2).interior W.carrier = interior (endPiece e f c) := by
  have hlc : LocallyConnectedSpace D.L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) D.L.carrier
  have hcomp : ∀ C : ConnectedComponents D.L.carrier,
      IsOpen (ConnectedComponents.mk ⁻¹' {C}) ∧ IsClosed (ConnectedComponents.mk ⁻¹' {C}) := by
    intro C
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [connectedComponents_preimage_singleton]
    exact ⟨isOpen_connectedComponent, isClosed_connectedComponent⟩
  let U : TopologicalSpace.Opens D.L.carrier :=
    ⟨⋃ j, ConnectedComponents.mk ⁻¹' {h.endComponent D j},
      isOpen_iUnion fun j => (hcomp _).1⟩
  have hU : IsClosed (U : Set D.L.carrier) := isClosed_iUnion_of_finite fun j => (hcomp _).2
  have hmemU : ∀ y : U, ∃ j, ConnectedComponents.mk (y : D.L.carrier) = h.endComponent D j :=
    fun y => Set.mem_iUnion.1 y.2
  have hrev : ∀ p : EuclideanHalfSpace 1 × (D.L.restrictOpens U hU).carrier, p.1.1 0 < D.δ →
      (BordismB.halfLine.prod (D.L.restrictOpens U hU).orientation).PreservesAt (-o)
        (fun q : EuclideanHalfSpace 1 × (D.L.restrictOpens U hU).carrier =>
          D.β (-(q.1.1 0), (Subtype.val : U → D.L.carrier) q.2)) p :=
    fun p hp => D.preservesAt_comp_neg (N := D.L.restrictOpens U hU)
      (Manifold.isLocalDiffeomorph_subtype_val U) (D.L.orientation.restrictOpens_preserves U) p hp
  let β₁ : ℝ × (BordismB.ClosedOrientedManifold.empty 1).carrier → F := fun q => isEmptyElim q.2
  have hP₂ : ∀ p : ℝ × (D.L.restrictOpens U hU).carrier, |p.1| < D.δ →
      (D.β (-p.1, (Subtype.val : U → D.L.carrier) p.2) ∈ endPiece e f c ↔ 0 ≤ p.1) := by
    rintro ⟨s, y⟩ hs
    obtain ⟨j, hj⟩ := hmemU y
    have hs' : |-s| < D.δ := by rwa [abs_neg]
    exact (h.β_mem_endPiece_iff D hj hs').trans neg_nonpos
  have hfr : frontier (endPiece e f c) ⊆ β₁ '' {p | p.1 = 0} ∪
      (fun q : ℝ × (D.L.restrictOpens U hU).carrier =>
        D.β (-q.1, (Subtype.val : U → D.L.carrier) q.2)) '' {p | p.1 = 0} := by
    intro x hx
    rw [h.frontier_endPiece D] at hx
    obtain ⟨j, ⟨s, y⟩, ⟨hs, hy⟩, rfl⟩ := Set.mem_iUnion.1 hx
    obtain rfl : s = 0 := hs
    refine Or.inr ⟨(0, ⟨y, Set.mem_iUnion.2 ⟨j, hy⟩⟩), rfl, ?_⟩
    show D.β (-0, y) = D.β (0, y)
    rw [neg_zero]
  obtain ⟨W, j, h1, h2, h3, h4, h5, -⟩ := BordismB.exists_of_bicollars o
    (BordismB.ClosedOrientedManifold.empty 1) (D.L.restrictOpens U hU) β₁
    (fun q : ℝ × (D.L.restrictOpens U hU).carrier =>
      D.β (-q.1, (Subtype.val : U → D.L.carrier) q.2))
    (endPiece e f c) D.δ_pos (h.isCompact_endPiece D)
    (fun x _ => BoundarylessManifold.isInteriorPoint' x) (fun p => isEmptyElim p.2)
    (fun p hp => D.isLocalDiffeomorphAt_comp_neg (N := D.L.restrictOpens U hU)
      (Manifold.isLocalDiffeomorph_subtype_val U) p hp)
    (fun p => isEmptyElim p.2) (D.injOn_comp_neg Subtype.val_injective)
    (Set.disjoint_left.2 fun x hx => isEmptyElim (Classical.choose hx).2)
    (fun p => isEmptyElim p.2) hrev (fun p => isEmptyElim p.2) hP₂ hfr
  exact ⟨_, W, j, h1, h2, h3, h4, h5⟩

/-- **The annulus of an end between two bicollared levels is a bordism, with given
parametrisations of the two circles.**  For two levels `c < c'` in the ends with bicollars, and
parametrisations `φ`, `φ'` by the circle of the two level circles that cut off the puncture `j`,
the annulus `Surface.endAnnulus (e j) f c c'` of the end `j` is the image of a bordism `X` from
the circle to the circle under a smooth injective map `i`, which is an orientation-preserving
local diffeomorphism at the interior points of `X`.  The space of `X` is `Circle × [0, 1]`, and
near the ends the collars of `X` are the bicollars of the two levels read through the
parametrisations: the incoming collar is `(t, w) ↦ β (t, φ w)` at the level `c`, and the outgoing
collar is `(t, w) ↦ β' (-t, φ' w)` at the level `c'`. -/
theorem exists_bordism_endAnnulus_of_isParam {c' : ℝ} (h : IsEndLevel e f c)
    (h' : IsEndLevel e f c') (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c')
    (j : ι) {φ : C(Circle, D.L.carrier)} {φ' : C(Circle, D'.L.carrier)}
    (hφ : BordismB.ClosedOrientedManifold.IsParam D.L (h.endComponent D j) φ)
    (hφ' : BordismB.ClosedOrientedManifold.IsParam D'.L (h'.endComponent D' j) φ') :
    ∃ (X : BordismB BordismB.circle BordismB.circle) (i : X.carrier → F),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ i ∧ Function.Injective i ∧
      Set.range i = endAnnulus (e j) f c c' ∧
      (∀ w ∈ (𝓡∂ 2).interior X.carrier,
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ i w ∧ X.orientation.PreservesAt o i w) ∧
      Nonempty (X.carrier ≃ₜ Circle × Set.Icc (0 : ℝ) 1) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
          i (X.inCollar p) = D.β (p.1.1 0, φ p.2)) ∧
        ∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
          i (X.outCollar p) = D'.β (-(p.1.1 0), φ' p.2) := by
  have hδ : 0 < min (min D.δ D'.δ) ((c' - c) / 2) :=
    lt_min (lt_min D.δ_pos D'.δ_pos) (by linarith)
  have hδ₁ : min (min D.δ D'.δ) ((c' - c) / 2) ≤ D.δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : min (min D.δ D'.δ) ((c' - c) / 2) ≤ D'.δ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : min (min D.δ D'.δ) ((c' - c) / 2) ≤ (c' - c) / 2 := min_le_right _ _
  have hdisj : Disjoint
      ((fun q : ℝ × BordismB.circle.carrier => D.β (q.1, φ q.2)) ''
        {p | |p.1| < min (min D.δ D'.δ) ((c' - c) / 2)})
      ((fun q : ℝ × BordismB.circle.carrier => D'.β (-q.1, φ' q.2)) ''
        {p | |p.1| < min (min D.δ D'.δ) ((c' - c) / 2)}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have hp' : |p.1| < (c' - c) / 2 := lt_of_lt_of_le hp hδ₃
    have hq' : |q.1| < (c' - c) / 2 := lt_of_lt_of_le hq hδ₃
    have e1 : f (D.β (p.1, φ p.2)) = c + p.1 := D.f_β (p.1, φ p.2) (lt_of_lt_of_le hp hδ₁)
    have e2 : f (D'.β (-q.1, φ' q.2)) = c' + -q.1 :=
      D'.f_β (-q.1, φ' q.2) (by rw [abs_neg]; exact lt_of_lt_of_le hq hδ₂)
    have e3 : f (D'.β (-q.1, φ' q.2)) = f (D.β (p.1, φ p.2)) := congrArg f hpq
    have := (abs_lt.1 hp').2
    have := (abs_lt.1 hq').2
    linarith
  have hP₁ : ∀ p : ℝ × BordismB.circle.carrier, |p.1| < min (min D.δ D'.δ) ((c' - c) / 2) →
      (D.β (p.1, φ p.2) ∈ endAnnulus (e j) f c c' ↔ 0 ≤ p.1) := by
    rintro ⟨s, θ⟩ hs
    have hs' : |s| < (c' - c) / 2 := lt_of_lt_of_le hs hδ₃
    exact h.β_mem_endAnnulus_iff h' D D' hcc (hφ.eq_mk θ).symm (lt_of_lt_of_le hs hδ₁)
      (by have := (abs_lt.1 hs').2; linarith)
  have hP₂ : ∀ p : ℝ × BordismB.circle.carrier, |p.1| < min (min D.δ D'.δ) ((c' - c) / 2) →
      (D'.β (-p.1, φ' p.2) ∈ endAnnulus (e j) f c c' ↔ 0 ≤ p.1) := by
    rintro ⟨s, θ⟩ hs
    have hs' : |s| < (c' - c) / 2 := lt_of_lt_of_le hs hδ₃
    have hs'' : |-s| < D'.δ := by rw [abs_neg]; exact lt_of_lt_of_le hs hδ₂
    exact (h.β_mem_endAnnulus_iff' h' D D' hcc (hφ'.eq_mk θ).symm hs''
      (by have := (abs_lt.1 hs').2; linarith)).trans neg_nonpos
  have hfr : frontier (endAnnulus (e j) f c c') ⊆
      (fun q : ℝ × BordismB.circle.carrier => D.β (q.1, φ q.2)) '' {p | p.1 = 0} ∪
        (fun q : ℝ × BordismB.circle.carrier => D'.β (-q.1, φ' q.2)) '' {p | p.1 = 0} := by
    intro x hx
    rcases h.frontier_endAnnulus_subset h' D D' j hx with ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩ |
      ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    · obtain rfl : s = 0 := hs
      rw [← hφ.range_eq] at hy
      obtain ⟨θ, rfl⟩ := hy
      exact Or.inl ⟨(0, θ), rfl, rfl⟩
    · obtain rfl : s = 0 := hs
      rw [← hφ'.range_eq] at hy
      obtain ⟨θ, rfl⟩ := hy
      refine Or.inr ⟨(0, θ), rfl, ?_⟩
      show D'.β (-0, φ' θ) = D'.β (0, φ' θ)
      rw [neg_zero]
  obtain ⟨X, i, h1, h2, h3, h4, -, ε, hε, h6, h7⟩ := BordismB.exists_of_bicollars o
    BordismB.circle BordismB.circle
    (fun q : ℝ × BordismB.circle.carrier => D.β (q.1, φ q.2))
    (fun q : ℝ × BordismB.circle.carrier => D'.β (-q.1, φ' q.2))
    (endAnnulus (e j) f c c') hδ (h.isCompact_endAnnulus h' D' j)
    (fun x _ => BoundarylessManifold.isInteriorPoint' x)
    (fun p hp => D.isLocalDiffeomorphAt_comp (N := BordismB.circle) hφ.isLocalDiffeomorph p
      (hp.trans_le hδ₁))
    (fun p hp => D'.isLocalDiffeomorphAt_comp_neg (N := BordismB.circle) hφ'.isLocalDiffeomorph p
      (hp.trans_le hδ₂))
    ((D.injOn_comp hφ.injective).mono fun p hp => lt_of_lt_of_le hp hδ₁)
    ((D'.injOn_comp_neg hφ'.injective).mono fun p hp => lt_of_lt_of_le hp hδ₂) hdisj
    (fun p hp => D.preservesAt_comp (N := BordismB.circle) hφ.isLocalDiffeomorph hφ.preserves p
      (hp.trans_le hδ₁))
    (fun p hp => D'.preservesAt_comp_neg (N := BordismB.circle) hφ'.isLocalDiffeomorph
      hφ'.preserves p (hp.trans_le hδ₂)) hP₁ hP₂ hfr
  refine ⟨X, i, h1, h2, h3, h4, ?_, ε, hε, h6, h7⟩
  obtain ⟨Ψ⟩ := h.nonempty_homeomorph_endAnnulus h' D D' hcc j
  have hmem : ∀ w, i w ∈ endAnnulus (e j) f c c' := fun w => h3 ▸ mem_range_self w
  have hbij : Function.Bijective (fun w => (⟨i w, hmem w⟩ : endAnnulus (e j) f c c')) :=
    ⟨fun a b hab => h2 (congrArg Subtype.val hab), fun ⟨x, hx⟩ => by
      obtain ⟨w, rfl⟩ := h3 ▸ hx
      exact ⟨w, rfl⟩⟩
  exact ⟨((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
    (h1.continuous.subtype_mk hmem) (h1.continuous.subtype_mk hmem).isClosedMap).trans Ψ⟩

/-- **The annulus of an end between two bicollared levels is a bordism.**  For two levels
`c < c'` in the ends with bicollars, the annulus `Surface.endAnnulus (e j) f c c'` of the end `j`
is the image of a bordism `X` from the circle to the circle under a smooth injective map `i`,
which is an orientation-preserving local diffeomorphism at the interior points of `X`.  The
space of `X` is `Circle × [0, 1]`, and near the ends the collars of `X` follow the bicollars of
the two levels along the circles that cut off the puncture: the incoming collar follows
`t ↦ β (t, y)` at the level `c`, and the outgoing collar follows `t ↦ β' (-t, y)` at the level
`c'`. -/
theorem exists_bordism_endAnnulus {c' : ℝ} (h : IsEndLevel e f c) (h' : IsEndLevel e f c')
    (D : LevelCollar o f c) (D' : LevelCollar o f c') (hcc : c < c') (j : ι) :
    ∃ (X : BordismB BordismB.circle BordismB.circle) (i : X.carrier → F),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ i ∧ Function.Injective i ∧
      Set.range i = endAnnulus (e j) f c c' ∧
      (∀ w ∈ (𝓡∂ 2).interior X.carrier,
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ i w ∧ X.orientation.PreservesAt o i w) ∧
      Nonempty (X.carrier ≃ₜ Circle × Set.Icc (0 : ℝ) 1) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
          ∃ y : D.L.carrier, ConnectedComponents.mk y = h.endComponent D j ∧
            i (X.inCollar p) = D.β (p.1.1 0, y)) ∧
        ∀ p : EuclideanHalfSpace 1 × BordismB.circle.carrier, p.1.1 0 < ε →
          ∃ y : D'.L.carrier, ConnectedComponents.mk y = h'.endComponent D' j ∧
            i (X.outCollar p) = D'.β (-(p.1.1 0), y) := by
  obtain ⟨φ, hφ⟩ := BordismB.ClosedOrientedManifold.exists_isParam D.L (h.endComponent D j)
  obtain ⟨φ', hφ'⟩ := BordismB.ClosedOrientedManifold.exists_isParam D'.L (h'.endComponent D' j)
  obtain ⟨X, i, h1, h2, h3, h4, h5, ε, hε, h6, h7⟩ :=
    h.exists_bordism_endAnnulus_of_isParam h' D D' hcc j hφ hφ'
  exact ⟨X, i, h1, h2, h3, h4, h5, ε, hε, fun p hp => ⟨φ p.2, (hφ.eq_mk p.2).symm, h6 p hp⟩,
    fun p hp => ⟨φ' p.2, (hφ'.eq_mk p.2).symm, h7 p hp⟩⟩

end Surface.IsEndLevel
