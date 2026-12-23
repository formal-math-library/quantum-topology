/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.Leading
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.Skein.EndCount
import Canon.Lemmas.Skein.Wall.CutFamily

/-!
# The numbers of a plus normal tangle

Let `K` be a plus normal stated tangle of type `ν` of a triangulated surface
(`Skein.IsPlusNormal`).  The type counts the points of `K` on the edges: on a boundary edge `e`
the state sum of `K` is `(ν e).1 - (ν e).2`, and the state sum of a stated tangle with the bands
of `K` and all states `+`, the number of the ends of `K` on `e`, is `(ν e).1 + (ν e).2`.  In
every face the total numbers on the three sides satisfy the triangle inequalities, every arc of
`K` in the face joining two different sides.

## Main statements

* `Skein.StatedTangle.stateSum_edgeSet_eq_of_eq_preimage`: the state sum of a piece of a
  tangle on a side of a face that lies on a boundary edge is the state sum of the tangle on
  that edge.
* `Skein.IsPlusNormal.stateSum_edgeSet`, `Skein.IsPlusNormal.stateSum_edgeSet_of_plus`: the
  state sums of a plus normal tangle on a boundary edge.
* `Skein.IsPlusNormal.endCount_edgeSet`: the number of the ends of a plus normal tangle on a
  boundary edge.
* `Skein.IsPlusNormal.total_le_add`: the triangle inequalities.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

namespace Skein

section Piece

variable {D S : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] {F : Type v}
  {E : Type t} {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
  {χ : F → D → S}

/-- **The state sum of a piece on a side over a boundary edge.**  Let the side `i` of the face
`f` of a triangulated surface lie on a boundary edge, let `X` be a stated tangle of the surface
and `T₀` a stated tangle of the triangle whose bands are the preimage of the bands of `X` under
the characteristic map of `f`, every end of `T₀` on the side `i` going to an end of `X` with the
same state.  Then the state sum of `T₀` on the side `i` is the state sum of `X` on the edge. -/
theorem StatedTangle.stateSum_edgeSet_eq_of_eq_preimage (hχ : lam.IsFaceMapFamily τ χ)
    {X : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
    {T₀ : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ} {f : F} {i : Fin 3}
    (hb : lam.IsBoundaryEdge (lam.side f i)) (hB : T₀.1.1 = Prod.map (χ f) id ⁻¹' X.1.1)
    (hl : ∀ (l : ℤˣ) (p : D × ℝ), p.1 ∈ τ.edgeSet (τ.side () i) → p ∈ T₀.1.2 l →
      (χ f p.1, p.2) ∈ X.1.2 l) :
    T₀.stateSum (τ.edgeSet (τ.side () i)) = X.stateSum (lam.edgeSet (lam.side f i)) := by
  refine StatedTangle.stateSum_eq_of_image_eq T₀ X
    (IdealTriangulation.edgeSet_subset_boundary (IdealTriangulation.isBoundaryEdge_unit τ _))
    (IdealTriangulation.edgeSet_subset_boundary hb) (j := χ f) (j₂ := id)
    (hχ.injOn_edgeSet f i) (injOn_id _) ?_ ?_
  · ext y
    constructor
    · rintro ⟨p, ⟨hp, hpi⟩, rfl⟩
      rw [hB] at hp
      exact ⟨_, ⟨hp, hχ.image_edgeSet f i ▸ mem_image_of_mem _ hpi⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqe⟩, rfl⟩
      rw [← hχ.image_edgeSet f i] at hqe
      obtain ⟨x, hx, hxq⟩ := hqe
      refine ⟨(x, q.2), ⟨?_, hx⟩, Prod.ext hxq rfl⟩
      rw [hB]
      change (χ f x, q.2) ∈ X.1.1
      rw [hxq]
      exact hq
  · intro l p q hpi _ hpq h2 hp
    have := hl l p hpi hp
    rwa [show (χ f p.1, p.2) = q from Prod.ext hpq h2] at this

end Piece

section PlusNormal

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} {lam : IdealTriangulation S F E}
  {χ : F → ModelTriangle.{u} → S} {K : StatedSurfaceTangle (𝓡∂ 2) S} {ν : E → ℕ × ℕ}

/-- **The state sum of a plus normal tangle on a boundary edge** is the number of its ends with
the state `+` minus the number of its ends with the state `-` there, as given by its type. -/
theorem IsPlusNormal.stateSum_edgeSet
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) (hK : IsPlusNormal lam χ K ν)
    {e : E} (he : lam.IsBoundaryEdge e) :
    K.stateSum (lam.edgeSet e) = ((ν e).1 : ℤ) - (ν e).2 := by
  have := lam.t2Space
  obtain ⟨-, K₀, P, m, α, η, hK₀, -, -, -, -, hsum, -⟩ := hK
  obtain ⟨f, i, rfl⟩ := lam.side_surjective e
  rw [← (hsum f i).2]
  exact (StatedTangle.stateSum_edgeSet_eq_of_eq_preimage hχ he (hK₀.1 f) fun l p hpi hp =>
    (hK₀.2.1 f l p (IdealTriangulation.edgeSet_subset_boundary he
      (hχ.image_edgeSet f i ▸ mem_image_of_mem _ hpi))).1 hp).symm

/-- **The number of the ends of a plus normal tangle on a boundary edge.**  A stated tangle
with the bands of a plus normal tangle of type `ν` and all states `+` has the state sum
`(ν e).1 + (ν e).2` on every boundary edge `e`: this is the number of the ends of the tangle on
the edge. -/
theorem IsPlusNormal.stateSum_edgeSet_of_plus
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) (hK : IsPlusNormal lam χ K ν)
    {X : StatedSurfaceTangle (𝓡∂ 2) S} (hX : X.1.1 = K.1.1) (hplus : X.1.2 (-1) = ∅) {e : E}
    (he : lam.IsBoundaryEdge e) :
    X.stateSum (lam.edgeSet e) = ((ν e).1 : ℤ) + (ν e).2 := by
  have := lam.t2Space
  obtain ⟨-, K₀, P, m, α, η, hK₀, hP, hfam, -, -, hsum, -⟩ := hK
  obtain ⟨f, i, rfl⟩ := lam.side_surjective e
  rw [← (hsum f i).1]
  have hB : (P f).1.1 = Prod.map (χ f) id ⁻¹' X.1.1 := by rw [hP, hK₀.1 f, hX]
  refine (StatedTangle.stateSum_edgeSet_eq_of_eq_preimage hχ he hB fun l p hpi hp => ?_).symm
  -- the ends of the piece with all states `+` go to ends of `X`, which has no state `-`
  have hpb : χ f p.1 ∈ (𝓡∂ 2).boundary S := IdealTriangulation.edgeSet_subset_boundary he
    (hχ.image_edgeSet f i ▸ mem_image_of_mem _ hpi)
  have hp1 : (χ f p.1, p.2) ∈ X.1.1 := by
    have := ((P f).ends_subset_inter_boundary l hp).1
    rw [hB] at this
    exact this
  obtain ⟨l', hl'⟩ := X.exists_mem_ends hp1 hpb
  obtain ⟨-, -, -, -, -, h, hPf⟩ := hfam f
  have hl1 : l = 1 := by
    rw [hPf] at hp
    have hp' : p ∈ bandEnds (fun j => verticalBand (α f j) (η f j) 1) (fun _ _ => (1 : ℤˣ)) l :=
      hp
    obtain ⟨e', he', -⟩ := mem_bandEnds_iff.1 hp'
    exact he'.symm
  rcases Int.units_eq_one_or l' with h1 | h1
  · rw [hl1, ← h1]
    exact hl'
  · rw [h1, hplus] at hl'
    exact absurd hl' (notMem_empty _)

/-- **The end count of a plus normal tangle on a boundary edge.**  A stated tangle with the
bands of a plus normal tangle of type `ν`, whatever the labels of its ends, has
`(ν e).1 + (ν e).2` ends on every boundary edge `e`. -/
theorem IsPlusNormal.endCount_edgeSet
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) (hK : IsPlusNormal lam χ K ν)
    {L : Type*} {X : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) L} (hX : X.1.1 = K.1.1) {e : E}
    (he : lam.IsBoundaryEdge e) :
    X.endCount (lam.edgeSet e) = (ν e).1 + (ν e).2 := by
  have := lam.t2Space
  obtain ⟨P, hP, hplus⟩ := X.exists_eq_fst_and_snd_eq_empty
  have h1 := hK.stateSum_edgeSet_of_plus hχ (hP.trans hX) hplus he
  rw [StatedTangle.stateSum_eq_endCount P hplus] at h1
  rw [← StatedTangle.endCount_congr hP]
  exact_mod_cast h1

/-- **The triangle inequalities of a plus normal tangle.**  In every face, the total number of
the points of a plus normal tangle on a side is at most the sum of the total numbers on the two
other sides: every arc of the tangle in the face joins two different sides. -/
theorem IsPlusNormal.total_le_add (hK : IsPlusNormal lam χ K ν) (f : F) (i : Fin 3) :
    (ν (lam.side f i)).1 + (ν (lam.side f i)).2 ≤
      (ν (lam.side f (i + 1))).1 + (ν (lam.side f (i + 1))).2 +
        ((ν (lam.side f (i + 2))).1 + (ν (lam.side f (i + 2))).2) := by
  classical
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτ
  obtain ⟨-, K₀, P, m, α, η, -, -, hfam, hab, -, hsum, -⟩ := hK
  obtain ⟨-, -, -, -, -, h, hPf⟩ := hfam f
  -- the number of the ends of the arcs on a side
  have hcount : ∀ k : Fin 3, (((ν (lam.side f k)).1 + (ν (lam.side f k)).2 : ℕ) : ℤ) =
      ∑ j : Fin (m f), ((if α f j 0 ∈ τ.edgeSet k then (1 : ℤ) else 0) +
        if α f j 1 ∈ τ.edgeSet k then (1 : ℤ) else 0) := by
    intro k
    have h1 := (hsum f k).1
    rw [hPf, StatedTangle.stateSum_eq _ h (σ := fun _ _ => 1) rfl] at h1
    rw [Nat.cast_add, ← h1]
    unfold paramStateSum
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  -- an arc has its ends on two different sides
  have hdis : ∀ {k l : Fin 3} {d : ModelTriangle.{u}}, d ∈ τ.edgeSet k → d ∈ τ.edgeSet l →
      k = l := by
    intro k l d hk hl
    by_contra hne
    exact Set.disjoint_left.1 (τ.edgeSet_disjoint hne) hk hl
  have hkey : ∀ j : Fin (m f), ((if α f j 0 ∈ τ.edgeSet i then (1 : ℤ) else 0) +
      if α f j 1 ∈ τ.edgeSet i then (1 : ℤ) else 0) ≤
      ((if α f j 0 ∈ τ.edgeSet (i + 1) then (1 : ℤ) else 0) +
        if α f j 1 ∈ τ.edgeSet (i + 1) then (1 : ℤ) else 0) +
      ((if α f j 0 ∈ τ.edgeSet (i + 2) then (1 : ℤ) else 0) +
        if α f j 1 ∈ τ.edgeSet (i + 2) then (1 : ℤ) else 0) := by
    intro j
    obtain ⟨a, b, hne, ha, hb⟩ := hab f j
    have ha' : ∀ k, α f j 0 ∈ τ.edgeSet k ↔ a = k := fun k =>
      ⟨fun hk => hdis ha hk, fun hk => hk ▸ ha⟩
    have hb' : ∀ k, α f j 1 ∈ τ.edgeSet k ↔ b = k := fun k =>
      ⟨fun hk => hdis hb hk, fun hk => hk ▸ hb⟩
    simp only [ha', hb']
    revert hne
    clear ha hb ha' hb'
    revert a b i
    decide
  have hle : (((ν (lam.side f i)).1 + (ν (lam.side f i)).2 : ℕ) : ℤ) ≤
      (((ν (lam.side f (i + 1))).1 + (ν (lam.side f (i + 1))).2 +
        ((ν (lam.side f (i + 2))).1 + (ν (lam.side f (i + 2))).2) : ℕ) : ℤ) := by
    rw [Nat.cast_add ((ν (lam.side f (i + 1))).1 + (ν (lam.side f (i + 1))).2), hcount i,
      hcount (i + 1), hcount (i + 2), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hkey j
  exact_mod_cast hle

end PlusNormal

end Skein
