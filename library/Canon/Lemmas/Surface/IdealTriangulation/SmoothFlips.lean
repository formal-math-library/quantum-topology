/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.HiattChange.Connected
import Canon.Lemmas.QuantumTrace.SLn.Tighten.FacePaths
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# Smooth flips of ideal triangulations

The relation `Surface.IdealTriangulation.IsDiagonalExchange` between two ideal triangulations of a
surface is topological. Here it is shown that every smooth ideal triangulation has a smooth diagonal
exchange at each edge that is not in the boundary. So on a surface without boundary the edges of any
list can be flipped smoothly, one after the other.

## Main definitions

* `Surface.IdealTriangulation.IsSmoothlyFlipped`: an ideal triangulation is reached from another one
  by smooth diagonal exchanges at the edges of a list.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_isDiagonalExchange`: smooth diagonal exchanges exist.
* `Surface.IdealTriangulation.IsSmooth.exists_isSmoothlyFlipped`: the edges of any list can be
  flipped smoothly.
-/

open scoped Manifold ContDiff
open Set Filter Topology

namespace Surface.IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] {T T' : IdealTriangulation S F E}

/-- A re-parametrisation of the faces does not change the edges. -/
theorem IsFaceReparam.edgeSet_eq (h : T.IsFaceReparam T') (e : E) : T'.edgeSet e = T.edgeSet e := by
  ext s
  constructor
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨κ, hκ, hs⟩ := h.2 f
    exact ⟨f, k, κ x, h.1 ▸ hk, (hs _ x).2 hx, (hκ x).symm⟩
  · rintro ⟨f, k, x, hk, hx, rfl⟩
    obtain ⟨κ, hκ, hs⟩ := h.2 f
    refine ⟨f, k, κ.symm x, h.1.symm ▸ hk, (hs _ _).1 (by rwa [κ.apply_symm_apply]), ?_⟩
    rw [hκ, κ.apply_symm_apply]

/-- A re-parametrisation of the faces does not change the faces. -/
theorem IsFaceReparam.faceSet_eq (h : T.IsFaceReparam T') (f : F) : T'.faceSet f = T.faceSet f := by
  obtain ⟨κ, hκ, -⟩ := h.2 f
  exact (congrArg range (funext hκ)).trans (κ.surjective.range_comp (T.faceMap f))

/-- The diagonal exchanges do not depend on the parametrisation of the faces. -/
theorem IsFaceReparam.isDiagonalExchange [DecidableEq F] {T₁ : IdealTriangulation S F E}
    (h : T.IsFaceReparam T₁) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hx : T₁.IsDiagonalExchange T' f₁ k₁ f₂ k₂) : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ := by
  have key {f : F} {j : Fin 3} {A : Set S}
      (hA : ∀ ε > (0 : ℝ), ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) j ∧ T₁.faceMap f x ∈ A)
      (ε : ℝ) (hε : 0 < ε) :
      ∃ x : idealTriangle, 1 - ε < (x : Fin 3 → ℝ) j ∧ T.faceMap f x ∈ A := by
    obtain ⟨κ, hκ, hs⟩ := h.2 f
    obtain ⟨δ, hδ, hδκ⟩ := Metric.eventually_nhds_iff.1 <| eventually_comap.1 <|
      (FaceIsotopy.tendsto_coord_of_side κ (fun k z hz => (hs k z).2 hz) j).eventually
        (lt_mem_nhds (sub_lt_self (1 : ℝ) hε))
    obtain ⟨x, hx, hxA⟩ := hA δ hδ
    refine ⟨κ x, hδκ ?_ x rfl, hκ x ▸ hxA⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [idealTriangle_lt_one x.2 j]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  simp only [h.1, h.edgeSet_eq, h.faceSet_eq] at h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, fun hf => ⟨(h6 hf).1, key (h6 hf).2.1, key (h6 hf).2.2⟩⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Every side of an ideal triangulation of a surface without boundary is glued to another side. -/
theorem exists_isMate_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S] (T : IdealTriangulation S F E)
    (p : F × Fin 3) : ∃ q, T.IsMate p q := by
  by_contra hcon
  push Not at hcon
  exact not_isBoundaryEdge_of_boundaryless (lam := T) _
    ⟨p, rfl, fun q hq => by_contra fun hne => hcon q ⟨Ne.symm hne, hq.symm⟩⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} [DecidableEq F]

/-- **Smooth diagonal exchanges exist.** -/
theorem IsSmooth.exists_isDiagonalExchange (h : T.IsSmooth (𝓡∂ 2) o) {p q : F × Fin 3}
    (hpq : T.IsMate p q) :
    ∃ T' : IdealTriangulation S F E, T'.IsSmooth (𝓡∂ 2) o ∧
      T.IsDiagonalExchange T' p.1 p.2 q.1 q.2 := by
  by_cases hf : p.1 = q.1
  · exact ⟨T, h, hpq.1, hpq.2, funext₂ fun _ _ => (if_pos hf).symm, fun _ _ => rfl, fun _ => rfl,
      fun hn => absurd hf hn⟩
  · obtain ⟨T₁, -, hr, hx⟩ := h.exists_isFaceReparam_diagonalExchange
    have hd : T₁.side p.1 p.2 = T₁.side q.1 q.2 := hr.1 ▸ hpq.2
    exact ⟨_, hx _ _ _ _ hf hd,
      hr.isDiagonalExchange (T₁.isDiagonalExchange_diagonalExchange hf hd)⟩

variable (o) in
/-- The ideal triangulation `T'` is reached from `T` by *smooth flips* at the edges of the list `w`,
one after the other: by diagonal exchanges of smooth ideal triangulations. At an edge with one face
on both sides nothing is exchanged. -/
def IsSmoothlyFlipped (T' : IdealTriangulation S F E) : List E → IdealTriangulation S F E → Prop
  | [], T => T' = T
  | k :: w, T => ∃ (T₁ : IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3),
      T₁.IsSmooth (𝓡∂ 2) o ∧ T.side f₁ k₁ = k ∧ T.IsDiagonalExchange T₁ f₁ k₁ f₂ k₂ ∧
        IsSmoothlyFlipped T' w T₁

/-- Every list of edges is the list of the edges of some smooth flips. -/
theorem IsSmooth.exists_isSmoothlyFlipped [BoundarylessManifold (𝓡∂ 2) S]
    (h : T.IsSmooth (𝓡∂ 2) o) (w : List E) :
    ∃ T' : IdealTriangulation S F E, T'.IsSmooth (𝓡∂ 2) o ∧ T'.IsSmoothlyFlipped o w T := by
  induction w generalizing T with
  | nil => exact ⟨T, h, rfl⟩
  | cons k w ih =>
    obtain ⟨f, l, rfl⟩ := T.side_surjective k
    obtain ⟨q, hq⟩ := T.exists_isMate_of_boundaryless (f, l)
    obtain ⟨T₁, h₁, hx⟩ := h.exists_isDiagonalExchange hq
    obtain ⟨T', h', hw⟩ := ih h₁
    exact ⟨T', h', T₁, _, _, _, _, h₁, rfl, hx, hw⟩

end Surface.IdealTriangulation
