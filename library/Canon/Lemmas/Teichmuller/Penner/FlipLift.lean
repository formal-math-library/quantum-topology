/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.QuantumTrace.FareyHiatt.GeometricLift
import Canon.Lemmas.Teichmuller.Penner.EdgeLift

/-!
# The lifted square of a flip

Let the ideal triangulation `T'` be a flip of `T` at the common side of two different faces.  In
the universal cover there is a lifted square whose sides lie over the four sides of the two faces
in their cyclic order and whose diagonal lies over the old edge; the new edge has a lift between
the two other cusps of the square.

## Main statements

* `FareySet.IdealTriangulation.IsLiftOfSide.exists_isLiftedSquare`: the square over two faces.
-/

open Topology Filter Set
open Surface (SideLeTwo)

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {F : Type*}

omit [TopologicalSpace S] in
/-- Two corners on the two sides of one edge span a lifted square. -/
theorem IsCorner.sbtw_square {v x y z : C} {label : Sym2 C → Option ι}
    (h : IsCorner label v x y) (h' : IsCorner label x v z) : sbtw z x y ∧ sbtw y v z :=
  ⟨(h.1.cyclic_left.cyclic_left.trans_left h'.1.cyclic_left).cyclic_left,
    (h'.1.cyclic_right.trans_left h.1.cyclic_left).cyclic_left⟩

/-- **The square over two faces.**  Where the side `k₁` of the face `f₁` and the side `k₂` of
another face `f₂` are one edge, a lift of it is the diagonal of a lifted square whose sides are
over the other four sides of the two faces, in their cyclic order. -/
theorem IsLiftOfSide.exists_isLiftedSquare {T : IdealTriangulation G p cusp ι}
    {side : F → Fin 3 → ι} (h : T.IsLiftOfSide side) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (h₁₂ : side f₁ k₁ = side f₂ k₂) :
    ∃ v₁ v₂ v₃ v₄, T.IsLiftedSquare v₁ v₂ v₃ v₄ ∧
      T.label s(v₂, v₄) = some (side f₁ k₁) ∧ T.label s(v₂, v₃) = some (side f₁ (k₁ + 1)) ∧
      T.label s(v₃, v₄) = some (side f₁ (k₁ + 2)) ∧
      T.label s(v₄, v₁) = some (side f₂ (k₂ + 1)) ∧
      T.label s(v₁, v₂) = some (side f₂ (k₂ + 2)) := by
  have := T.isFareyAction
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  obtain ⟨v, x, y, hc, hq⟩ := h3 (f₁, k₁)
  obtain ⟨v', x', y', hc', hq'⟩ := h3 (f₂, k₂)
  have hl : T.label s(v, x) = some (side f₁ k₁) := by rw [h1 v x y hc, hq]
  have hl' : T.label s(v', x') = some (side f₁ k₁) := by rw [h1 v' x' y' hc', hq', h₁₂]
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ _ hl' hl
  have hcg : IsCorner T.label (g • v') (g • x') (g • y') := isCorner_smul T.label_smul g hc'
  have hqg : π (g • v', g • x', g • y') = (f₂, k₂) := by
    rw [← hq']
    exact ((h4 v' x' y' _ _ _ hc' hcg).mpr ⟨g, rfl⟩).symm
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exfalso
    rw [e1, e2] at hcg hqg
    have hyz : g • y' = y := IsCorner.unique T.not_crosses hcg hc
    rw [hyz, hq] at hqg
    exact hf (Prod.mk.inj hqg).1
  · rw [e1, e2] at hcg hqg
    obtain ⟨z, hz⟩ : ∃ z, z = g • y' := ⟨_, rfl⟩
    rw [← hz] at hcg hqg
    have hc1 : IsCorner T.label x y v := hc.rotate
    have hc2 : IsCorner T.label y v x := hc1.rotate
    have hd1 : IsCorner T.label v z x := hcg.rotate
    have hd2 : IsCorner T.label z x v := hd1.rotate
    have q1 : π (x, y, v) = (f₁, k₁ + 1) := by rw [h2 v x y hc, hq]
    have q2 : π (y, v, x) = (f₁, k₁ + 2) := by rw [h2 x y v hc1, q1, add_assoc]; rfl
    have r1 : π (v, z, x) = (f₂, k₂ + 1) := by rw [h2 x v z hcg, hqg]
    have r2 : π (z, x, v) = (f₂, k₂ + 2) := by rw [h2 v z x hd1, r1, add_assoc]; rfl
    obtain ⟨s1, s2⟩ := hc.sbtw_square hcg
    refine ⟨z, x, y, v, ⟨s1, s2, hd2.2.1, hc1.2.1, hc2.2.1, hd1.2.1, hcg.2.1⟩,
      (congrArg T.label Sym2.eq_swap).trans hl, ?_, ?_, ?_, ?_⟩
    · rw [h1 x y v hc1, q1]
    · rw [h1 y v x hc2, q2]
    · rw [h1 v z x hd1, r1]
    · rw [h1 z x v hd2, r2]

variable [DecidableEq F]

end FareySet.IdealTriangulation
