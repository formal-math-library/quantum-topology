/-
The model surface of the closed skein domain: a closed surface triangulated along a pants pattern.
-/
import Canon.Lemmas.Surface.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangulation
import Canon.Lemmas.Surface.IdealRealization.PantsEssential
import Canon.Lemmas.Surface.TypeCompact

/-!
# A closed surface triangulated along a pants pattern

For every genus `g ≥ 2` there is a closed oriented smooth surface of genus `g` triangulated by
the closed triangles of a pants pattern: each pair of pants is cut into ten triangles, and all
the vertices of the triangles lie on the pants curves, one on each.  The surface is the
compactification of the glued space of the ideal triangles of the pattern `cyclic (g - 1)`,
with its closed triangles (`Surface.IdealRealization.exists_closedTriangulation`).

## Main statements

* `Surface.PantsPattern.exists_cyclicPantsModel`: the closed model of the pattern `cyclic m`,
  of genus `m + 1`, with `3 m` vertices.
* `Surface.PantsPattern.exists_pantsModel`: a pants pattern and its closed model, of every genus
  `g ≥ 2`; the model is connected, and every pants curve has a non-zero value under integers on
  the curves which add up to zero around every pair of pants.
-/

open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace PantsPattern

/-- **The closed model of the cyclic pants pattern.**  For `m ≥ 1` there is a compact oriented
smooth surface `S` of genus `m + 1` without boundary, triangulated by the `10 m` closed triangles
of the pattern `cyclic m` with `3 m` vertices, one on each pants curve, such that the ideal
triangulation of the complement of the vertices by the same triangles is smooth. -/
theorem exists_cyclicPantsModel {m : ℕ} (hm : 0 < m) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (V : Set S)
      (T : PuncturedIdealTriangulation S V ((Fin m × Bool) × (Bool ⊕ Fin 3))
        (Fin m × Fin 3 ⊕ (Fin m × Bool) × Fin 3 × Bool))
      (U : Opens S) (lam : IdealTriangulation U ((Fin m × Bool) × (Bool ⊕ Fin 3))
        (Fin m × Fin 3 ⊕ (Fin m × Bool) × Fin 3 × Bool)),
      CompactSpace S ∧ T2Space S ∧ (𝓡∂ 2).boundary S = ∅ ∧ IsOfType S (m + 1) 0 0 ∧
        V.ncard = 3 * m ∧ T.side = (cyclic m).side ∧ IsSmoothClosedTriangulation o T lam := by
  have : Fact (SideLeTwo (cyclic m).side) := ⟨(cyclic m).sideLeTwo_side⟩
  have : Nonempty ((Fin m × Bool) × (Bool ⊕ Fin 3)) := ⟨((⟨0, hm⟩, false), Sum.inl false)⟩
  have := connectedSpace_cyclic hm
  obtain ⟨S, _, _, _, o, V, T, U, lam, hc, ht, hbd, htype, hV, hside, hU, hls, hlf, hsm⟩ :=
    IdealRealization.exists_closedTriangulation (side := (cyclic m).side)
      (cyclic m).side_surjective (cyclic m).not_isBoundarySide_side (isOfType_cyclic hm)
  refine ⟨S, inferInstance, inferInstance, inferInstance, o, V, T, U, lam, hc, ht, hbd, htype,
    ?_, hside, ⟨hU, hls, hlf, hsm⟩⟩
  rw [hV, card_quot_cornerGlued_side, Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]

/-- **Existence of the model.**  For every genus `g ≥ 2` there are a pants pattern `Q` and a
compact connected oriented smooth surface `S` of genus `g` without boundary which is
triangulated by the closed triangles of `Q`, with one vertex on each pants curve, such that the
ideal triangulation of the complement of the vertices by the same triangles is smooth.
Moreover, for every pants curve there are integers on the pants curves, not zero on this curve,
which add up to zero around every pair of pants. -/
theorem exists_pantsModel (g : ℕ) (hg : 2 ≤ g) :
    ∃ (P Γ : Type) (_ : Fintype P) (_ : Fintype Γ) (Q : PantsPattern P Γ)
      (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (V : Set S)
      (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
      (U : Opens S) (lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)),
      CompactSpace S ∧ T2Space S ∧ ConnectedSpace S ∧ (𝓡∂ 2).boundary S = ∅ ∧
        IsOfType S g 0 0 ∧ T.side = Q.side ∧ IsSmoothClosedTriangulation o T lam ∧
        ∀ c : Γ, ∃ w : Γ → ℤ, w c ≠ 0 ∧
          ∀ p, w (Q.curve p 0) + w (Q.curve p 1) + w (Q.curve p 2) = 0 := by
  obtain ⟨S, _, _, _, o, V, T, U, lam, hc, ht, hbd, htype, -, hside, hT⟩ :=
    exists_cyclicPantsModel (m := g - 1) (by omega)
  rw [show g - 1 + 1 = g by omega] at htype
  exact ⟨Fin (g - 1) × Bool, Fin (g - 1) × Fin 3, inferInstance, inferInstance, cyclic (g - 1),
    S, inferInstance, inferInstance, inferInstance, o, V, T, U, lam, hc, ht,
    htype.connectedSpace, hbd, htype, hside, hT, exists_winding_cyclic (g - 1)⟩

end PantsPattern

end Surface
