/-
The triangles of the base triangulation of a bordered surface, in the labelled form used for
realisations of triangulations by arcs.
-/
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeClosure
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcCusps
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.Surface.IdealTriangulation.LocalDegree
import Canon.MarkedSurface.TaggedArc.Proofs.BaseTriangulation
import Canon.MarkedSurface.TaggedArc.Realisation

/-!
# Labelled triangles of a bordered surface

A smooth ideal triangulation of a bordered surface without its marked points is put in the form
in which triangulations by arcs are realised: finitely many numbered triangles, positively
oriented in the topological sense, whose interior edges are numbered and close up to simple
curves between marked points, and whose other edges are the boundary segments.

## Main results

* `MarkedSurface.exists_labelledTriangles_of_isSmooth`: the labelled form of a smooth ideal
  triangulation.
* `MarkedSurface.IsBordered.exists_labelledTriangles`: every smooth bordered surface has one.
* `MarkedSurface.IsBordered.exists_realisation`: some labelled arcs have a realisation.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace Topology Module Surface

universe u

noncomputable section

namespace MarkedSurface

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **The labelled form of a smooth triangulation.**  A smooth ideal triangulation of the
complement of the marked points gives numbered triangles with numbered interior edges and
boundary segments: every face has local degree one on its open triangle, every boundary segment
is glued to nothing, and the closure of every interior edge is a simple curve between marked
points which avoids the marked points and the boundary between its ends. -/
theorem exists_labelledTriangles_of_isSmooth {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    {F E : Type} (lam : IdealTriangulation (unmarked M) F E)
    (hlam : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens (unmarked M))) :
    ∃ (n m k : ℕ) (T : IdealTriangulation {x : S // x ∉ M} (Fin m) (Fin n ⊕ Fin k)),
      (∀ e, T.IsBoundaryEdge e ↔ e.isRight) ∧
      (∀ (f : Fin m) (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        (∀ i, 0 < planeToTriangle p i) →
        ∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
          (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
          _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
              ((Manifold.Orientation.euclidean 2).toFun p) = o.toFun (T.faceMap f ⟨_, hp⟩).1 ∧
            (∀ᶠ q in 𝓝 p, ∀ hq : planeToTriangle q ∈ idealTriangle,
              g q = A.symm (extChartAt (𝓡∂ 2) (T.faceMap f ⟨_, hp⟩).1 (T.faceMap f ⟨_, hq⟩).1)) ∧
            IsOrientationPreservingAt g p) ∧
      ∀ i, ∃ γ : unitInterval → S, Continuous γ ∧
        range γ = closure (Subtype.val '' T.edgeSet (Sum.inl i)) ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
        (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
        ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S := by
  classical
  obtain ⟨hfr, hfaces⟩ := hlam
  have := lam.finite_faces
  have := lam.finite_edges
  let h : unmarked M ≃ₜ {x : S // x ∉ M} := Homeomorph.setCongr (s := ((↑M : Set S)ᶜ)) rfl
  obtain ⟨m, ⟨φ⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨n, ⟨ψ₁⟩⟩ := Finite.exists_equiv_fin {e // ¬ lam.IsBoundaryEdge e}
  obtain ⟨k, ⟨ψ₂⟩⟩ := Finite.exists_equiv_fin {e // lam.IsBoundaryEdge e}
  let ψ : E ≃ Fin n ⊕ Fin k :=
    ((Equiv.sumCompl fun e => lam.IsBoundaryEdge e).symm.trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCongr ψ₁ ψ₂)
  have hψ : ∀ e, (ψ e).isRight ↔ lam.IsBoundaryEdge e := fun e => by
    by_cases he : lam.IsBoundaryEdge e
    · simp [ψ, Equiv.sumCompl_symm_apply_of_pos, he]
    · simp [ψ, Equiv.sumCompl_symm_apply_of_neg, he]
  let side : Fin m → Fin 3 → Fin n ⊕ Fin k := fun f j => ψ (lam.side (φ.symm f) j)
  let T : IdealTriangulation {x : S // x ∉ M} (Fin m) (Fin n ⊕ Fin k) :=
    { side := side
      finite_faces := inferInstance
      side_surjective := fun e => by
        obtain ⟨f, j, hf⟩ := lam.side_surjective (ψ.symm e)
        exact ⟨φ f, j, by simp [side, hf]⟩
      side_le_two := fun p q r hpq hqr => by
        rcases lam.side_le_two (φ.symm p.1, p.2) (φ.symm q.1, q.2) (φ.symm r.1, r.2)
          (ψ.injective hpq) (ψ.injective hqr) with h' | h' | h' <;>
          simp only [Prod.ext_iff, EmbeddingLike.apply_eq_iff_eq] at h'
        · exact Or.inl (Prod.ext h'.1 h'.2)
        · exact Or.inr (Or.inl (Prod.ext h'.1 h'.2))
        · exact Or.inr (Or.inr (Prod.ext h'.1 h'.2))
      toHomeomorph := (IdealRealization.mapHomeomorph φ.symm ψ.symm fun f j => by
        simp [side]).trans (lam.toHomeomorph.trans h) }
  have hbd : ∀ e, T.IsBoundaryEdge e ↔ e.isRight := fun e => by
    obtain ⟨e, rfl⟩ := ψ.surjective e
    rw [hψ]
    constructor
    · rintro ⟨p, hp, huniq⟩
      refine ⟨(φ.symm p.1, p.2), ψ.injective hp, fun q hq => ?_⟩
      have h1 := huniq (φ q.1, q.2) (by simp [T, side, hq])
      simp [← h1]
    · rintro ⟨p, hp, huniq⟩
      refine ⟨(φ p.1, p.2), by simp [T, side, hp], fun q hq => ?_⟩
      have h1 := huniq (φ.symm q.1, q.2) (ψ.injective hq)
      simp [← h1]
  refine ⟨n, m, k, T, hbd, fun f p hp hpos => ?_, fun i => ?_⟩
  · have hface : IsPositiveFace o hfr (fun x => (lam.faceMap (φ.symm f) x : S)) :=
      IsPositiveFace.subtypeVal (hfaces (φ.symm f))
    exact hface.exists_localDegree p hp hpos
  · -- the closure of an interior edge
    let Ts : IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin m) (Fin n ⊕ Fin k) := T
    obtain ⟨f, j, hfj⟩ := T.side_surjective (Sum.inl i)
    obtain ⟨γ, hc, hr, h0, h1, hinj, hint⟩ :=
      Ts.exists_path_closure_edgeArc M.finite_toSet f j
    refine ⟨γ, hc, ?_, h0, h1, hinj, fun t ht0 ht1 => ?_⟩
    · rw [hr, ← hfj]
      rfl
    · have hmem : ∀ u, FareySet.edgeArc Ts f j u ∈ Ts.edgeSet (Sum.inl i) := fun u => by
        rw [← hfj, ← FareySet.range_edgeArc]
        exact mem_range_self u
      rw [hint t ht0 ht1]
      exact ⟨(FareySet.edgeArc Ts f j _).2, Ts.notMem_boundary_of_mem_edgeSet M.finite_toSet
        (fun hb => by simpa using (hbd (Sum.inl i)).1 hb) (hmem _)⟩

/-- **Labelled triangles exist.**  Every smooth bordered surface with marked points, in the sense
of Fomin, Shapiro and Thurston, is cut into numbered positively oriented ideal triangles whose
interior edges close up to simple curves between marked points. -/
theorem IsBordered.exists_labelledTriangles [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (h : IsBordered o M) :
    ∃ (n m k : ℕ) (T : IdealTriangulation {x : S // x ∉ M} (Fin m) (Fin n ⊕ Fin k)),
      (∀ e, T.IsBoundaryEdge e ↔ e.isRight) ∧
      (∀ (f : Fin m) (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
        (∀ i, 0 < planeToTriangle p i) →
        ∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
          (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
          _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
              ((Manifold.Orientation.euclidean 2).toFun p) = o.toFun (T.faceMap f ⟨_, hp⟩).1 ∧
            (∀ᶠ q in 𝓝 p, ∀ hq : planeToTriangle q ∈ idealTriangle,
              g q = A.symm (extChartAt (𝓡∂ 2) (T.faceMap f ⟨_, hp⟩).1 (T.faceMap f ⟨_, hq⟩).1)) ∧
            IsOrientationPreservingAt g p) ∧
      ∀ i, ∃ γ : unitInterval → S, Continuous γ ∧
        range γ = closure (Subtype.val '' T.edgeSet (Sum.inl i)) ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
        (∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
        ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S := by
  obtain ⟨F, E, lam, hlam⟩ := h.exists_idealTriangulation_isSmooth
  exact exists_labelledTriangles_of_isSmooth lam hlam

/-- **A base realisation.**  Every smooth bordered surface with marked points has labelled arcs
cut out by positively oriented triangles. -/
theorem IsBordered.exists_realisation [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (h : IsBordered o M) :
    ∃ (n : ℕ) (T : Fin n → Arc (𝓡∂ 2) M), Nonempty (Realisation o T) := by
  obtain ⟨n, m, k, T, hb, hpos, -⟩ := h.exists_labelledTriangles
  let Ts : IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin m) (Fin n ⊕ Fin k) := T
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  obtain ⟨G, C, _, _, _, Ec, _, _, _, p, cusp, U, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface Ts
  have hin : ∀ i : Fin n, U.IsInnerEdge (Sum.inl i) := fun i => by
    by_contra hi
    simpa using (hb (Sum.inl i)).1 ((isBoundaryEdge_iff_not_isInnerEdge U hπ (Sum.inl i)).2 hi)
  exact ⟨n, fun i => Arc.mk _ (isSimpleArcCurve_closure_edgeSet U hπ hL (hin i)),
    ⟨⟨m, k, T, hb, fun i => ⟨_, rfl⟩, hpos⟩⟩⟩

end MarkedSurface
