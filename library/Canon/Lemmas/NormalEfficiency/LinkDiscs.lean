/-
The discs of a vertex link.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateVectors
import Canon.Lemmas.NormalSurface.Gluing.LinkCoordinates
import Canon.Lemmas.ThreeDIndex.Surfaces

/-!
# The discs of a vertex link

A realised normal surface has the coordinates of the link of an ideal vertex exactly when it
consists of one triangle at each corner at that vertex.

## Main results

* `ComparisonTheorems.NormalEfficiency.isVertexLink_iff_exists_discs`.
-/

open Set TuraevViro GluedTetrahedra

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- The coordinates of a vertex link: a triangle at each corner at the vertex. -/
theorem pieceCoordinates_of_isVertexLink {N : T.NormalSurface} {c : T.Cusp} (hN : N.IsVertexLink c)
    (t : T.Tet) (k : Fin 10) [∀ a, Decidable (T.cuspAt t a = c)] :
    N.pieceCoordinates (t, k) =
      if h : k.val < 4 then if T.cuspAt t ⟨k.val, h⟩ = c then 1 else 0 else 0 := by
  split_ifs with h4 hc
  · have := N.pieceCoordinates_tri t ⟨k.val, h4⟩
    rw [hN.1, if_pos hc] at this
    exact this
  · have := N.pieceCoordinates_tri t ⟨k.val, h4⟩
    rw [hN.1, if_neg hc] at this
    exact this
  · by_cases h7 : k.val < 7
    · obtain ⟨j, rfl⟩ : ∃ j : Fin 3, (j.natAdd 4).castLE (by norm_num) = k :=
        ⟨⟨k.val - 4, by omega⟩, Fin.ext (by simp; omega)⟩
      rw [N.pieceCoordinates_quad, hN.2]
    · obtain ⟨o, rfl⟩ : ∃ o : Fin 3, o.natAdd 7 = k :=
        ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
      exact N.pieceCoordinates_octagon t o

/-- **A realised normal surface is a vertex link** exactly when it consists of one triangle at each
corner at an ideal vertex. -/
theorem isVertexLink_iff_exists_discs {N : T.NormalSurface} {S : Set g.space}
    (h : g.HasPieceCoordinates S N.pieceCoordinates) (c : T.Cusp) :
    N.IsVertexLink c ↔ ∀ t, ∃ D : Fin 4 → Set (stdSimplex ℝ (Fin 4)),
      (∀ a, T.cuspAt t a = c → IsDiscSeparating {a} (D a)) ∧ (∀ a, T.cuspAt t a ≠ c → D a = ∅) ∧
        Pairwise (fun a b => Disjoint (D a) (D b)) ∧ g.tetrahedronPart t S = ⋃ a, D a := by
  classical
  constructor
  · intro hN t
    obtain ⟨D, hD, hdisj, hpart⟩ := h t
    have hval := pieceCoordinates_of_isVertexLink hN t
    refine ⟨fun a => ⋃ i, D ⟨a.castLE (by norm_num), i⟩, fun a ha => ?_, fun a ha => ?_, ?_, ?_⟩
    · have h1 : N.pieceCoordinates (t, a.castLE (by norm_num)) = 1 := by
        rw [N.pieceCoordinates_tri, hN.1, if_pos ha]
      have : Unique (Fin (N.pieceCoordinates (t, a.castLE (by norm_num)))) := by
        rw [h1]
        infer_instance
      have hp := hD ⟨a.castLE (by norm_num), default⟩
      rw [TetrahedralGluing.isPieceOfType_corner] at hp
      convert hp
      exact ciSup_unique
    · have h0 : N.pieceCoordinates (t, a.castLE (by norm_num)) = 0 := by
        rw [N.pieceCoordinates_tri, hN.1, if_neg ha]
      have : IsEmpty (Fin (N.pieceCoordinates (t, a.castLE (by norm_num)))) := by
        rw [h0]
        infer_instance
      exact iUnion_of_empty _
    · intro a b hab
      simp only [disjoint_iUnion_left, disjoint_iUnion_right]
      exact fun i j => hdisj fun e =>
        hab (by simpa [Fin.ext_iff] using congrArg (fun p => p.1.val) e)
    · rw [hpart]
      ext y
      simp only [mem_iUnion]
      constructor
      · rintro ⟨⟨k, i⟩, hy⟩
        have hi := i.pos
        rw [hval] at hi
        split_ifs at hi with h4 hc
        · exact ⟨⟨k.val, h4⟩, i, hy⟩
        all_goals omega
      · rintro ⟨a, i, hy⟩
        exact ⟨_, hy⟩
  · intro hS
    suffices hc : g.HasPieceCoordinates S (NormalSurface.cuspLink c).pieceCoordinates by
      have e := TetrahedralGluing.HasPieceCoordinates.unique g h hc
      refine ⟨fun t a => ?_, fun t j => ?_⟩
      · rw [← N.pieceCoordinates_tri, e, NormalSurface.pieceCoordinates_tri]
      · rw [← N.pieceCoordinates_quad, e, NormalSurface.pieceCoordinates_quad]
    intro t
    obtain ⟨D, hD, hD0, hdisj, hpart⟩ := hS t
    have hval := pieceCoordinates_of_isVertexLink (N := NormalSurface.cuspLink c)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ t
    have hk : ∀ p : Σ k : Fin 10, Fin ((NormalSurface.cuspLink c).pieceCoordinates (t, k)),
        ∃ hk : p.1.val < 4, T.cuspAt t ⟨p.1.val, hk⟩ = c := by
      rintro ⟨k, i⟩
      have hi := i.pos
      rw [hval] at hi
      split_ifs at hi with h4 hc
      · exact ⟨h4, hc⟩
      all_goals omega
    have hone : ∀ k, (NormalSurface.cuspLink c).pieceCoordinates (t, k) ≤ 1 := fun k => by
      rw [hval]
      split_ifs <;> omega
    refine ⟨fun p => D ⟨p.1.val, (hk p).1⟩, fun p => ?_, ?_, ?_⟩
    · obtain ⟨h4, hv⟩ := hk p
      have := hD ⟨p.1.val, h4⟩ hv
      rwa [← TetrahedralGluing.isPieceOfType_corner] at this
    · rintro ⟨k, i⟩ ⟨l, j⟩ hne
      refine hdisj fun e => hne ?_
      obtain rfl : k = l := Fin.ext (congrArg (fun c : Fin 4 => c.val) e :)
      exact congrArg (Sigma.mk k) (Fin.ext (by have := hone k; omega))
    · rw [hpart]
      ext y
      simp only [mem_iUnion]
      constructor
      · rintro ⟨a, hy⟩
        by_cases hv : T.cuspAt t a = c
        · exact ⟨⟨a.castLE (by norm_num), ⟨0, by simp [hval, hv]⟩⟩, by simpa using hy⟩
        · simp [hD0 a hv] at hy
      · rintro ⟨p, hy⟩
        exact ⟨_, hy⟩

end ComparisonTheorems.NormalEfficiency
