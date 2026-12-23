/-
1-efficient triangulations and the vectors of normal surfaces.
-/
import Canon.Lemmas.NormalEfficiency.DoubledSurface
import Canon.Lemmas.NormalEfficiency.VectorTypes
import Canon.ThreeDIndex.NormalSurface.Efficiency

/-!
# 1-efficient triangulations and the vectors of normal surfaces

An oriented ideal triangulation is 1-efficient exactly when every connected vector of a normal
surface with non-negative Euler characteristic is that of a vertex link and has Euler
characteristic zero.  The condition on embedded surfaces is only needed for spheres and tori: the
double of a one-sided projective plane or Klein bottle is a sphere or a torus.

## Main results

* `ComparisonTheorems.NormalEfficiency.isOneEfficient_of_spheres_of_tori` and
  `ComparisonTheorems.NormalEfficiency.isOneEfficient_of_vectors`: 1-efficient triangulations.
-/

open Metric Topology TuraevViro AlgebraicTopology Surface

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The double of a vector is coorientable: the two copies of a piece are the two sides of a
neighbourhood of it. -/
theorem isCoorientable_double (g : TetrahedralGluing T.Tet) (N : T.NormalSurface) :
    g.IsCoorientable (double N).pieceCoordinates := by
  rw [pieceCoordinates_double]
  have key : ∀ (p : T.Tet × Fin 10 × ℕ) a b i, IsPieceArc (2 • N.pieceCoordinates) p a b i →
      (p.2.2 : ZMod 2) + layerReversal p.2.1 b = (i : ZMod 2) := by
    rintro ⟨t, k, j⟩ a b i ⟨hj, -, rfl⟩
    dsimp only at hj ⊢
    have hk : k.val < 7 := not_le.1 fun h => by simp [pieceCoordinates_eq_zero N t k h] at hj
    have hj' : j / 2 < N.pieceCoordinates (t, k) := by simp at hj; omega
    have h := pieceLayer_two_nsmul (j : ZMod 2) b hk hj'
    have hv : 2 * (j / 2) + ((j : ZMod 2)).val = j := by
      rw [ZMod.val_natCast]
      omega
    rw [hv] at h
    rw [h]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id, show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  exact ⟨fun p => (p.2.2 : ZMod 2), fun p q a b i _ hp _ hq =>
    (key p a b i hp).trans (key q _ _ i hq).symm⟩

/-- **Spheres and tori suffice.**  If no normal surface is a sphere and the normal tori link ideal
vertices, then the only connected vectors of non-negative Euler characteristic are those of vertex
links. -/
theorem isOneEfficient_of_spheres_of_tori (hT : T.IsOrientedIdeal)
    (h0 : ∀ S : Set M, IsNormalSurface T S →
      ¬Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h1 : ∀ S : Set M, IsNormalSurface T S → Nonempty (S ≃ₜ Circle × Circle) →
      IsVertexLinking T S) : T.IsOneEfficient := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  have hrev := hT.not_hasReversedEdge
  have hsphere : ∀ N : T.NormalSurface, N.IsConnected → 2 ≤ N.eulerChar → False :=
    fun N hN hχ => by
    obtain ⟨S, hS⟩ := exists_hasCoordinates N
    have h := hS.types hrev hN
    exact h0 S hS.1 (h.2.1.1 (le_antisymm h.1 hχ))
  have htorus : ∀ N : T.NormalSurface, N.IsConnected → N.eulerChar = 0 →
      g.IsCoorientable N.pieceCoordinates → ∃ c, N.IsVertexLink c := fun N hN hχ hco => by
    obtain ⟨S, hS⟩ := exists_hasCoordinates N
    exact hS.isVertexLinking_iff.1 (h1 S hS.1 (((hS.types hrev hN).2.2.2.1 hχ).resolve_right
      (hS.not_isNonorientableOfGenus hN ((hS.nonempty_orientation_iff hT hg).2 hco) 2)))
  intro N hN hχ
  -- a one-sided surface would have a double that is a sphere or a torus
  have hco : g.IsCoorientable N.pieceCoordinates := by
    by_contra hco
    have hd := isConnected_double hg hN hco
    have hχd := eulerChar_double N
    rcases hχ.eq_or_lt with h | h
    · obtain ⟨c, hc⟩ := htorus _ hd (by omega) (isCoorientable_double g N)
      exact not_isVertexLink_double N c hc
    · exact hsphere _ hd (by omega)
  have hχ0 : N.eulerChar = 0 := by
    by_contra hne
    rcases (by omega : N.eulerChar = 1 ∨ 2 ≤ N.eulerChar) with h | h
    · exact hsphere _ (isConnected_double_of_odd hT hN (by rw [h]; exact odd_one))
        (by rw [eulerChar_double]; omega)
    · exact hsphere N hN h
  exact ⟨hχ0, htorus N hN hχ0 hco⟩

/-- **1-efficiency from the vectors.** -/
theorem isOneEfficient_of_vectors (hT : T.IsOrientedIdeal) (h : T.IsOneEfficient) :
    IsOneEfficient T := by
  have hrev := hT.not_hasReversedEdge
  refine ⟨fun S hS => ?_, fun S hS => ?_⟩ <;> obtain ⟨N, hN⟩ := hS.exists_hasCoordinates
  · refine ⟨fun hs => ?_, fun ⟨hP, _⟩ => ?_⟩
    · have hc := hN.isConnected_of_type (.inl hs)
      have hχ := (hN.types hrev hc).2.1.2 hs
      have := (h N hc (by omega)).1
      omega
    · have hc := hN.isConnected_of_type (.inr (.inl hP))
      have hχ := (hN.types hrev hc).2.2.1.2 hP
      have := (h N hc (by omega)).1
      omega
  · have hlink (hty : Nonempty (S ≃ₜ Circle × Circle) ∨ IsNonorientableOfGenus S 2) :
        IsVertexLinking T S := by
      have hc := hN.isConnected_of_type (.inr (.inr hty))
      exact hN.isVertexLinking_iff.2 (h N hc ((hN.types hrev hc).2.2.2.2 hty).ge).2
    exact ⟨fun ht => hlink (.inl ht), fun ⟨hK, _⟩ =>
      ((hlink (.inr hK)).nonempty_orientation hT).2 hK⟩

end ComparisonTheorems.NormalEfficiency
