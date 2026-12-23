/-
The points and arcs of normal discs at the darts of a complex of tetrahedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Numbers
import Canon.Lemmas.Links3.Proofs.NormalSurface.ArcSums
import Canon.Lemmas.Links3.Proofs.NormalSurface.PieceCounts
import Canon.Published3.NormalSurface.EdgeCount
import Canon.Published3.NormalSurface.SolutionSpace

/-!
# Points and arcs at the darts of a complex of tetrahedra

The pattern of given numbers of flat discs counts their points on every dart and their arcs round
the tail of the dart in its face. These are the official numbers for the edge and for the corner of
the tetrahedron.

## Main results

* `Published3.Links.StagePoints.cornerArcs_eq_arcCount`: the arcs round the tail of a dart.
* `Published3.Links.StagePoints.edgePoints_eq_edgeCount`: the points on a dart.
* `Published3.Links.StagePoints.edgePoints_eq_points`: the same without octagons.
-/

open NormalSurfaces.Knottedness Simplicial TuraevViro

namespace Published3.Links.StagePoints

open Published3.NormalSurface (arcCount edgeCount)

variable {n N : ℕ} {v : Fin n → Fin 4 → Fin N} (h : IsStageData v) {x : Fin n × Fin 10 → ℕ}
  (d : Fin h.simplicialComplex.size)

/-- **The arcs round the tail of a dart** are the official ones. -/
theorem cornerArcs_eq_arcCount : h.cornerArcs x d =
    arcCount x (h.dartCoord d).1 (apex (h.dartCoord d).2) (h.dartCoord d).2.1 :=
  ArcSums.arcSum_eq_arcCount x _ (ends_ne _).2.1.symm

/-- **The points on a dart** are the official ones on its edge. -/
theorem edgePoints_eq_edgeCount : h.edgePoints x d =
    edgeCount x (h.dartCoord d).1 ⟨s((h.dartCoord d).2.1, far (h.dartCoord d).2),
      by simpa using (ends_ne (h.dartCoord d).2).1⟩ := by
  have hd := (ends_ne (h.dartCoord d).2).1
  simp only [edgeCount, smul_eq_mul]
  rw [PieceCounts.sum_edgePoints x _ hd, IsStageData.edgePoints, NormalSurfaces.edgeGaps,
    dif_neg hd, Nat.add_sub_cancel]

/-- **The points on a dart without octagons.** Let the official disc weights `y` have at the
tetrahedron `t` the values of `x` at the tetrahedron of the dart, where `x` has no octagons. Then
the points on the dart are the official ones. -/
theorem edgePoints_eq_points {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {y : DiscWeights T ℕ} {t : T.Tet}
    (hy : ∀ u, y t u = x ((h.dartCoord d).1, (finSumFinEquiv u).castLE (by decide)))
    (ho : ∀ k, 7 ≤ k → x ((h.dartCoord d).1, k) = 0) :
    h.edgePoints x d = y.points t
      ⟨{(h.dartCoord d).2.1, far (h.dartCoord d).2}, Finset.card_pair (ends_ne _).1⟩ := by
  have h₁ : ∀ (a b : Fin 4) (h : a ≠ b) (c : Fin 4),
      Published3.NormalSurface.edgePoints ((c.castAdd 3).castAdd 3) ⟨s(a, b), by simpa using h⟩ =
        if c ∈ ({a, b} : Finset _) then 1 else 0 := by
    decide +kernel
  have h₂ : ∀ (a b : Fin 4) (h : a ≠ b) (j : Fin 3),
      Published3.NormalSurface.edgePoints ((j.natAdd 4).castAdd 3) ⟨s(a, b), by simpa using h⟩ =
        if j ≠ TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair h⟩ then 1 else 0 := by
    decide +kernel
  have h₃ (c : Fin 4) : x ((h.dartCoord d).1, (c.castAdd 3).castAdd 3) = y t (.inl c) :=
    (hy (.inl c)).symm
  have h₄ (j : Fin 3) : x ((h.dartCoord d).1, (j.natAdd 4).castAdd 3) = y t (.inr j) :=
    (hy (.inr j)).symm
  have h₅ (j : Fin 3) : x ((h.dartCoord d).1, j.natAdd 7) = 0 :=
    ho _ (Fin.le_def.2 (Nat.le_add_right 7 j))
  have hd := (ends_ne (h.dartCoord d).2).1
  rw [edgePoints_eq_edgeCount, edgeCount, Fin.sum_univ_add (a := 7) (b := 3),
    Fin.sum_univ_add (a := 4) (b := 3)]
  simp only [h₁ _ _ hd, h₂ _ _ hd, h₃, h₄, h₅, smul_zero, Finset.sum_const_zero, add_zero,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_filter,
    DiscWeights.points]

end Published3.Links.StagePoints
