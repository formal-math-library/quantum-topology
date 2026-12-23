/-
Normal multicurves of an ideal triangulation: every curve of the second of two aligned cut
curve systems is a partner.
-/
import Canon.Lemmas.Surface.NormalCurve.Aligned
import Canon.Lemmas.Surface.NormalCurve.Matching

/-!
# The partner map of two aligned cut curve systems is surjective

For the uniqueness of the normal position of a multicurve with given numbers of points on the
edges (Bonahon–Wong, *Quantum traces*, Proposition 29).  Let every curve `γ i` of a family of
cut closed curves be aligned (`Surface.IdealTriangulation.IsAligned`) with the curve `γ' (σ i)`
of a cut curve system, run forwards or backwards.  If the two families have the same numbers of
points on the sides of the faces, then every curve of the second is a partner: its first cut
point has a rank on its side, a point of the first family on that side has this rank and is an
end of a piece of one of its curves, and the corresponding cut point of the partner of this
curve is a point of the second family on that side with the same rank, so it is the cut point
we started from.

## Main statement

* `Surface.IdealTriangulation.IsAligned.surjective`: the partner map `σ` is surjective.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E} {n n' : ℕ} {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S}
  {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F} {a b : Fin n → ℤ → Fin 3}
  {y : Fin n → ℤ → ℝ → Fin 3 → ℝ} {m' : Fin n' → ℕ} {t' : Fin n' → ℤ → ℝ}
  {f' : Fin n' → ℤ → F} {a' b' : Fin n' → ℤ → Fin 3} {y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}
  {σ : Fin n → Fin n'} {ε : Fin n → ℝ} {t'' : Fin n → ℤ → ℝ}
  {y'' : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- A point of the second system which lies on a side of a face at a parameter of the same rank
as a point of the curve `γ' (σ i)` on that side is this point, so its curve is `γ' (σ i)`. -/
private theorem eq_of_sideRank_eq (hγ' : IsCurveSystem γ')
    (hfin' : ∀ g k, (lam.sideParams (⋃ i, range (γ' i)) g k).Finite) {i : Fin n} {i' : Fin n'}
    {g : F} {k : Fin 3} {τ' τ'' s' s'' : ℝ}
    (hX' : lam.IsSidePoint g k τ' (γ' i' s')) (hX'' : lam.IsSidePoint g k τ'' (γ' (σ i) s''))
    (hr : lam.sideRank (⋃ i, range (γ' i)) g k τ'' = lam.sideRank (⋃ i, range (γ' i)) g k τ') :
    σ i = i' := by
  have hτ' : τ' ∈ lam.sideParams (⋃ i, range (γ' i)) g k :=
    ⟨γ' i' s', mem_iUnion.2 ⟨i', mem_range_self s'⟩, hX'⟩
  have hτ'' : τ'' ∈ lam.sideParams (⋃ i, range (γ' i)) g k :=
    ⟨γ' (σ i) s'', mem_iUnion.2 ⟨σ i, mem_range_self s''⟩, hX''⟩
  have hττ : τ'' = τ' := sideRank_injOn (hfin' g k) hτ'' hτ' hr
  rw [hττ] at hX''
  exact (hγ'.eq_imp (σ i) i' s'' s' (hX''.eq hX')).1

/-- **The partner map is surjective.**  If every curve `γ i` of a family of cut closed curves
is aligned with the curve `γ' (σ i)` of a cut curve system, run forwards or backwards, and the
two families have the same numbers of points on every side of every face, then `σ` is
surjective: every curve of the second family is the partner of a curve of the first. -/
theorem IsAligned.surjective (hγ' : IsCurveSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (m' i) (t' i) (f' i) (a' i) (b' i) (y' i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard =
      (lam.sideParams (⋃ i, range (γ' i)) g k).ncard)
    (hal : ∀ i, lam.IsAligned (⋃ i, range (γ i)) (⋃ i, range (γ' i)) (γ i)
      (fun s => γ' (σ i) (ε i * s)) (m i) (t i) (t'' i) (f i) (a i) (b i) (y i) (y'' i)) :
    Function.Surjective σ := by
  intro i'
  have hcs := fun i => (hal i).left
  have hfin' := IsNormalSystem.finite_sideParams hcs'
  -- the first cut point of `γ' i'`, its side and its rank
  have hX' := (hcs' i').isSidePoint_start 0
  have hτ' : y' i' 0 (t' i' 0) (a' i' 0 + 1) ∈
      lam.sideParams (⋃ i, range (γ' i)) (f' i' 0) (a' i' 0) :=
    ⟨γ' i' (t' i' 0), mem_iUnion.2 ⟨i', mem_range_self _⟩, hX'⟩
  have hlt := sideRank_lt (hfin' _ _) hτ'
  rw [← hN] at hlt
  -- a point of the first family on that side with the same rank: an end of a piece
  obtain ⟨τ, hτ, hτr⟩ := exists_sideRank_eq (IsNormalSystem.finite_sideParams hcs _ _) hlt
  obtain ⟨i, j, ⟨hf, ha, hy⟩ | ⟨hf, hb, hy⟩⟩ :=
    IsNormalSystem.exists_piece_of_mem_sideParams hcs hτ
  · -- the start of the piece `j` of `γ i`
    refine ⟨i, eq_of_sideRank_eq hγ' hfin' hX' (τ'' := y'' i j (t'' i j) (a' i' 0 + 1))
      (s'' := ε i * t'' i j) ?_ ?_⟩
    · have h := (hal i).right.isSidePoint_start j
      rwa [hf, ha] at h
    · have h := (hal i).sideRank_start j
      rw [hf, ha, hy, hτr] at h
      exact h
  · -- the end of the piece `j` of `γ i`
    refine ⟨i, eq_of_sideRank_eq hγ' hfin' hX' (τ'' := y'' i j (t'' i (j + 1)) (a' i' 0 + 1))
      (s'' := ε i * t'' i (j + 1)) ?_ ?_⟩
    · have h := (hal i).right.isSidePoint_stop j
      rwa [hf, hb] at h
    · have h := (hal i).sideRank_stop j
      rw [hf, hb, hy, hτr] at h
      exact h

end IdealTriangulation

end Surface
