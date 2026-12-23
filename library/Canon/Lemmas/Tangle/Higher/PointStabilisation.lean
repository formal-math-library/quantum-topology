import Canon.Tangle.Higher.Stabilisation

/-!
# Stabilisation of the framed point

Stabilisation carries the framed point of codimension `m` to that of codimension `m + 1`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherBord HigherCat

variable {m k l : ℕ}

/-- The standard intervals with the standard pair put in are the standard intervals. -/
theorem insertAux_standardIntervals (K : Fin (m + k) → SimplexCategory)
    (o : Option (Fin (m + k))) :
    insertAux (l := l) K (fun _ => standardIntervals _ l) o = standardIntervals _ l := by
  cases o <;> rfl

/-- Putting a coordinate into the framed point gives the framed point. -/
theorem TangSimplex.insertCoord_point (K : Fin (m + k) → SimplexCategory) :
    (TangSimplex.point 0 m k (fun i => (K i).len) l).insertCoord =
      TangSimplex.point 0 (m + 1) k (fun i => (((insertIndex m k).obj K) i).len) l := by
  have hI : insertIntervals K (fun _ => standardIntervals _ l) =
      fun _ => standardIntervals _ l :=
    funext fun i => insertAux_standardIntervals K (insertSlot m k i)
  refine TangSimplex.ext_framing (PBordSimplex.ext hI ?_) fun s v hv hv' t => ?_
  · ext x
    refine ⟨fun ⟨⟨h1, h2, h3⟩, h0⟩ => ⟨h1, fun b => ?_, ?_⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨⟨h1, fun b => ?_, ?_⟩, h2 (Fin.last m)⟩⟩
    · induction b using Fin.lastCases with
      | last => exact h0
      | cast b =>
        have := h2 b
        simpa [dropNew, skipNew] using this
    · have h := (mem_boxFamily_insertIntervals K (fun _ => standardIntervals _ l) x.2.1 x.2.2).2
        ⟨h3, by rw [h0]; norm_num, by rw [h0]; norm_num⟩
      rw [hI] at h
      exact h
    · simpa [dropNew, skipNew] using h2 b.castSucc
    · have h : x.2 ∈ boxFamily (insertIntervals K fun _ => standardIntervals _ l) := by
        rw [hI]
        exact h3
      exact ((mem_boxFamily_insertIntervals K (fun _ => standardIntervals _ l) x.2.1 x.2.2).1 h).1
  · have h1 := ((TangSimplex.point 0 m k (fun i => (K i).len) l).insertCoord.framing s).map_one
      ⟨v, hv⟩
    refine Subtype.ext (ContinuousLinearMap.IsStarProjection.ext_iff ?_ ?_ |>.2 ?_)
    · exact (((TangSimplex.point 0 m k (fun i => (K i).len) l).insertCoord.framing s).toFun
        ⟨v, hv⟩ t).2.1
    · exact (((TangSimplex.point 0 (m + 1) k
        (fun i => (((insertIndex m k).obj K) i).len) l).framing s).toFun ⟨v, hv'⟩ t).2.1
    · exact Eq.trans h1 (Submodule.range_starProjection _).symm

end HigherTangle
