/-
A vector field transverse to three families of curves without triple points.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field

/-!
# Fields transverse to three families of curves

Three families of closed curves cross pairwise and no point is on all three.  Then near every point
only two of them are to be looked at, so a constant field of a chart points to prescribed sides
there, and a continuous field does so along all the curves.

## Main result

* `FloerAnalysis.TransverseField.exists_transverse_triple`.
-/

noncomputable section

namespace FloerAnalysis

namespace TransverseField

open Set HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b c : Fin d → Circle → S}

/-- A point off a family of curves has a neighbourhood off it. -/
theorem isOpen_offFamily (hc : IsCurveFamily c) : IsOpen (⋃ k, range (c k))ᶜ :=
  (isClosed_iUnion_of_finite fun k => (isCompact_range (hc.continuous k)).isClosed).isOpen_compl

/-- **A field transverse to three families.**  For three families that cross pairwise, without
triple points, and for any choice of sides there is a continuous field pointing to these sides
along all the curves. -/
theorem exists_transverse_triple (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (htriple : ∀ i j k r s t, a i r = b j s → b j s ≠ c k t) {sa sb sc : Fin d → ℝ}
    (hsa : ∀ k, sa k ≠ 0) (hsb : ∀ k, sb k ≠ 0) (hsc : ∀ k, sc k ≠ 0) :
    ∃ V : S → ℂ, IsContinuousField V ∧ PointsTo a sa V ∧ PointsTo b sb V ∧ PointsTo c sc V := by
  obtain ⟨V, hV, -, hP⟩ := exists_transverse_of_local (e := ![a, b, c]) (s := ![sa, sb, sc])
    (Fin.forall_fin_succ.2 ⟨ha, Fin.forall_fin_two.2 ⟨hb, hc⟩⟩) fun x => by
      by_cases hxc : x ∈ ⋃ k, range (c k)
      · by_cases hxb : x ∈ ⋃ k, range (b k)
        · have hxa : x ∉ ⋃ k, range (a k) := by
            simp only [mem_iUnion, mem_range] at hxb hxc ⊢
            rintro ⟨i, r, h⟩
            obtain ⟨j, s, h'⟩ := hxb
            obtain ⟨k, t, h''⟩ := hxc
            exact htriple i j k r s t (h.trans h'.symm) (h'.trans h''.symm)
          obtain ⟨C, U, hU, hx, hs, hB, hC⟩ := exists_local hb hc hbc hsb hsc x
          exact ⟨C, U ∩ _, hU.inter (isOpen_offFamily ha), ⟨hx, hxa⟩, inter_subset_left.trans hs,
            Fin.forall_fin_succ.2 ⟨fun k t h => (h.2 (mem_iUnion.2 ⟨k, mem_range_self t⟩)).elim,
              Fin.forall_fin_two.2 ⟨fun k t h => hB k t h.1, fun k t h => hC k t h.1⟩⟩⟩
        · obtain ⟨C, U, hU, hx, hs, hA, hC⟩ := exists_local ha hc hac hsa hsc x
          exact ⟨C, U ∩ _, hU.inter (isOpen_offFamily hb), ⟨hx, hxb⟩, inter_subset_left.trans hs,
            Fin.forall_fin_succ.2 ⟨fun k t h => hA k t h.1, Fin.forall_fin_two.2
              ⟨fun k t h => (h.2 (mem_iUnion.2 ⟨k, mem_range_self t⟩)).elim,
                fun k t h => hC k t h.1⟩⟩⟩
      · obtain ⟨C, U, hU, hx, hs, hA, hB⟩ := exists_local ha hb hab hsa hsb x
        exact ⟨C, U ∩ _, hU.inter (isOpen_offFamily hc), ⟨hx, hxc⟩, inter_subset_left.trans hs,
          Fin.forall_fin_succ.2 ⟨fun k t h => hA k t h.1, Fin.forall_fin_two.2
            ⟨fun k t h => hB k t h.1,
              fun k t h => (h.2 (mem_iUnion.2 ⟨k, mem_range_self t⟩)).elim⟩⟩⟩
  exact ⟨V, hV, hP 0, hP 1, hP 2⟩

end TransverseField

end FloerAnalysis

end
