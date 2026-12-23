/-
Analytic data for holomorphic disks and for holomorphic polygons.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.Face
import Canon.Sutured.Floer

/-!
# Data for disks and data for polygons

Nearly symmetric almost complex structures are taken for marked points, an open set about the
diagonal of the symmetric product and a Kähler metric.  The library has these data twice: for two
families of curves on any surface without boundary, as sutured Floer homology uses them, and for
the families of circles of a multi-diagram on a closed surface.

Data of a multi-diagram are data for any two of its families.  For a diagram with two families the
data of a multi-diagram are the same as data for the two families in which the basepoints are
marked.

## Main definitions

* `SharedLemmasB.PolygonData.pairData`: the data of a multi-diagram for two of its families.
* `SharedLemmasB.PolygonData.equiv`: both sorts of data are the same for two families.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.PolygonData

/-- The data of a multi-diagram are data for any two of its families, with the same marked points,
open set and metric. -/
def pairData {n : ℕ} {D : MultiDiagram n} (A : MultiAnalyticData D) {i j : Fin n}
    (h : i ≠ j) :
    Sutured.SurfaceFloerData (range ∘ D.curve i) (range ∘ D.curve j) where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  exists_isNearlySymmetric := A.exists_isNearlySymmetric.imp fun _ hJ => hJ i j
  meetsEveryRegion := by
    have he : Injective ![i, j] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hc : ⋃ a, ⋃ c, range ((D.face ![i, j] he le_rfl).curve a c) =
        ⋃ k, (range ∘ D.curve i) k ∪ (range ∘ D.curve j) k := by
      rw [iUnion_union_distrib]
      ext x
      simp [Fin.exists_fin_two]
    intro p hp
    rw [← hc] at hp ⊢
    exact (A.face ![i, j] he le_rfl).meetsEveryRegion p hp
  exists_compact := ⟨univ, isCompact_univ, fun p ⟨k, hk⟩ => absurd (mem_univ (p k)) hk⟩
  disjoint_closure := (A.disjoint_closure i).union_right (A.disjoint_closure j)

/-- **For two families both sorts of data are the same**: the data of a multi-diagram with two
families, and data for the two families in which the basepoints are marked. -/
def equiv (D : MultiDiagram 2) :
    MultiAnalyticData D ≃
      {T : Sutured.SurfaceFloerData (range ∘ D.curve 0) (range ∘ D.curve 1) //
        ∀ m, D.w m ∈ T.marked} where
  toFun A := ⟨pairData A zero_ne_one, A.w_mem⟩
  invFun T :=
    { marked := T.1.marked
      nearDiagonal := T.1.nearDiagonal
      metric := T.1.metric
      exists_isNearlySymmetric := by
        obtain ⟨J, ⟨hfin, hoff, hV, hdiag, hB, hT, hg⟩, hJ⟩ := T.1.exists_isNearlySymmetric
        have h := disjoint_union_right.1 hT
        have hoff' := disjoint_iUnion_right.1 hoff
        refine ⟨J, fun i j => ⟨⟨hfin, disjoint_iUnion_right.2 fun k =>
          disjoint_union_right.2 ⟨?_, ?_⟩, hV, hdiag, hB, disjoint_union_right.2 ⟨?_, ?_⟩, hg⟩,
          hJ⟩⟩
        · fin_cases i
          exacts [(disjoint_union_right.1 (hoff' k)).1, (disjoint_union_right.1 (hoff' k)).2]
        · fin_cases j
          exacts [(disjoint_union_right.1 (hoff' k)).1, (disjoint_union_right.1 (hoff' k)).2]
        · fin_cases i
          exacts [h.1, h.2]
        · fin_cases j
          exacts [h.1, h.2]
      meetsEveryRegion := by
        intro p hp
        have hc : ⋃ a, ⋃ c, range (D.curve a c) =
            ⋃ k, (range ∘ D.curve 0) k ∪ (range ∘ D.curve 1) k := by
          rw [iUnion_union_distrib]
          ext x
          simp [Fin.exists_fin_two]
        rw [hc] at hp ⊢
        exact T.1.meetsEveryRegion p hp
      w_mem := T.2
      disjoint_closure := fun i => by
        have h := disjoint_union_right.1 T.1.disjoint_closure
        fin_cases i
        exacts [h.1, h.2] }
  left_inv _ := rfl
  right_inv _ := rfl

end SharedLemmasB.PolygonData
