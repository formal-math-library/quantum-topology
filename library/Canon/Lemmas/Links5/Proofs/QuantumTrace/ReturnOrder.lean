/-
The order along the boundary and the parameters of the sides of a face.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.PositiveOrder
import Canon.Lemmas.Links5.Proofs.MullerBasis.Punctured
import Canon.Lemmas.QuantumTrace.Lead.HalfDiscExchange

/-!
# The order along the boundary sides of a face

The parameter of a side of a face increases in the direction of the boundary.

## Main result

* `Links5.exists_isSidePoint_lt`: of two points on one boundary side the earlier one has the smaller
  parameter.
-/

noncomputable section

open Set Skein Surface
open scoped Manifold ContDiff

namespace Links5

variable {S : Canon.MarkedSurface} {F E : Type*} {lam : IdealTriangulation S.punctured F E}

/-- If a path along the boundary leads from one point of a side to another one, the parameter of the
first point is smaller than that of the second. -/
theorem exists_isSidePoint_lt (hS : S.IsPuncturedBordered)
    (h : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S)) {f : F} {k : Fin 3} {x y : S.punctured}
    (hx : x ∈ lam.edgeSet (lam.side f k)) (hy : y ∈ lam.edgeSet (lam.side f k))
    (hxy : S.BoundaryPrecedes x y) :
    ∃ t₁ t₂, lam.IsSidePoint f k t₁ x ∧ lam.IsSidePoint f k t₂ y ∧ t₁ < t₂ := by
  have hxb : (x : S.carrier) ∈ S.boundary := by
    obtain ⟨γ, s, t, -, hs, hst, ht, hγ, -, hb⟩ := hxy
    exact hγ ▸ (hb s ⟨hs, hst.trans ht⟩).2.1
  have hsymm := Canon.MarkedSurface.not_boundaryPrecedes_symm (hS.2 x hxb) hxy
  obtain ⟨e, he, hxe⟩ := IdealTriangulation.mem_boundary_iff.1
    ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hxb : x ∈ (𝓡∂ 2).boundary S.punctured)
  obtain rfl : e = lam.side f k := by
    by_contra hne
    exact disjoint_left.1 (lam.edgeSet_disjoint hne) hxe hx
  obtain ⟨f₁, k₁, a, ha, ha2, hax⟩ := hx
  obtain ⟨f₂, k₂, b, hb, hb2, hby⟩ := hy
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.unique (y₁ := (f₁, k₁)) (y₂ := (f, k)) ha rfl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.unique (y₁ := (f₂, k₂)) (y₂ := (f₁, k₁)) hb rfl)
  have hxa : lam.IsSidePoint f₂ k₂ _ x := ⟨a, ha2, rfl, hax⟩
  have hyb : lam.IsSidePoint f₂ k₂ _ y := ⟨b, hb2, rfl, hby⟩
  refine ⟨_, _, hxa, hyb, lt_of_not_ge fun hle => ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨ψ, hψ, hqa, hqb⟩ := exists_isOrientedHalfDisc_of_isSidePoint h he hxa hyb hlt
    refine hsymm ((SharedLemmasB.PositiveOrder.boundaryPrecedes_iff hS.2 (preserves_subtypeVal S)).2
      ⟨ψ, hψ, halfPlanePt 0 1, halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num),
        halfPlanePt 0 (-1), halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num),
        by simp [halfPlanePt_val_zero], by simp [halfPlanePt_val_zero],
        by simp [halfPlanePt_val_one], hqb.symm, hqa.symm⟩)
  · obtain rfl : x = y := hxa.eq (heq ▸ hyb)
    exact hsymm hxy

end Links5
