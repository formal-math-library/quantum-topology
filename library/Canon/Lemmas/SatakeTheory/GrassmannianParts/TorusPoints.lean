import Canon.Lemmas.LanglandsStatement.Satake.BoundedPoints
import Canon.Lemmas.SatakeTheory.GrassmannianParts.MultiplicativeGroup
import Canon.SatakeTheory.GrassmannianClass

/-!
# The parts of the affine Grassmannian of the multiplicative group

In the realisation of the multiplicative group by its standard character the part of level `N`
consists of the closed points of the powers `t^m` with `|m| ≤ N`, which are `2 N + 1` points.

## Main results

* `SatakeTheory.grassmannianPart_gm`, `SatakeTheory.ncard_grassmannianPart_gm`
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

variable (k : Type u) [Field k] [IsAlgClosed k] (N : ℕ)

/-- **The part of level `N` of the multiplicative group** consists of the closed points of the
powers `t^m` with `|m| ≤ N`. -/
theorem grassmannianPart_gm : grassmannianPart (gmRealisation k) N =
    (fun m : ℤ => (gmRealisation k).loopClosedPoint N (gmLoop k m)) '' Set.Icc (-N : ℤ) N := by
  refine subset_antisymm (closure_minimal ?_ ?_) ?_
  · rintro _ ⟨g, ⟨hg, -⟩, rfl⟩
    obtain ⟨m, hm, h⟩ := exists_loopClosedPoint_eq hg N le_rfl
    exact ⟨m, abs_le.1 hm, h.symm⟩
  · rw [Set.image_eq_iUnion]
    exact (Set.finite_Icc _ _).isClosed_biUnion fun m _ =>
      (gmRealisation k).isClosed_loopClosedPoint (gmLoop k m)
  · rintro _ ⟨m, hm, rfl⟩
    exact subset_closure ⟨_, ⟨isBounded_gmLoop k (abs_le.2 hm), Set.mem_univ _⟩, rfl⟩

/-- **The part of level `N` of the multiplicative group has `2 N + 1` points.** -/
theorem ncard_grassmannianPart_gm :
    (grassmannianPart (gmRealisation k) N).ncard = 2 * N + 1 := by
  rw [grassmannianPart_gm, (injOn_loopClosedPoint_gmLoop k N).ncard_image,
    Set.ncard_eq_toFinset_card', Set.toFinset_Icc, Int.card_Icc]
  omega

end SatakeTheory

end
