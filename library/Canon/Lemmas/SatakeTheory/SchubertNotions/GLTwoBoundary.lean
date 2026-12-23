/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.GLTwoMinuscule
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.SatakeTheory.SchubertNotions.BoundarySum

/-!
# Two comparable orbits of `GL₂` at level one

For `GL₂` and its standard representation at level one the orbit of `(1, -1)` is not closed, the
point of the identity being in its boundary. So there are `IC_(1,-1)` and `IC_0`, and their sum is
not `IC_(1,-1)`.

## Main results

* `SatakeTheory.glTwo_zero_lt_cochar`, `SatakeTheory.schubertCell_cochar_ne_schubertVariety`.
* `SatakeTheory.exists_intersectionCohomology_glTwo`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsStatement.GLTwoSchubert
  HopfAlgebra.GLTwoBorelTorus

namespace SatakeTheory

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- `0` and `(1, -1)` are dominant, `0` is strictly smaller, and `t^(1,-1)` has level one. -/
theorem glTwo_zero_lt_cochar :
    (glTwo k).IsDominant 0 ∧ (glTwo k).IsDominant cochar ∧ (glTwo k).DominanceLE 0 cochar ∧
      0 ≠ cochar ∧ (standard k).IsBounded 1 ((glTwo k).loopPoint cochar) := by
  refine ⟨fun _ _ => le_rfl, (LanglandsSatake.glTwo_isDominant_iff k _).2 (by simp [cochar]), ?_,
    fun h => absurd (DFunLike.congr_fun h ((1, 0) : ℤ × ℤ)) (by simp [cochar]),
    LanglandsSatake.isBounded_glTwo_loopPoint k 1 fun i => by fin_cases i <;> simp [cochar, e]⟩
  change cochar - 0 ∈ AddSubmonoid.closure (glTwo k).positiveCoroots
  rw [sub_zero]
  exact AddSubmonoid.subset_closure ⟨(1, -1), by simp [positiveRoots_eq], isCoroot_upper⟩

omit [CharZero k] in
/-- **The cell of `(1, -1)` at level one is not closed.** -/
theorem schubertCell_cochar_ne_schubertVariety :
    (standard k).schubertCell (glTwo k) 1 cochar ≠
      (standard k).schubertVariety (glTwo k) 1 cochar := fun h =>
  (h.ge (basePoint_mem_schubertVariety k)).2 (subset_closure
    ⟨1, ⟨isBounded_one k, base_mem_closure_arcOrbit k, base_notMem_arcOrbit k⟩, rfl⟩)

/-- **The modules `IC_(1,-1)` and `IC_0` at level one exist**, and their sum is an object of the
Satake category there that is not `IC_(1,-1)`. -/
theorem exists_intersectionCohomology_glTwo :
    ∃ M L : SheafOfModules.{0} (differentialOperatorSheaf ((standard k).latticeAmbient 1 k)),
      (standard k).IsIntersectionCohomology (glTwo k) 1 cochar M ∧
      (standard k).IsIntersectionCohomology (glTwo k) 1 0 L ∧
      (standard k).IsSatakeModule (glTwo k) 1 (M ⊞ L) ∧
      ¬ (standard k).IsIntersectionCohomology (glTwo k) 1 cochar (M ⊞ L) := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  obtain ⟨h0, hc, hle, hne, hb⟩ := glTwo_zero_lt_cochar k
  obtain ⟨M, hM⟩ := (standard k).exists_isIntersectionCohomology hG (glTwo k) hc hb
  obtain ⟨L, hL⟩ := (standard k).exists_isIntersectionCohomology hG (glTwo k) (N := 1) h0
    (LanglandsSatake.isBounded_glTwo_loopPoint k 1 fun i => by simp)
  obtain ⟨h1, -, -, h4⟩ := clauses_intersectionCohomology_biprod hG (glTwo k) (standard k) h0 hc
    hle hne hM hL
  exact ⟨M, L, hM, hL, h1, h4⟩

end SatakeTheory

end
