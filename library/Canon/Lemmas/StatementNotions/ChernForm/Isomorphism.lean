/-
Complex structures under isomorphisms of schemes.
-/
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions
import Canon.StatementNotions.ChernForm

/-!
# Complex structures and isomorphisms of schemes

An isomorphism of complex schemes is a homeomorphism of their complex points, and it keeps the
complex structure of a manifold of smooth points.

## Main definitions

* `StatementNotions.analyticPointsHomeo`: the homeomorphism.

## Main results

* `StatementNotions.IsComplexStructure.comp_iso`: the complex structure.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.ValuedPoints FurtherTheory.AnalyticPoints
open scoped Manifold ContDiff

namespace StatementNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X Y : Over (Spec (CommRingCat.of ℂ))} {j : M → analyticPoints X}

/-- An isomorphism of schemes is a homeomorphism of the complex points. -/
def analyticPointsHomeo (u : X ≅ Y) : analyticPoints X ≃ₜ analyticPoints Y where
  toFun := map u.hom
  invFun := map u.inv
  left_inv p := by
    refine Subtype.ext ?_
    change (p.1 ≫ u.hom.left) ≫ u.inv.left = p.1
    rw [Category.assoc, ← Over.comp_left, u.hom_inv_id]
    exact Category.comp_id _
  right_inv p := by
    refine Subtype.ext ?_
    change (p.1 ≫ u.inv.left) ≫ u.hom.left = p.1
    rw [Category.assoc, ← Over.comp_left, u.inv_hom_id]
    exact Category.comp_id _
  continuous_toFun := continuous_map u.hom
  continuous_invFun := continuous_map u.inv

omit [TopologicalSpace M] in
/-- Regular functions on the image of a manifold of points. -/
theorem regularFunction_map (u : X ⟶ Y) {W : Y.left.Opens} (f : Γ(Y.left, W)) :
    regularFunction (map u ∘ j) f = regularFunction j (u.left.app W f) := by
  funext x
  by_cases h : ⊤ ≤ (j x).1 ⁻¹ᵁ (u.left ⁻¹ᵁ W)
  · exact (evalOrZero_of_mem f (p := map u (j x)) h).trans
      ((evalHom_map u (j x) (V := W) h f).trans (evalOrZero_of_mem _ (p := j x) h).symm)
  · exact (show evalOrZero f (map u (j x)) = 0 from dif_neg h).trans
      (show evalOrZero (u.left.app W f) (j x) = 0 from dif_neg h).symm

/-- The complex structure does not change under an isomorphism. -/
theorem IsComplexStructure.comp_iso {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (h : IsComplexStructure I j J) (u : X ≅ Y) :
    IsComplexStructure I (analyticPointsHomeo u ∘ j) J := by
  refine ⟨(analyticPointsHomeo u).isOpenEmbedding.comp h.1, fun {W} f ↦ ?_,
    fun x v hv ↦ h.2.2 x v fun {W} f hx ↦ ?_⟩
  · have hf := regularFunction_map (j := j) u.hom f
    exact hf ▸ h.2.1 (u.hom.left.app W f)
  · have hf := regularFunction_map (j := analyticPointsHomeo u ∘ j) u.inv f
    have hj : map u.inv ∘ analyticPointsHomeo u ∘ j = j :=
      funext fun y ↦ (analyticPointsHomeo u).symm_apply_apply (j y)
    rw [hj] at hf
    rw [hf]
    refine hv _ ?_
    have hx' : ⊤ ≤ (map u.inv (analyticPointsHomeo u (j x))).1 ⁻¹ᵁ W := by
      rw [show map u.inv (analyticPointsHomeo u (j x)) = j x from congrFun hj x]
      exact hx
    exact hx'

end StatementNotions
