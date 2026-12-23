/-
The contraction along the arcs of a shadow, for any dual families at its edges.
-/
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight

/-!
# Arcs contracted by any dual families

In the contraction along the arcs a basis is chosen at each edge.

## Main results

* `StatementNotions.ShadowCircles.arcContraction_eq_sum`: any dual families give the contraction.
-/

open CategoryTheory MonoidalCategory TensorCat Set Geometry Geometry.SimplicialComplex
  FurtherTheory.ShadowFrames TensorNetwork

noncomputable section

namespace StatementNotions.ShadowCircles

universe w v u

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k} {ε : T.RegionOrientation} {col : Finset E → ι}
  (hθ : IsRibbon θ) [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- **The contraction along the arcs does not depend on the bases.**  Any dual families at the edges
of the arcs give it. -/
theorem arcContraction_eq_sum (F : T.GermFrame) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    {κ : PartEdge F {w | ¬OnCircleEdge T w} → Type*} [∀ e, Fintype (κ e)]
    (b : ∀ e, κ e → firstSpace V ε F col e.1) (b' : ∀ e, κ e → secondSpace V ε F col e.1)
    (hb : ∀ e, IsDualPair (edgeForm k θ V ε F col e.1) (b e) (b' e)) :
    arcContraction k hθ V r ε F col =
      ∑ᶠ p : ∀ e, κ e, partValue k θ V r ε F col {w | ¬OnCircleEdge T w}
        (fun e => b e (p e)) fun e => b' e (p e) := by
  classical
  have := finite_nodes hT
  have := finite_firstEnds hT F
  let _ := Fintype.ofFinite (PartEdge F {w | ¬OnCircleEdge T w})
  rw [arcContraction_eq, partFactor_eq_sum _ hval b b' hb, finsum_eq_sum_of_fintype]
  exact fun w x h hw hx => hw fun y hy => hx y (.head (isSingularEdge_symm h) hy)

end StatementNotions.ShadowCircles
