/-
The contraction of a polyhedron whose singular edges form one circle.
-/
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight

/-!
# One circle of singular edges

If the singular edges of a polyhedron form one circle that keeps its sheets, the contraction of a
colouring is the dimension of the multiplicity space of the three colours that meet there.

## Main results

* `StatementNotions.ShadowCircles.contraction_of_circle`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Geometry Geometry.SimplicialComplex FurtherTheory
  FurtherTheory.ShadowFrames

universe w v u

namespace StatementNotions.ShadowCircles

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {V : ι → C} {r : ι → k} {ε : T.RegionOrientation} {col : Finset E → ι} [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C]

/-- **One circle.**  The contraction is the dimension of the multiplicity space of the colours of
the triangles `w x (p i)` at an edge. -/
theorem contraction_of_circle (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (hr : ∀ i, r i ≠ 0) (hT : T.faces.Finite)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F : T.GermFrame) (hs : KeepsSheets T)
    {w x : E} (hx : T.IsSingularEdge w x) (hw : OnCircleEdge T w)
    (hall : ∀ y z, T.IsSingularEdge y z → y ∈ singularComponent T w) {p : Fin 3 → E}
    (hp : Function.Injective p) (hp' : ∀ i, T.IsOrderedFace ![w, x, p i]) :
    let leg := germLeg ε col w x
    contraction k hθ V r ε F col =
      Module.finrank k (multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) := by
  intro leg
  have hon : ∀ y z, T.IsSingularEdge y z → OnCircleEdge T y := fun y z hyz u hu =>
    hw u ((hall y z hyz).trans hu)
  have hval : ∀ y z, T.IsSingularEdge y z → (T.branches y).ncard = 2 ∨ (T.branches y).ncard = 4 :=
    fun y z hyz => .inl (hon y z hyz y .refl)
  have hK : singularComponent T w ∈ circleEdges T := ⟨w, ⟨x, hx⟩, rfl, hw⟩
  have hpart := isPart_of_mem_circleEdges hK
  have hno : partFactor k θ V r ε F col (singularComponent T w)ᶜ = 1 := by
    have : IsEmpty (PartEdge F (singularComponent T w)ᶜ) := ⟨fun e => e.2 (hall _ _ e.1.2.1)⟩
    have : IsEmpty {n : Nodes T // nodePoint n ∈ (singularComponent T w)ᶜ} := ⟨fun n => by
      obtain ⟨z, hz⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches (nodePoint n.1)) (by
        rcases n with ⟨⟨y, hy⟩ | ⟨y, hy⟩, -⟩ <;> simp [nodePoint, hy])
      exact n.2 (hall _ _ hz)⟩
    rw [partFactor, finsum_unique, partValue, finprod_of_isEmpty]
  obtain ⟨n, c, hc⟩ := exists_circle_of_mem_circleEdges hT F hK fun y hy z a b hyz ha hab =>
    eq_of_keepsSheets hs (hon y z hyz) hyz ha hab
  have hF := F.side_spec w x hx
  rw [contraction_eq, ← partFactor_univ hT hval, ← Set.union_compl_self (singularComponent T w),
    partFactor_union hpart hpart.compl disjoint_compl_right hT, hno, mul_one, ← hc,
    c.partFactor_eq_finrank hθ h hr hT hval hcol F,
    ← c.finrank_germSpace hθ h hr F hcol hx (hc.symm.subset .refl)]
  refine congrArg Nat.cast (finrank_listing hθ h hr leg hF.1 hp
    (Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.2 fun i => (hF.2 _).1 (hp' i)) ?_).symm)
  rw [Set.ncard_range_of_injective hF.1, Set.ncard_range_of_injective hp]

end StatementNotions.ShadowCircles

end
