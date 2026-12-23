/-
The vertex-and-edge factor with the circles taken apart.
-/
import Canon.Lemmas.StatementNotions.ShadowCircles.Sheets

/-!
# Circles and arcs in a state sum

The multiplicity spaces at all germs of a circle of singular edges have one dimension.  Where the
sheets along the circles are not permuted, the contraction of a colouring is the product of these
dimensions and of the contraction over the arcs.

## Main definitions

* `StatementNotions.ShadowCircles.circleEdges`: the circles of singular edges.

## Main results

* `StatementNotions.ShadowCircles.Circle.finrank_germSpace`: the dimension at any germ of a circle.
* `StatementNotions.ShadowCircles.vertexEdgeFactor_eq_mul_finprod`: arcs and circles.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set

noncomputable section

namespace StatementNotions.ShadowCircles

open Geometry Geometry.SimplicialComplex FurtherTheory.ShadowFrames

universe w v u

variable {ι : Type*} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  (V : ι → C) [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- The space of a germ is at least as large as that of the opposite germ. -/
theorem finrank_opposite_le (x y z : ι × Bool) :
    Module.finrank k (multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) ≤
      Module.finrank k (multiplicitySpace V x y z) := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨b', hb, -⟩ := exists_dual_multiplicityPairing V k (Iso.refl _)
    (Module.finBasis k (multiplicitySpace V x y z))
  have h : Submodule.span k (range b') = ⊤ := eq_top_iff.2 fun g _ => by
    rw [← hb.2 g]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  simpa using finrank_le_of_span_eq_top h

/-- The spaces of two opposite germs have the same dimension. -/
theorem finrank_opposite (x y z : ι × Bool) :
    Module.finrank k (multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) =
      Module.finrank k (multiplicitySpace V x y z) := by
  refine (finrank_opposite_le k V x y z).antisymm ?_
  have e : ∀ x : ι × Bool, negLeg (negLeg x) = x := fun x => Prod.ext rfl (Bool.not_not _)
  have h := finrank_opposite_le k V (negLeg z) (negLeg y) (negLeg x)
  rwa [e, e, e] at h

variable {k V} {E : Type*} [DecidableEq E] {θ : 𝟭 C ≅ 𝟭 C} {r : ι → k} (hθ : IsRibbon θ)
  (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)

include hθ h hr

omit [DecidableEq E] in
/-- The dimension of the space of a germ does not depend on the order of its three legs. -/
theorem finrank_listing (leg : E → ι × Bool) {p q : Fin 3 → E} (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : range p = range q) :
    Module.finrank k (multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) =
      Module.finrank k (multiplicitySpace V (leg (q 0)) (leg (q 1)) (leg (q 2))) := by
  classical
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  refine le_antisymm ?_ ?_
  · exact LinearMap.finrank_le_finrank_of_surjective (surjective_relistLinear hθ h hr leg hq hp
      (fun i => hpq ▸ ⟨i, rfl⟩) (fun i => hpq ▸ ⟨i, rfl⟩) rfl rfl rfl)
  · exact LinearMap.finrank_le_finrank_of_surjective (surjective_relistLinear hθ h hr leg hp hq
      (fun i => hpq ▸ ⟨i, rfl⟩) (fun i => hpq ▸ ⟨i, rfl⟩) rfl rfl rfl)

variable [AddCommGroup E] [Module ℝ E] {T : SimplicialComplex ℝ E} {n : ℕ} (c : Circle T n)
  {ε : T.RegionOrientation} {col : Finset E → ι}

/-- **The multiplicity spaces at all germs of a circle have one dimension.** -/
theorem Circle.finrank_germSpace (F : T.GermFrame)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) {w x : E} (hx : T.IsSingularEdge w x)
    (hw : w ∈ range c.point) :
    Module.finrank k (germSpace V ε F col w x) =
      Module.finrank k (multiplicitySpace V
        (germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 0))
        (germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 1))
        (germLeg ε col (c.point 0) (c.point (0 + 1)) (c.sheet 0 2))) := by
  have hs : ∀ i, range (F.side (c.point i) (c.point (i + 1))) = range (c.sheet i) := fun i => by
    ext y
    rw [← (F.side_spec _ _ (c.isSingularEdge i)).2, c.isOrderedFace_iff F]
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := c.exists_of_isSingularEdge hx hw <;>
    rw [← c.germLeg_eq F hcol i 0, ← c.germLeg_eq F hcol i 1, ← c.germLeg_eq F hcol i 2]
  · exact finrank_listing hθ h hr (germLeg ε col (c.point i) (c.point (i + 1)))
      (F.side_spec _ _ hx).1 (c.sheet_injective i) (hs i)
  · rw [← finrank_opposite k V (germLeg ε col _ _ (c.sheet i 0)),
      ← germLeg_swap ε col (c.isOrderedFace i 0), ← germLeg_swap ε col (c.isOrderedFace i 1),
      ← germLeg_swap ε col (c.isOrderedFace i 2)]
    refine finrank_listing hθ h hr (germLeg ε col (c.point (i + 1)) (c.point i))
      (q := ![c.sheet i 2, c.sheet i 1, c.sheet i 0]) (F.side_spec _ _ hx).1
      (injective_revListing (c.sheet_injective i)) ?_
    rw [range_revListing, ← hs i]
    exact Subset.antisymm (by rintro _ ⟨j, rfl⟩; exact side_mem_swap F F hx j)
      (by rintro _ ⟨j, rfl⟩; exact side_mem_swap F F (c.isSingularEdge i) j)

omit hθ h hr in
/-- The circles of singular edges, by their points: the components of the singular graph without
true vertices. -/
def circleEdges (T : SimplicialComplex ℝ E) : Set (Set E) :=
  {K | ∃ a, (∃ x, T.IsSingularEdge a x) ∧ K = {b | Relation.ReflTransGen T.IsSingularEdge a b} ∧
    ∀ b ∈ K, (T.branches b).ncard = 2}

omit [DecidableEq E] hθ h hr in
/-- A circle of singular edges contains with one end of a singular edge the other one. -/
theorem isPart_of_mem_circleEdges {K : Set E} (hK : K ∈ circleEdges T) : IsPart T K := by
  obtain ⟨a, -, rfl, -⟩ := hK
  exact fun w x hx hw => hw.tail hx

omit [DecidableEq E] hθ h hr in
/-- A circle of singular edges consists of vertices of triangles. -/
theorem subset_of_mem_circleEdges {K : Set E} (hK : K ∈ circleEdges T) :
    K ⊆ {w | ∃ t ∈ T.faces, w ∈ t} := by
  obtain ⟨a, -, -, h2⟩ := hK
  intro w hw
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := T.branches w) (by rw [h2 w hw]; decide)
  exact (exists_face_of_isSingularEdge hx).1

omit hθ h hr in
/-- The sheets are numbered round a circle along which no triangle comes back to another one. -/
theorem exists_circle_of_mem_circleEdges (hT : T.faces.Finite) (F : T.GermFrame) {K : Set E}
    (hK : K ∈ circleEdges T)
    (hs : ∀ w ∈ K, ∀ x y y', T.IsSingularEdge w x → T.IsOrderedFace ![w, x, y] →
      Relation.ReflTransGen (SheetStep T) (w, x, y) (w, x, y') → y = y') :
    ∃ (n : ℕ) (c : Circle T n), range c.point = K := by
  obtain ⟨a, -, e, h2⟩ := id hK
  have ha : a ∈ K := by
    rw [e]
    exact .refl
  exact exists_circle F ((finite_vertices hT).subset (subset_of_mem_circleEdges hK))
    (isPart_of_mem_circleEdges hK) h2 ha (fun b hb => by rwa [e] at hb) hs

/-- **The vertex-and-edge factor with the circles taken apart.**  If along the circles of singular
edges no triangle comes back to another one, the factor of a colouring is its contraction over the
arcs times the dimensions `d` of the multiplicity spaces of the circles. -/
theorem vertexEdgeFactor_eq_mul_finprod (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F : T.GermFrame)
    (hs : ∀ K ∈ circleEdges T, ∀ w ∈ K, ∀ x y y', T.IsSingularEdge w x →
      T.IsOrderedFace ![w, x, y] →
        Relation.ReflTransGen (SheetStep T) (w, x, y) (w, x, y') → y = y')
    {d : circleEdges T → ℕ} (hd : ∀ (K : circleEdges T), ∀ w ∈ K.1, ∀ x, T.IsSingularEdge w x →
      d K = Module.finrank k (germSpace V ε F col w x)) :
    vertexEdgeFactor k θ V r ε F col =
      partFactor k θ V r ε F col (⋃₀ circleEdges T)ᶜ * ∏ᶠ K, (d K : k) := by
  have : Finite (circleEdges T) := ((finite_vertices hT).finite_subsets.subset fun _ =>
    subset_of_mem_circleEdges).to_subtype
  have hD : Pairwise (Function.onFun Disjoint fun K : circleEdges T => K.1) := by
    rintro ⟨_, a, _, rfl, _⟩ ⟨_, b, _, rfl, _⟩ hab
    refine disjoint_left.2 fun w hw hw' => hab (Subtype.ext ?_)
    have hsym : ∀ {x y}, Relation.ReflTransGen T.IsSingularEdge x y →
        Relation.ReflTransGen T.IsSingularEdge y x := fun h => by
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact ih.head (isSingularEdge_symm h)
    ext x
    exact ⟨fun hx => (hw'.trans (hsym hw)).trans hx, fun hx => (hw.trans (hsym hw')).trans hx⟩
  let _ := Fintype.ofFinite (circleEdges T)
  rw [vertexEdgeFactor_eq_mul_prod (fun K : circleEdges T => isPart_of_mem_circleEdges K.2) hD hT
    hval Finset.univ, finprod_eq_prod_of_fintype]
  congr 1
  · simp [sUnion_eq_iUnion]
  · refine Finset.prod_congr rfl fun K _ => ?_
    obtain ⟨n, c, hc⟩ := exists_circle_of_mem_circleEdges hT F K.2 (hs K K.2)
    obtain ⟨a, ⟨x, hx⟩, hK, -⟩ := K.2
    have ha : a ∈ K.1 := hK ▸ Relation.ReflTransGen.refl
    rw [hd K a ha x hx, c.finrank_germSpace hθ h hr F hcol hx (hc ▸ ha), ← hc,
      c.partFactor_eq_finrank hθ h hr hT hval hcol F]

end StatementNotions.ShadowCircles

end
