/-
The singular simplices of the universal cover under continuous maps and covering maps.
-/
import Canon.Lemmas.TwistedAlexander.LiftedChains
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# The simplices of the universal cover under continuous maps

A singular simplex of the universal cover of a pointed space `(X, x₀)` is a pair `(σ, c)` of a
singular simplex `σ` of `X` and a class `c` of paths from `x₀` to its vertex `0`.  A continuous map
`f : Y → X` sends `(σ, c)` to `(f ∘ σ, f ∘ c)`.

* `Published3.TwistedHomology.liftedSimplicesMap f y₀`: this map, as a map of simplicial sets with
  actions of the fundamental groups.
* If `f` is a covering map, it is bijective (`liftedSimplexMap_injective`,
  `liftedSimplexMap_surjective`).
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology

noncomputable section

namespace Published3.TwistedHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a product of path classes is the product of the images. -/
theorem quotient_map_trans (f : C(Y, X)) {x y z : Y} (a : Path.Homotopic.Quotient x y)
    (b : Path.Homotopic.Quotient y z) : (a.trans b).map f = (a.map f).trans (b.map f) := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans a b f.continuous)

/-- The image of the inverse of a path class is the inverse of the image. -/
theorem quotient_map_symm (f : C(Y, X)) {x y : Y} (a : Path.Homotopic.Quotient x y) :
    a.symm.map f = (a.map f).symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  rfl

/-- The image of a singular simplex of the universal cover under a continuous map `f`: the pair
`(σ, c)` goes to `(f ∘ σ, f ∘ c)`. -/
def liftedSimplexMap (f : C(Y, X)) (y₀ : Y) {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex Y y₀ n) :
    LiftedSimplex X (f y₀) n :=
  ⟨(TopCat.toSSet.map (TopCat.ofHom f)).app n s.1, s.2.map f⟩

/-- The image of a simplex of the universal cover commutes with the simplicial operators. -/
theorem liftedSimplexMap_map (f : C(Y, X)) (y₀ : Y) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : LiftedSimplex Y y₀ n) :
    liftedSimplexMap f y₀ (LiftedSimplex.map θ s) = LiftedSimplex.map θ (liftedSimplexMap f y₀ s) :=
  congrArg (Sigma.mk _) (quotient_map_trans f _ _)

/-- The image of a simplex of the universal cover is compatible with the deck transformations. -/
theorem liftedSimplexMap_smul (f : C(Y, X)) (y₀ : Y) {n : SimplexCategoryᵒᵖ}
    (g : FundamentalGroup Y y₀) (s : LiftedSimplex Y y₀ n) :
    liftedSimplexMap f y₀ (g • s) = FundamentalGroup.map f y₀ g • liftedSimplexMap f y₀ s :=
  congrArg (Sigma.mk _) ((quotient_map_trans f _ _).trans
    (congrArg (fun c : Path.Homotopic.Quotient (f y₀) (f y₀) => c.trans (s.2.map f))
      (quotient_map_symm f (FundamentalGroup.toPath g))))

/-- The map on the singular simplices of the universal covers that is induced by a continuous map
`f`, as a map of simplicial sets with actions of the fundamental groups. -/
def liftedSimplicesMap (f : C(Y, X)) (y₀ : Y) :
    liftedSimplicesAction Y y₀ ⟶
      liftedSimplicesAction X (f y₀) ⋙ Action.res (Type u) (FundamentalGroup.map f y₀) where
  app _ := ⟨↾(liftedSimplexMap f y₀), fun g => ConcreteCategory.hom_ext _ _ fun s =>
    liftedSimplexMap_smul f y₀ g s⟩
  naturality _ _ θ := Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun s =>
    liftedSimplexMap_map f y₀ θ s)

section Covering

variable {q : Y → X} (cov : IsCoveringMap q) (y₀ : Y) {n : SimplexCategoryᵒᵖ}

/-- The vertex `0` of a simplex of the covering space, read off its image: the end point of the lift
of the path class. -/
theorem monodromy_liftedSimplexMap (s : LiftedSimplex Y y₀ n) :
    (cov.monodromy (liftedSimplexMap ⟨q, cov.continuous⟩ y₀ s).lift ⟨y₀, rfl⟩ : Y) =
      (TopCat.of Y).toSSetObjEquiv n s.simplex (stdSimplex.vertex 0) :=
  congrArg Subtype.val (cov.monodromy_map s.lift)

/-- A covering map is injective on the singular simplices of the universal covers. -/
theorem liftedSimplexMap_injective :
    Function.Injective (liftedSimplexMap (n := n) ⟨q, cov.continuous⟩ y₀) := by
  rintro ⟨σ, c⟩ ⟨σ', c'⟩ h
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have h0 : (TopCat.of Y).toSSetObjEquiv n σ (stdSimplex.vertex 0) =
      (TopCat.of Y).toSSetObjEquiv n σ' (stdSimplex.vertex 0) := by
    refine (monodromy_liftedSimplexMap cov y₀ ⟨σ, c⟩).symm.trans ?_
    rw [h]
    exact monodromy_liftedSimplexMap cov y₀ ⟨σ', c'⟩
  have hσ : σ = σ' := by
    refine ((TopCat.of Y).toSSetObjEquiv n).injective (DFunLike.coe_injective
      (cov.eq_of_comp_eq ((TopCat.of Y).toSSetObjEquiv n σ).continuous
        ((TopCat.of Y).toSSetObjEquiv n σ').continuous ?_ (stdSimplex.vertex 0) h0))
    exact congrArg (fun τ => ⇑((TopCat.of X).toSSetObjEquiv n τ)) (congrArg Sigma.fst h)
  subst hσ
  refine congrArg (Sigma.mk σ) (cov.injective_path_homotopic_map _ _ ?_)
  exact eq_of_heq (Sigma.mk.inj h).2

/-- A covering map is surjective on the singular simplices of the universal covers. -/
theorem liftedSimplexMap_surjective :
    Function.Surjective (liftedSimplexMap (n := n) ⟨q, cov.continuous⟩ y₀) := by
  rintro ⟨σ, c⟩
  have : ContractibleSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ (Fin (n.unop.len + 1))).locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    ((TopCat.of X).toSSetObjEquiv n σ) (stdSimplex.vertex 0) (cov.monodromy c ⟨y₀, rfl⟩ : Y)
    (cov.monodromy c ⟨y₀, rfl⟩).2
  refine ⟨⟨((TopCat.of Y).toSSetObjEquiv n).symm F,
    (cov.liftPathQuotient c ⟨y₀, rfl⟩).cast rfl hF0⟩, LiftedSimplex.ext' ?_ ?_⟩
  · refine ((TopCat.of X).toSSetObjEquiv n).injective ?_
    exact ContinuousMap.ext fun z => congrFun hF z
  · refine (Path.Homotopic.Quotient.map_cast _).trans ?_
    rw [cov.map_liftPathQuotient]
    exact Path.Homotopic.Quotient.cast_cast c _ _ _ _

end Covering

end Published3.TwistedHomology

end
