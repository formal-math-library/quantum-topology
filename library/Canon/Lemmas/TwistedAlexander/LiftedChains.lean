/-
Singular simplices of the universal cover of a pointed space, described without a topology on
the cover, and their chain complex over the group ring of the fundamental group.
-/
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# The chain complex of the universal cover, by lifted singular simplices

Let `X` be a topological space with a base point `x₀` and let `π = FundamentalGroup X x₀`.
A point of the universal cover of `(X, x₀)` over `x : X` is a homotopy class of paths from `x₀`
to `x`, and a singular simplex of the universal cover is determined by its image `σ` in `X`
together with the point over `σ (vertex 0)` at which it starts.  This file takes the pairs
`(σ, c)`, with `σ` a singular simplex of `X` and `c` a path class from `x₀` to the vertex `0` of
`σ`, as the simplices of the universal cover (`AlgebraicTopology.LiftedSimplex`).  No topology
on the cover is used, so that the construction makes sense for every space; when `X` has a
universal covering `p : E → X`, the lifted simplices correspond to the singular simplices of
`E`.

* A simplicial operator `θ` acts on `σ` as in the singular simplicial set of `X` and moves the
  starting point along the image under `σ` of the straight segment of the standard simplex from
  the vertex `0` to the image of the vertex `0` under `θ` (`LiftedSimplex.map`).  Any other path
  of the simplex with these end points gives the same class, the simplex being simply connected
  (`edgeClass_eq`).
* A loop class `g : π` acts by `g • (σ, c) = (σ, g⁻¹ · c)`, where `·` is concatenation of path
  classes (`LiftedSimplex.deck`).  As the product of Mathlib's `FundamentalGroup` is
  `g * h = h · g` (first `h`, then `g`), this is a left action (`instMulActionLiftedSimplex`),
  and it commutes with the simplicial operators (`LiftedSimplex.map_smul`).
* `universalCoverChains k X x₀` is the resulting chain complex of `k`-linear representations of
  `π`: in degree `n` the free `k`-module on the lifted `n`-simplices, with the alternating sum
  of the faces as differential (`universalCoverChains_d_single`).

For a representation `A` of `π` over `k`, the homology of `X` with coefficients twisted by `A`
is the homology of `(universalCoverChains k X x₀).coinvariantsTensorObj A`, whose term in
degree `n` is the module of coinvariants of `A ⊗ k[lifted n-simplices]`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The points of the straight segment between two points of the standard simplex lie in the
standard simplex. -/
lemma lineMap_mem_stdSimplex {m : ℕ} (a b : stdSimplex ℝ (Fin (m + 1))) (t : unitInterval) :
    AffineMap.lineMap (a : Fin (m + 1) → ℝ) (b : Fin (m + 1) → ℝ) (t : ℝ) ∈
      stdSimplex ℝ (Fin (m + 1)) :=
  (convex_stdSimplex ℝ (Fin (m + 1))).lineMap_mem a.2 b.2 t.2

/-- The straight segment between two points of the standard simplex depends continuously on its
parameter. -/
lemma continuous_lineMap_stdSimplex {m : ℕ} (a b : stdSimplex ℝ (Fin (m + 1))) :
    Continuous fun t : unitInterval =>
      (⟨AffineMap.lineMap (a : Fin (m + 1) → ℝ) (b : Fin (m + 1) → ℝ) (t : ℝ),
        lineMap_mem_stdSimplex a b t⟩ : stdSimplex ℝ (Fin (m + 1))) :=
  Continuous.subtype_mk
    (Path.segment (a : Fin (m + 1) → ℝ) (b : Fin (m + 1) → ℝ)).continuous _

/-- The straight path in the standard simplex from `a` to `b`. -/
def simplexSegment {m : ℕ} (a b : stdSimplex ℝ (Fin (m + 1))) : Path a b where
  toFun t := ⟨AffineMap.lineMap (a : Fin (m + 1) → ℝ) (b : Fin (m + 1) → ℝ) (t : ℝ),
    lineMap_mem_stdSimplex a b t⟩
  continuous_toFun := continuous_lineMap_stdSimplex a b
  source' := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  target' := Subtype.ext (AffineMap.lineMap_apply_one _ _)

/-- The class of the image under `σ` of the straight path of the standard simplex from `a` to
`b`.  Every path of the simplex from `a` to `b` has the same class (`edgeClass_eq`). -/
def edgeClass {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) (a b : stdSimplex ℝ (Fin (m + 1))) :
    Path.Homotopic.Quotient (σ a) (σ b) :=
  Path.Homotopic.Quotient.mk ((simplexSegment a b).map σ.continuous)

/-- The class `edgeClass σ a b` is the class of the image under `σ` of any path from `a` to `b`
in the standard simplex, which is simply connected. -/
lemma edgeClass_eq {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) {a b : stdSimplex ℝ (Fin (m + 1))}
    (γ : Path a b) : edgeClass σ a b = Path.Homotopic.Quotient.mk (γ.map σ.continuous) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (m + 1))) :=
    (convex_stdSimplex ℝ (Fin (m + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  unfold edgeClass
  rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map]
  congr 1
  exact Quotient.sound (SimplyConnectedSpace.paths_homotopic _ _)

/-- The class of a path of the simplex from a point to itself is the constant class. -/
lemma edgeClass_self {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X)) (a : stdSimplex ℝ (Fin (m + 1))) :
    edgeClass σ a a = Path.Homotopic.Quotient.refl (σ a) := by
  rw [edgeClass_eq σ (Path.refl a)]
  rfl

/-- The classes of paths of the simplex from `a` to `b` and from `b` to `c` concatenate to the
class of a path from `a` to `c`. -/
lemma edgeClass_trans {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X))
    (a b c : stdSimplex ℝ (Fin (m + 1))) :
    (edgeClass σ a b).trans (edgeClass σ b c) = edgeClass σ a c := by
  rw [edgeClass_eq σ ((simplexSegment a b).trans (simplexSegment b c)), edgeClass, edgeClass,
    ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]

/-- The classes of `σ ∘ F`, for a continuous map `F` between standard simplices, are classes of
`σ` between the images under `F`. -/
lemma edgeClass_comp {m l : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X))
    (F : C(stdSimplex ℝ (Fin (l + 1)), stdSimplex ℝ (Fin (m + 1))))
    (a b : stdSimplex ℝ (Fin (l + 1))) :
    edgeClass (σ.comp F) a b = edgeClass σ (F a) (F b) := by
  rw [edgeClass_eq σ ((simplexSegment a b).map F.continuous)]
  rfl

/-- The classes of the image of `σ` under a simplicial operator are classes of `σ` between the
images under the affine map of that operator. -/
lemma edgeClass_comp_map {m l : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X))
    (f : Fin (l + 1) → Fin (m + 1)) (a b : stdSimplex ℝ (Fin (l + 1))) :
    edgeClass (σ.comp ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩) a b =
      edgeClass σ (stdSimplex.map f a) (stdSimplex.map f b) :=
  edgeClass_comp σ ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩ a b

/-- Concatenating with the class of a path of the simplex whose end point is its starting point
changes nothing. -/
lemma trans_edgeClass_of_eq {x₀ : X} {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X))
    {a b : stdSimplex ℝ (Fin (m + 1))} (c : Path.Homotopic.Quotient x₀ (σ a)) (h : b = a)
    (h' : σ b = σ a) : c.trans (edgeClass σ a b) = c.cast rfl h' := by
  subst h
  rw [edgeClass_self, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Concatenating with the class of a path of the simplex depends on the end point only up to
the evident transport. -/
lemma trans_edgeClass_congr {x₀ : X} {m : ℕ} (σ : C(stdSimplex ℝ (Fin (m + 1)), X))
    {a b b' : stdSimplex ℝ (Fin (m + 1))} (c : Path.Homotopic.Quotient x₀ (σ a)) (h : b' = b)
    (h' : σ b' = σ b) :
    c.trans (edgeClass σ a b') = (c.trans (edgeClass σ a b)).cast rfl h' := by
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- A singular `n`-simplex of the universal cover of the pointed space `(X, x₀)`: a singular
simplex `σ` of `X` together with a homotopy class of paths from `x₀` to the image under `σ` of
the vertex `0`, the point of the universal cover at which the lifted simplex starts. -/
def LiftedSimplex (X : Type u) [TopologicalSpace X] (x₀ : X) (n : SimplexCategoryᵒᵖ) : Type u :=
  Σ σ : (TopCat.toSSet.obj (TopCat.of X)).obj n,
    Path.Homotopic.Quotient x₀ ((TopCat.of X).toSSetObjEquiv n σ (stdSimplex.vertex 0))

namespace LiftedSimplex

variable {x₀ : X}

/-- The singular simplex of `X` under a lifted simplex. -/
abbrev simplex {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    (TopCat.toSSet.obj (TopCat.of X)).obj n :=
  s.1

/-- The path class from the base point to the vertex `0` of a lifted simplex. -/
abbrev lift {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) :
    Path.Homotopic.Quotient x₀ ((TopCat.of X).toSSetObjEquiv n s.simplex (stdSimplex.vertex 0)) :=
  s.2

/-- Two lifted simplices are equal when their simplices are equal and their path classes agree
after the transport along that equality. -/
lemma ext' {n : SimplexCategoryᵒᵖ} {a b : LiftedSimplex X x₀ n} (h : a.simplex = b.simplex)
    (h' : a.lift = b.lift.cast rfl (by rw [h])) : a = b := by
  obtain ⟨σ, c⟩ := a
  obtain ⟨τ, d⟩ := b
  obtain rfl : σ = τ := h
  obtain rfl : c = d.cast rfl rfl := h'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The simplicial operators on lifted simplices: the operator of the singular simplicial set
on the simplex, while the path class is continued inside the simplex from the vertex `0` to the
image of the vertex `0` of the new simplex. -/
def map {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (s : LiftedSimplex X x₀ n) :
    LiftedSimplex X x₀ m :=
  ⟨(TopCat.toSSet.obj (TopCat.of X)).map f s.1,
    s.2.trans (edgeClass ((TopCat.of X).toSSetObjEquiv n s.1) (stdSimplex.vertex 0)
      (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0)))⟩

/-- The identity operator acts trivially on lifted simplices. -/
lemma map_id (n : SimplexCategoryᵒᵖ) (s : LiftedSimplex X x₀ n) : map (𝟙 n) s = s :=
  ext' (Functor.map_id_apply _ _ _)
    (trans_edgeClass_of_eq ((TopCat.of X).toSSetObjEquiv n s.simplex) s.lift
      (stdSimplex.map_id_apply _) _)

/-- The operators on lifted simplices compose. -/
lemma map_comp {n m l : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : m ⟶ l) (s : LiftedSimplex X x₀ n) :
    map (f ≫ g) s = map g (map f s) := by
  refine ext' (Functor.map_comp_apply _ _ _ _) ?_
  change s.lift.trans (edgeClass ((TopCat.of X).toSSetObjEquiv n s.simplex) (stdSimplex.vertex 0)
      (stdSimplex.map (f ≫ g).unop.toOrderHom (stdSimplex.vertex 0))) =
    ((s.lift.trans (edgeClass ((TopCat.of X).toSSetObjEquiv n s.simplex) (stdSimplex.vertex 0)
      (stdSimplex.map f.unop.toOrderHom (stdSimplex.vertex 0)))).trans
      (edgeClass (((TopCat.of X).toSSetObjEquiv n s.simplex).comp
          ⟨_, stdSimplex.continuous_map f.unop.toOrderHom⟩)
        (stdSimplex.vertex 0) (stdSimplex.map g.unop.toOrderHom (stdSimplex.vertex 0)))).cast rfl _
  rw [edgeClass_comp_map, Path.Homotopic.Quotient.trans_assoc, edgeClass_trans]
  have h : stdSimplex.map (S := ℝ) (⇑(SimplexCategory.Hom.toOrderHom (f ≫ g).unop))
      (stdSimplex.vertex (0 : Fin (l.unop.len + 1))) =
      stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom f.unop))
        (stdSimplex.map (⇑(SimplexCategory.Hom.toOrderHom g.unop)) (stdSimplex.vertex 0)) := by
    rw [stdSimplex.map_comp_apply]
    rfl
  exact trans_edgeClass_congr ((TopCat.of X).toSSetObjEquiv n s.simplex) s.lift h _

/-- The deck transformation of the loop class `g` on lifted simplices: `(σ, c)` goes to
`(σ, g⁻¹ · c)`. -/
def deck {n : SimplexCategoryᵒᵖ} (g : FundamentalGroup X x₀) (s : LiftedSimplex X x₀ n) :
    LiftedSimplex X x₀ n :=
  ⟨s.1, (FundamentalGroup.toPath g).symm.trans s.2⟩

/-- The deck transformation of the constant loop is the identity. -/
lemma deck_one {n : SimplexCategoryᵒᵖ} (s : LiftedSimplex X x₀ n) : deck 1 s = s := by
  refine ext' rfl ?_
  change (Path.Homotopic.Quotient.refl x₀).symm.trans s.lift = s.lift.cast rfl rfl
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  exact Path.Homotopic.Quotient.refl_trans _

/-- The deck transformation of a product is the composite of the deck transformations. -/
lemma deck_mul {n : SimplexCategoryᵒᵖ} (g h : FundamentalGroup X x₀) (s : LiftedSimplex X x₀ n) :
    deck (g * h) s = deck g (deck h s) := by
  refine ext' rfl ?_
  change ((FundamentalGroup.toPath h).trans (FundamentalGroup.toPath g)).symm.trans s.lift =
    ((FundamentalGroup.toPath g).symm.trans ((FundamentalGroup.toPath h).symm.trans s.lift)).cast
      rfl rfl
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.trans_assoc]
  congr 1
  induction g using Quotient.inductionOn
  induction h using Quotient.inductionOn
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm _ _)

end LiftedSimplex

variable {x₀ : X}

/-- The action of the fundamental group on lifted simplices by deck transformations: the loop
class `g` sends `(σ, c)` to `(σ, g⁻¹ · c)`. -/
instance instMulActionLiftedSimplex (n : SimplexCategoryᵒᵖ) :
    MulAction (FundamentalGroup X x₀) (LiftedSimplex X x₀ n) where
  smul := LiftedSimplex.deck
  one_smul := LiftedSimplex.deck_one
  mul_smul := LiftedSimplex.deck_mul

namespace LiftedSimplex

/-- The deck transformation of `g` concatenates the inverse of `g` before the path class. -/
lemma smul_lift {n : SimplexCategoryᵒᵖ} (g : FundamentalGroup X x₀) (s : LiftedSimplex X x₀ n) :
    (g • s).lift = (FundamentalGroup.toPath g).symm.trans s.lift :=
  rfl

/-- The simplicial operators commute with the deck transformations. -/
lemma map_smul {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : FundamentalGroup X x₀)
    (s : LiftedSimplex X x₀ n) : map f (g • s) = g • map f s :=
  congrArg (Sigma.mk _) (Path.Homotopic.Quotient.trans_assoc _ _ _)

end LiftedSimplex

variable (X) in
/-- The lifted singular simplices of `(X, x₀)` as a simplicial set with an action of the
fundamental group of `X` at `x₀`. -/
def liftedSimplicesAction (x₀ : X) : SimplicialObject (Action (Type u) (FundamentalGroup X x₀)) where
  obj n := Action.ofMulAction (FundamentalGroup X x₀) (LiftedSimplex X x₀ n)
  map f := ⟨↾(LiftedSimplex.map f), fun g =>
    ConcreteCategory.hom_ext _ _ fun s => LiftedSimplex.map_smul f g s⟩
  map_id n := Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun s => LiftedSimplex.map_id n s)
  map_comp f g :=
    Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun s => LiftedSimplex.map_comp f g s)

/-- The chain complex of the universal cover of the pointed space `(X, x₀)` with coefficients in
`k`, as a complex of `k`-linear representations of the fundamental group: the free `k`-modules
on the lifted singular simplices, with the alternating sums of the faces as differentials. -/
def universalCoverChains (k : Type u) [CommRing k] (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ChainComplex (Rep.{u} k (FundamentalGroup X x₀)) ℕ :=
  (alternatingFaceMapComplex _).obj
    (liftedSimplicesAction X x₀ ⋙ Rep.linearization k (FundamentalGroup X x₀))

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the chain complex of the universal cover sends a lifted simplex to the
alternating sum of its faces. -/
lemma universalCoverChains_d_single (k : Type u) [CommRing k] {x₀ : X} (n : ℕ)
    (s : LiftedSimplex X x₀ (Opposite.op ⦋n + 1⦌)) (r : k) :
    ((universalCoverChains k X x₀).d (n + 1) n).hom (MonoidAlgebra.single s r) =
      ∑ i : Fin (n + 2),
        MonoidAlgebra.single (LiftedSimplex.map (SimplexCategory.δ i).op s) ((-1 : k) ^ (i : ℕ) * r) := by
  simp [universalCoverChains, liftedSimplicesAction, SimplicialObject.δ,
    ← Int.cast_smul_eq_zsmul k ((-1) ^ _ : ℤ), ← Rep.ofHom_smul, ← Rep.ofHom_sum,
    Representation.IntertwiningMap.sum_apply, Representation.IntertwiningMap.smul_apply,
    (Representation.linearizeMap_single), smul_eq_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The fundamental group acts on the chains of the universal cover through its action on the
lifted simplices. -/
lemma universalCoverChains_ρ_single (k : Type u) [CommRing k] {x₀ : X} (n : ℕ)
    (g : FundamentalGroup X x₀) (s : LiftedSimplex X x₀ (Opposite.op ⦋n⦌)) (r : k) :
    ((universalCoverChains k X x₀).X n).ρ g (MonoidAlgebra.single s r) =
      MonoidAlgebra.single (g • s) r := by
  exact MonoidAlgebra.mapDomainLinearMap_single ..

end AlgebraicTopology
