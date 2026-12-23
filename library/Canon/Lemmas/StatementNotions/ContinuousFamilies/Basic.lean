/-
The singular simplices of the space of piecewise-linear homeomorphisms.
-/
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses

/-!
# Continuous families of piecewise-linear homeomorphisms

The piecewise-linear homeomorphisms from a manifold `X` to a manifold `Y` are a subspace of the
space of maps from `X` to `Y`.  A singular simplex of this subspace is a family of homeomorphisms
that is continuous in parameter and point together; in the parameter it need not be piecewise
linear.

## Main definitions

* `PLBlob.continuousHomeoSimplices X Y φ`: the singular simplices of the space of the
  piecewise-linear homeomorphisms from `X` to `Y` that extend `φ`.
* `PLBlob.continuousHomeoMonoid X`: those of the homeomorphisms of `X` that fix the boundary, as a
  simplicial monoid.
* `PLBlob.homeoMonoidInclusion X`: the piecewise-linear families, as continuous ones.
* `PLBlob.continuousHomeoAlgebra K X`: all singular chains on the homeomorphisms of `X` that fix the
  boundary, a differential graded algebra.
* `PLBlob.homeoChainsInclusion K X`: the chains of piecewise-linear families in all singular chains.

## Main results

* `PLBlob.bijective_homeoMonoidInclusion_vertices`: the vertices are the same.
-/

open CategoryTheory Function Opposite Set Simplicial StatementNotions.SimplicialMonoid Topology

universe w

noncomputable section

namespace PLBlob

variable {k : ℕ} (X Y : Manifold (k + 1))

/-- The singular simplices of the space of the piecewise-linear homeomorphisms from `X` to `Y` that
extend the homeomorphism `φ` of the boundaries, a subspace of the space of maps from `X` to `Y`. -/
def continuousHomeoSimplices (φ : PLHomeo X.boundary.carrier Y.boundary.carrier) :
    (TopCat.toSSet.obj (.of (HomeomorphSpace X Y))).Subcomplex where
  obj j := {σ | ∀ t, IsPL ⇑(TopCat.toSSetObjEquiv _ j σ t).1.1 ∧
    ∀ x, (TopCat.toSSetObjEquiv _ j σ t).1.1 (X.incl x) = Y.incl (φ x)}
  map _ _ hσ _ := hσ _

namespace continuousHomeoSimplices

variable {X Y} {φ : PLHomeo X.boundary.carrier Y.boundary.carrier} {j : SimplexCategoryᵒᵖ}

/-- The homeomorphism at the parameter `t`, as a map. -/
def eval (σ : (continuousHomeoSimplices X Y φ).obj j) (t : stdSimplex ℝ (Fin (j.unop.len + 1))) :
    X → Y :=
  (TopCat.toSSetObjEquiv _ j σ.1 t).1.1

theorem isPL_eval (σ : (continuousHomeoSimplices X Y φ).obj j) (t) : IsPL (eval σ t) := (σ.2 t).1

theorem bijective_eval (σ : (continuousHomeoSimplices X Y φ).obj j) (t) : Bijective (eval σ t) :=
  ⟨(TopCat.toSSetObjEquiv _ j σ.1 t).1.2.injective, (TopCat.toSSetObjEquiv _ j σ.1 t).2⟩

theorem eval_incl (σ : (continuousHomeoSimplices X Y φ).obj j) (t) (x : X.boundary) :
    eval σ t (X.incl x) = Y.incl (φ x) := (σ.2 t).2 x

/-- A singular simplex is continuous in parameter and point together. -/
theorem continuous_uncurry_eval (σ : (continuousHomeoSimplices X Y φ).obj j) :
    Continuous (uncurry (eval σ)) := by
  have := isCompact_iff_compactSpace.1 X.isCompact
  exact ContinuousMap.continuous_uncurry_of_continuous
    ⟨fun t => (TopCat.toSSetObjEquiv _ j σ.1 t).1.1,
      continuous_subtype_val.comp
        (continuous_subtype_val.comp (TopCat.toSSetObjEquiv _ j σ.1).continuous)⟩

theorem ext {σ τ : (continuousHomeoSimplices X Y φ).obj j} (h : eval σ = eval τ) : σ = τ :=
  Subtype.ext <| (TopCat.toSSetObjEquiv _ j).injective <| ContinuousMap.ext fun t =>
    Subtype.ext <| Subtype.ext <| DFunLike.coe_injective (congrFun h t)

/-- The simplex given by a continuous family of piecewise-linear bijections. -/
def mk (f : stdSimplex ℝ (Fin (j.unop.len + 1)) → X → Y) (hf : Continuous (uncurry f))
    (hp : ∀ t, IsPL (f t)) (hb : ∀ t, Bijective (f t))
    (hφ : ∀ t x, f t (X.incl x) = Y.incl (φ x)) : (continuousHomeoSimplices X Y φ).obj j :=
  have := isCompact_iff_compactSpace.1 X.isCompact
  ⟨(TopCat.toSSetObjEquiv _ j).symm
    ⟨fun t => ⟨⟨⟨f t, (hp t).continuous⟩, (Continuous.homeoOfEquivCompactToT2
        (f := .ofBijective _ (hb t)) (hp t).continuous).isOpenEmbedding⟩, (hb t).2⟩,
      .subtype_mk (.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hf) _) _⟩,
    fun t => by simpa using And.intro (hp t) (fun a b => hφ t ⟨a, b⟩)⟩

/-- Simplices of homeomorphisms that fix the boundary are composed for each parameter. -/
instance : Monoid ((continuousHomeoSimplices X X 1).obj j) where
  mul σ τ := mk (fun t => eval σ t ∘ eval τ t)
    ((continuous_uncurry_eval σ).comp (continuous_fst.prodMk (continuous_uncurry_eval τ)))
    (fun t => (isPL_eval σ t).comp (isPL_eval τ t))
    (fun t => (bijective_eval σ t).comp (bijective_eval τ t)) fun t x =>
      (congrArg _ (eval_incl τ t x)).trans (eval_incl σ t x)
  one := mk (fun _ => id) continuous_snd (fun _ => isPL_id) (fun _ => bijective_id) fun _ _ => rfl
  mul_assoc _ _ _ := ext <| funext fun _ => rfl
  one_mul _ := ext <| funext fun _ => rfl
  mul_one _ := ext <| funext fun _ => rfl

end continuousHomeoSimplices

/-- The simplicial monoid of the singular simplices of the space of the piecewise-linear
homeomorphisms of `X` that fix the boundary. -/
def continuousHomeoMonoid : SimplicialObject MonCat.{0} where
  obj j := .of ((continuousHomeoSimplices X X 1).obj j)
  map θ := MonCat.ofHom
    { toFun := (continuousHomeoSimplices X X 1 : SSet).map θ
      map_one' := continuousHomeoSimplices.ext <| funext fun _ => rfl
      map_mul' _ _ := continuousHomeoSimplices.ext <| funext fun _ => rfl }
  map_id _ := MonCat.ext fun σ => congr($((continuousHomeoSimplices X X 1 : SSet).map_id _) σ)
  map_comp _ _ :=
    MonCat.ext fun σ => congr($((continuousHomeoSimplices X X 1 : SSet).map_comp _ _) σ)

/-- The piecewise-linear families of homeomorphisms are continuous families. -/
def homeoMonoidInclusion : homeoMonoid X ⟶ continuousHomeoMonoid X where
  app j := MonCat.ofHom
    { toFun σ := ⟨σ.1, fun t => ⟨σ.2.1.isPL t, σ.2.2 t⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }

/-- The two simplicial monoids have the same vertices. -/
theorem bijective_homeoMonoidInclusion_vertices :
    Bijective ((homeoMonoidInclusion X).app (op ⦋0⦌)).hom := by
  refine ⟨fun σ τ h => Subtype.ext (Subtype.ext_iff.1 h :), fun σ => ?_⟩
  refine ⟨⟨σ.1, ?_, fun t => (σ.2 t).2⟩, rfl⟩
  have h : (fun t => ⇑(TopCat.toSSetObjEquiv _ (op ⦋0⦌) σ.1 t).1.1) =
      fun _ => ⇑(TopCat.toSSetObjEquiv _ (op ⦋0⦌) σ.1 default).1.1 :=
    funext fun t => by rw [Subsingleton.elim t default]
  rw [h]
  exact (σ.2 default).1.isPLFamily

/-- The singular chains on the space of the piecewise-linear homeomorphisms of `X` that fix the
boundary, with the product given by composition. -/
def continuousHomeoAlgebra (K : Type w) [CommRing K] (X : Manifold (k + 1)) :
    Mon (ChainComplex (ModuleCat.{w} K) ℕ) :=
  (chainAlgebra.{0, w} K).obj (continuousHomeoMonoid X)

/-- The chains of piecewise-linear families of homeomorphisms, in all singular chains. -/
def homeoChainsInclusion (K : Type w) [CommRing K] (X : Manifold (k + 1)) :
    homeoChains K X X 1 ⟶ (continuousHomeoAlgebra K X).X :=
  ((chainAlgebra.{0, w} K).map (homeoMonoidInclusion X)).hom

end PLBlob

end
