/-
Gluing continuous families of piecewise-linear homeomorphisms.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Basic
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Gluing

/-!
# Gluing continuous families of homeomorphisms

If `Z` is obtained from `X` by gluing, then a continuous family of piecewise-linear homeomorphisms
of `X` that fix the boundary induces one of homeomorphisms of `Z`.

## Main definitions

* `PLBlob.Gluing.continuousHomeoMonoidMap g`: the map of the simplicial monoids.
* `PLBlob.Gluing.continuousHomeoChainsMap K g`: the map of the singular chains.

## Main results

* `PLBlob.Gluing.homeoChainsMap_comp_inclusion`: on piecewise-linear families this is the gluing map
  of `PLBlob.homeoChains`.
-/

open CategoryTheory Function Set StatementNotions.SimplicialMonoid Topology

universe w

noncomputable section

namespace PLBlob.Gluing

variable {k : ℕ}

namespace IsCompatible

variable {X X' Y Y' : Manifold (k + 1)} {g : Gluing X X'} {g' : Gluing Y Y'}
  {φ : PLHomeo X.boundary.carrier Y.boundary.carrier}
  {φ' : PLHomeo X'.boundary.carrier Y'.boundary.carrier} (h : IsCompatible g g' φ φ')
include h

theorem isPL_descend {f : X → Y} (hf : IsPL f) (hb : Bijective f)
    (hφ : ∀ x, f (X.incl x) = Y.incl (φ x)) : IsPL (descend g g' f) :=
  (h.isPLFamily_descend (n := 0) (fun _ => hb) (fun _ => hφ) hf.isPLFamily).isPL default

/-- A continuous family of homeomorphisms that matches the points which are glued to each other
induces a continuous family. -/
theorem continuous_descend {T : Type*} [TopologicalSpace T] {f : T → X → Y}
    (hf : Continuous (uncurry f)) (hb : ∀ t, Bijective (f t))
    (hφ : ∀ t x, f t (X.incl x) = Y.incl (φ x)) :
    Continuous (uncurry fun t => descend g g' (f t)) := by
  have := isCompact_iff_compactSpace.1 X.isCompact
  have hq : IsQuotientMap (Prod.map (id : T → T) g.proj) :=
    (isProperMap_id.prodMap g.isPL_proj.continuous.isProperMap).isClosedMap.isQuotientMap
      (continuous_id.prodMap g.isPL_proj.continuous) (surjective_id.prodMap g.proj_surjective)
  refine hq.continuous_iff.2 ((g'.isPL_proj.continuous.comp hf).congr fun x => ?_)
  exact (h.descend_proj (hb x.1) (hφ x.1) x.2).symm

end IsCompatible

variable {X Z : Manifold (k + 1)} (g : Gluing X Z)

open continuousHomeoSimplices in
/-- The simplex of homeomorphisms of the glued manifold that is induced by one of `X`. -/
def glueContinuousSimplex {j : SimplexCategoryᵒᵖ} (σ : (continuousHomeoMonoid X).obj j) :
    (continuousHomeoMonoid Z).obj j :=
  continuousHomeoSimplices.mk (fun t => descend g g (eval σ t))
    (g.isCompatible_one.continuous_descend (continuous_uncurry_eval σ) (bijective_eval σ)
      (eval_incl σ))
    (fun t => g.isCompatible_one.isPL_descend (isPL_eval σ t) (bijective_eval σ t) (eval_incl σ t))
    (fun t => g.isCompatible_one.bijective_descend (bijective_eval σ t) (eval_incl σ t))
    fun t => g.isCompatible_one.descend_incl (bijective_eval σ t) (eval_incl σ t)

open continuousHomeoSimplices in
theorem eval_glueContinuousSimplex {j : SimplexCategoryᵒᵖ} (σ : (continuousHomeoMonoid X).obj j)
    (t) (x : X) : eval (g.glueContinuousSimplex σ) t (g.proj x) = g.proj (eval σ t x) :=
  g.isCompatible_one.descend_proj (bijective_eval σ t) (eval_incl σ t) x

open continuousHomeoSimplices in
/-- The map of simplicial monoids that sends a continuous family of homeomorphisms of `X` to the
induced family of homeomorphisms of the glued manifold. -/
def continuousHomeoMonoidMap : continuousHomeoMonoid X ⟶ continuousHomeoMonoid Z where
  app _ := MonCat.ofHom
    { toFun := g.glueContinuousSimplex
      map_one' := continuousHomeoSimplices.ext <| funext fun t => funext <|
        g.proj_surjective.forall.2 (g.eval_glueContinuousSimplex 1 t)
      map_mul' σ τ := continuousHomeoSimplices.ext <| funext fun t => funext <|
        g.proj_surjective.forall.2 fun x =>
          (g.eval_glueContinuousSimplex (σ * τ) t x).trans <|
            (g.eval_glueContinuousSimplex σ t _).symm.trans <|
              congrArg _ (g.eval_glueContinuousSimplex τ t x).symm }
  naturality _ _ _ := rfl

/-- The gluing map of piecewise-linear families, as a map of simplicial monoids. -/
def homeoMonoidMap : homeoMonoid X ⟶ homeoMonoid Z where
  app j := MonCat.ofHom (g.homeoGroupMap.app j).hom
  naturality _ _ _ := rfl

/-- On piecewise-linear families the two gluing maps agree. -/
theorem homeoMonoidMap_comp_inclusion : g.homeoMonoidMap ≫ homeoMonoidInclusion Z =
    homeoMonoidInclusion X ≫ g.continuousHomeoMonoidMap := rfl

/-- The map of all singular chains on homeomorphisms that is given by gluing. -/
def continuousHomeoChainsMap (K : Type w) [CommRing K] {X Z : Manifold (k + 1)} (g : Gluing X Z) :
    (continuousHomeoAlgebra K X).X ⟶ (continuousHomeoAlgebra K Z).X :=
  ((chainAlgebra.{0, w} K).map g.continuousHomeoMonoidMap).hom

/-- The gluing map of the chains on homeomorphisms extends to all singular chains. -/
theorem homeoChainsMap_comp_inclusion (K : Type w) [CommRing K] :
    g.isCompatible_one.homeoChainsMap K ≫ homeoChainsInclusion K Z =
      homeoChainsInclusion K X ≫ g.continuousHomeoChainsMap K := by
  change ((chainAlgebra K).map g.homeoMonoidMap).hom ≫ ((chainAlgebra K).map _).hom =
    ((chainAlgebra K).map _).hom ≫ ((chainAlgebra K).map _).hom
  rw [← Mon.comp_hom', ← Mon.comp_hom', ← Functor.map_comp, ← Functor.map_comp,
    homeoMonoidMap_comp_inclusion]

end PLBlob.Gluing

end
