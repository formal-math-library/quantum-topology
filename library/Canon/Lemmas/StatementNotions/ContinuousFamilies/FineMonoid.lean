/-
The singular simplices of the fine space of piecewise-linear homeomorphisms.
-/
import Canon.Lemmas.StatementNotions.ContinuousFamilies.FineChains
import Canon.Lemmas.StatementNotions.ContinuousFamilies.Gluing
import Canon.Lemmas.StatementNotions.SimplicialMonoid.SingularChains

/-!
# Composition in the fine space of homeomorphisms

In the finest topology for which piecewise-linear families are continuous, every compact set of
homeomorphisms lies in one piecewise-linear family over a compact semilinear set.  So the composites
of two continuous families with a compact parameter space form a continuous family, and the singular
simplices form a simplicial monoid.

## Main definitions

* `PLBlob.FineHomeoSpace.toPLHomeo X`: the points of the space, as homeomorphisms.
* `PLBlob.toFineMonoid X`: the piecewise-linear families over simplices, as singular simplices of
  the fine space.
* `PLBlob.Gluing.fineMonoidMap g`: the gluing map on the singular simplices.

## Main results

* `PLBlob.quasiIso_toFineMonoid`: the piecewise-linear families carry the homology of the space.
-/

open CategoryTheory Function Opposite Set Simplicial Topology
open PiecewiseLinear SingularSubdivision StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

variable {k : ℕ} {X : Manifold (k + 1)}

namespace HomeoSpace

/-- Homeomorphisms are multiplied by composition. -/
instance : Monoid (HomeoSpace X) where
  mul f g := mk (f ∘ g) (f.isPL.comp g.isPL) (f.bijective.comp g.bijective) fun x =>
    (congrArg f (g.apply_incl x)).trans (f.apply_incl x)
  one := mk id isPL_id bijective_id fun _ => rfl
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

end HomeoSpace

namespace FineHomeoSpace

instance : FunLike (FineHomeoSpace X) X X := inferInstanceAs (FunLike (HomeoSpace X) X X)

instance : Monoid (FineHomeoSpace X) := inferInstanceAs (Monoid (HomeoSpace X))

/-- Continuous maps from a compact space to the fine space can be composed. -/
instance : HasCompactMul (FineHomeoSpace X) where
  continuous_mul {T} _ _ _ a b := by
    obtain ⟨m, P, f, hP, hP', hf, ha⟩ := exists_family_of_isCompact (isCompact_range a.continuous)
    obtain ⟨n, Q, g, hQ, hQ', hg, hb⟩ := exists_family_of_isCompact (isCompact_range b.continuous)
    have hPQ : IsSemilinear (P ×ˢ Q) :=
      (hP'.preimage (LinearMap.fst ℝ (Fin m → ℝ) (Fin n → ℝ)).toAffineMap).and
        (hQ'.preimage (LinearMap.snd ℝ (Fin m → ℝ) (Fin n → ℝ)).toAffineMap)
    have hfg : Continuous fun z : (P ×ˢ Q : Set _) => f ⟨z.1.1, z.2.1⟩ * g ⟨z.1.2, z.2.2⟩ :=
      continuous_of_isPLFamily (hP.prod hQ) hPQ
        ((hf.comp_param isPL_prod_fst).comp (hg.comp_param isPL_prod_snd))
    have := isCompact_iff_compactSpace.1 hP
    have := isCompact_iff_compactSpace.1 hQ
    have hf' := continuous_of_isPLFamily hP hP' hf
    have hg' := continuous_of_isPLFamily hQ hQ' hg
    let S : Set (T × P × Q) := {z | f z.2.1 = a z.1 ∧ g z.2.2 = b z.1}
    have hS : IsClosed S := (isClosed_eq (by fun_prop) (by fun_prop)).and
      (isClosed_eq (by fun_prop) (by fun_prop))
    have := isCompact_iff_compactSpace.1 hS.isCompact
    have hπ : Continuous fun z : S => z.1.1 := by fun_prop
    refine (hπ.isClosedMap.isQuotientMap hπ fun t => ?_).continuous_iff.2 ?_
    · obtain ⟨p, hp⟩ := ha (mem_range_self t)
      obtain ⟨q, hq⟩ := hb (mem_range_self t)
      exact ⟨⟨(t, p, q), hp, hq⟩, rfl⟩
    · refine (hfg.comp (f := fun z : S => ⟨(z.1.2.1, z.1.2.2), z.1.2.1.2, z.1.2.2.2⟩)
        (by fun_prop)).congr fun z => ?_
      exact congr($(z.2.1) * $(z.2.2))

end FineHomeoSpace

/-- A simplex of homeomorphisms, as a piecewise-linear family. -/
def homeoSimplices.family {j : SimplexCategoryᵒᵖ} (σ : (homeoSimplices X X 1).obj j) :
    HomeoSpace.families X j.unop.len :=
  ⟨⟨fun t => ⟨TopCat.toSSetObjEquiv _ j σ.1 t, σ.2.1.isPL t, σ.2.2 t⟩,
    .subtype_mk (ContinuousMap.continuous _) _⟩, σ.2.1⟩

attribute [local instance] singularSimplexMonoid

variable (X) in
/-- The piecewise-linear families of homeomorphisms, as singular simplices of the fine space. -/
def toFineMonoid : homeoMonoid X ⟶ singularSimplices (FineHomeoSpace X) where
  app j := MonCat.ofHom
    { toFun σ := (TopCat.toSSetObjEquiv (.of (FineHomeoSpace X)) j).symm
        (FineHomeoSpace.family (homeoSimplices.family σ))
      map_one' := rfl
      map_mul' _ _ := rfl }
  naturality _ _ _ := rfl

theorem injective_toFineMonoid (j : SimplexCategoryᵒᵖ) : Injective ((toFineMonoid X).app j) :=
  fun _ _ h => homeoSimplices.ext <| funext fun t =>
    congr(⇑($((TopCat.toSSetObjEquiv (.of (FineHomeoSpace X)) j).symm.injective h) t))

variable (X) in
/-- **The piecewise-linear families of homeomorphisms carry the homology of the fine space.** -/
theorem quasiIso_toFineMonoid (K : Type w) [CommRing K] :
    QuasiIso ((chainAlgebra.{0, w} K).map (toFineMonoid X)).hom :=
  quasiIso_of_relative (toFineMonoid X) injective_toFineMonoid (P := FineHomeoSpace.families X)
    (fun n σ => ⟨fun h => ⟨homeoSimplices.mk (fun t => σ t) h (fun t => (σ t).bijective)
      fun t => (σ t).apply_incl, rfl⟩, by rintro ⟨τ, rfl⟩; exact τ.2.1⟩)
    (fun σ => by
      rw [show σ = .const _ (σ default) from ContinuousMap.ext fun t =>
        congrArg σ (Subsingleton.elim _ _)]
      exact FineHomeoSpace.const_mem_families 0 _)
    (fun _ _ => FineHomeoSpace.exists_sub_sbdry_mem) K

namespace FineHomeoSpace

/-- A homeomorphism, as a vertex of the simplicial group of homeomorphisms. -/
def vertex (f : FineHomeoSpace X) : (homeoGroup X) _⦋0⦌ :=
  homeoSimplices.mk (fun _ => f) (toHomeoSpace X f).isPL.isPLFamily (fun _ => f.bijective)
    fun _ => f.apply_incl

variable (X) in
/-- The points of the space are the piecewise-linear homeomorphisms that fix the boundary. -/
def toPLHomeo : FineHomeoSpace X ≃* fixingSubgroup (PLHomeo X.carrier X.carrier)
    (Subtype.val ⁻¹' X.boundary.carrier : Set X.carrier) where
  toFun f := homeoGroup.vertexEquiv X f.vertex
  invFun f := HomeoSpace.mk f.1 f.1.isPL (EquivLike.bijective f.1)
    (Manifold.apply_incl_of_fixes f.2)
  left_inv _ := rfl
  right_inv _ := Subtype.ext (PLHomeo.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (PLHomeo.ext fun _ => rfl)

theorem toFineMonoid_vertex (p : (singularSimplices (FineHomeoSpace X)) _⦋0⦌) :
    (toFineMonoid X).app (op ⦋0⦌)
      (vertex (TopCat.toSSetObj₀Equiv (X := .of (FineHomeoSpace X)) p)) = p :=
  (TopCat.toSSetObjEquiv (.of (FineHomeoSpace X)) (op ⦋0⦌)).injective <|
    ContinuousMap.ext fun t => congrArg (TopCat.toSSetObjEquiv (.of (FineHomeoSpace X)) (op ⦋0⦌) p)
      (Subsingleton.elim _ t)

end FineHomeoSpace

namespace Gluing

variable {Z : Manifold (k + 1)} (g : Gluing X Z)

/-- The homeomorphism of the glued manifold that is induced by one of `X`. -/
def glueHomeo (f : HomeoSpace X) : HomeoSpace Z :=
  .mk (descend g g f) (g.isCompatible_one.isPL_descend f.isPL f.bijective f.apply_incl)
    (g.isCompatible_one.bijective_descend f.bijective f.apply_incl)
    (g.isCompatible_one.descend_incl f.bijective f.apply_incl)

theorem glueHomeo_proj (f : HomeoSpace X) (x : X) : g.glueHomeo f (g.proj x) = g.proj (f x) :=
  g.isCompatible_one.descend_proj f.bijective f.apply_incl x

/-- The homeomorphisms of the glued manifold that are induced by those of `X`. -/
def fineHomeoMap : FineHomeoSpace X →* FineHomeoSpace Z where
  toFun := g.glueHomeo
  map_one' := DFunLike.ext _ _ <| g.proj_surjective.forall.2 (g.glueHomeo_proj 1)
  map_mul' f f' := DFunLike.ext _ _ <| g.proj_surjective.forall.2 fun x =>
    (g.glueHomeo_proj _ x).trans <| (g.glueHomeo_proj f _).symm.trans <|
      congrArg (g.glueHomeo f) (g.glueHomeo_proj f' x).symm

theorem continuous_fineHomeoMap : Continuous g.fineHomeoMap :=
  continuous_iff_isClosed.2 fun _ hs => FineHomeoSpace.isClosed_iff.2 fun n σ hσ =>
    have h : IsPLFamily fun t => descend g g (σ t) := g.isCompatible_one.isPLFamily_descend
      (fun t => (σ t).bijective) (fun t => (σ t).apply_incl) hσ
    FineHomeoSpace.isClosed_iff.1 hs n ⟨fun t => g.fineHomeoMap (σ t),
      HomeoSpace.continuous_iff.2 h.continuous_uncurry⟩ h

/-- The gluing map on the singular simplices of the fine spaces of homeomorphisms. -/
def fineMonoidMap : singularSimplices (FineHomeoSpace X) ⟶ singularSimplices (FineHomeoSpace Z) :=
  singularSimplicesMap g.fineHomeoMap g.continuous_fineHomeoMap

theorem toFineMonoid_comp_fineMonoidMap :
    toFineMonoid X ≫ g.fineMonoidMap = g.homeoMonoidMap ≫ toFineMonoid Z :=
  rfl

end Gluing

end PLBlob

end
