/-
The twisted chains of a space are the equivariant chains of its simply connected covering
space.
-/
import Canon.Lemmas.TwistedAlexander.LiftedCovering
import Canon.Lemmas.TwistedAlexander.ChangeOfGroup

/-!
# Twisted chains and simply connected covering spaces

Let `p : E → X` be a quotient covering map for the action of a group `G` on the simply
connected space `E` (Mathlib's `IsQuotientCoveringMap`: `X` is the quotient of `E` by a free
and properly discontinuous action), and let `e₀ : E`.

* `singularAction G E`: the singular simplicial set of `E`, with the action of `G` on singular
  simplices by composition, as a simplicial set with an action of `G`.
* `singularToLiftedSimplices hq e₀`: the bijection of
  `Canon.Lemmas.TwistedAlexander.LiftedCovering` from the singular simplices of `E` onto the
  lifted simplices of `(X, p e₀)`, as a map of simplicial sets with group actions along the
  isomorphism `deckEquiv hq e₀ : G ≃* FundamentalGroup X (p e₀)`.
* `coveringTwistedChainsIso k hq e₀ A`: for a representation `A` of the fundamental group of
  `X`, the complex `(A ⊗ k[Sing E])_G`, with `G` acting on `A` through `deckEquiv`, is
  isomorphic to the chains of the universal cover of `X` twisted by `A`; the class of `a ⊗ τ`
  goes to the class of `a ⊗ (p ∘ τ, path class)`.
* `coveringTwistedHomologyIso k hq e₀ A i`: the resulting isomorphism in homology.

This is the classical description `C_*(X̃) ⊗_{ℤ[π]} A` of twisted chains, recovered from the
lifted simplices whenever `X` has a universal covering space.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable (G E : Type u) [Group G] [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]

/-- The action of a group acting continuously on `E` on the singular `n`-simplices of `E`, by
composition. -/
@[reducible]
def singularMulAction (n : SimplexCategoryᵒᵖ) :
    MulAction G ((TopCat.toSSet.obj (TopCat.of E)).obj n) where
  smul g τ := ((TopCat.of E).toSSetObjEquiv n).symm
    ((⟨(g • ·), continuous_const_smul g⟩ : C(E, E)).comp ((TopCat.of E).toSSetObjEquiv n τ))
  one_smul τ := by
    change ((TopCat.of E).toSSetObjEquiv n).symm _ = τ
    rw [Equiv.symm_apply_eq]
    ext z
    exact one_smul G _
  mul_smul g h τ := by
    change ((TopCat.of E).toSSetObjEquiv n).symm _ = ((TopCat.of E).toSSetObjEquiv n).symm _
    congr 1
    ext z
    change (g * h) • _ = g • ((TopCat.of E).toSSetObjEquiv n
      (((TopCat.of E).toSSetObjEquiv n).symm _)) z
    rw [Equiv.apply_symm_apply]
    exact mul_smul g h _

variable {G E} in
/-- The translate of a singular simplex, in terms of continuous maps. -/
lemma toSSetObjEquiv_singular_smul (n : SimplexCategoryᵒᵖ) (g : G)
    (τ : (TopCat.toSSet.obj (TopCat.of E)).obj n) :
    (TopCat.of E).toSSetObjEquiv n ((singularMulAction G E n).smul g τ) =
      (⟨(g • ·), continuous_const_smul g⟩ : C(E, E)).comp ((TopCat.of E).toSSetObjEquiv n τ) :=
  Equiv.apply_symm_apply _ _

variable {G E} in
/-- The simplicial operators commute with the translations of singular simplices. -/
lemma singular_map_smul {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (g : G)
    (τ : (TopCat.toSSet.obj (TopCat.of E)).obj n) :
    (TopCat.toSSet.obj (TopCat.of E)).map f ((singularMulAction G E n).smul g τ) =
      (singularMulAction G E m).smul g ((TopCat.toSSet.obj (TopCat.of E)).map f τ) := by
  apply ((TopCat.of E).toSSetObjEquiv m).injective
  rw [toSSetObjEquiv_obj_map, toSSetObjEquiv_singular_smul, toSSetObjEquiv_singular_smul,
    toSSetObjEquiv_obj_map]
  rfl

/-- The singular simplicial set of a space `E` with a continuous action of a group `G`, as a
simplicial set with an action of `G`. -/
def singularAction : SimplicialObject (Action (Type u) G) where
  obj n := @Action.ofMulAction G ((TopCat.toSSet.obj (TopCat.of E)).obj n) _
    (singularMulAction G E n)
  map f := ⟨(TopCat.toSSet.obj (TopCat.of E)).map f, fun g =>
    ConcreteCategory.hom_ext _ _ fun τ => singular_map_smul f g τ⟩
  map_id n := Action.Hom.ext ((TopCat.toSSet.obj (TopCat.of E)).map_id n)
  map_comp f g := Action.Hom.ext ((TopCat.toSSet.obj (TopCat.of E)).map_comp f g)

variable {G E} {X : Type u} [TopologicalSpace X] {p : E → X} [SimplyConnectedSpace E]

/-- The bijection from the singular simplices of a simply connected covering space onto the
lifted simplices is equivariant along `deckEquiv`. -/
lemma singularEquivLiftedSimplex_smul (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (n : SimplexCategoryᵒᵖ) (g : G) (τ : (TopCat.toSSet.obj (TopCat.of E)).obj n) :
    singularEquivLiftedSimplex hq.isCoveringMap e₀ n ((singularMulAction G E n).smul g τ) =
      deckEquiv hq e₀ g • singularEquivLiftedSimplex hq.isCoveringMap e₀ n τ := by
  rw [singularEquivLiftedSimplex_apply, singularEquivLiftedSimplex_apply,
    toSSetObjEquiv_singular_smul]
  exact LiftedSimplex.ofSingular_smul hq e₀ g _

/-- The singular simplices of a simply connected quotient covering space `E` of `X`, with the
action of the group `G` of the covering, map to the lifted simplices of `X` with the action of
the fundamental group, along the isomorphism `deckEquiv`. -/
def singularToLiftedSimplices (hq : IsQuotientCoveringMap p G) (e₀ : E) :
    singularAction G E ⟶
      liftedSimplicesAction X (p e₀) ⋙ Action.res (Type u) (deckEquiv hq e₀).toMonoidHom where
  app n := ⟨↾(singularEquivLiftedSimplex hq.isCoveringMap e₀ n), fun g =>
    ConcreteCategory.hom_ext _ _ fun τ => singularEquivLiftedSimplex_smul hq e₀ n g τ⟩
  naturality _ _ f := Action.Hom.ext (ConcreteCategory.hom_ext _ _ fun τ =>
    singularEquivLiftedSimplex_map hq.isCoveringMap e₀ f τ)

/-- The map `singularToLiftedSimplices` on simplices is `singularEquivLiftedSimplex`. -/
lemma appRes_singularToLiftedSimplices (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (n : SimplexCategoryᵒᵖ) (τ : (TopCat.toSSet.obj (TopCat.of E)).obj n) :
    Rep.appRes _ (singularToLiftedSimplices hq e₀) n τ =
      singularEquivLiftedSimplex hq.isCoveringMap e₀ n τ :=
  rfl

variable (k : Type u) [CommRing k]

/-- The chains of the universal cover of `(X, x₀)` twisted by a representation `A` of the
fundamental group are the twisted chains of the simplicial set of lifted simplices. -/
lemma coinvariantsTensorObj_universalCoverChains (x₀ : X)
    (A : Rep.{u} k (FundamentalGroup X x₀)) :
    (universalCoverChains k X x₀).coinvariantsTensorObj A =
      Rep.twistedChains A (liftedSimplicesAction X x₀) :=
  rfl

/-- The map from the chains of a simply connected quotient covering space `E` of `X`, twisted
by a representation `A` of the fundamental group of `X` pulled back to the group `G` of the
covering along `deckEquiv`, to the chains of the universal cover of `X` twisted by `A`: the
class of `a ⊗ τ` goes to the class of `a ⊗ (lifted simplex of τ)`. -/
def coveringTwistedChainsMap (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) :
    Rep.twistedChains (Rep.res (deckEquiv hq e₀).toMonoidHom A) (singularAction G E) ⟶
      Rep.twistedChains A (liftedSimplicesAction X (p e₀)) :=
  Rep.twistedChainsMap (deckEquiv hq e₀).toMonoidHom
    (𝟙 (Rep.res (deckEquiv hq e₀).toMonoidHom A)) (singularToLiftedSimplices hq e₀)

/-- **The twisted chains of a space are the equivariant chains of its simply connected covering
space.**  For a quotient covering map `p : E → X` for the action of a group `G` on the simply
connected space `E`, the map `coveringTwistedChainsMap` is an isomorphism of complexes. -/
theorem isIso_coveringTwistedChainsMap (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) :
    IsIso (coveringTwistedChainsMap k hq e₀ A) :=
  Rep.isIso_twistedChainsMap _ (deckEquiv hq e₀).bijective _ Function.bijective_id _
    (fun n => (singularEquivLiftedSimplex hq.isCoveringMap e₀ n).bijective)

/-- The isomorphism of complexes of `isIso_coveringTwistedChainsMap`. -/
def coveringTwistedChainsIso (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) :
    Rep.twistedChains (Rep.res (deckEquiv hq e₀).toMonoidHom A) (singularAction G E) ≅
      Rep.twistedChains A (liftedSimplicesAction X (p e₀)) :=
  haveI := isIso_coveringTwistedChainsMap k hq e₀ A
  asIso (coveringTwistedChainsMap k hq e₀ A)

/-- On the class of `a ⊗ τ`, the map `coveringTwistedChainsMap` is
`⟦a ⊗ τ⟧ ↦ ⟦a ⊗ (lifted simplex of τ)⟧`. -/
theorem twistedChainsι_coveringTwistedChainsMap (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) (n : ℕ)
    (τ : ((singularAction G E).obj (op ⦋n⦌)).V) :
    Rep.twistedChainsι (Rep.res (deckEquiv hq e₀).toMonoidHom A) (singularAction G E) n τ ≫
        (coveringTwistedChainsMap k hq e₀ A).f n =
      Rep.twistedChainsι A (liftedSimplicesAction X (p e₀)) n
        (Rep.appRes _ (singularToLiftedSimplices hq e₀) (op ⦋n⦌) τ) :=
  (Rep.twistedChainsι_twistedChainsMapF _ _ _ n τ).trans (Category.id_comp _)

/-- **The homology of a space twisted by a representation of its fundamental group is the
equivariant homology of its simply connected covering space.** -/
def coveringTwistedHomologyIso (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (A : Rep.{u} k (FundamentalGroup X (p e₀))) (i : ℕ) :
    (Rep.twistedChains (Rep.res (deckEquiv hq e₀).toMonoidHom A)
        (singularAction G E)).homology i ≅
      ((universalCoverChains k X (p e₀)).coinvariantsTensorObj A).homology i :=
  (HomologicalComplex.homologyFunctor _ _ i).mapIso (coveringTwistedChainsIso k hq e₀ A)

end AlgebraicTopology
