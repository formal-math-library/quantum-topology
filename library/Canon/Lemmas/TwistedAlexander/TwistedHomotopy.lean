/-
Composition and homotopies for the maps of twisted chains of simplicial sets with group
actions.
-/
import Canon.Lemmas.TwistedAlexander.ChangeOfGroup
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Homotopies between maps of twisted chains

For a homomorphism of groups `e : G →* H`, a map of representations `φ : A ⟶ res e B` and a map
`θ : L ⟶ M ⋙ Action.res _ e` of simplicial sets with group actions,
`Rep.twistedChainsMap e φ θ` is the induced map from the chains of `L` twisted by `A` to the
chains of `M` twisted by `B`.

* `Rep.twistedChainsMap_comp`, `Rep.twistedChainsMap_comp_eq_comp`: these maps compose, and
  the composite only depends on the composite linear map and the composite map of simplices.
* `Rep.homRes e l hl`: a linear map `l` that intertwines two representations along `e`, as a
  morphism `A ⟶ res e B`.
* `Rep.twistedChainsMapHomotopy e φ h`: a simplicial homotopy `h` between `θ₀` and `θ₁`, made of
  maps that commute with the group actions along `e`, induces a chain homotopy between
  `twistedChainsMap e φ θ₀` and `twistedChainsMap e φ θ₁`.
* `HomologicalComplex.quasiIso_of_homotopy`, `HomologicalComplex.quasiIso_of_comp_of_comp`: a
  map homotopic to a quasi-isomorphism is one, and so is `b` when `a ≫ b` and `b ≫ d` are.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace HomologicalComplex

variable {ι : Type*} {C : Type*} [Category C] [Abelian C] {c : ComplexShape ι}
  {K₁ K₂ K₃ K₄ : HomologicalComplex C c}

/-- A map of complexes that is homotopic to a quasi-isomorphism is a quasi-isomorphism. -/
theorem quasiIso_of_homotopy {f g : K₁ ⟶ K₂} (h : Homotopy f g) [QuasiIso f] : QuasiIso g := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap, ← h.homologyMap_eq i,
    ← quasiIsoAt_iff_isIso_homologyMap]
  infer_instance

/-- If `a ≫ b` and `b ≫ d` are quasi-isomorphisms, then so is `b`. -/
theorem quasiIso_of_comp_of_comp (a : K₁ ⟶ K₂) (b : K₂ ⟶ K₃) (d : K₃ ⟶ K₄)
    [QuasiIso (a ≫ b)] [QuasiIso (b ≫ d)] : QuasiIso b := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have h1 : IsIso (homologyMap a i ≫ homologyMap b i) := by
    rw [← homologyMap_comp, ← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  have h2 : IsIso (homologyMap b i ≫ homologyMap d i) := by
    rw [← homologyMap_comp, ← quasiIsoAt_iff_isIso_homologyMap]
    infer_instance
  have : Mono (homologyMap b i) := mono_of_mono (homologyMap b i) (homologyMap d i)
  have : Epi (homologyMap b i) := epi_of_epi (homologyMap a i) (homologyMap b i)
  exact isIso_of_mono_of_epi _

end HomologicalComplex

namespace Rep

variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  {A : Rep.{u} k G} {B : Rep.{u} k H} {C : Rep.{u} k K}
  {L : SimplicialObject (Action (Type u) G)} {M : SimplicialObject (Action (Type u) H)}
  {N : SimplicialObject (Action (Type u) K)}

/-- A linear map `l : A → B` that intertwines the representations along a homomorphism `e`, as
a morphism from `A` to the restriction of `B` along `e`. -/
def homRes (e : G →* H) (l : A.V →ₗ[k] B.V) (hl : ∀ g a, l (A.ρ g a) = B.ρ (e g) (l a)) :
    A ⟶ res e B :=
  Rep.ofHom (ρ := A.ρ) (σ := B.ρ.comp e) ⟨l, fun g => LinearMap.ext fun a => hl g a⟩

/-- The linear map under `homRes e l hl` is `l`. -/
theorem homRes_hom_toLinearMap (e : G →* H) (l : A.V →ₗ[k] B.V)
    (hl : ∀ g a, l (A.ρ g a) = B.ρ (e g) (l a)) : (homRes e l hl).hom.toLinearMap = l :=
  rfl

/-- The composite of two maps `twistedChainsMap` is the map `twistedChainsMap` of the composite
linear map and the composite map of simplices. -/
theorem twistedChainsMap_comp {e : G →* H} {φ : A ⟶ res e B}
    {θ : L ⟶ M ⋙ Action.res (Type u) e} {e' : H →* K} {φ' : B ⟶ res e' C}
    {θ' : M ⟶ N ⋙ Action.res (Type u) e'} {e'' : G →* K} {φ'' : A ⟶ res e'' C}
    {θ'' : L ⟶ N ⋙ Action.res (Type u) e''}
    (hφ : ∀ a, φ'.hom.toLinearMap (φ.hom.toLinearMap a) = φ''.hom.toLinearMap a)
    (hθ : ∀ n x, appRes e' θ' n (appRes e θ n x) = appRes e'' θ'' n x) :
    twistedChainsMap e φ θ ≫ twistedChainsMap e' φ' θ' = twistedChainsMap e'' φ'' θ'' := by
  ext n : 1
  refine twistedChains_hom_ext fun x => ?_
  rw [HomologicalComplex.comp_f, twistedChainsMap_f, twistedChainsMap_f, twistedChainsMap_f,
    twistedChainsι_twistedChainsMapF_assoc, twistedChainsι_twistedChainsMapF,
    twistedChainsι_twistedChainsMapF, hθ, ← Category.assoc]
  congr 1
  ext a
  exact hφ a

/-- Two composites of maps `twistedChainsMap` are equal when the composite linear maps and the
composite maps of simplices agree. -/
theorem twistedChainsMap_comp_eq_comp {H' : Type u} [Group H'] {B' : Rep.{u} k H'}
    {M' : SimplicialObject (Action (Type u) H')} {e₁ : G →* H} {φ₁ : A ⟶ res e₁ B}
    {θ₁ : L ⟶ M ⋙ Action.res (Type u) e₁} {e₂ : H →* K} {φ₂ : B ⟶ res e₂ C}
    {θ₂ : M ⟶ N ⋙ Action.res (Type u) e₂} {e₃ : G →* H'} {φ₃ : A ⟶ res e₃ B'}
    {θ₃ : L ⟶ M' ⋙ Action.res (Type u) e₃} {e₄ : H' →* K} {φ₄ : B' ⟶ res e₄ C}
    {θ₄ : M' ⟶ N ⋙ Action.res (Type u) e₄}
    (hφ : ∀ a, φ₂.hom.toLinearMap (φ₁.hom.toLinearMap a) =
      φ₄.hom.toLinearMap (φ₃.hom.toLinearMap a))
    (hθ : ∀ n x, appRes e₂ θ₂ n (appRes e₁ θ₁ n x) = appRes e₄ θ₄ n (appRes e₃ θ₃ n x)) :
    twistedChainsMap e₁ φ₁ θ₁ ≫ twistedChainsMap e₂ φ₂ θ₂ =
      twistedChainsMap e₃ φ₃ θ₃ ≫ twistedChainsMap e₄ φ₄ θ₄ := by
  ext n : 1
  refine twistedChains_hom_ext fun x => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, twistedChainsMap_f,
    twistedChainsMap_f, twistedChainsMap_f, twistedChainsMap_f,
    twistedChainsι_twistedChainsMapF_assoc, twistedChainsι_twistedChainsMapF,
    twistedChainsι_twistedChainsMapF_assoc, twistedChainsι_twistedChainsMapF, hθ,
    ← Category.assoc, ← Category.assoc]
  congr 1
  ext a
  exact hφ a

variable (A) in
/-- The map of twisted chains induced by a map of simplicial sets with an action of one
group. -/
noncomputable def twistedChainsFunctorMap {L L' : SimplicialObject (Action (Type u) G)}
    (θ : L ⟶ L') : twistedChains A L ⟶ twistedChains A L' :=
  (((coinvariantsTensor k G).obj A).mapHomologicalComplex _).map
    ((AlgebraicTopology.alternatingFaceMapComplex _).map
      (((SimplicialObject.whiskering _ _).obj (linearization k G)).map θ))

/-- On the class of `a ⊗ x` the map `twistedChainsFunctorMap` is `⟦a ⊗ x⟧ ↦ ⟦a ⊗ θ x⟧`. -/
@[reassoc]
theorem twistedChainsι_twistedChainsFunctorMap {L L' : SimplicialObject (Action (Type u) G)}
    (θ : L ⟶ L') (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) :
    twistedChainsι A L n x ≫ (twistedChainsFunctorMap A θ).f n =
      twistedChainsι A L' n ((θ.app (op ⦋n⦌)).hom x) :=
  coinvariantsTensorLinearizationι_map A (θ.app (op ⦋n⦌)) x

/-- The map `twistedChainsMap e φ θ` is the map induced by `θ` followed by the change of group
along `e`. -/
theorem twistedChainsFunctorMap_comp (e : G →* H) (φ : A ⟶ res e B)
    (θ : L ⟶ M ⋙ Action.res (Type u) e) :
    twistedChainsFunctorMap A θ ≫ twistedChainsMap e φ (𝟙 (M ⋙ Action.res (Type u) e)) =
      twistedChainsMap e φ θ := by
  ext n : 1
  refine twistedChains_hom_ext fun x => ?_
  rw [HomologicalComplex.comp_f, twistedChainsι_twistedChainsFunctorMap_assoc,
    twistedChainsMap_f, twistedChainsMap_f, twistedChainsι_twistedChainsMapF,
    twistedChainsι_twistedChainsMapF]
  rfl

/-- A simplicial homotopy between two maps of simplicial sets with group actions along a
homomorphism `e` induces a chain homotopy between the maps of twisted chains. -/
noncomputable def twistedChainsMapHomotopy (e : G →* H) (φ : A ⟶ res e B)
    {θ₀ θ₁ : L ⟶ M ⋙ Action.res (Type u) e} (h : SimplicialObject.Homotopy θ₀ θ₁) :
    Homotopy (twistedChainsMap e φ θ₀) (twistedChainsMap e φ θ₁) :=
  (Homotopy.ofEq (twistedChainsFunctorMap_comp e φ θ₀).symm).trans
    (((Functor.mapHomotopy ((coinvariantsTensor k G).obj A)
        (h.whiskerRight (linearization k G)).toChainHomotopy).compRight
      (twistedChainsMap e φ (𝟙 (M ⋙ Action.res (Type u) e)))).trans
    (Homotopy.ofEq (twistedChainsFunctorMap_comp e φ θ₁)))

end Rep
