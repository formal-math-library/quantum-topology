/-
The dual category of graded vector spaces with respect to vector spaces.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.VecEndofunctor
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.TensorCat.ModuleEnd
import Mathlib.CategoryTheory.Action.Monoidal

/-!
# The dual category of graded vector spaces with respect to vector spaces

For a finite group `G` and a field `k`, the category of finite-dimensional vector spaces is an
exact module category over the category `Vec_G` of finite-dimensional `G`-graded vector
spaces, through the forgetful functor (`TensorCat.VecG.forgetAction`), and its dual category
is the category of finite-dimensional representations of `G`. With
`TensorCat.VecG.isExactModuleCategory_forgetAction` and
`TensorCat.VecG.isTensorEquivalent_rep_mop_moduleEnd` this says that `Vec_G` and the category
of representations of `G` are categorically Morita equivalent.

## Main statements

* `TensorCat.VecG.actionLinear_forgetAction`, `TensorCat.VecG.isModuleCategory_forgetAction`,
  `TensorCat.VecG.isExactModuleCategory_forgetAction`: vector spaces are an exact module
  category over `Vec_G`.
* `TensorCat.VecG.repModuleEnd`: a representation `V` of `G` gives the module endofunctor
  `- ⊗ V` of vector spaces; on the summand of `X ⊙ m` indexed by a basis vector of degree `g`
  its module structure is the action of `g⁻¹` on `V`.
* `TensorCat.VecG.repFunctor`: the functor `V ↦ - ⊗ V` from representations of `G` to the
  monoidal opposite of the dual category. It is monoidal, additive, `k`-linear, faithful and
  full: morphisms of module functors `- ⊗ V ⟶ - ⊗ W` are the maps of representations.
* `TensorCat.VecG.modTwist`, `TensorCat.VecG.modRep`: a module endofunctor `F` gives the
  endomorphisms `s_g` of `F(k)`, its module structure at the objects `δ_g`; they compose as
  `s_{gh} = s_h ∘ s_g`, so `g ↦ s_{g⁻¹}` is a representation of `G` on `F(k)`.
* `TensorCat.VecG.repModuleEndIso`: `F` is isomorphic, as a module functor, to `- ⊗ F(k)` for
  this representation, so `repFunctor` is essentially surjective.
* `TensorCat.VecG.isTensorEquivalent_rep_mop_moduleEnd`: the tensor equivalence between
  representations of `G` and the monoidal opposite of the dual category.

Representations of `G` are Mathlib's `Action (FGModuleCat k) G`, which is `FDRep k G` when `k`
and `G` lie in the same universe.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped TensorProduct

universe u v

section OfOplaxIso

variable {C : Type*} [Category C] [MonoidalCategory C] {D D' : Type*} [Category D] [Category D']
  [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (F : D ⥤ D')
  (e : ∀ (c : C) (d : D), F.obj (c ⊙ₗ d) ≅ c ⊙ₗ F.obj d)
  (nat_left : ∀ {c c' : C} (f : c ⟶ c') (d : D),
    F.map (f ⊵ₗ d) ≫ (e c' d).hom = (e c d).hom ≫ f ⊵ₗ F.obj d)
  (nat_right : ∀ (c : C) {d d' : D} (f : d ⟶ d'),
    F.map (c ⊴ₗ f) ≫ (e c d').hom = (e c d).hom ≫ c ⊴ₗ F.map f)
  (assoc : ∀ (c c' : C) (d : D), (e (c ⊗ c') d).hom ≫ (αₗ c c' (F.obj d)).hom =
    F.map (αₗ c c' d).hom ≫ (e c (c' ⊙ₗ d)).hom ≫ c ⊴ₗ (e c' d).hom)
  (unit : ∀ d : D, (λₗ (F.obj d)).inv = F.map (λₗ d).inv ≫ (e (𝟙_ C) d).hom)

/-- A module structure on a functor, from a family of isomorphisms `F (c ⊙ d) ≅ c ⊙ F d` that
is natural in both variables and compatible with the associativity and unit constraints. -/
@[instance_reducible]
def leftLinearOfOplaxIso : F.LeftLinear C where
  μₗ c d := (e c d).inv
  δₗ c d := (e c d).hom
  μₗ_naturality_left f d := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, nat_left]
  μₗ_naturality_right c _ _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, nat_right]
  μₗ_associativity c c' d := by
    have h := assoc c c' d
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc,
      reassoc_of% h, ← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id,
      Category.comp_id]
  μₗ_unitality d := by
    have h : (e (𝟙_ C) d).hom = F.map (λₗ d).hom ≫ (λₗ (F.obj d)).inv := by
      rw [unit d, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
    rw [Iso.eq_inv_comp, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  δₗ_naturality_left f d := nat_left f d
  δₗ_naturality_right c _ _ f := nat_right c f
  δₗ_associativity c c' d := assoc c c' d
  δₗ_unitality_inv d := unit d
  μₗ_comp_δₗ c d := (e c d).inv_hom_id
  δₗ_comp_μₗ c d := (e c d).hom_inv_id

end OfOplaxIso

namespace VecG

section Twist

variable {k : Type u} [CommRing k] {ι : Type} (m V : Type u)
  [AddCommGroup m] [Module k m] [AddCommGroup V] [Module k V]

/-- The map `(ι → m) ⊗ V → (ι → m ⊗ V)` that sends `v ⊗ x` to the family `i ↦ v i ⊗ s i x`,
for a family `s` of endomorphisms of `V`. -/
def piTwist (s : ι → V →ₗ[k] V) : (ι → m) ⊗[k] V →ₗ[k] (ι → m ⊗[k] V) :=
  LinearMap.pi fun i => TensorProduct.map (LinearMap.proj i) (s i)

variable {m V}

@[simp]
theorem piTwist_tmul (s : ι → V →ₗ[k] V) (v : ι → m) (x : V) (i : ι) :
    piTwist m V s (v ⊗ₜ[k] x) i = v i ⊗ₜ[k] s i x := rfl

variable (m V) [Fintype ι] [DecidableEq ι]

/-- The map `(ι → m ⊗ V) → (ι → m) ⊗ V` that sends a family `w` to the sum over `i` of the
image of `w i` under `m ⊗ V → (ι → m) ⊗ V`, the inclusion of the `i`-th summand tensored with
`s i`. -/
def piTwistInv (s : ι → V →ₗ[k] V) : (ι → m ⊗[k] V) →ₗ[k] (ι → m) ⊗[k] V :=
  ∑ i, TensorProduct.map (LinearMap.single k (fun _ : ι => m) i) (s i) ∘ₗ LinearMap.proj i

/-- If `s i ∘ t i = id` for all `i`, the map twisted by `s` is a left inverse of the map
twisted by `t` in the other direction. -/
theorem piTwist_comp_piTwistInv (s t : ι → V →ₗ[k] V) (h : ∀ i, s i ∘ₗ t i = LinearMap.id) :
    piTwist m V s ∘ₗ piTwistInv m V t = LinearMap.id := by
  apply LinearMap.pi_ext'
  intro i
  apply TensorProduct.ext'
  intro y x
  funext j
  simp only [piTwistInv, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single,
    LinearMap.id_coe, id_eq, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_proj,
    Function.eval, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, TensorProduct.map_tmul, piTwist_tmul, LinearMap.coe_single]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Pi.single_eq_same]
      exact congrArg (fun z => y ⊗ₜ[k] z) (LinearMap.congr_fun (h j) x)
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, TensorProduct.zero_tmul]
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc, map_zero, map_zero]
    rfl
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- If `t i ∘ s i = id` for all `i`, the map twisted by `s` is a right inverse of the map
twisted by `t` in the other direction. -/
theorem piTwistInv_comp_piTwist (s t : ι → V →ₗ[k] V) (h : ∀ i, t i ∘ₗ s i = LinearMap.id) :
    piTwistInv m V t ∘ₗ piTwist m V s = LinearMap.id := by
  apply TensorProduct.ext'
  intro v x
  simp only [piTwistInv, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.coe_proj, Function.eval, piTwist_tmul, TensorProduct.map_tmul,
    LinearMap.id_coe, id_eq]
  have h1 : ∀ c, t c (s c x) = x := fun c => LinearMap.congr_fun (h c) x
  simp only [h1, LinearMap.coe_single]
  rw [← TensorProduct.sum_tmul, Finset.univ_sum_single]

/-- The isomorphism `(ι → m) ⊗ V ≃ (ι → m ⊗ V)` that sends `v ⊗ x` to `i ↦ v i ⊗ s i x`, for a
family `s` of automorphisms of `V`. -/
def piTwistEquiv (s : ι → V ≃ₗ[k] V) : ((ι → m) ⊗[k] V) ≃ₗ[k] (ι → m ⊗[k] V) :=
  LinearEquiv.ofLinearMap (piTwist m V fun i => (s i : V →ₗ[k] V))
    (piTwistInv m V fun i => ((s i).symm : V →ₗ[k] V))
    (piTwist_comp_piTwistInv m V _ _ fun i => by ext x; simp)
    (piTwistInv_comp_piTwist m V _ _ fun i => by ext x; simp)

variable {m V}

@[simp]
theorem piTwistEquiv_tmul (s : ι → V ≃ₗ[k] V) (v : ι → m) (x : V) (i : ι) :
    piTwistEquiv m V s (v ⊗ₜ[k] x) i = v i ⊗ₜ[k] s i x := rfl

end Twist

section Rep

variable {k : Type u} [Field k] {G : Type v} [Group G]

/-- The linear map by which a group element acts on a representation. -/
def repLin (V : Action (FGModuleCat.{u} k) G) (g : G) : V.V →ₗ[k] V.V :=
  (V.ρ g).hom.hom

/-- The identity of the group acts as the identity. -/
theorem repLin_one (V : Action (FGModuleCat.{u} k) G) : repLin V 1 = LinearMap.id := by
  unfold repLin
  rw [map_one]
  rfl

/-- A product `g * h` acts as `h` followed by `g`. -/
theorem repLin_mul (V : Action (FGModuleCat.{u} k) G) (g h : G) :
    repLin V (g * h) = repLin V g ∘ₗ repLin V h := by
  unfold repLin
  rw [map_mul]
  rfl

/-- The automorphism by which a group element acts on a representation. -/
def repEquiv (V : Action (FGModuleCat.{u} k) G) (g : G) : V.V ≃ₗ[k] V.V :=
  LinearEquiv.ofLinearMap (repLin V g) (repLin V g⁻¹)
    (by rw [← repLin_mul, mul_inv_cancel, repLin_one])
    (by rw [← repLin_mul, inv_mul_cancel, repLin_one])

@[simp]
theorem repEquiv_apply (V : Action (FGModuleCat.{u} k) G) (g : G) (x : V.V) :
    repEquiv V g x = repLin V g x := rfl

/-- A morphism of representations commutes with the action of every group element. -/
theorem repLin_comm {V W : Action (FGModuleCat.{u} k) G} (f : V ⟶ W) (g : G) (x : V.V) :
    f.hom.hom.hom (repLin V g x) = repLin W g (f.hom.hom.hom x) := by
  have h := f.comm g
  exact congrArg (fun φ : V.V ⟶ W.V => φ.hom.hom x) h

/-- A group element acts on a tensor product of representations diagonally. -/
theorem repLin_tensor (V W : Action (FGModuleCat.{u} k) G) (g : G) (x : V.V) (y : W.V) :
    repLin (V ⊗ W) g (x ⊗ₜ[k] y) = repLin V g x ⊗ₜ[k] repLin W g y := rfl

/-- Every group element acts trivially on the unit representation. -/
theorem repLin_unit (g : G) (x : k) :
    repLin (𝟙_ (Action (FGModuleCat.{u} k) G)) g x = x := rfl

end Rep

section TensorRight

variable {k : Type u} [Field k]

/-- Tensoring the morphism `1 ↦ x` with `W` sends `t : k ⊗ W` to `x ⊗ t`, with `t` read in
`W`. -/
theorem pointHom_whiskerRight_apply (m W : FGModuleCat.{u} k) (x : m) (t : k ⊗[k] W) :
    (pointHom m x ▷ W).hom.hom t = x ⊗ₜ[k] TensorProduct.lid k W t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r w =>
    change (r • x) ⊗ₜ[k] w = x ⊗ₜ[k] (r • w)
    rw [TensorProduct.smul_tmul]
  | add a b ha hb => rw [map_add, ha, hb, map_add, TensorProduct.tmul_add]

/-- A natural transformation between the functors `- ⊗ V` and `- ⊗ W` on finite-dimensional
vector spaces is `- ⊗ f` for the linear map `f : V ⟶ W` read off from its component at the
unit object. -/
theorem natTrans_tensorRight_app_tmul {V W : FGModuleCat.{u} k}
    (ν : tensorRight V ⟶ tensorRight W) (m : FGModuleCat.{u} k) (x : m) (v : V) :
    (ν.app m).hom.hom (x ⊗ₜ[k] v) =
      x ⊗ₜ[k] TensorProduct.lid k W ((ν.app (𝟙_ (FGModuleCat.{u} k))).hom.hom ((1 : k) ⊗ₜ[k] v)) := by
  have h := ν.naturality (pointHom m x)
  have h1 := congrArg (fun φ : (𝟙_ (FGModuleCat.{u} k) ⊗ V : FGModuleCat.{u} k) ⟶ (m ⊗ W :
    FGModuleCat.{u} k) => φ.hom.hom ((1 : k) ⊗ₜ[k] v)) h
  have h2 : (ν.app m).hom.hom (((1 : k) • x) ⊗ₜ[k] v) =
      (pointHom m x ▷ W).hom.hom ((ν.app (𝟙_ (FGModuleCat.{u} k))).hom.hom ((1 : k) ⊗ₜ[k] v)) := h1
  rw [one_smul, pointHom_whiskerRight_apply] at h2
  exact h2

end TensorRight

section Dual

variable (k : Type u) [Field k] (G : Type v) [Group G]

/-- The forgetful action of graded vector spaces on vector spaces is bilinear on
morphisms. -/
theorem actionLinear_forgetAction :
    letI := forgetAction k G
    ActionLinear k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k) := by
  let _ := forgetAction k G
  exact
    { add_actionHomLeft := fun f g m => forgetAction_add_actionHomLeft f g m
      actionHomRight_add := fun X _ _ f g => forgetAction_actionHomRight_add X f g
      smul_actionHomLeft := fun r _ _ f m => forgetAction_smul_actionHomLeft r f m
      actionHomRight_smul := fun r X _ _ f => forgetAction_actionHomRight_smul r X f }

attribute [local instance] forgetAction

local instance :
    ActionLinear k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k) :=
  actionLinear_forgetAction k G

/-- For a finite group `G`, finite-dimensional vector spaces with the forgetful action are a
module category over `G`-graded vector spaces. -/
theorem isModuleCategory_forgetAction [Finite G] :
    IsModuleCategory k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k) where
  toIsLocallyFinite := FiniteModules.isLocallyFinite k k
  toActionLinear := actionLinear_forgetAction k G
  preservesFiniteLimits_actionRight := fun m => forgetAction_preservesFiniteLimits m
  preservesFiniteColimits_actionRight := fun m => forgetAction_preservesFiniteColimits m

/-- For a finite group `G`, finite-dimensional vector spaces with the forgetful action are an
exact module category over `G`-graded vector spaces: every vector space is projective. -/
theorem isExactModuleCategory_forgetAction [Finite G] :
    IsExactModuleCategory k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (FGModuleCat.{u} k) where
  toIsModuleCategory := isModuleCategory_forgetAction k G
  projective_actionObj := fun _ _ _ => fgModuleCat_projective _

variable {k G}

/-- The module structure of the functor `- ⊗ V` for a representation `V` of `G`: the
isomorphism `(X ⊙ m) ⊗ V ≅ X ⊙ (m ⊗ V)` sends `v ⊗ x` to the family `i ↦ v i ⊗ g⁻¹ x`, where
`g` is the degree of the basis vector `i` of `X`. -/
noncomputable def repTwistIso (V : Action (FGModuleCat.{u} k) G)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (m : FGModuleCat.{u} k) :
    (tensorRight V.V).obj (X ⊙ₗ m) ≅ X ⊙ₗ (tensorRight V.V).obj m :=
  (piTwistEquiv m V.V fun i => repEquiv V (X.deg i)⁻¹).toFGModuleCatIso

/-- The twisted isomorphism on elements. -/
theorem repTwistIso_hom_tmul (V : Action (FGModuleCat.{u} k) G)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (m : FGModuleCat.{u} k)
    (v : X.ι → m) (x : V.V) (i : X.ι) :
    (repTwistIso V X m).hom.hom.hom (v ⊗ₜ[k] x) i = v i ⊗ₜ[k] repLin V (X.deg i)⁻¹ x := rfl

/-- The twisted isomorphism is natural in the graded vector space: a morphism of graded
vector spaces only relates basis vectors of the same degree. -/
theorem repTwistIso_naturality_left (V : Action (FGModuleCat.{u} k) G)
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (f : X ⟶ Y) (m : FGModuleCat.{u} k) :
    (tensorRight V.V).map (f ⊵ₗ m) ≫ (repTwistIso V Y m).hom =
      (repTwistIso V X m).hom ≫ f ⊵ₗ (tensorRight V.V).obj m := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun v x => ?_)
  funext j
  change (matAct m (mat f) v j) ⊗ₜ[k] repLin V (Y.deg j)⁻¹ x =
    matAct _ (mat f) (fun i => v i ⊗ₜ[k] repLin V (X.deg i)⁻¹ x) j
  rw [matAct_apply, matAct_apply, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : X.deg i = Y.deg j
  · rw [h, TensorProduct.smul_tmul']
  · rw [mat_eq_zero f h, zero_smul, zero_smul, TensorProduct.zero_tmul]

/-- The twisted isomorphism is natural in the vector space. -/
theorem repTwistIso_naturality_right (V : Action (FGModuleCat.{u} k) G)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) {m m' : FGModuleCat.{u} k}
    (g : m ⟶ m') :
    (tensorRight V.V).map (X ⊴ₗ g) ≫ (repTwistIso V X m').hom =
      (repTwistIso V X m).hom ≫ X ⊴ₗ (tensorRight V.V).map g := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun v x => ?_)
  rfl

/-- The twisted isomorphism is compatible with the associativity constraint of the action:
`(g * h)⁻¹` acts as `g⁻¹` followed by `h⁻¹`. -/
theorem repTwistIso_associativity (V : Action (FGModuleCat.{u} k) G)
    (X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (m : FGModuleCat.{u} k) :
    (repTwistIso V (X ⊗ Y) m).hom ≫ (αₗ X Y ((tensorRight V.V).obj m)).hom =
      (tensorRight V.V).map (αₗ X Y m).hom ≫ (repTwistIso V X (Y ⊙ₗ m)).hom ≫
        X ⊴ₗ (repTwistIso V Y m).hom := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun v x => ?_)
  funext i j
  change v (i, j) ⊗ₜ[k] repLin V (X.deg i * Y.deg j)⁻¹ x =
    v (i, j) ⊗ₜ[k] repLin V (Y.deg j)⁻¹ (repLin V (X.deg i)⁻¹ x)
  rw [mul_inv_rev, repLin_mul]
  rfl

/-- The twisted isomorphism is compatible with the unit constraint of the action: the unit
of the group acts trivially. -/
theorem repTwistIso_unitality (V : Action (FGModuleCat.{u} k) G) (m : FGModuleCat.{u} k) :
    (λₗ ((tensorRight V.V).obj m)).inv =
      (tensorRight V.V).map (λₗ[VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)] m).inv ≫
        (repTwistIso V (𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) m).hom := by
  refine FGModuleCat.hom_ext (TensorProduct.ext' fun y x => ?_)
  funext i
  change y ⊗ₜ[k] x = y ⊗ₜ[k] repLin V (1 : G)⁻¹ x
  rw [inv_one, repLin_one]
  rfl

/-- The module endofunctor of vector spaces of a representation `V` of `G`: the functor
`- ⊗ V`, commuting with the action of graded vector spaces through `g⁻¹` on `V` in
degree `g`. -/
noncomputable def repModuleEnd (V : Action (FGModuleCat.{u} k) G) :
    ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k) where
  toFunctor := tensorRight V.V
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := preservesFiniteColimits_tensorRight_fgModuleCat V.V
  leftLinear := leftLinearOfOplaxIso _ (repTwistIso V) (repTwistIso_naturality_left V)
    (repTwistIso_naturality_right V) (repTwistIso_associativity V) (repTwistIso_unitality V)

@[simp]
theorem repModuleEnd_toFunctor_obj (V : Action (FGModuleCat.{u} k) G) (m : FGModuleCat.{u} k) :
    (repModuleEnd V).toFunctor.obj m = m ⊗ V.V := rfl

@[simp]
theorem repModuleEnd_toFunctor_map (V : Action (FGModuleCat.{u} k) G) {m m' : FGModuleCat.{u} k}
    (f : m ⟶ m') : (repModuleEnd V).toFunctor.map f = f ▷ V.V := rfl

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear in
/-- The module structure of `- ⊗ V` is the twisted isomorphism. -/
theorem δₗ_repModuleEnd (V : Action (FGModuleCat.{u} k) G)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (m : FGModuleCat.{u} k) :
    δₗ (repModuleEnd V).toFunctor X m = (repTwistIso V X m).hom := rfl

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear in
/-- The module structure of `- ⊗ V` on elements: `v ⊗ x` goes to `i ↦ v i ⊗ g⁻¹ x`, with `g`
the degree of `i`. -/
theorem δₗ_repModuleEnd_tmul (V : Action (FGModuleCat.{u} k) G)
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (m : FGModuleCat.{u} k)
    (v : X.ι → m) (x : V.V) (i : X.ι) :
    (δₗ (repModuleEnd V).toFunctor X m).hom.hom (v ⊗ₜ[k] x) i =
      v i ⊗ₜ[k] repLin V (X.deg i)⁻¹ x := rfl

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear in
/-- A morphism of representations gives a morphism of module endofunctors, with components
`m ◁ f`. -/
noncomputable def repModuleEndMap {V W : Action (FGModuleCat.{u} k) G} (f : V ⟶ W) :
    repModuleEnd V ⟶ repModuleEnd W :=
  ⟨{ app := fun m => m ◁ f.hom
     naturality := fun m m' g => by
      change g ▷ V.V ≫ m' ◁ f.hom = m ◁ f.hom ≫ g ▷ W.V
      exact (whisker_exchange g f.hom).symm },
    fun X m => by
      refine FGModuleCat.hom_ext (TensorProduct.ext' fun v x => ?_)
      funext i
      change v i ⊗ₜ[k] f.hom.hom.hom (repLin V (X.deg i)⁻¹ x) =
        v i ⊗ₜ[k] repLin W (X.deg i)⁻¹ (f.hom.hom.hom x)
      rw [repLin_comm]⟩

@[simp]
theorem natTrans_repModuleEndMap_app {V W : Action (FGModuleCat.{u} k) G} (f : V ⟶ W)
    (m : FGModuleCat.{u} k) :
    (ModuleEnd.natTrans (repModuleEndMap f)).app m = m ◁ f.hom := rfl

variable (k G) in
/-- Representations of `G` to the monoidal opposite of the dual category of vector spaces over
graded vector spaces: `V ↦ - ⊗ V`. -/
noncomputable def repFunctor : Action (FGModuleCat.{u} k) G ⥤
    (ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k))ᴹᵒᵖ where
  obj V := mop (repModuleEnd V)
  map f := (repModuleEndMap f).mop
  map_id V := by
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    simp
  map_comp f g := by
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    simp

@[simp]
theorem repFunctor_obj (V : Action (FGModuleCat.{u} k) G) :
    (repFunctor k G).obj V = mop (repModuleEnd V) := rfl

@[simp]
theorem repFunctor_map {V W : Action (FGModuleCat.{u} k) G} (f : V ⟶ W) :
    (repFunctor k G).map f = (repModuleEndMap f).mop := rfl

variable (k G) in
/-- The identity functor is tensoring with the trivial representation. -/
noncomputable def repUnitIso :
    𝟙_ (ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k)) ≅
      repModuleEnd (𝟙_ (Action (FGModuleCat.{u} k) G)) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (ρ_ m).symm) (by
    intro m m' f
    exact rightUnitor_inv_naturality f)) (fun X m => by
      refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      rfl)

@[simp]
theorem natTrans_repUnitIso_hom_app (m : FGModuleCat.{u} k) :
    (ModuleEnd.natTrans (repUnitIso k G).hom).app m = (ρ_ m).inv := rfl

@[simp]
theorem natTrans_repUnitIso_inv_app (m : FGModuleCat.{u} k) :
    (ModuleEnd.natTrans (repUnitIso k G).inv).app m = (ρ_ m).hom := rfl

/-- Tensoring with `V` and then with `W` is tensoring with the representation `V ⊗ W`. -/
noncomputable def repTensorIso (V W : Action (FGModuleCat.{u} k) G) :
    repModuleEnd W ⊗ repModuleEnd V ≅ repModuleEnd (V ⊗ W) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => α_ m V.V W.V) (by
    intro m m' f
    exact associator_naturality_left f V.V W.V)) (fun X m => by
      refine FGModuleCat.hom_ext (TensorProduct.ext_threefold fun v x y => ?_)
      rfl)

@[simp]
theorem natTrans_repTensorIso_hom_app (V W : Action (FGModuleCat.{u} k) G)
    (m : FGModuleCat.{u} k) :
    (ModuleEnd.natTrans (repTensorIso V W).hom).app m = (α_ m V.V W.V).hom := rfl

@[simp]
theorem natTrans_repTensorIso_inv_app (V W : Action (FGModuleCat.{u} k) G)
    (m : FGModuleCat.{u} k) :
    (ModuleEnd.natTrans (repTensorIso V W).inv).app m = (α_ m V.V W.V).inv := rfl

variable (k G) in
/-- The monoidal structure of `V ↦ - ⊗ V`: `(- ⊗ V) ⊗ W ≅ - ⊗ (V ⊗ W)` and `- ≅ - ⊗ k`. -/
noncomputable def repCoreMonoidal : (repFunctor k G).CoreMonoidal where
  εIso := (repUnitIso k G).mop
  μIso V W := (repTensorIso V W).mop
  μIso_hom_natural_left := by
    intro V W f V'
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    exact associator_naturality_middle m f.hom V'.V
  μIso_hom_natural_right := by
    intro V W V' f
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    exact associator_naturality_right m V'.V f.hom
  associativity := by
    intro V W Z
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    simp only [repFunctor_obj, unmop_tensorObj, Functor.mapIso_hom, mopFunctor_map, repFunctor_map,
      unmop_comp, unmop_whiskerRight, Quiver.Hom.unmop_mop, ModuleEnd.natTrans_comp,
      NatTrans.comp_app, ModuleEnd.natTrans_whiskerLeft, natTrans_repTensorIso_hom_app,
      natTrans_repModuleEndMap_app, unmop_hom_associator, unmop_whiskerLeft,
      ModuleEnd.natTrans_associator_inv, ModuleEnd.natTrans_whiskerRight,
      Action.associator_hom_hom]
    exact (pentagon m V.V W.V Z.V).trans (Category.id_comp _).symm
  left_unitality := by
    intro V
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    simp only [repFunctor_obj, unmop_tensorObj, unmop_tensorUnit, unmop_hom_leftUnitor,
      ModuleEnd.natTrans_rightUnitor_hom, Functor.mapIso_hom, mopFunctor_map, repFunctor_map,
      unmop_comp, unmop_whiskerRight, Quiver.Hom.unmop_mop, ModuleEnd.natTrans_comp,
      NatTrans.comp_app, ModuleEnd.natTrans_whiskerLeft, natTrans_repUnitIso_hom_app,
      natTrans_repTensorIso_hom_app, natTrans_repModuleEndMap_app, Action.leftUnitor_hom_hom]
    have h := triangle m V.V
    have h2 := inv_hom_whiskerRight (ρ_ m) V.V
    exact h2.symm.trans (congrArg (fun t => (ρ_ m).inv ▷ V.V ≫ t) h.symm)
  right_unitality := by
    intro V
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    simp only [repFunctor_obj, unmop_tensorObj, unmop_tensorUnit, unmop_hom_rightUnitor,
      ModuleEnd.natTrans_leftUnitor_hom, Functor.mapIso_hom, mopFunctor_map, repFunctor_map,
      unmop_comp, unmop_whiskerLeft, Quiver.Hom.unmop_mop, ModuleEnd.natTrans_comp,
      NatTrans.comp_app, ModuleEnd.natTrans_whiskerRight, natTrans_repUnitIso_hom_app,
      natTrans_repTensorIso_hom_app, natTrans_repModuleEndMap_app, Action.rightUnitor_hom_hom]
    have h := rightUnitor_tensor_hom m V.V
    have h2 := (ρ_ (m ⊗ V.V : FGModuleCat.{u} k)).inv_hom_id
    exact h2.symm.trans (congrArg (fun t => (ρ_ (m ⊗ V.V : FGModuleCat.{u} k)).inv ≫ t) h)

/-- The functor `V ↦ - ⊗ V` from representations to the monoidal opposite of the dual
category is monoidal. -/
noncomputable instance repFunctorMonoidal : (repFunctor k G).Monoidal :=
  (repCoreMonoidal k G).toMonoidal

/-- The functor `V ↦ - ⊗ V` is additive. -/
instance repFunctor_additive : (repFunctor k G).Additive where
  map_add := by
    intro V W f g
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    change m ◁ (f.hom + g.hom) = m ◁ f.hom + m ◁ g.hom
    exact MonoidalPreadditive.whiskerLeft_add f.hom g.hom

/-- The functor `V ↦ - ⊗ V` is `k`-linear. -/
instance repFunctor_linear : (repFunctor k G).Linear k where
  map_smul := by
    intro V W f r
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    change m ◁ (r • f.hom) = r • m ◁ f.hom
    exact MonoidalLinear.whiskerLeft_smul m r f.hom

/-- The functor `V ↦ - ⊗ V` is faithful: a map of representations is recovered from the
component at the unit object. -/
instance repFunctor_faithful : (repFunctor k G).Faithful where
  map_injective := by
    intro V W f g h
    have h1 := congrArg (fun φ => (ModuleEnd.natTrans φ.unmop).app (𝟙_ (FGModuleCat.{u} k))) h
    have h2 : 𝟙_ (FGModuleCat.{u} k) ◁ f.hom = 𝟙_ (FGModuleCat.{u} k) ◁ g.hom := h1
    rw [id_whiskerLeft, id_whiskerLeft] at h2
    apply Action.Hom.ext
    exact (cancel_mono (λ_ W.V).inv).1 ((cancel_epi (λ_ V.V).hom).1 h2)

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear in
/-- The functor `V ↦ - ⊗ V` is full: a morphism of module functors `- ⊗ V ⟶ - ⊗ W` is
`- ⊗ f` for a linear map `f`, by naturality, and `f` commutes with `G` because the morphism
commutes with the module structures at the objects `δ_g`. -/
instance repFunctor_full : (repFunctor k G).Full where
  map_surjective := by
    intro V W φ
    let ν : tensorRight V.V ⟶ tensorRight W.V := ModuleEnd.natTrans φ.unmop
    let f₀ : V.V ⟶ W.V := (λ_ V.V).inv ≫ ν.app (𝟙_ (FGModuleCat.{u} k)) ≫ (λ_ W.V).hom
    have happ : ∀ (m : FGModuleCat.{u} k) (x : m) (v : V.V),
        (ν.app m).hom.hom (x ⊗ₜ[k] v) = x ⊗ₜ[k] f₀.hom.hom v :=
      natTrans_tensorRight_app_tmul ν
    have hcomm : ∀ g : G, V.ρ g ≫ f₀ = f₀ ≫ W.ρ g := by
      intro g
      have h := ModuleEnd.δₗ_natTrans φ.unmop
        (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g⁻¹) (𝟙_ (FGModuleCat.{u} k))
      refine FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      have h1 := congrArg (fun ψ : (repModuleEnd V).toFunctor.obj
          (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g⁻¹ ⊙ₗ 𝟙_ (FGModuleCat.{u} k)) ⟶
          single k (1 : groupCohomology.mulCocycles₃ G kˣ) g⁻¹ ⊙ₗ
            (repModuleEnd W).toFunctor.obj (𝟙_ (FGModuleCat.{u} k)) =>
          ψ.hom.hom ((fun _ => (1 : k)) ⊗ₜ[k] v) PUnit.unit) h
      have h2 : (ν.app (𝟙_ (FGModuleCat.{u} k))).hom.hom
            ((1 : k) ⊗ₜ[k] repLin V (g⁻¹)⁻¹ v) =
          (δₗ (repModuleEnd W).toFunctor (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g⁻¹)
            (𝟙_ (FGModuleCat.{u} k))).hom.hom
            ((ν.app (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g⁻¹ ⊙ₗ
              𝟙_ (FGModuleCat.{u} k))).hom.hom ((fun _ => (1 : k)) ⊗ₜ[k] v)) PUnit.unit := h1
      rw [happ, happ, δₗ_repModuleEnd_tmul, inv_inv] at h2
      have h3 := congrArg (TensorProduct.lid k W.V) h2
      rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul] at h3
      exact h3
    refine ⟨⟨f₀, hcomm⟩, ?_⟩
    apply Quiver.Hom.unmop_inj
    apply ModuleEnd.hom_ext
    intro m
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun x v => ?_)
    exact (happ m x v).symm

section EssSurj

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

variable (F : ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k))

/-- The family with the single member `x`, as a morphism `m ⟶ δ_g ⊙ m`. -/
noncomputable def constHom (m : FGModuleCat.{u} k) : m ⟶ FGModuleCat.of k (PUnit.{1} → m) :=
  (LinearEquiv.funUnique PUnit.{1} k m).symm.toFGModuleCatIso.hom

/-- The only member of a family indexed by the one-point type, as a morphism
`δ_g ⊙ m ⟶ m`. -/
noncomputable def evalHom (m : FGModuleCat.{u} k) : FGModuleCat.of k (PUnit.{1} → m) ⟶ m :=
  (LinearEquiv.funUnique PUnit.{1} k m).toFGModuleCatIso.hom

/-- The endomorphism `s_g` of `F(k)` given by a module endofunctor `F` and a group element
`g`: the module structure `F (δ_g ⊙ k) ⟶ δ_g ⊙ F k` read through `δ_g ⊙ m = m`. -/
noncomputable def modTwist (g : G) :
    F.toFunctor.obj (FGModuleCat.of k k) ⟶ F.toFunctor.obj (FGModuleCat.of k k) :=
  F.toFunctor.map (constHom (FGModuleCat.of k k)) ≫
    δₗ F.toFunctor (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g) (FGModuleCat.of k k) ≫
      evalHom (F.toFunctor.obj (FGModuleCat.of k k))

/-- The endomorphism `s_g` on elements. -/
theorem modTwist_apply (g : G) (w : F.toFunctor.obj (FGModuleCat.of k k)) :
    (modTwist F g).hom.hom w =
      (δₗ F.toFunctor (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g)
        (FGModuleCat.of k k)).hom.hom
        ((F.toFunctor.map (constHom (FGModuleCat.of k k))).hom.hom w) PUnit.unit := rfl

/-- Acting by the projection of a graded vector space onto its `i`-th basis vector picks the
`i`-th member of a family. -/
theorem proj_actionHomLeft_apply
    (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (i : X.ι)
    (n : FGModuleCat.{u} k) (y : X.ι → n) (a : PUnit) :
    (proj X i ⊵ₗ n).hom.hom y a = y i := by
  rw [forgetAction_actionHomLeft_apply]
  simp [mat_proj]

/-- The module structure of a module endofunctor `F`, read through `F m ≅ m ⊗ F k`: on the
summand of `X ⊙ m` indexed by a basis vector of degree `g` it is `s_g` on `F k`. -/
theorem δₗ_wattsEquiv_tmul (X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (m : FGModuleCat.{u} k) (v : X.ι → m) (w : F.toFunctor.obj (FGModuleCat.of k k)) (i : X.ι) :
    (δₗ F.toFunctor X m).hom.hom (wattsEquiv F.toFunctor (X ⊙ₗ m) (v ⊗ₜ[k] w)) i =
      wattsEquiv F.toFunctor m (v i ⊗ₜ[k] (modTwist F (X.deg i)).hom.hom w) := by
  have hnat := δₗ_naturality_left F.toFunctor (proj X i) m
  have h1 := congrArg (fun φ : F.toFunctor.obj (X ⊙ₗ m) ⟶
      single k (1 : groupCohomology.mulCocycles₃ G kˣ) (X.deg i) ⊙ₗ F.toFunctor.obj m =>
    φ.hom.hom (wattsEquiv F.toFunctor (X ⊙ₗ m) (v ⊗ₜ[k] w)) PUnit.unit) hnat
  have h2 : (δₗ F.toFunctor (single k (1 : groupCohomology.mulCocycles₃ G kˣ) (X.deg i)) m).hom.hom
        ((F.toFunctor.map (proj X i ⊵ₗ m)).hom.hom
          (wattsEquiv F.toFunctor (X ⊙ₗ m) (v ⊗ₜ[k] w))) PUnit.unit =
      (proj X i ⊵ₗ F.toFunctor.obj m).hom.hom
        ((δₗ F.toFunctor X m).hom.hom (wattsEquiv F.toFunctor (X ⊙ₗ m) (v ⊗ₜ[k] w)))
        PUnit.unit := h1
  rw [proj_actionHomLeft_apply] at h2
  rw [← h2, wattsEquiv_naturality, LinearMap.rTensor_tmul]
  have h3 : (proj X i ⊵ₗ m).hom.hom v = fun _ => v i :=
    funext fun a => proj_actionHomLeft_apply X i m v a
  have h4 : pointHom (single k (1 : groupCohomology.mulCocycles₃ G kˣ) (X.deg i) ⊙ₗ m)
      (fun _ => v i) = constHom (FGModuleCat.of k k) ≫
        single k (1 : groupCohomology.mulCocycles₃ G kˣ) (X.deg i) ⊴ₗ pointHom m (v i) := by
    refine FGModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    rfl
  rw [h3, wattsEquiv_tmul, h4, F.toFunctor.map_comp]
  have hnat' := δₗ_naturality_right F.toFunctor
    (single k (1 : groupCohomology.mulCocycles₃ G kˣ) (X.deg i)) (pointHom m (v i))
  have h5 := congrArg (fun φ : F.toFunctor.obj
      (single k (1 : groupCohomology.mulCocycles₃ G kˣ) (X.deg i) ⊙ₗ FGModuleCat.of k k) ⟶
      single k (1 : groupCohomology.mulCocycles₃ G kˣ) (X.deg i) ⊙ₗ F.toFunctor.obj m =>
    φ.hom.hom ((F.toFunctor.map (constHom (FGModuleCat.of k k))).hom.hom w) PUnit.unit) hnat'
  exact h5

/-- The endomorphism `s_1` of the unit of the group is the identity. -/
theorem modTwist_one : modTwist F (1 : G) = 𝟙 _ := by
  have h := δₗ_unitality_inv (C := VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) F.toFunctor
    (FGModuleCat.of k k)
  have h1 : modTwist F (1 : G) =
      (F.toFunctor.map (λₗ[VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)]
          (FGModuleCat.of k k)).inv ≫
        δₗ F.toFunctor (𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)))
          (FGModuleCat.of k k)) ≫
        (λₗ[VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)]
          (F.toFunctor.obj (FGModuleCat.of k k))).hom := by
    rw [Category.assoc]
    rfl
  rw [h1, ← h, Iso.inv_hom_id]

/-- The endomorphisms `s_g` compose in the opposite order: `s_{gh}` is `s_g` followed by
`s_h`. -/
theorem modTwist_mul (g h : G) : modTwist F (g * h) = modTwist F g ≫ modTwist F h := by
  refine FGModuleCat.hom_ext (LinearMap.ext fun w => ?_)
  have hassoc := δₗ_associativity F.toFunctor
    (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g)
    (single k (1 : groupCohomology.mulCocycles₃ G kˣ) h) (FGModuleCat.of k k)
  let v : PUnit.{1} × PUnit.{1} → k := fun _ => 1
  have h1 := congrArg (fun φ : F.toFunctor.obj
      ((single k (1 : groupCohomology.mulCocycles₃ G kˣ) g ⊗
        single k (1 : groupCohomology.mulCocycles₃ G kˣ) h) ⊙ₗ FGModuleCat.of k k) ⟶
      single k (1 : groupCohomology.mulCocycles₃ G kˣ) g ⊙ₗ
        single k (1 : groupCohomology.mulCocycles₃ G kˣ) h ⊙ₗ
          F.toFunctor.obj (FGModuleCat.of k k) =>
    φ.hom.hom (wattsEquiv F.toFunctor
      ((single k (1 : groupCohomology.mulCocycles₃ G kˣ) g ⊗
        single k (1 : groupCohomology.mulCocycles₃ G kˣ) h) ⊙ₗ FGModuleCat.of k k)
      (v ⊗ₜ[k] w)) PUnit.unit PUnit.unit) hassoc
  have h2 : (δₗ F.toFunctor (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g ⊗
        single k (1 : groupCohomology.mulCocycles₃ G kˣ) h) (FGModuleCat.of k k)).hom.hom
        (wattsEquiv F.toFunctor
          ((single k (1 : groupCohomology.mulCocycles₃ G kˣ) g ⊗
            single k (1 : groupCohomology.mulCocycles₃ G kˣ) h) ⊙ₗ FGModuleCat.of k k)
          (v ⊗ₜ[k] w)) (PUnit.unit, PUnit.unit) =
      (δₗ F.toFunctor (single k (1 : groupCohomology.mulCocycles₃ G kˣ) h)
        (FGModuleCat.of k k)).hom.hom
        ((δₗ F.toFunctor (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g)
          (single k (1 : groupCohomology.mulCocycles₃ G kˣ) h ⊙ₗ FGModuleCat.of k k)).hom.hom
          ((F.toFunctor.map (αₗ (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g)
            (single k (1 : groupCohomology.mulCocycles₃ G kˣ) h)
            (FGModuleCat.of k k)).hom).hom.hom
            (wattsEquiv F.toFunctor
              ((single k (1 : groupCohomology.mulCocycles₃ G kˣ) g ⊗
                single k (1 : groupCohomology.mulCocycles₃ G kˣ) h) ⊙ₗ FGModuleCat.of k k)
              (v ⊗ₜ[k] w))) PUnit.unit) PUnit.unit := h1
  rw [δₗ_wattsEquiv_tmul, wattsEquiv_naturality, LinearMap.rTensor_tmul, δₗ_wattsEquiv_tmul,
    δₗ_wattsEquiv_tmul] at h2
  have h3 := (wattsEquiv F.toFunctor (FGModuleCat.of k k)).injective h2
  have h4 := congrArg (TensorProduct.lid k (F.toFunctor.obj (FGModuleCat.of k k))) h3
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at h4
  have h5 : (1 : k) • (modTwist F (g * h)).hom.hom w =
      (1 : k) • (modTwist F h).hom.hom ((modTwist F g).hom.hom w) := h4
  rw [one_smul, one_smul] at h5
  exact h5

/-- The representation of `G` on `F(k)` given by a module endofunctor `F` of vector spaces
over graded vector spaces: `g` acts by `s_{g⁻¹}`. -/
noncomputable def modRep : Action (FGModuleCat.{u} k) G where
  V := F.toFunctor.obj (FGModuleCat.of k k)
  ρ :=
    { toFun := fun g => modTwist F g⁻¹
      map_one' := by
        rw [inv_one, modTwist_one]
        rfl
      map_mul' := fun g h => by
        rw [mul_inv_rev, modTwist_mul]
        rfl }

/-- In the representation on `F(k)` the element `g` acts by `s_{g⁻¹}`. -/
theorem repLin_modRep (g : G) (w : F.toFunctor.obj (FGModuleCat.of k k)) :
    repLin (modRep F) g w = (modTwist F g⁻¹).hom.hom w := rfl

/-- Every module endofunctor `F` of vector spaces over graded vector spaces is isomorphic to
`- ⊗ F(k)` for the representation of `G` on `F(k)` read off from its module structure. -/
noncomputable def repModuleEndIso : repModuleEnd (modRep F) ≅ F :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun m => (wattsEquiv F.toFunctor m).toFGModuleCatIso) (by
      intro m m' f
      refine FGModuleCat.hom_ext (LinearMap.ext fun t => ?_)
      exact (wattsEquiv_naturality F.toFunctor f t).symm))
    (fun X m => by
      refine FGModuleCat.hom_ext (TensorProduct.ext' fun v w => ?_)
      funext i
      have h := δₗ_wattsEquiv_tmul F X m v w i
      change wattsEquiv F.toFunctor m (v i ⊗ₜ[k] repLin (modRep F) (X.deg i)⁻¹ w) =
        (δₗ F.toFunctor X m).hom.hom (wattsEquiv F.toFunctor (X ⊙ₗ m) (v ⊗ₜ[k] w)) i
      have h' : repLin (modRep F) (X.deg i)⁻¹ w = (modTwist F (X.deg i)).hom.hom w := by
        change (modTwist F ((X.deg i)⁻¹)⁻¹).hom.hom w = _
        rw [inv_inv]
      rw [h]
      exact congrArg (fun z => wattsEquiv F.toFunctor m (v i ⊗ₜ[k] z)) h')

/-- The functor `V ↦ - ⊗ V` is essentially surjective. -/
instance repFunctor_essSurj : (repFunctor k G).EssSurj where
  mem_essImage F := ⟨modRep F.unmop, ⟨(repModuleEndIso F.unmop).mop⟩⟩

/-- The functor `V ↦ - ⊗ V` from representations of `G` to the monoidal opposite of the dual
category of vector spaces over graded vector spaces is an equivalence. -/
instance repFunctor_isEquivalence : (repFunctor k G).IsEquivalence where

end EssSurj

variable (k G) in
/-- **The dual of vector spaces over graded vector spaces.** The category of
finite-dimensional representations of a group `G` is tensor equivalent to the monoidal
opposite of the dual category of the module category of finite-dimensional vector spaces over
`G`-graded vector spaces, by `V ↦ - ⊗ V`. -/
theorem isTensorEquivalent_rep_mop_moduleEnd :
    IsTensorEquivalent k (Action (FGModuleCat.{u} k) G)
      (ModuleEnd k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FGModuleCat.{u} k))ᴹᵒᵖ :=
  ⟨repFunctor k G, inferInstance, IsTensorFunctor.of_isEquivalence (repFunctor k G),
    inferInstance⟩

end Dual

end VecG

end TensorCat
