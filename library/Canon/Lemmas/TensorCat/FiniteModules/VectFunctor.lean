/-
Linear functors between categories of modules over finite-dimensional algebras are
bimodule functors for the actions of vector spaces.
-/
import Canon.Lemmas.TensorCat.FiniteModules.TensorBalanced
import Canon.Lemmas.TensorCat.FiniteModules.VectAction
import Canon.TensorCat.BimoduleFunctor
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Linear functors are bimodule functors over vector spaces

Let `A` and `B` be finite-dimensional algebras over a field `k`, and let the monoidal
category `FGModuleCat k` of finite-dimensional vector spaces act on `FGModuleCat A` and on
`FGModuleCat B` by `(M, V) ↦ M ⊗[k] V` (`vectLeftAction`, `vectRightAction`). A `k`-linear
functor `F : FGModuleCat A ⥤ FGModuleCat B` carries canonical isomorphisms
`F M ⊗ V ≅ F (M ⊗ V)`: the morphism `laxLineator` sends `x ⊗ v` to the image of `x` under
`F` applied to `m ↦ m ⊗ v`, and its inverse is written in a basis of `V`.

* `leftLinearOfLineator`, `rightLinearOfLineator`, `middle_of_lax`: module structures on a
  functor from coherent families of isomorphisms, for arbitrary actions.
* `lineatorIso`: the canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)`, with its naturality and
  its compatibility with the associativity, exchange and unit isomorphisms.
* `vectBimoduleFunctor`: a right exact linear functor `FGModuleCat A ⥤ FGModuleCat B` as a
  bimodule functor.
* `actBimoduleFunctor`: the functor `V ↦ N ⊗ V`, as a bimodule functor from the regular
  bimodule category of vector spaces.
* `vectToRegular`: a right exact linear functor `FGModuleCat A ⥤ FGModuleCat k` as a
  bimodule functor to the regular bimodule category of vector spaces.

In the last two the category `FGModuleCat k` carries its regular actions, by the tensor
product of vector spaces; they are compared with the module `X ⊗[k] V` over the algebra `k`
by `tensorIsoAct` and `tensorSwapIsoAct`.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace TensorCat.FiniteModules

section OfLineator

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M N : Type*} [Category M] [Category N]

/-- A functor commutes with left actions as soon as it carries isomorphisms
`c ⊙ₗ F m ≅ F (c ⊙ₗ m)` that are natural in both variables and compatible with the
associators and the unitors of the two actions. -/
@[reducible]
def leftLinearOfLineator [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F : M ⥤ N)
    (e : ∀ (c : C) (m : M), c ⊙ₗ F.obj m ≅ F.obj (c ⊙ₗ m))
    (naturality_left : ∀ {c c' : C} (f : c ⟶ c') (m : M),
      f ⊵ₗ F.obj m ≫ (e c' m).hom = (e c m).hom ≫ F.map (f ⊵ₗ m))
    (naturality_right : ∀ (c : C) {m m' : M} (f : m ⟶ m'),
      c ⊴ₗ F.map f ≫ (e c m').hom = (e c m).hom ≫ F.map (c ⊴ₗ f))
    (associativity : ∀ (c c' : C) (m : M),
      (e (c ⊗ c') m).hom ≫ F.map (αₗ c c' m).hom =
        (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (e c' m).hom ≫ (e c (c' ⊙ₗ m)).hom)
    (unitality : ∀ m : M, (λₗ (F.obj m)).hom = (e (𝟙_ C) m).hom ≫ F.map (λₗ m).hom) :
    F.LeftLinear C where
  μₗ c m := (e c m).hom
  δₗ c m := (e c m).inv
  μₗ_naturality_left := naturality_left
  μₗ_naturality_right := naturality_right
  μₗ_associativity := associativity
  μₗ_unitality := unitality
  δₗ_naturality_left := by
    intro c c' f m
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δₗ_naturality_right := by
    intro c m m' f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δₗ_associativity := by
    intro c c' m
    rw [Iso.inv_comp_eq, reassoc_of% associativity c c' m, Iso.hom_inv_id_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  δₗ_unitality_inv := by
    intro m
    apply Iso.inv_ext
    rw [unitality m, Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
      Category.id_comp, Iso.hom_inv_id]
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- A functor commutes with right actions as soon as it carries isomorphisms
`F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` that are natural in both variables and compatible with the
associators and the unitors of the two actions. -/
@[reducible]
def rightLinearOfLineator [MonoidalRightAction C M] [MonoidalRightAction C N] (F : M ⥤ N)
    (e : ∀ (m : M) (c : C), F.obj m ⊙ᵣ c ≅ F.obj (m ⊙ᵣ c))
    (naturality_right : ∀ (m : M) {c c' : C} (f : c ⟶ c'),
      F.obj m ⊴ᵣ f ≫ (e m c').hom = (e m c).hom ≫ F.map (m ⊴ᵣ f))
    (naturality_left : ∀ {m m' : M} (f : m ⟶ m') (c : C),
      F.map f ⊵ᵣ c ≫ (e m' c).hom = (e m c).hom ≫ F.map (f ⊵ᵣ c))
    (associativity : ∀ (m : M) (c c' : C),
      (e m (c ⊗ c')).hom ≫ F.map (αᵣ m c c').hom =
        (αᵣ (F.obj m) c c').hom ≫ (e m c).hom ⊵ᵣ c' ≫ (e (m ⊙ᵣ c) c').hom)
    (unitality : ∀ m : M, (ρᵣ (F.obj m)).hom = (e m (𝟙_ C)).hom ≫ F.map (ρᵣ m).hom) :
    F.RightLinear C where
  μᵣ m c := (e m c).hom
  δᵣ m c := (e m c).inv
  μᵣ_naturality_right := naturality_right
  μᵣ_naturality_left := naturality_left
  μᵣ_associativity := associativity
  μᵣ_unitality := unitality
  δᵣ_naturality_right := by
    intro m c c' f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_right]
  δᵣ_naturality_left := by
    intro m m' f c
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, naturality_left]
  δᵣ_associativity := by
    intro m c c'
    rw [Iso.inv_comp_eq, reassoc_of% associativity m c c', Iso.hom_inv_id_assoc,
      ← MonoidalRightAction.comp_actionHomLeft, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  δᵣ_unitality_inv := by
    intro m
    apply Iso.inv_ext
    rw [unitality m, Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
      Category.id_comp, Iso.hom_inv_id]
  μᵣ_comp_δᵣ := by intros; simp
  δᵣ_comp_μᵣ := by intros; simp

end OfLineator

section Middle

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable {C D : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M N : Type u} [Category.{v} M] [Category.{v} N]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]

/-- The compatibility of the two lineators of a functor with the middle associators of two
bimodule categories can be checked on the lax lineators `c ⊙ₗ F m ⟶ F (c ⊙ₗ m)` and
`F m ⊙ᵣ d ⟶ F (m ⊙ᵣ d)`. -/
theorem middle_of_lax (F : M ⥤ N) [F.LeftLinear C] [F.RightLinear D]
    (h : ∀ (c : C) (m : M) (d : D),
      (c ⊴ₗ μᵣ F m d) ≫ μₗ F c (m ⊙ᵣ d) ≫ F.map (BimoduleCategory.middleAssocIso c m d).inv =
        (BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫ (μₗ F c m ⊵ᵣ d) ≫
          μᵣ F (c ⊙ₗ m) d)
    (c : C) (m : M) (d : D) :
    F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F m d) =
      δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫
        (BimoduleCategory.middleAssocIso c (F.obj m) d).hom := by
  have h1 : ((c ⊴ₗ μᵣ F m d) ≫ μₗ F c (m ⊙ᵣ d) ≫
        F.map (BimoduleCategory.middleAssocIso c m d).inv) ≫
      (F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫
        (c ⊴ₗ δᵣ F m d)) = 𝟙 _ := by
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
      Functor.LeftLinear.μₗ_comp_δₗ_assoc, ← MonoidalLeftAction.actionHomRight_comp,
      Functor.RightLinear.μᵣ_comp_δᵣ, MonoidalLeftAction.actionHomRight_id]
  have h2 : (δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫
        (BimoduleCategory.middleAssocIso c (F.obj m) d).hom) ≫
      ((BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫ (μₗ F c m ⊵ᵣ d) ≫
        μᵣ F (c ⊙ₗ m) d) = 𝟙 _ := by
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.id_actionHomLeft, Category.id_comp,
      Functor.RightLinear.δᵣ_comp_μᵣ]
  calc F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫
        (c ⊴ₗ δᵣ F m d)
      = ((δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫
            (BimoduleCategory.middleAssocIso c (F.obj m) d).hom) ≫
          ((BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫ (μₗ F c m ⊵ᵣ d) ≫
            μᵣ F (c ⊙ₗ m) d)) ≫
          (F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫
            (c ⊴ₗ δᵣ F m d)) := by rw [h2, Category.id_comp]
    _ = (δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫
            (BimoduleCategory.middleAssocIso c (F.obj m) d).hom) ≫
          (((c ⊴ₗ μᵣ F m d) ≫ μₗ F c (m ⊙ᵣ d) ≫
            F.map (BimoduleCategory.middleAssocIso c m d).inv) ≫
          (F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫
            (c ⊴ₗ δᵣ F m d))) := by rw [h c m d, Category.assoc]
    _ = δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫
          (BimoduleCategory.middleAssocIso c (F.obj m) d).hom := by
      rw [h1, Category.comp_id]

end Middle

section Incl

open ModuleCat

variable (k : Type w) [Field k] {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]

/-- The morphism `M ⟶ M ⊗ V`, `x ↦ x ⊗ v`, attached to a vector `v` of `V`. -/
noncomputable def inclHom (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (v : V) :
    M ⟶ actObj k M V :=
  haveI := finite_tensor k M V
  FGModuleCat.ofHom ((TensorProduct.AlgebraTensorModule.mk k A M V).flip v)

/-- The morphism attached to a vector `v` sends `x` to `x ⊗ v`. -/
theorem inclHom_apply (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (v : V) (x : M) :
    (inclHom k M V v).hom.hom x = actObj.tmul k x v :=
  rfl

/-- The morphism `x ↦ x ⊗ v` is additive in `v`. -/
theorem inclHom_add (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (v v' : V) :
    inclHom k M V (v + v') = inclHom k M V v + inclHom k M V v' := by
  ext x
  exact TensorProduct.tmul_add x v v'

/-- The morphism `x ↦ x ⊗ v` is homogeneous in `v`. -/
theorem inclHom_smul (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (c : k) (v : V) :
    inclHom k M V (c • v) = c • inclHom k M V v := by
  ext x
  exact TensorProduct.tmul_smul c x v

/-- Two morphisms out of `M ⊗ V` agree when they agree after the morphisms `x ↦ x ⊗ v`. -/
theorem actObj_hom_ext_incl {M : FGModuleCat.{w} A} {V : FGModuleCat.{w} k}
    {X : FGModuleCat.{w} A} {φ ψ : actObj k M V ⟶ X}
    (h : ∀ v : V, inclHom k M V v ≫ φ = inclHom k M V v ≫ ψ) : φ = ψ :=
  actObj_hom_ext k fun x v => congrArg (fun t => t.hom.hom x) (h v)

/-- The morphism `M ⊗ V ⟶ M`, `x ⊗ v ↦ φ v • x`, attached to a linear form `φ` on `V`. -/
noncomputable def evalHom (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (φ : V →ₗ[k] k) :
    actObj k M V ⟶ M :=
  actHom k (𝟙 M) (FGModuleCat.ofHom φ : V ⟶ 𝟙_ (FGModuleCat.{w} k)) ≫ (actUnitIso k M).hom

/-- The morphism attached to a linear form `φ` sends `x ⊗ v` to `φ v • x`. -/
theorem evalHom_tmul (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (φ : V →ₗ[k] k) (x : M)
    (v : V) : (evalHom k M V φ).hom.hom (actObj.tmul k x v) = φ v • x :=
  rfl

/-- Tensoring with `v` and then evaluating a linear form `φ` is multiplication by `φ v`. -/
theorem inclHom_evalHom (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (v : V)
    (φ : V →ₗ[k] k) : inclHom k M V v ≫ evalHom k M V φ = φ v • 𝟙 M := by
  ext x
  rfl

/-- A vector is the sum of its coordinates in a basis: the same for the morphisms
`x ↦ x ⊗ v`. -/
theorem sum_coord_smul_inclHom (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k V) (v : V) :
    ∑ i, b.coord i v • inclHom k M V (b i) = inclHom k M V v := by
  have h : ∀ s : Finset ι, ∑ i ∈ s, b.coord i v • inclHom k M V (b i) =
      inclHom k M V (∑ i ∈ s, b.coord i v • b i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      ext x
      exact (TensorProduct.tmul_zero V x).symm
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, inclHom_add, inclHom_smul, ih]
  rw [h, show ∑ i, b.coord i v • b i = v from b.sum_repr v]

/-- In a basis of `V`, the identity of `M ⊗ V` is the sum over the basis of the coordinate
evaluations followed by the morphisms `x ↦ x ⊗ bᵢ`. -/
theorem sum_evalHom_inclHom (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k V) :
    ∑ i, evalHom k M V (b.coord i) ≫ inclHom k M V (b i) = 𝟙 (actObj k M V) := by
  refine actObj_hom_ext_incl k fun v => ?_
  rw [Preadditive.comp_sum, Category.comp_id]
  have h : ∀ i, inclHom k M V v ≫ evalHom k M V (b.coord i) ≫ inclHom k M V (b i) =
      b.coord i v • inclHom k M V (b i) := by
    intro i
    rw [← Category.assoc, inclHom_evalHom, Linear.smul_comp, Category.id_comp]
  rw [Finset.sum_congr rfl fun i _ => h i, sum_coord_smul_inclHom]

/-- The morphisms `x ↦ x ⊗ v` are natural in the module. -/
theorem inclHom_naturality_left {M M' : FGModuleCat.{w} A} (g : M ⟶ M')
    (V : FGModuleCat.{w} k) (v : V) :
    inclHom k M V v ≫ actHom k g (𝟙 V) = g ≫ inclHom k M' V v := by
  ext x
  rfl

/-- The morphisms `x ↦ x ⊗ v` are natural in the vector space. -/
theorem inclHom_naturality_right (M : FGModuleCat.{w} A) {V V' : FGModuleCat.{w} k}
    (f : V ⟶ V') (v : V) :
    inclHom k M V v ≫ actHom k (𝟙 M) f = inclHom k M V' (f.hom.hom v) := by
  ext x
  rfl

/-- Tensoring with `v` and then with `w` is tensoring with `v ⊗ w`, up to the associativity
isomorphism. -/
theorem inclHom_assoc (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) (v : V) (w : W) :
    inclHom k M (V ⊗ W) (v ⊗ₜ[k] w) ≫ (actAssocIso k M V W).hom =
      inclHom k M V v ≫ inclHom k (actObj k M V) W w := by
  ext x
  rfl

/-- Tensoring with `v` and then with `w`, or with `w` and then with `v`, agree up to the
exchange isomorphism. -/
theorem inclHom_swap (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) (v : V) (w : W) :
    inclHom k M V v ≫ inclHom k (actObj k M V) W w ≫ (actSwapIso k M V W).hom =
      inclHom k M W w ≫ inclHom k (actObj k M W) V v := by
  ext x
  rfl

/-- Tensoring with a scalar `c` and then identifying `M ⊗ k` with `M` is multiplication
by `c`. -/
theorem inclHom_unit (M : FGModuleCat.{w} A) (c : k) :
    inclHom k M (𝟙_ (FGModuleCat.{w} k)) c ≫ (actUnitIso k M).hom = c • 𝟙 M := by
  ext x
  rfl

/-- Tensor products of morphisms compose componentwise. -/
theorem actHom_comp_actHom {M M' M'' : FGModuleCat.{w} A} {V V' V'' : FGModuleCat.{w} k}
    (f : M ⟶ M') (f' : M' ⟶ M'') (g : V ⟶ V') (g' : V' ⟶ V'') :
    actHom k f g ≫ actHom k f' g' = actHom k (f ≫ f') (g ≫ g') :=
  actObj_hom_ext k fun _ _ => rfl

/-- The tensor product of two identities is the identity. -/
theorem actHom_id_id (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) :
    actHom k (𝟙 M) (𝟙 V) = 𝟙 (actObj k M V) :=
  actObj_hom_ext k fun _ _ => rfl

end Incl

section Lineator

open ModuleCat

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
variable [Ring B] [Algebra k B] [Module.Finite k B]
variable (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B) [F.Additive] [F.Linear k]

/-- The canonical morphism `F M ⊗ V ⟶ F (M ⊗ V)` of a `k`-linear functor `F` between
categories of modules: it sends `x ⊗ v` to the image of `x` under `F` applied to the
morphism `m ↦ m ⊗ v`. -/
noncomputable def laxLineator (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) :
    actObj k (F.obj M) V ⟶ F.obj (actObj k M V) :=
  haveI := finite_tensor k (F.obj M) V
  FGModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift
    { toFun := fun x =>
        { toFun := fun v => (F.map (inclHom k M V v)).hom.hom x
          map_add' := fun v v' => by
            rw [inclHom_add, F.map_add]
            rfl
          map_smul' := fun c v => by
            rw [inclHom_smul, F.map_smul]
            rfl }
      map_add' := fun x y => LinearMap.ext fun v => map_add (F.map (inclHom k M V v)).hom.hom x y
      map_smul' := fun b x =>
        LinearMap.ext fun v => map_smul (F.map (inclHom k M V v)).hom.hom b x })

/-- The canonical morphism `F M ⊗ V ⟶ F (M ⊗ V)` on a pure tensor. -/
theorem laxLineator_tmul (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (x : F.obj M)
    (v : V) :
    (laxLineator k F M V).hom.hom (actObj.tmul k x v) = (F.map (inclHom k M V v)).hom.hom x :=
  rfl

/-- The canonical morphism `F M ⊗ V ⟶ F (M ⊗ V)` restricts along `x ↦ x ⊗ v` to the image
under `F` of `m ↦ m ⊗ v`. -/
theorem inclHom_laxLineator (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) (v : V) :
    inclHom k (F.obj M) V v ≫ laxLineator k F M V = F.map (inclHom k M V v) := by
  ext x
  rfl

/-- The morphism `F (M ⊗ V) ⟶ F M ⊗ V` inverse to the canonical one, written in the
standard basis of `V`. -/
noncomputable def oplaxLineator (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) :
    F.obj (actObj k M V) ⟶ actObj k (F.obj M) V :=
  ∑ i, F.map (evalHom k M V ((Module.finBasis k V).coord i)) ≫
    inclHom k (F.obj M) V (Module.finBasis k V i)

/-- The canonical morphism `F M ⊗ V ⟶ F (M ⊗ V)` has the basis expression as a right
inverse. -/
theorem laxLineator_oplaxLineator (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) :
    laxLineator k F M V ≫ oplaxLineator k F M V = 𝟙 (actObj k (F.obj M) V) := by
  refine actObj_hom_ext_incl k fun v => ?_
  rw [← Category.assoc, inclHom_laxLineator, oplaxLineator, Preadditive.comp_sum,
    Category.comp_id]
  have h : ∀ i, F.map (inclHom k M V v) ≫
      F.map (evalHom k M V ((Module.finBasis k V).coord i)) ≫
        inclHom k (F.obj M) V (Module.finBasis k V i) =
      (Module.finBasis k V).coord i v • inclHom k (F.obj M) V (Module.finBasis k V i) := by
    intro i
    rw [← Category.assoc, ← F.map_comp, inclHom_evalHom, F.map_smul, F.map_id,
      Linear.smul_comp, Category.id_comp]
  rw [Finset.sum_congr rfl fun i _ => h i, sum_coord_smul_inclHom]

/-- The canonical morphism `F M ⊗ V ⟶ F (M ⊗ V)` has the basis expression as a left
inverse. -/
theorem oplaxLineator_laxLineator (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) :
    oplaxLineator k F M V ≫ laxLineator k F M V = 𝟙 (F.obj (actObj k M V)) := by
  rw [oplaxLineator, Preadditive.sum_comp]
  simp only [Category.assoc, inclHom_laxLineator, ← F.map_comp]
  rw [← F.map_sum, sum_evalHom_inclHom, F.map_id]

/-- The canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)` of a `k`-linear functor between
categories of modules. -/
noncomputable def lineatorIso (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) :
    actObj k (F.obj M) V ≅ F.obj (actObj k M V) where
  hom := laxLineator k F M V
  inv := oplaxLineator k F M V
  hom_inv_id := laxLineator_oplaxLineator k F M V
  inv_hom_id := oplaxLineator_laxLineator k F M V

/-- The canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)` is natural in the module. -/
theorem laxLineator_naturality_left {M M' : FGModuleCat.{w} A} (g : M ⟶ M')
    (V : FGModuleCat.{w} k) :
    actHom k (F.map g) (𝟙 V) ≫ laxLineator k F M' V =
      laxLineator k F M V ≫ F.map (actHom k g (𝟙 V)) := by
  refine actObj_hom_ext_incl k fun v => ?_
  rw [← Category.assoc, inclHom_naturality_left, Category.assoc, inclHom_laxLineator,
    ← Category.assoc, inclHom_laxLineator, ← F.map_comp, ← F.map_comp,
    inclHom_naturality_left]

/-- The canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)` is natural in the vector space. -/
theorem laxLineator_naturality_right (M : FGModuleCat.{w} A) {V V' : FGModuleCat.{w} k}
    (f : V ⟶ V') :
    actHom k (𝟙 (F.obj M)) f ≫ laxLineator k F M V' =
      laxLineator k F M V ≫ F.map (actHom k (𝟙 M) f) := by
  refine actObj_hom_ext_incl k fun v => ?_
  rw [← Category.assoc, inclHom_naturality_right, inclHom_laxLineator, ← Category.assoc,
    inclHom_laxLineator, ← F.map_comp, inclHom_naturality_right]

/-- The canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)` is compatible with the associativity
isomorphisms `M ⊗ (V ⊗ W) ≅ (M ⊗ V) ⊗ W`. -/
theorem laxLineator_assoc (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) :
    laxLineator k F M (V ⊗ W) ≫ F.map (actAssocIso k M V W).hom =
      (actAssocIso k (F.obj M) V W).hom ≫ actHom k (laxLineator k F M V) (𝟙 W) ≫
        laxLineator k F (actObj k M V) W := by
  refine actObj_hom_ext_tensor k fun x v w => ?_
  change (F.map (inclHom k M (V ⊗ W) (v ⊗ₜ[k] w)) ≫ F.map (actAssocIso k M V W).hom).hom.hom x =
    (F.map (inclHom k M V v) ≫ F.map (inclHom k (actObj k M V) W w)).hom.hom x
  rw [← F.map_comp, ← F.map_comp, inclHom_assoc]

/-- The canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)` is compatible with the exchange
isomorphisms `(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V`. -/
theorem laxLineator_swap (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) :
    actHom k (laxLineator k F M V) (𝟙 W) ≫ laxLineator k F (actObj k M V) W ≫
        F.map (actSwapIso k M V W).hom =
      (actSwapIso k (F.obj M) V W).hom ≫ actHom k (laxLineator k F M W) (𝟙 V) ≫
        laxLineator k F (actObj k M W) V := by
  refine actObj_hom_ext₂ k fun x v w => ?_
  change (F.map (inclHom k M V v) ≫ F.map (inclHom k (actObj k M V) W w) ≫
      F.map (actSwapIso k M V W).hom).hom.hom x =
    (F.map (inclHom k M W w) ≫ F.map (inclHom k (actObj k M W) V v)).hom.hom x
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp, inclHom_swap]

/-- The compatibility of the canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)` with the exchange
isomorphisms, read through their inverses. -/
theorem laxLineator_swap_inv (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) :
    actHom k (laxLineator k F M W) (𝟙 V) ≫ laxLineator k F (actObj k M W) V ≫
        F.map (actSwapIso k M V W).inv =
      (actSwapIso k (F.obj M) V W).inv ≫ actHom k (laxLineator k F M V) (𝟙 W) ≫
        laxLineator k F (actObj k M V) W := by
  rw [Iso.eq_inv_comp, ← reassoc_of% (laxLineator_swap k F M V W), ← F.map_comp,
    Iso.hom_inv_id, F.map_id, Category.comp_id]

/-- The canonical isomorphism `F M ⊗ V ≅ F (M ⊗ V)` is compatible with the unit
isomorphisms `M ⊗ k ≅ M`. -/
theorem laxLineator_unit (M : FGModuleCat.{w} A) :
    (actUnitIso k (F.obj M)).hom =
      laxLineator k F M (𝟙_ (FGModuleCat.{w} k)) ≫ F.map (actUnitIso k M).hom := by
  refine actObj_hom_ext_incl k fun c => ?_
  rw [inclHom_unit, ← Category.assoc, inclHom_laxLineator, ← F.map_comp, inclHom_unit,
    F.map_smul, F.map_id]

end Lineator

section Bimodule

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
variable [Ring B] [Algebra k B] [Module.Finite k B]
variable (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B) [F.Additive] [F.Linear k]

attribute [local instance] vectRightAction vectLeftAction vectBimoduleCategory

/-- A `k`-linear functor between categories of modules commutes with the right actions of
finite-dimensional vector spaces, through the canonical isomorphisms
`F M ⊗ V ≅ F (M ⊗ V)`. -/
@[reducible]
noncomputable def vectRightLinear : F.RightLinear (FGModuleCat.{w} k) :=
  rightLinearOfLineator F (fun M V => lineatorIso k F M V)
    (fun M _ _ f => laxLineator_naturality_right k F M f)
    (fun f V => laxLineator_naturality_left k F f V)
    (fun M V W => laxLineator_assoc k F M V W)
    (fun M => laxLineator_unit k F M)

/-- A `k`-linear functor between categories of modules commutes with the left actions of
finite-dimensional vector spaces, through the canonical isomorphisms
`F M ⊗ V ≅ F (M ⊗ V)`. -/
@[reducible]
noncomputable def vectLeftLinear : F.LeftLinear (FGModuleCat.{w} k) :=
  leftLinearOfLineator F (fun V M => lineatorIso k F M V)
    (fun f M => laxLineator_naturality_right k F M f)
    (fun V _ _ f => laxLineator_naturality_left k F f V)
    (fun V W M => by
      change laxLineator k F M (V ⊗ W) ≫
          F.map ((actAssocIso k M V W).hom ≫ (actSwapIso k M V W).hom) =
        ((actAssocIso k (F.obj M) V W).hom ≫ (actSwapIso k (F.obj M) V W).hom) ≫
          actHom k (laxLineator k F M W) (𝟙 V) ≫ laxLineator k F (actObj k M W) V
      rw [F.map_comp, reassoc_of% laxLineator_assoc k F M V W, laxLineator_swap,
        Category.assoc])
    (fun M => laxLineator_unit k F M)

end Bimodule

section BimoduleFunctor

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Algebra k A] [Module.Finite k A]
variable [Ring B] [Algebra k B] [Module.Finite k B]

attribute [local instance] vectRightAction vectLeftAction vectBimoduleCategory

/-- Every right exact `k`-linear functor between the categories of finitely generated
modules over two finite-dimensional algebras is a bimodule functor for the actions of
finite-dimensional vector spaces, with the canonical isomorphisms `F (M ⊗ V) ≅ F M ⊗ V` as
lineators on both sides. -/
noncomputable def vectBimoduleFunctor (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B)
    (hF : IsRightExactLinear k F) :
    BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A)
      (FGModuleCat.{w} B) :=
  haveI : F.Additive := hF.1
  haveI : F.Linear k := hF.2.1
  { toFunctor := F
    leftLinear := vectLeftLinear k F
    rightLinear := vectRightLinear k F
    isRightExactLinear := hF
    middle := by
      let _ := vectLeftLinear k F
      let _ := vectRightLinear k F
      refine middle_of_lax F fun V M W => ?_
      exact laxLineator_swap_inv k F M V W }

/-- The underlying functor of the canonical bimodule functor is the given functor. -/
theorem vectBimoduleFunctor_toFunctor (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B)
    (hF : IsRightExactLinear k F) : (vectBimoduleFunctor k F hF).toFunctor = F :=
  rfl

end BimoduleFunctor

section ActFunctor

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]

/-- Two morphisms out of `((M ⊗ V) ⊗ W) ⊗ U` agree when they agree on pure tensors. -/
theorem actObj_hom_ext₃ {M : FGModuleCat.{w} A} {V W U : FGModuleCat.{w} k}
    {X : FGModuleCat.{w} A} {φ ψ : actObj k (actObj k (actObj k M V) W) U ⟶ X}
    (h : ∀ (x : M) (v : V) (w : W) (u : U),
      φ.hom.hom (actObj.tmul k (actObj.tmul k (actObj.tmul k x v) w) u) =
        ψ.hom.hom (actObj.tmul k (actObj.tmul k (actObj.tmul k x v) w) u)) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul k (closure_image2_tmul k (closure_image2_tmul k
      (S := (Set.univ : Set M)) (T := (Set.univ : Set V)) AddSubmonoid.closure_univ
      AddSubmonoid.closure_univ) (T := (Set.univ : Set W)) AddSubmonoid.closure_univ)
      (T := (Set.univ : Set U)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨_, ⟨x, -, v, -, rfl⟩, w, -, rfl⟩, u, -, rfl⟩
  exact h x v w u

/-- The functor `V ↦ N ⊗ V` from finite-dimensional vector spaces to finitely generated
modules, for a fixed module `N`. -/
noncomputable def actFunctor (N : FGModuleCat.{w} A) :
    FGModuleCat.{w} k ⥤ FGModuleCat.{w} A where
  obj V := actObj k N V
  map f := actHom k (𝟙 N) f
  map_id V := actHom_id_id k N V
  map_comp _ _ := actObj_hom_ext k fun _ _ => rfl

attribute [local instance 10] vectRightAction vectLeftAction vectBimoduleCategory

/-- The functor `V ↦ N ⊗ V` is additive, linear and right exact. -/
theorem isRightExactLinear_actFunctor (N : FGModuleCat.{w} A) :
    IsRightExactLinear k (actFunctor k N) :=
  isRightExactLinear_actionLeft k A N

/-- The functor `V ↦ N ⊗ V` as a bimodule functor from the regular bimodule category of
finite-dimensional vector spaces to the bimodule category of finitely generated modules:
both lineators come from the associativity isomorphism `N ⊗ (V ⊗ W) ≅ (N ⊗ V) ⊗ W`. -/
noncomputable def actBimoduleFunctor (N : FGModuleCat.{w} A) :
    BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} k)
      (FGModuleCat.{w} A) :=
  letI hl : (actFunctor k N).LeftLinear (FGModuleCat.{w} k) :=
    leftLinearOfLineator (actFunctor k N)
      (fun W V => actSwapIso k N V W ≪≫ (actAssocIso k N W V).symm)
      (fun _ _ => actObj_hom_ext₂ k fun _ _ _ => rfl)
      (fun _ _ _ _ => actObj_hom_ext₂ k fun _ _ _ => rfl)
      (fun _ _ _ => actObj_hom_ext_tensor₂ k fun _ _ _ _ => rfl)
      (fun _ => actObj_hom_ext₂ k fun x v c => (TensorProduct.tmul_smul c x v).symm)
  letI hr : (actFunctor k N).RightLinear (FGModuleCat.{w} k) :=
    rightLinearOfLineator (actFunctor k N) (fun V W => (actAssocIso k N V W).symm)
      (fun _ _ _ _ => actObj_hom_ext₂ k fun _ _ _ => rfl)
      (fun _ _ => actObj_hom_ext₂ k fun _ _ _ => rfl)
      (fun _ _ _ => actObj_hom_ext_tensor₂ k fun _ _ _ _ => rfl)
      (fun _ => actObj_hom_ext₂ k fun x v c => (TensorProduct.tmul_smul c x v).symm)
  { toFunctor := actFunctor k N
    leftLinear := hl
    rightLinear := hr
    isRightExactLinear := isRightExactLinear_actFunctor k N
    middle := middle_of_lax (actFunctor k N) fun _ _ _ =>
      actObj_hom_ext₃ k fun _ _ _ _ => rfl }

end ActFunctor

section Regular

open ModuleCat

variable (k : Type w) [Field k]

/-- The tensor product `X ⊗ V` of two finite-dimensional vector spaces in the monoidal
category of vector spaces is the module `X ⊗ V` over the algebra `k`. -/
noncomputable def tensorIsoAct (X V : FGModuleCat.{w} k) : X ⊗ V ≅ actObj k X V :=
  haveI : Module.Finite k (X ⊗[k] V) := finite_tensor k X V
  let i := LinearEquiv.toFGModuleCatIso (LinearEquiv.refl k (X ⊗[k] V))
  i

/-- The tensor product `V ⊗ X` of two finite-dimensional vector spaces in the monoidal
category of vector spaces is the module `X ⊗ V` over the algebra `k`, by exchanging the
factors. -/
noncomputable def tensorSwapIsoAct (X V : FGModuleCat.{w} k) : V ⊗ X ≅ actObj k X V :=
  haveI : Module.Finite k (V ⊗[k] X) := finite_tensor k V X
  haveI : Module.Finite k (X ⊗[k] V) := finite_tensor k X V
  let i := LinearEquiv.toFGModuleCatIso (TensorProduct.comm k V X)
  i

/-- Two morphisms out of a tensor product of vector spaces agree when they agree on pure
tensors. -/
theorem tensor_hom_ext {X V Y : FGModuleCat.{w} k} {φ ψ : X ⊗ V ⟶ Y}
    (h : ∀ (x : X) (v : V), φ.hom.hom (x ⊗ₜ[k] v) = ψ.hom.hom (x ⊗ₜ[k] v)) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul k (S := (Set.univ : Set X))
    (T := (Set.univ : Set V)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ) ?_
  rintro _ ⟨x, -, v, -, rfl⟩
  exact h x v

/-- The identification of `X ⊗ V` with the module `X ⊗ V` is natural in `V`. -/
theorem tensorIsoAct_naturality_right (X : FGModuleCat.{w} k) {V V' : FGModuleCat.{w} k}
    (f : V ⟶ V') :
    (X ◁ f) ≫ (tensorIsoAct k X V').hom = (tensorIsoAct k X V).hom ≫ actHom k (𝟙 X) f :=
  tensor_hom_ext k fun _ _ => rfl

/-- The identification of `X ⊗ V` with the module `X ⊗ V` is natural in `X`. -/
theorem tensorIsoAct_naturality_left {X X' : FGModuleCat.{w} k} (h : X ⟶ X')
    (V : FGModuleCat.{w} k) :
    (h ▷ V) ≫ (tensorIsoAct k X' V).hom = (tensorIsoAct k X V).hom ≫ actHom k h (𝟙 V) :=
  tensor_hom_ext k fun _ _ => rfl

/-- Two morphisms out of `X ⊗ (V ⊗ W)` agree when they agree on pure tensors. -/
theorem tensor_hom_ext_right {X V W Y : FGModuleCat.{w} k} {φ ψ : X ⊗ (V ⊗ W) ⟶ Y}
    (h : ∀ (x : X) (v : V) (w : W),
      φ.hom.hom (x ⊗ₜ[k] (v ⊗ₜ[k] w)) = ψ.hom.hom (x ⊗ₜ[k] (v ⊗ₜ[k] w))) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul k (S := (Set.univ : Set X))
    AddSubmonoid.closure_univ (closure_image2_tmul k (S := (Set.univ : Set V))
      (T := (Set.univ : Set W)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨x, -, _, ⟨v, -, w, -, rfl⟩, rfl⟩
  exact h x v w

/-- Two morphisms out of `(V ⊗ W) ⊗ X` agree when they agree on pure tensors. -/
theorem tensor_hom_ext_left {V W X Y : FGModuleCat.{w} k} {φ ψ : (V ⊗ W) ⊗ X ⟶ Y}
    (h : ∀ (v : V) (w : W) (x : X),
      φ.hom.hom ((v ⊗ₜ[k] w) ⊗ₜ[k] x) = ψ.hom.hom ((v ⊗ₜ[k] w) ⊗ₜ[k] x)) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul k (closure_image2_tmul k
    (S := (Set.univ : Set V)) (T := (Set.univ : Set W)) AddSubmonoid.closure_univ
    AddSubmonoid.closure_univ) (T := (Set.univ : Set X)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨v, -, w, -, rfl⟩, x, -, rfl⟩
  exact h v w x

/-- The identification of `X ⊗ V` with the module `X ⊗ V` takes the associator of vector
spaces to the associativity isomorphism of modules. -/
theorem tensorIsoAct_assoc (X V W : FGModuleCat.{w} k) :
    (tensorIsoAct k X (V ⊗ W)).hom ≫ (actAssocIso k X V W).hom =
      (α_ X V W).inv ≫ ((tensorIsoAct k X V).hom ▷ W) ≫
        (tensorIsoAct k (actObj k X V) W).hom :=
  tensor_hom_ext_right k fun _ _ _ => rfl

/-- The identification of `X ⊗ V` with the module `X ⊗ V` takes the right unitor of vector
spaces to the unit isomorphism of modules. -/
theorem tensorIsoAct_unit (X : FGModuleCat.{w} k) :
    (tensorIsoAct k X (𝟙_ (FGModuleCat.{w} k))).hom ≫ (actUnitIso k X).hom = (ρ_ X).hom :=
  tensor_hom_ext k fun _ _ => rfl

/-- The identification of `V ⊗ X` with the module `X ⊗ V` is natural in `V`. -/
theorem tensorSwapIsoAct_naturality_left (X : FGModuleCat.{w} k) {V V' : FGModuleCat.{w} k}
    (f : V ⟶ V') :
    (f ▷ X) ≫ (tensorSwapIsoAct k X V').hom =
      (tensorSwapIsoAct k X V).hom ≫ actHom k (𝟙 X) f :=
  tensor_hom_ext k fun _ _ => rfl

/-- The identification of `V ⊗ X` with the module `X ⊗ V` is natural in `X`. -/
theorem tensorSwapIsoAct_naturality_right {X X' : FGModuleCat.{w} k} (h : X ⟶ X')
    (V : FGModuleCat.{w} k) :
    (V ◁ h) ≫ (tensorSwapIsoAct k X' V).hom =
      (tensorSwapIsoAct k X V).hom ≫ actHom k h (𝟙 V) :=
  tensor_hom_ext k fun _ _ => rfl

/-- The identification of `V ⊗ X` with the module `X ⊗ V` takes the associator of vector
spaces to the associativity isomorphism of modules followed by the exchange. -/
theorem tensorSwapIsoAct_assoc (X V W : FGModuleCat.{w} k) :
    (tensorSwapIsoAct k X (V ⊗ W)).hom ≫ (actAssocIso k X V W).hom ≫
        (actSwapIso k X V W).hom =
      (α_ V W X).hom ≫ (V ◁ (tensorSwapIsoAct k X W).hom) ≫
        (tensorSwapIsoAct k (actObj k X W) V).hom :=
  tensor_hom_ext_left k fun _ _ _ => rfl

/-- The identification of `V ⊗ X` with the module `X ⊗ V` takes the left unitor of vector
spaces to the unit isomorphism of modules. -/
theorem tensorSwapIsoAct_unit (X : FGModuleCat.{w} k) :
    (tensorSwapIsoAct k X (𝟙_ (FGModuleCat.{w} k))).hom ≫ (actUnitIso k X).hom =
      (λ_ X).hom :=
  tensor_hom_ext k fun _ _ => rfl

/-- The two identifications of tensor products of vector spaces with modules take the
associator `(V ⊗ X) ⊗ W ≅ V ⊗ (X ⊗ W)` to the exchange isomorphism of modules. -/
theorem tensorIsoAct_tensorSwapIsoAct (X V W : FGModuleCat.{w} k) :
    (V ◁ (tensorIsoAct k X W).hom) ≫ (tensorSwapIsoAct k (actObj k X W) V).hom ≫
        (actSwapIso k X V W).inv =
      (α_ V X W).inv ≫ ((tensorSwapIsoAct k X V).hom ▷ W) ≫
        (tensorIsoAct k (actObj k X V) W).hom :=
  tensor_hom_ext_right k fun _ _ _ => rfl

end Regular

section ToRegular

open ModuleCat

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

variable (k : Type w) [Field k] {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance 10] vectRightAction vectLeftAction vectBimoduleCategory

/-- Every right exact `k`-linear functor from the finitely generated modules over a
finite-dimensional algebra to finite-dimensional vector spaces is a bimodule functor to the
regular bimodule category of vector spaces: its lineators are the canonical isomorphisms
`F N ⊗ V ≅ F (N ⊗ V)`, read through the tensor product of vector spaces and its
symmetry. -/
noncomputable def vectToRegular (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} k)
    (hF : IsRightExactLinear k F) :
    BimoduleFunctor k (FGModuleCat.{w} k) (FGModuleCat.{w} k) (FGModuleCat.{w} A)
      (FGModuleCat.{w} k) :=
  haveI : F.Additive := hF.1
  haveI : F.Linear k := hF.2.1
  letI hl : F.LeftLinear (FGModuleCat.{w} k) :=
    leftLinearOfLineator F (fun V N => tensorSwapIsoAct k (F.obj N) V ≪≫ lineatorIso k F N V)
      (fun {V V'} f N => by
        change (f ▷ F.obj N) ≫ (tensorSwapIsoAct k (F.obj N) V').hom ≫ laxLineator k F N V' =
          ((tensorSwapIsoAct k (F.obj N) V).hom ≫ laxLineator k F N V) ≫
            F.map (actHom k (𝟙 N) f)
        rw [← Category.assoc, tensorSwapIsoAct_naturality_left, Category.assoc,
          laxLineator_naturality_right, Category.assoc])
      (fun V {N N'} g => by
        change (V ◁ F.map g) ≫ (tensorSwapIsoAct k (F.obj N') V).hom ≫ laxLineator k F N' V =
          ((tensorSwapIsoAct k (F.obj N) V).hom ≫ laxLineator k F N V) ≫
            F.map (actHom k g (𝟙 V))
        rw [← Category.assoc, tensorSwapIsoAct_naturality_right, Category.assoc,
          laxLineator_naturality_left, Category.assoc])
      (fun V W N => by
        change ((tensorSwapIsoAct k (F.obj N) (V ⊗ W)).hom ≫ laxLineator k F N (V ⊗ W)) ≫
            F.map ((actAssocIso k N V W).hom ≫ (actSwapIso k N V W).hom) =
          (α_ V W (F.obj N)).hom ≫
            (V ◁ ((tensorSwapIsoAct k (F.obj N) W).hom ≫ laxLineator k F N W)) ≫
              (tensorSwapIsoAct k (F.obj (actObj k N W)) V).hom ≫
                laxLineator k F (actObj k N W) V
        rw [F.map_comp, Category.assoc, reassoc_of% laxLineator_assoc k F N V W,
          laxLineator_swap, ← Category.assoc, ← Category.assoc, Category.assoc
            (tensorSwapIsoAct k (F.obj N) (V ⊗ W)).hom, tensorSwapIsoAct_assoc,
          MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [reassoc_of% tensorSwapIsoAct_naturality_right k (laxLineator k F N W) V])
      (fun N => by
        change (λ_ (F.obj N)).hom =
          ((tensorSwapIsoAct k (F.obj N) (𝟙_ (FGModuleCat.{w} k))).hom ≫
            laxLineator k F N (𝟙_ (FGModuleCat.{w} k))) ≫ F.map (actUnitIso k N).hom
        rw [Category.assoc, ← laxLineator_unit, tensorSwapIsoAct_unit])
  letI hr : F.RightLinear (FGModuleCat.{w} k) :=
    rightLinearOfLineator F (fun N V => tensorIsoAct k (F.obj N) V ≪≫ lineatorIso k F N V)
      (fun N {V V'} f => by
        change (F.obj N ◁ f) ≫ (tensorIsoAct k (F.obj N) V').hom ≫ laxLineator k F N V' =
          ((tensorIsoAct k (F.obj N) V).hom ≫ laxLineator k F N V) ≫ F.map (actHom k (𝟙 N) f)
        rw [← Category.assoc, tensorIsoAct_naturality_right, Category.assoc,
          laxLineator_naturality_right, Category.assoc])
      (fun {N N'} g V => by
        change (F.map g ▷ V) ≫ (tensorIsoAct k (F.obj N') V).hom ≫ laxLineator k F N' V =
          ((tensorIsoAct k (F.obj N) V).hom ≫ laxLineator k F N V) ≫ F.map (actHom k g (𝟙 V))
        rw [← Category.assoc, tensorIsoAct_naturality_left, Category.assoc,
          laxLineator_naturality_left, Category.assoc])
      (fun N V W => by
        change ((tensorIsoAct k (F.obj N) (V ⊗ W)).hom ≫ laxLineator k F N (V ⊗ W)) ≫
            F.map (actAssocIso k N V W).hom =
          (α_ (F.obj N) V W).inv ≫
            (((tensorIsoAct k (F.obj N) V).hom ≫ laxLineator k F N V) ▷ W) ≫
              (tensorIsoAct k (F.obj (actObj k N V)) W).hom ≫ laxLineator k F (actObj k N V) W
        rw [Category.assoc, laxLineator_assoc, ← Category.assoc, tensorIsoAct_assoc,
          MonoidalCategory.comp_whiskerRight]
        simp only [Category.assoc]
        rw [reassoc_of% tensorIsoAct_naturality_left k (laxLineator k F N V) W])
      (fun N => by
        change (ρ_ (F.obj N)).hom =
          ((tensorIsoAct k (F.obj N) (𝟙_ (FGModuleCat.{w} k))).hom ≫
            laxLineator k F N (𝟙_ (FGModuleCat.{w} k))) ≫ F.map (actUnitIso k N).hom
        rw [Category.assoc, ← laxLineator_unit, tensorIsoAct_unit])
  { toFunctor := F
    leftLinear := hl
    rightLinear := hr
    isRightExactLinear := hF
    middle := middle_of_lax F fun V N W => by
      change (V ◁ ((tensorIsoAct k (F.obj N) W).hom ≫ laxLineator k F N W)) ≫
          ((tensorSwapIsoAct k (F.obj (actObj k N W)) V).hom ≫
            laxLineator k F (actObj k N W) V) ≫ F.map (actSwapIso k N V W).inv =
        (α_ V (F.obj N) W).inv ≫
          (((tensorSwapIsoAct k (F.obj N) V).hom ≫ laxLineator k F N V) ▷ W) ≫
            (tensorIsoAct k (F.obj (actObj k N V)) W).hom ≫ laxLineator k F (actObj k N V) W
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
      simp only [Category.assoc]
      rw [reassoc_of% tensorSwapIsoAct_naturality_right k (laxLineator k F N W) V,
        laxLineator_swap_inv, reassoc_of% tensorIsoAct_tensorSwapIsoAct k (F.obj N) V W,
        reassoc_of% tensorIsoAct_naturality_left k (laxLineator k F N V) W] }

/-- The underlying functor of the bimodule functor to the regular bimodule category is the
given functor. -/
theorem vectToRegular_toFunctor (F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} k)
    (hF : IsRightExactLinear k F) : (vectToRegular k F hF).toFunctor = F :=
  rfl

end ToRegular

end TensorCat.FiniteModules
