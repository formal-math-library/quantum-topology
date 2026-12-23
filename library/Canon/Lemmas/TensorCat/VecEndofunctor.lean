/-
Linear endofunctors of finite dimensional vector spaces are tensor products.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Linear endofunctors of finite dimensional vector spaces

Let `F` be an additive `k`-linear endofunctor of the category of finite dimensional vector
spaces over a field `k`. Then `F` is tensoring with the vector space `F(k)`: this is the
Eilenberg–Watts theorem over a field, where no exactness has to be assumed and the
isomorphism is explicit. (For finitely generated modules over a Noetherian algebra see
`Canon.Lemmas.TensorCat.FiniteModules.EilenbergWatts`.)

* `TensorCat.pointHom m x`: the morphism `k ⟶ m` with value `x` at `1`.
* `TensorCat.wattsMap F m`: the canonical linear map `m ⊗ F(k) → F(m)` sending `x ⊗ w` to
  `F(pointHom m x)(w)`; it is natural in `m` (`TensorCat.wattsMap_naturality`).
* `TensorCat.wattsEquiv F m`: it is a linear equivalence.
* `TensorCat.wattsBasisEquiv F b m`: for a basis `b` of `F(k)` indexed by `κ`, the linear
  equivalence `(κ → m) ≃ F(m)` sending a family `y` to `∑ j, F(pointHom m (y j))(b j)`,
  natural in `m` (`TensorCat.wattsBasisEquiv_naturality`).
-/

universe u

open CategoryTheory TensorProduct

namespace TensorCat

variable {k : Type u} [Field k]

/-- The linear map of a sum of morphisms of finite dimensional vector spaces. -/
theorem fgModuleCat_add_hom_hom {V W : FGModuleCat.{u} k} (f g : V ⟶ W) :
    (f + g).hom.hom = f.hom.hom + g.hom.hom := rfl

/-- The linear map of a scalar multiple of a morphism of finite dimensional vector spaces. -/
theorem fgModuleCat_smul_hom_hom {V W : FGModuleCat.{u} k} (a : k) (f : V ⟶ W) :
    (a • f).hom.hom = a • f.hom.hom := rfl

/-- The linear map of a finite sum of morphisms of finite dimensional vector spaces. -/
theorem fgModuleCat_sum_hom_hom {V W : FGModuleCat.{u} k} {ι : Type*} (s : Finset ι)
    (f : ι → (V ⟶ W)) : (∑ i ∈ s, f i).hom.hom = ∑ i ∈ s, (f i).hom.hom := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

/-- The morphism from the ground field to a vector space `m` with value `x` at `1`. -/
noncomputable def pointHom (m : FGModuleCat.{u} k) (x : m) : FGModuleCat.of k k ⟶ m :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton k m x)

theorem pointHom_apply (m : FGModuleCat.{u} k) (x : m) (c : k) :
    (pointHom m x).hom.hom c = c • x := rfl

theorem pointHom_add (m : FGModuleCat.{u} k) (x y : m) :
    pointHom m (x + y) = pointHom m x + pointHom m y :=
  FGModuleCat.hom_ext (LinearMap.ext fun c => smul_add c x y)

theorem pointHom_smul (m : FGModuleCat.{u} k) (a : k) (x : m) :
    pointHom m (a • x) = a • pointHom m x :=
  FGModuleCat.hom_ext (LinearMap.ext fun c => smul_comm c a x)

theorem pointHom_comp {m m' : FGModuleCat.{u} k} (f : m ⟶ m') (x : m) :
    pointHom m x ≫ f = pointHom m' (f.hom.hom x) :=
  FGModuleCat.hom_ext (LinearMap.ext fun c => map_smul f.hom.hom c x)

variable (F : FGModuleCat.{u} k ⥤ FGModuleCat.{u} k) [F.Additive] [F.Linear k]

/-- The canonical map `m ⊗ F(k) → F(m)` of an additive linear endofunctor `F` of the
category of finite dimensional vector spaces: `x ⊗ w ↦ F(c ↦ c • x)(w)`. -/
noncomputable def wattsMap (m : FGModuleCat.{u} k) :
    (m ⊗[k] F.obj (FGModuleCat.of k k)) →ₗ[k] F.obj m :=
  TensorProduct.lift
    { toFun := fun x => (F.map (pointHom m x)).hom.hom
      map_add' := fun x y => by
        rw [pointHom_add, F.map_add, fgModuleCat_add_hom_hom]
      map_smul' := fun a x => by
        rw [pointHom_smul, F.map_smul, fgModuleCat_smul_hom_hom]; rfl }

@[simp]
theorem wattsMap_tmul (m : FGModuleCat.{u} k) (x : m) (w : F.obj (FGModuleCat.of k k)) :
    wattsMap F m (x ⊗ₜ w) = (F.map (pointHom m x)).hom.hom w := rfl

theorem wattsMap_naturality {m m' : FGModuleCat.{u} k} (f : m ⟶ m')
    (t : m ⊗[k] F.obj (FGModuleCat.of k k)) :
    (F.map f).hom.hom (wattsMap F m t) = wattsMap F m' (f.hom.hom.rTensor _ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    rw [wattsMap_tmul, LinearMap.rTensor_tmul, wattsMap_tmul, ← pointHom_comp, F.map_comp]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The coordinate morphism of a basis vector. -/
noncomputable def coordHom {ι : Type*} {m : FGModuleCat.{u} k} (b : Module.Basis ι k m)
    (i : ι) : m ⟶ FGModuleCat.of k k :=
  FGModuleCat.ofHom (b.coord i)

theorem pointHom_comp_coordHom {ι : Type*} {m : FGModuleCat.{u} k} (b : Module.Basis ι k m)
    (i : ι) (x : m) : pointHom m x ≫ coordHom b i = b.coord i x • 𝟙 _ :=
  FGModuleCat.hom_ext (LinearMap.ext fun c => by
    change b.coord i (c • x) = b.coord i x • c
    rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm])

theorem sum_coordHom_comp_pointHom {ι : Type*} [Fintype ι] {m : FGModuleCat.{u} k}
    (b : Module.Basis ι k m) : ∑ i, coordHom b i ≫ pointHom m (b i) = 𝟙 m :=
  FGModuleCat.hom_ext (LinearMap.ext fun x => by
    rw [fgModuleCat_sum_hom_hom, LinearMap.sum_apply]
    exact b.sum_repr x)

/-- The inverse of the canonical map `m ⊗ F(k) → F(m)`, written in a basis of `m`. -/
noncomputable def wattsInv {ι : Type*} [Fintype ι] (m : FGModuleCat.{u} k)
    (b : Module.Basis ι k m) : F.obj m →ₗ[k] (m ⊗[k] F.obj (FGModuleCat.of k k)) :=
  ∑ i, (TensorProduct.mk k m (F.obj (FGModuleCat.of k k)) (b i)).comp
    (F.map (coordHom b i)).hom.hom

omit [F.Additive] [F.Linear k] in
theorem wattsInv_apply {ι : Type*} [Fintype ι] (m : FGModuleCat.{u} k)
    (b : Module.Basis ι k m) (y : F.obj m) :
    wattsInv F m b y = ∑ i, b i ⊗ₜ[k] (F.map (coordHom b i)).hom.hom y := by
  simp [wattsInv]

theorem wattsInv_wattsMap {ι : Type*} [Fintype ι] (m : FGModuleCat.{u} k)
    (b : Module.Basis ι k m) (t : m ⊗[k] F.obj (FGModuleCat.of k k)) :
    wattsInv F m b (wattsMap F m t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x w =>
    rw [wattsMap_tmul, wattsInv_apply]
    have h : ∀ i, (F.map (coordHom b i)).hom.hom ((F.map (pointHom m x)).hom.hom w) =
        b.coord i x • w := fun i => by
      have h1 : F.map (pointHom m x) ≫ F.map (coordHom b i) = b.coord i x • 𝟙 _ := by
        rw [← F.map_comp, pointHom_comp_coordHom, F.map_smul, F.map_id]
      have h2 := congrArg (fun f => f.hom.hom w) h1
      exact h2
    simp only [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [← TensorProduct.sum_tmul]
    congr 1
    exact b.sum_repr x
  | add a c ha hc => simp only [map_add, ha, hc]

theorem wattsMap_wattsInv {ι : Type*} [Fintype ι] (m : FGModuleCat.{u} k)
    (b : Module.Basis ι k m) (y : F.obj m) : wattsMap F m (wattsInv F m b y) = y := by
  rw [wattsInv_apply, map_sum]
  simp only [wattsMap_tmul]
  have h : ∀ i, (F.map (pointHom m (b i))).hom.hom ((F.map (coordHom b i)).hom.hom y) =
      (F.map (coordHom b i ≫ pointHom m (b i))).hom.hom y := fun i => by
    rw [F.map_comp]; rfl
  simp only [h]
  rw [← LinearMap.sum_apply, ← fgModuleCat_sum_hom_hom, ← F.map_sum,
    sum_coordHom_comp_pointHom, F.map_id]
  rfl

/-- Eilenberg–Watts for finite dimensional vector spaces: an additive linear endofunctor `F`
is tensoring with `F(k)`. The canonical map `m ⊗ F(k) → F(m)` is a linear equivalence. -/
noncomputable def wattsEquiv (m : FGModuleCat.{u} k) :
    (m ⊗[k] F.obj (FGModuleCat.of k k)) ≃ₗ[k] F.obj m :=
  LinearEquiv.ofLinearMap (wattsMap F m) (wattsInv F m (Module.finBasis k m))
    (LinearMap.ext fun y => wattsMap_wattsInv F m _ y)
    (LinearMap.ext fun t => wattsInv_wattsMap F m _ t)

@[simp]
theorem wattsEquiv_tmul (m : FGModuleCat.{u} k) (x : m) (w : F.obj (FGModuleCat.of k k)) :
    wattsEquiv F m (x ⊗ₜ w) = (F.map (pointHom m x)).hom.hom w := rfl

theorem wattsEquiv_naturality {m m' : FGModuleCat.{u} k} (f : m ⟶ m')
    (t : m ⊗[k] F.obj (FGModuleCat.of k k)) :
    (F.map f).hom.hom (wattsEquiv F m t) = wattsEquiv F m' (f.hom.hom.rTensor _ t) :=
  wattsMap_naturality F f t

/-- The basis form of Eilenberg–Watts: a basis of `F(k)` indexed by `κ` identifies `F(m)` with
the space of families in `m` indexed by `κ`, the family `y` going to
`∑ j, F(c ↦ c • y j)(b j)`. -/
noncomputable def wattsBasisEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k (F.obj (FGModuleCat.of k k))) (m : FGModuleCat.{u} k) :
    (κ → m) ≃ₗ[k] F.obj m :=
  (TensorProduct.piScalarRight k k m κ).symm ≪≫ₗ
    (LinearEquiv.lTensor m b.equivFun.symm) ≪≫ₗ wattsEquiv F m

theorem wattsBasisEquiv_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k (F.obj (FGModuleCat.of k k))) (m : FGModuleCat.{u} k) (y : κ → m) :
    wattsBasisEquiv F b m y = ∑ j, (F.map (pointHom m (y j))).hom.hom (b j) := by
  have h : (TensorProduct.piScalarRight k k m κ).symm y =
      ∑ j, y j ⊗ₜ[k] (Pi.single j (1 : k) : κ → k) := by
    rw [LinearEquiv.symm_apply_eq, map_sum]
    ext i
    simp [Pi.single_apply]
  simp [wattsBasisEquiv, h]

theorem wattsBasisEquiv_naturality {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ k (F.obj (FGModuleCat.of k k))) {m m' : FGModuleCat.{u} k}
    (f : m ⟶ m') (y : κ → m) :
    (F.map f).hom.hom (wattsBasisEquiv F b m y) =
      wattsBasisEquiv F b m' fun j => f.hom.hom (y j) := by
  rw [wattsBasisEquiv_apply, wattsBasisEquiv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pointHom_comp, F.map_comp]
  rfl

end TensorCat
