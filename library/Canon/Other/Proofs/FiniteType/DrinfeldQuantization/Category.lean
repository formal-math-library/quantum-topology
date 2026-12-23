import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Topologically free modules of a Lie algebra over formal power series

A topologically free module over `k[[ℏ]]` is `V[[ℏ]]` for a `k`-module `V`; its endomorphisms are
the series of endomorphisms of `V`, its morphisms the series of linear maps, and the completed
tensor product of `V[[ℏ]]` and `W[[ℏ]]` is `(V ⊗ W)[[ℏ]]`. An action of a Lie algebra is written
in these terms, and the category is given the tensor product with the diagonal action.
-/

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

namespace LinearSeries

variable {A B C D : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]

/-- The composite of two formal series of linear maps, the first applied first. -/
def comp (f : ℕ → A →ₗ[k] B) (f' : ℕ → B →ₗ[k] C) (N : ℕ) : A →ₗ[k] C :=
  ∑ p ∈ Finset.antidiagonal N, (f' p.1).comp (f p.2)

/-- A linear map as a constant series. -/
def const (φ : A →ₗ[k] B) (N : ℕ) : A →ₗ[k] B :=
  if N = 0 then φ else 0

theorem const_comp (φ : A →ₗ[k] B) (f : ℕ → B →ₗ[k] C) :
    comp (const φ) f = fun N ↦ (f N).comp φ :=
  funext fun N ↦ (Finset.sum_eq_single (N, 0) (fun p hp hne ↦ by
    have : p.2 ≠ 0 := fun h ↦ hne (Prod.ext (by simpa [h] using Finset.mem_antidiagonal.1 hp) h)
    simp [const, this]) (by simp)).trans (by simp [const])

theorem comp_const (f : ℕ → A →ₗ[k] B) (φ : B →ₗ[k] C) :
    comp f (const φ) = fun N ↦ φ.comp (f N) :=
  funext fun N ↦ (Finset.sum_eq_single (0, N) (fun p hp hne ↦ by
    have : p.1 ≠ 0 := fun h ↦ hne (Prod.ext h (by simpa [h] using Finset.mem_antidiagonal.1 hp))
    simp [const, this]) (by simp)).trans (by simp [const])

theorem comp_assoc (f : ℕ → A →ₗ[k] B) (f' : ℕ → B →ₗ[k] C) (f'' : ℕ → C →ₗ[k] D) :
    comp (comp f f') f'' = comp f (comp f' f'') := by
  funext N
  ext a
  simp only [comp, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Finset.sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨i, _⟩, ⟨l, m⟩⟩ ↦ ⟨(i + l, m), (i, l)⟩)
    (fun ⟨⟨_, j⟩, ⟨l, m⟩⟩ ↦ ⟨(l, m + j), (m, j)⟩) <;>
    aesop (add simp [add_assoc])

theorem comp_add (f : ℕ → A →ₗ[k] B) (f' f'' : ℕ → B →ₗ[k] C) :
    comp f (f' + f'') = comp f f' + comp f f'' := by
  funext N
  simp [comp, LinearMap.add_comp, Finset.sum_add_distrib]

theorem add_comp (f f' : ℕ → A →ₗ[k] B) (f'' : ℕ → B →ₗ[k] C) :
    comp (f + f') f'' = comp f f'' + comp f' f'' := by
  funext N
  simp [comp, LinearMap.comp_add, Finset.sum_add_distrib]

theorem comp_rTensor (f : ℕ → A →ₗ[k] B) (f' : ℕ → B →ₗ[k] C) :
    comp (fun N ↦ (f N).rTensor D) (fun N ↦ (f' N).rTensor D) =
      fun N ↦ (comp f f' N).rTensor D := by
  funext N
  simp only [comp, ← LinearMap.coe_rTensorHom, map_sum]
  simp [LinearMap.rTensor_comp]

theorem comp_lTensor (f : ℕ → A →ₗ[k] B) (f' : ℕ → B →ₗ[k] C) :
    comp (fun N ↦ (f N).lTensor D) (fun N ↦ (f' N).lTensor D) =
      fun N ↦ (comp f f' N).lTensor D := by
  funext N
  simp only [comp, ← LinearMap.coe_lTensorHom, map_sum]
  simp [LinearMap.lTensor_comp]

theorem comp_lTensor_rTensor (f : ℕ → A →ₗ[k] B) (f' : ℕ → C →ₗ[k] D) :
    comp (fun N ↦ (f' N).lTensor A) (fun N ↦ (f N).rTensor D) =
      comp (fun N ↦ (f N).rTensor C) (fun N ↦ (f' N).lTensor B) := by
  funext N
  simp only [comp]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simp [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- A series `f` intertwines the series of endomorphisms `a` and `b`: the series `f` after `a`
is `b` after `f`, in every degree. -/
def Intertwines (a : ℕ → A →ₗ[k] A) (b : ℕ → B →ₗ[k] B) (f : ℕ → A →ₗ[k] B) : Prop :=
  comp a f = comp f b

theorem intertwines_const {a : ℕ → A →ₗ[k] A} {b : ℕ → B →ₗ[k] B} (φ : A →ₗ[k] B)
    (h : ∀ N, φ.comp (a N) = (b N).comp φ) : Intertwines a b (const φ) := by
  rw [Intertwines, comp_const, const_comp]
  exact funext h

theorem Intertwines.trans {a : ℕ → A →ₗ[k] A} {b : ℕ → B →ₗ[k] B} {c : ℕ → C →ₗ[k] C}
    {f : ℕ → A →ₗ[k] B} {f' : ℕ → B →ₗ[k] C} (h : Intertwines a b f) (h' : Intertwines b c f') :
    Intertwines a c (comp f f') := by
  unfold Intertwines at *
  rw [← comp_assoc, h, comp_assoc, h', comp_assoc]

theorem Intertwines.whiskerRight {a : ℕ → A →ₗ[k] A} {b : ℕ → B →ₗ[k] B} {f : ℕ → A →ₗ[k] B}
    (h : Intertwines a b f) (c : ℕ → C →ₗ[k] C) :
    Intertwines ((fun N ↦ (a N).rTensor C) + fun N ↦ (c N).lTensor A)
      ((fun N ↦ (b N).rTensor C) + fun N ↦ (c N).lTensor B) (fun N ↦ (f N).rTensor C) := by
  unfold Intertwines at *
  rw [add_comp, comp_add, comp_rTensor, comp_rTensor, h, comp_lTensor_rTensor]

theorem Intertwines.whiskerLeft {a : ℕ → A →ₗ[k] A} {b : ℕ → B →ₗ[k] B} {f : ℕ → A →ₗ[k] B}
    (h : Intertwines a b f) (c : ℕ → C →ₗ[k] C) :
    Intertwines ((fun N ↦ (c N).rTensor A) + fun N ↦ (a N).lTensor C)
      ((fun N ↦ (c N).rTensor B) + fun N ↦ (b N).lTensor C) (fun N ↦ (f N).lTensor C) := by
  unfold Intertwines at *
  rw [add_comp, comp_add, comp_lTensor, comp_lTensor, h, ← comp_lTensor_rTensor]

end LinearSeries

variable (k g) in
/-- A topologically free `g`-module over `k[[ℏ]]`: a `k`-module `V` and an action of `g` on
`V[[ℏ]]` by `k[[ℏ]]`-linear maps, given as series of endomorphisms of `V`.


-/
structure TopologicallyFreeModule where
  /-- The `k`-module `V`. -/
  space : Type u
  [addCommGroup : AddCommGroup space]
  [module : Module k space]
  /-- The action on `V[[ℏ]]`. -/
  action : g →ₗ⁅k⁆ PowerSeries (Module.End k space)

namespace TopologicallyFreeModule

instance (X : TopologicallyFreeModule k g) : AddCommGroup X.space := X.addCommGroup

instance (X : TopologicallyFreeModule k g) : Module k X.space := X.module

variable {X X' Y Y' Z : TopologicallyFreeModule k g}

/-- The coefficient of `ℏ^N` in the action of `x`. -/
abbrev actionSeries (X : TopologicallyFreeModule k g) (x : g) (N : ℕ) :
    X.space →ₗ[k] X.space :=
  PowerSeries.coeff N (X.action x)

/-- A morphism: a series of linear maps, that is a `k[[ℏ]]`-linear map `V[[ℏ]] → W[[ℏ]]`, which
commutes with the action of `g`.


-/
@[ext]
structure Hom (X Y : TopologicallyFreeModule k g) where
  /-- The coefficient of `ℏ^N`. -/
  series : ℕ → X.space →ₗ[k] Y.space
  /-- Compatibility with the action. -/
  comm (x : g) : LinearSeries.Intertwines (X.actionSeries x) (Y.actionSeries x) series

instance : Category (TopologicallyFreeModule k g) where
  Hom := Hom
  id _ := ⟨LinearSeries.const LinearMap.id, fun _ ↦
    LinearSeries.intertwines_const _ fun _ ↦ rfl⟩
  comp f f' := ⟨LinearSeries.comp f.series f'.series, fun x ↦ (f.comm x).trans (f'.comm x)⟩
  id_comp _ := Hom.ext (LinearSeries.const_comp _ _)
  comp_id _ := Hom.ext (LinearSeries.comp_const _ _)
  assoc _ _ _ := Hom.ext (LinearSeries.comp_assoc _ _ _)

@[ext]
theorem hom_ext {f f' : X ⟶ Y} (h : f.series = f'.series) : f = f' :=
  Hom.ext h

theorem id_series (X : TopologicallyFreeModule k g) :
    (𝟙 X : X ⟶ X).series = LinearSeries.const LinearMap.id :=
  rfl

theorem comp_series (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (f ≫ f').series = LinearSeries.comp f.series f'.series :=
  rfl

/-- A linear isomorphism of the underlying modules commuting with the action in every degree. -/
def isoOfLinearEquiv (e : X.space ≃ₗ[k] Y.space)
    (h : ∀ x N, e.toLinearMap.comp (X.actionSeries x N) =
      (Y.actionSeries x N).comp e.toLinearMap) : X ≅ Y where
  hom := ⟨LinearSeries.const e.toLinearMap, fun x ↦ LinearSeries.intertwines_const _ (h x)⟩
  inv := ⟨LinearSeries.const e.symm.toLinearMap, fun x ↦ LinearSeries.intertwines_const _ fun N ↦ by
    ext v
    have := LinearMap.congr_fun (h x N) (e.symm v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    rw [← this, LinearEquiv.symm_apply_apply]⟩
  hom_inv_id := hom_ext (by
    rw [comp_series, LinearSeries.const_comp, id_series]
    funext N
    simp only [LinearSeries.const]
    split_ifs <;> simp)
  inv_hom_id := hom_ext (by
    rw [comp_series, LinearSeries.const_comp, id_series]
    funext N
    simp only [LinearSeries.const]
    split_ifs <;> simp)

theorem commute_rTensor_lTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (F : PowerSeries (Module.End k V)) (G : PowerSeries (Module.End k W)) :
    Commute (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) F)
      (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) G) := by
  refine PowerSeries.ext fun N ↦ ?_
  simp only [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_mul, PowerSeries.coeff_map]
  conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact TensorProduct.ext' fun v w ↦ rfl

/-- The tensor product, with `x` acting by `x ⊗ 1 + 1 ⊗ x`. -/
def tensor (X Y : TopologicallyFreeModule k g) : TopologicallyFreeModule k g where
  space := X.space ⊗[k] Y.space
  action :=
    { toLinearMap :=
        (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.space Y.space)).toLinearMap.comp
          (X.action : g →ₗ[k] PowerSeries (Module.End k X.space)) +
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.space X.space)).toLinearMap.comp
          (Y.action : g →ₗ[k] PowerSeries (Module.End k Y.space))
      map_lie' := fun {x y} ↦ by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.add_apply,
          LinearMap.comp_apply, LieHom.coe_toLinearMap, AlgHom.toLinearMap_apply, LieHom.map_lie]
        simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul, mul_add, add_mul,
          (commute_rTensor_lTensor (X.action x) (Y.action y)).eq,
          (commute_rTensor_lTensor (X.action y) (Y.action x)).eq]
        abel }

theorem actionSeries_tensor (X Y : TopologicallyFreeModule k g) (x : g) :
    (tensor X Y).actionSeries x =
      (fun N ↦ (X.actionSeries x N).rTensor Y.space) +
        fun N ↦ (Y.actionSeries x N).lTensor X.space :=
  funext fun N ↦ by
    simp [tensor, actionSeries]
    rfl

variable (k g) in
/-- The trivial module `k[[ℏ]]`. -/
def unit : TopologicallyFreeModule k g where
  space := k
  action := 0

theorem actionSeries_unit (x : g) : (unit k g).actionSeries x = 0 :=
  funext fun N ↦ map_zero (PowerSeries.coeff N)

/-- A morphism tensored on the left with an object. -/
def whiskerLeft (Z : TopologicallyFreeModule k g) (f : X ⟶ Y) : tensor Z X ⟶ tensor Z Y :=
  ⟨fun N ↦ (f.series N).lTensor Z.space, fun x ↦ by
    rw [actionSeries_tensor, actionSeries_tensor]
    exact (f.comm x).whiskerLeft _⟩

/-- A morphism tensored on the right with an object. -/
def whiskerRight (f : X ⟶ Y) (Z : TopologicallyFreeModule k g) : tensor X Z ⟶ tensor Y Z :=
  ⟨fun N ↦ (f.series N).rTensor Z.space, fun x ↦ by
    rw [actionSeries_tensor, actionSeries_tensor]
    exact (f.comm x).whiskerRight _⟩

/-- The left unit isomorphism. -/
def leftUnitor (X : TopologicallyFreeModule k g) : tensor (unit k g) X ≅ X :=
  isoOfLinearEquiv (TensorProduct.lid k X.space) fun x N ↦ by
    rw [actionSeries_tensor, actionSeries_unit]
    change (TensorProduct.lid k X.space).toLinearMap.comp
      ((0 : k →ₗ[k] k).rTensor X.space + (X.actionSeries x N).lTensor k) = _
    refine TensorProduct.ext' fun r v ↦ ?_
    simp only [LinearMap.rTensor_zero, zero_add, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.lTensor_tmul, TensorProduct.lid_tmul]
    exact ((X.actionSeries x N).map_smul r v).symm.trans
      (congrArg _ (TensorProduct.lid_tmul v r).symm)

/-- The right unit isomorphism. -/
def rightUnitor (X : TopologicallyFreeModule k g) : tensor X (unit k g) ≅ X :=
  isoOfLinearEquiv (TensorProduct.rid k X.space) fun x N ↦ by
    rw [actionSeries_tensor, actionSeries_unit]
    change (TensorProduct.rid k X.space).toLinearMap.comp
      ((X.actionSeries x N).rTensor k + (0 : k →ₗ[k] k).lTensor X.space) = _
    refine TensorProduct.ext' fun v r ↦ ?_
    simp only [LinearMap.lTensor_zero, add_zero, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.rid_tmul]
    exact ((X.actionSeries x N).map_smul r v).symm.trans
      (congrArg _ (TensorProduct.rid_tmul v r).symm)

/-- The tensor product, unit and unit isomorphisms, with given associativity isomorphisms. -/
@[instance_reducible]
def tensorStruct
    (α : ∀ X Y Z : TopologicallyFreeModule k g,
      tensor (tensor X Y) Z ≅ tensor X (tensor Y Z)) :
    MonoidalCategoryStruct (TopologicallyFreeModule k g) where
  tensorObj := tensor
  whiskerLeft Z _ _ f := whiskerLeft Z f
  whiskerRight f Z := whiskerRight f Z
  tensorUnit := unit k g
  associator := α
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

end TopologicallyFreeModule

end Canon.FiniteType
