/-
Finite-dimensional vector spaces acting on the finitely generated modules over a
finite-dimensional algebra, from the right and from the left.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Presentation
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Module categories over vector spaces

Let `A` be a finite-dimensional algebra over a field `k`. For a finitely generated
`A`-module `M` and a finite-dimensional vector space `V`, the tensor product `M ⊗[k] V` is a
finitely generated `A`-module, `A` acting on the factor `M` (`actObj`). This makes the
monoidal category `FGModuleCat k` of finite-dimensional vector spaces act on `FGModuleCat A`:

* `vectRightAction k A`: the right action `M ⊙ᵣ V = M ⊗[k] V`, with associator
  `M ⊗ (V ⊗ W) ≅ (M ⊗ V) ⊗ W` and unit isomorphism `M ⊗ k ≅ M`;
* `vectLeftAction k A`: the left action, on the same objects `V ⊙ₗ M = M ⊗[k] V`, obtained
  from the right action through the symmetry of the tensor product of vector spaces;
* `actSwapIso k M V W`: the isomorphism `(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V` by which the two
  actions commute;
* `isRightExactBilinear_vectRightAction`, `isRightExactBilinear_vectLeftAction`: both
  actions are additive, `k`-linear and right exact in each variable.

The two structures are definitions, to be used as local instances: Mathlib's classes on
Mathlib's categories get no global instance here. All laws are checked on pure tensors
(`actObj_hom_ext` and its variants for iterated tensor products). The bimodule category that
the two actions form is in `Canon.Lemmas.TensorCat.FiniteModules.VectAction`; this file does
not depend on the notion of a bimodule category.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe w

namespace TensorCat.FiniteModules

section ActObj

open ModuleCat

variable (k : Type w) [Field k] {A : Type w} [Ring A] [Algebra k A] [Module.Finite k A]

/-- The tensor product over `k` of a finitely generated module over a finite-dimensional
algebra `A` with a finite-dimensional vector space is a finitely generated `A`-module. -/
theorem finite_tensor (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) :
    Module.Finite A (M ⊗[k] V) :=
  haveI : Module.Finite k M := finite_of_fgModuleCat k A M
  Module.Finite.of_restrictScalars_finite k A (M ⊗[k] V)

/-- The tensor product `M ⊗[k] V` of a finitely generated `A`-module `M` with a
finite-dimensional vector space `V`, as a finitely generated `A`-module: `A` acts on the
factor `M`. -/
noncomputable def actObj (M : FGModuleCat.{w} A) (V : FGModuleCat.{w} k) : FGModuleCat.{w} A :=
  haveI := finite_tensor k M V
  FGModuleCat.of A (M ⊗[k] V)

/-- A pure tensor, as an element of `actObj k M V`. -/
abbrev actObj.tmul {M : FGModuleCat.{w} A} {V : FGModuleCat.{w} k} (x : M) (v : V) :
    actObj k M V := x ⊗ₜ[k] v

/-- Two morphisms out of `M ⊗ V` agree when they agree on pure tensors. -/
theorem actObj_hom_ext {M : FGModuleCat.{w} A} {V : FGModuleCat.{w} k} {X : FGModuleCat.{w} A}
    {φ ψ : actObj k M V ⟶ X}
    (h : ∀ (x : M) (v : V), φ.hom.hom (actObj.tmul k x v) = ψ.hom.hom (actObj.tmul k x v)) :
    φ = ψ := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z', rfl⟩ : ∃ z' : M ⊗[k] V, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero => exact (map_zero φ.hom.hom).trans (map_zero ψ.hom.hom).symm
  | tmul x v => exact h x v
  | add z z' hz hz' =>
    exact (map_add φ.hom.hom z z').trans
      ((congrArg₂ (· + ·) hz hz').trans (map_add ψ.hom.hom z z').symm)

/-- Two morphisms out of `(M ⊗ V) ⊗ W` agree when they agree on pure tensors. -/
theorem actObj_hom_ext₂ {M : FGModuleCat.{w} A} {V W : FGModuleCat.{w} k}
    {X : FGModuleCat.{w} A} {φ ψ : actObj k (actObj k M V) W ⟶ X}
    (h : ∀ (x : M) (v : V) (w : W),
      φ.hom.hom (actObj.tmul k (actObj.tmul k x v) w) =
        ψ.hom.hom (actObj.tmul k (actObj.tmul k x v) w)) : φ = ψ := by
  refine actObj_hom_ext k fun z w => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : M ⊗[k] V, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul k (M := actObj k M V) (0 : M ⊗[k] V) w = 0 :=
      TensorProduct.zero_tmul _ w
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul x v => exact h x v w
  | add z z' hz hz' =>
    have ha : actObj.tmul k (M := actObj k M V) (z + z') w =
        actObj.tmul k (M := actObj k M V) z w + actObj.tmul k (M := actObj k M V) z' w :=
      TensorProduct.add_tmul z z' w
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- Two morphisms out of `M ⊗ V'`, where `V'` is a tensor product `V ⊗ W` of vector spaces,
agree when they agree on pure tensors. -/
theorem actObj_hom_ext_tensor {M : FGModuleCat.{w} A} {V W : FGModuleCat.{w} k}
    {X : FGModuleCat.{w} A} {φ ψ : actObj k M (V ⊗ W) ⟶ X}
    (h : ∀ (x : M) (v : V) (w : W),
      φ.hom.hom (actObj.tmul k (V := V ⊗ W) x (v ⊗ₜ[k] w)) =
        ψ.hom.hom (actObj.tmul k (V := V ⊗ W) x (v ⊗ₜ[k] w))) : φ = ψ := by
  refine actObj_hom_ext k fun x z => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : V ⊗[k] W, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul k (V := V ⊗ W) x (0 : V ⊗[k] W) = 0 := TensorProduct.tmul_zero _ x
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul v w => exact h x v w
  | add z z' hz hz' =>
    have ha : actObj.tmul k (V := V ⊗ W) x (z + z') =
        actObj.tmul k (V := V ⊗ W) x z + actObj.tmul k (V := V ⊗ W) x z' :=
      TensorProduct.tmul_add x z z'
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- Two morphisms out of `M ⊗ ((V₁ ⊗ V₂) ⊗ V₃)` agree when they agree on pure tensors. -/
theorem actObj_hom_ext_tensor₃ {M : FGModuleCat.{w} A} {V₁ V₂ V₃ : FGModuleCat.{w} k}
    {X : FGModuleCat.{w} A} {φ ψ : actObj k M ((V₁ ⊗ V₂) ⊗ V₃) ⟶ X}
    (h : ∀ (x : M) (v₁ : V₁) (v₂ : V₂) (v₃ : V₃),
      φ.hom.hom (actObj.tmul k (V := (V₁ ⊗ V₂) ⊗ V₃) x ((v₁ ⊗ₜ[k] v₂) ⊗ₜ[k] v₃)) =
        ψ.hom.hom (actObj.tmul k (V := (V₁ ⊗ V₂) ⊗ V₃) x ((v₁ ⊗ₜ[k] v₂) ⊗ₜ[k] v₃))) :
    φ = ψ := by
  refine actObj_hom_ext_tensor k fun x z v₃ => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : V₁ ⊗[k] V₂, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul k (V := (V₁ ⊗ V₂) ⊗ V₃) x ((0 : V₁ ⊗[k] V₂) ⊗ₜ[k] v₃) = 0 :=
      (congrArg (fun t => x ⊗ₜ[k] t) (TensorProduct.zero_tmul _ v₃)).trans
        (TensorProduct.tmul_zero _ x)
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul v₁ v₂ => exact h x v₁ v₂ v₃
  | add z z' hz hz' =>
    have ha : actObj.tmul k (V := (V₁ ⊗ V₂) ⊗ V₃) x ((z + z') ⊗ₜ[k] v₃) =
        actObj.tmul k (V := (V₁ ⊗ V₂) ⊗ V₃) x (z ⊗ₜ[k] v₃) +
          actObj.tmul k (V := (V₁ ⊗ V₂) ⊗ V₃) x (z' ⊗ₜ[k] v₃) :=
      (congrArg (fun t => x ⊗ₜ[k] t) (TensorProduct.add_tmul z z' v₃)).trans
        (TensorProduct.tmul_add x _ _)
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- Two morphisms out of `(M ⊗ (V ⊗ V')) ⊗ W` agree when they agree on pure tensors. -/
theorem actObj_hom_ext₂_tensor {M : FGModuleCat.{w} A} {V V' W : FGModuleCat.{w} k}
    {X : FGModuleCat.{w} A} {φ ψ : actObj k (actObj k M (V ⊗ V')) W ⟶ X}
    (h : ∀ (x : M) (v : V) (v' : V') (w : W),
      φ.hom.hom (actObj.tmul k (actObj.tmul k (V := V ⊗ V') x (v ⊗ₜ[k] v')) w) =
        ψ.hom.hom (actObj.tmul k (actObj.tmul k (V := V ⊗ V') x (v ⊗ₜ[k] v')) w)) :
    φ = ψ := by
  refine actObj_hom_ext₂ k fun x z w => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : V ⊗[k] V', z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul k (actObj.tmul k (V := V ⊗ V') x (0 : V ⊗[k] V')) w = 0 :=
      (congrArg (fun t : M ⊗[k] (V ⊗[k] V') => t ⊗ₜ[k] w) (TensorProduct.tmul_zero _ x)).trans
        (TensorProduct.zero_tmul _ w)
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul v v' => exact h x v v' w
  | add z z' hz hz' =>
    have ha : actObj.tmul k (actObj.tmul k (V := V ⊗ V') x (z + z')) w =
        actObj.tmul k (actObj.tmul k (V := V ⊗ V') x z) w +
          actObj.tmul k (actObj.tmul k (V := V ⊗ V') x z') w :=
      (congrArg (fun t : M ⊗[k] (V ⊗[k] V') => t ⊗ₜ[k] w) (TensorProduct.tmul_add x z z')).trans
        (TensorProduct.add_tmul _ _ w)
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- Two morphisms out of `(M ⊗ V) ⊗ (W ⊗ W')` agree when they agree on pure tensors. -/
theorem actObj_hom_ext_tensor₂ {M : FGModuleCat.{w} A} {V W W' : FGModuleCat.{w} k}
    {X : FGModuleCat.{w} A} {φ ψ : actObj k (actObj k M V) (W ⊗ W') ⟶ X}
    (h : ∀ (x : M) (v : V) (w : W) (w' : W'),
      φ.hom.hom (actObj.tmul k (V := W ⊗ W') (actObj.tmul k x v) (w ⊗ₜ[k] w')) =
        ψ.hom.hom (actObj.tmul k (V := W ⊗ W') (actObj.tmul k x v) (w ⊗ₜ[k] w'))) :
    φ = ψ := by
  refine actObj_hom_ext_tensor k fun z w w' => ?_
  obtain ⟨z', rfl⟩ : ∃ z' : M ⊗[k] V, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    have h0 : actObj.tmul k (M := actObj k M V) (V := W ⊗ W') (0 : M ⊗[k] V) (w ⊗ₜ[k] w') = 0 :=
      TensorProduct.zero_tmul _ _
    exact (congrArg φ.hom.hom h0).trans ((map_zero φ.hom.hom).trans
      ((map_zero ψ.hom.hom).symm.trans (congrArg ψ.hom.hom h0).symm))
  | tmul x v => exact h x v w w'
  | add z z' hz hz' =>
    have ha : actObj.tmul k (M := actObj k M V) (V := W ⊗ W') (z + z') (w ⊗ₜ[k] w') =
        actObj.tmul k (M := actObj k M V) (V := W ⊗ W') z (w ⊗ₜ[k] w') +
          actObj.tmul k (M := actObj k M V) (V := W ⊗ W') z' (w ⊗ₜ[k] w') :=
      TensorProduct.add_tmul z z' _
    exact (congrArg φ.hom.hom ha).trans ((map_add φ.hom.hom _ _).trans
      ((congrArg₂ (· + ·) hz hz').trans
        ((map_add ψ.hom.hom _ _).symm.trans (congrArg ψ.hom.hom ha).symm)))

/-- The tensor product of a morphism of `A`-modules and a linear map of vector spaces. -/
noncomputable def actHom {M M' : FGModuleCat.{w} A} {V V' : FGModuleCat.{w} k} (f : M ⟶ M')
    (g : V ⟶ V') : actObj k M V ⟶ actObj k M' V' :=
  haveI := finite_tensor k M V
  haveI := finite_tensor k M' V'
  FGModuleCat.ofHom (TensorProduct.AlgebraTensorModule.map f.hom.hom g.hom.hom)

/-- The tensor product of two morphisms on a pure tensor. -/
theorem actHom_tmul {M M' : FGModuleCat.{w} A} {V V' : FGModuleCat.{w} k} (f : M ⟶ M')
    (g : V ⟶ V') (x : M) (v : V) :
    (actHom k f g).hom.hom (actObj.tmul k x v) = actObj.tmul k (f.hom.hom x) (g.hom.hom v) :=
  rfl

/-- The associativity isomorphism `M ⊗ (V ⊗ W) ≅ (M ⊗ V) ⊗ W` of `A`-modules. -/
noncomputable def actAssocIso (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) :
    actObj k M (V ⊗ W) ≅ actObj k (actObj k M V) W :=
  haveI : Module.Finite A (M ⊗[k] (V ⊗[k] W)) := finite_tensor k M (V ⊗ W)
  haveI : Module.Finite A ((M ⊗[k] V) ⊗[k] W) := finite_tensor k (actObj k M V) W
  let i := LinearEquiv.toFGModuleCatIso
    (TensorProduct.AlgebraTensorModule.assoc k k A M V W).symm
  i

/-- The associativity isomorphism on a pure tensor. -/
theorem actAssocIso_hom_tmul (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) (x : M) (v : V)
    (w : W) :
    (actAssocIso k M V W).hom.hom.hom (actObj.tmul k (V := V ⊗ W) x (v ⊗ₜ[k] w)) =
      actObj.tmul k (actObj.tmul k x v) w := rfl

/-- The inverse of the associativity isomorphism on a pure tensor. -/
theorem actAssocIso_inv_tmul (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) (x : M) (v : V)
    (w : W) :
    (actAssocIso k M V W).inv.hom.hom (actObj.tmul k (actObj.tmul k x v) w) =
      actObj.tmul k (V := V ⊗ W) x (v ⊗ₜ[k] w) := rfl

/-- The unit isomorphism `M ⊗ k ≅ M` of `A`-modules. -/
noncomputable def actUnitIso (M : FGModuleCat.{w} A) :
    actObj k M (𝟙_ (FGModuleCat.{w} k)) ≅ M :=
  haveI : Module.Finite A (M ⊗[k] k) := finite_tensor k M (𝟙_ (FGModuleCat.{w} k))
  let i := LinearEquiv.toFGModuleCatIso (TensorProduct.AlgebraTensorModule.rid k A M)
  i

/-- The unit isomorphism on a pure tensor. -/
theorem actUnitIso_hom_tmul (M : FGModuleCat.{w} A) (x : M) (c : k) :
    (actUnitIso k M).hom.hom.hom (actObj.tmul k (V := 𝟙_ (FGModuleCat.{w} k)) x c) = c • x :=
  rfl

/-- The isomorphism `(M ⊗ V) ⊗ W ≅ (M ⊗ W) ⊗ V` of `A`-modules exchanging the two vector
spaces. -/
noncomputable def actSwapIso (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) :
    actObj k (actObj k M V) W ≅ actObj k (actObj k M W) V :=
  haveI : Module.Finite A ((M ⊗[k] V) ⊗[k] W) := finite_tensor k (actObj k M V) W
  haveI : Module.Finite A ((M ⊗[k] W) ⊗[k] V) := finite_tensor k (actObj k M W) V
  let i := LinearEquiv.toFGModuleCatIso
    (TensorProduct.AlgebraTensorModule.rightComm k k A M V W)
  i

/-- The exchange isomorphism on a pure tensor. -/
theorem actSwapIso_hom_tmul (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) (x : M) (v : V)
    (w : W) :
    (actSwapIso k M V W).hom.hom.hom (actObj.tmul k (actObj.tmul k x v) w) =
      actObj.tmul k (actObj.tmul k x w) v := rfl

/-- The inverse of the exchange isomorphism on a pure tensor. -/
theorem actSwapIso_inv_tmul (M : FGModuleCat.{w} A) (V W : FGModuleCat.{w} k) (x : M) (v : V)
    (w : W) :
    (actSwapIso k M V W).inv.hom.hom (actObj.tmul k (actObj.tmul k x w) v) =
      actObj.tmul k (actObj.tmul k x v) w := rfl

end ActObj

section RightAction

open ModuleCat

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

/-- Finite-dimensional vector spaces act from the right on the finitely generated modules
over a finite-dimensional algebra `A`, by `(M, V) ↦ M ⊗[k] V`. -/
@[reducible]
noncomputable def vectRightAction :
    MonoidalRightAction (FGModuleCat.{w} k) (FGModuleCat.{w} A) where
  actionObj M V := actObj k M V
  actionHomRight M _ _ g := actHom k (𝟙 M) g
  actionHomLeft f V := actHom k f (𝟙 V)
  actionHom f g := actHom k f g
  actionAssocIso M V W := actAssocIso k M V W
  actionUnitIso M := actUnitIso k M
  actionHom_def _ _ := actObj_hom_ext k fun _ _ => rfl
  actionHomRight_id _ _ := actObj_hom_ext k fun _ _ => rfl
  id_actionHomLeft _ _ := actObj_hom_ext k fun _ _ => rfl
  actionHom_comp _ _ _ _ := actObj_hom_ext k fun _ _ => rfl
  actionAssocIso_hom_naturality _ _ _ := actObj_hom_ext_tensor k fun _ _ _ => rfl
  actionUnitIso_hom_naturality f := actObj_hom_ext k fun x c =>
    map_smul f.hom.hom (algebraMap k A c) x
  actionHomRight_whiskerRight := by
    intros
    exact actObj_hom_ext_tensor k fun _ _ _ => rfl
  whiskerRight_actionHomLeft := by
    intros
    exact actObj_hom_ext_tensor k fun _ _ _ => rfl
  actionHom_associator _ _ _ _ := actObj_hom_ext_tensor₃ k fun _ _ _ _ => rfl
  actionHom_leftUnitor _ _ := actObj_hom_ext_tensor k fun x c v =>
    (TensorProduct.smul_tmul c x v).symm
  actionHom_rightUnitor _ _ := actObj_hom_ext_tensor k fun x v c =>
    TensorProduct.tmul_smul c x v

end RightAction

section LeftAction

open ModuleCat

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

/-- Finite-dimensional vector spaces act from the left on the finitely generated modules
over a finite-dimensional algebra `A`. The object `V ⊙ₗ M` is again `M ⊗[k] V`: the left
action is the right action `vectRightAction` read through the symmetry of the tensor
product of vector spaces, so that its associator
`M ⊗ (V ⊗ W) ≅ (M ⊗ W) ⊗ V` exchanges the two vector spaces. -/
@[reducible]
noncomputable def vectLeftAction :
    MonoidalLeftAction (FGModuleCat.{w} k) (FGModuleCat.{w} A) where
  actionObj V M := actObj k M V
  actionHomLeft f M := actHom k (𝟙 M) f
  actionHomRight V _ _ g := actHom k g (𝟙 V)
  actionHom f g := actHom k g f
  actionAssocIso V W M := actAssocIso k M V W ≪≫ actSwapIso k M V W
  actionUnitIso M := actUnitIso k M
  actionHom_def _ _ := actObj_hom_ext k fun _ _ => rfl
  actionHomRight_id _ _ := actObj_hom_ext k fun _ _ => rfl
  id_actionHomLeft _ _ := actObj_hom_ext k fun _ _ => rfl
  actionHom_comp _ _ _ _ := actObj_hom_ext k fun _ _ => rfl
  actionAssocIso_hom_naturality _ _ _ := actObj_hom_ext_tensor k fun _ _ _ => rfl
  actionUnitIso_hom_naturality f := actObj_hom_ext k fun x c =>
    map_smul f.hom.hom (algebraMap k A c) x
  whiskerLeft_actionHomLeft := by
    intros
    exact actObj_hom_ext_tensor k fun _ _ _ => rfl
  whiskerRight_actionHomLeft := by
    intros
    exact actObj_hom_ext_tensor k fun _ _ _ => rfl
  associator_actionHom _ _ _ _ := actObj_hom_ext_tensor₃ k fun _ _ _ _ => rfl
  leftUnitor_actionHom _ _ := actObj_hom_ext_tensor k fun x c v =>
    TensorProduct.tmul_smul c x v
  rightUnitor_actionHom _ _ := actObj_hom_ext_tensor k fun x v c =>
    (TensorProduct.smul_tmul c x v).symm

end LeftAction

section Bilinear

open ModuleCat

variable (k : Type w) [Field k] (A : Type w) [Ring A] [Algebra k A] [Module.Finite k A]

attribute [local instance] vectRightAction vectLeftAction

/-- Tensoring with a fixed finite-dimensional vector space is an additive, `k`-linear and
right exact endofunctor of the finitely generated `A`-modules. -/
theorem isRightExactLinear_actionRight (V : FGModuleCat.{w} k) :
    IsRightExactLinear k (MonoidalRightAction.actionRight (FGModuleCat.{w} A) V) := by
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hadd : (MonoidalRightAction.actionRight (FGModuleCat.{w} A) V).Additive := by
    refine ⟨fun {M M' f f'} => actObj_hom_ext k fun x v => ?_⟩
    exact TensorProduct.add_tmul (f.hom.hom x) (f'.hom.hom x) v
  refine ⟨hadd, ⟨fun {M M'} f c => actObj_hom_ext k fun x v => ?_⟩, ?_⟩
  · exact (TensorProduct.smul_tmul' c (f.hom.hom x) v).symm
  · refine preservesFiniteColimits_of_exact _ fun {M M' M''} r p hex hs => ⟨?_, ?_⟩
    · exact rTensor_exact V (f := r.hom.hom.restrictScalars k)
        (g := p.hom.hom.restrictScalars k) hex hs
    · exact LinearMap.rTensor_surjective V (g := p.hom.hom.restrictScalars k) hs

/-- Tensoring a fixed finitely generated `A`-module with finite-dimensional vector spaces is
an additive, `k`-linear and right exact functor. -/
theorem isRightExactLinear_actionLeft (M : FGModuleCat.{w} A) :
    IsRightExactLinear k (MonoidalRightAction.actionLeft (FGModuleCat.{w} k) M) := by
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hadd : (MonoidalRightAction.actionLeft (FGModuleCat.{w} k) M).Additive := by
    refine ⟨fun {V V' g g'} => actObj_hom_ext k fun x v => ?_⟩
    exact TensorProduct.tmul_add x (g.hom.hom v) (g'.hom.hom v)
  refine ⟨hadd, ⟨fun {V V'} g c => actObj_hom_ext k fun x v => ?_⟩, ?_⟩
  · exact TensorProduct.tmul_smul c x (g.hom.hom v)
  · refine preservesFiniteColimits_of_exact _ fun {V V' V''} r p hex hs => ⟨?_, ?_⟩
    · exact lTensor_exact M (f := r.hom.hom) (g := p.hom.hom) hex hs
    · exact LinearMap.lTensor_surjective M (g := p.hom.hom) hs

/-- The right action of finite-dimensional vector spaces on finitely generated `A`-modules
is right exact and `k`-linear in each variable. -/
theorem isRightExactBilinear_vectRightAction :
    IsRightExactBilinear k
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) (FGModuleCat.{w} A)) :=
  ⟨isRightExactLinear_actionRight k A, isRightExactLinear_actionLeft k A⟩

/-- The left action of finite-dimensional vector spaces on finitely generated `A`-modules
is right exact and `k`-linear in each variable. -/
theorem isRightExactBilinear_vectLeftAction :
    IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) (FGModuleCat.{w} A)) :=
  ⟨isRightExactLinear_actionRight k A, isRightExactLinear_actionLeft k A⟩

end Bilinear

end TensorCat.FiniteModules
