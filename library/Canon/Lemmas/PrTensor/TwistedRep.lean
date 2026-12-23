/-
Representations of a commutative monoid on vector spaces as a braided tensor category in the
presentable setting, with a braiding twisted by two involutions of the monoid.
-/
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.ProdBraided
import Mathlib.Algebra.Group.Int.Units
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Representations with a twisted braiding

For a monoid `G`, the representations of `G` on vector spaces over a field `k` form the
category `Action (ModuleCat k) G`, with the tensor product of representations.

* `PrTensorLemmas.isPrTensor_action`: it is a tensor category in the presentable setting.
* `PrTensorLemmas.twistedBraiding hg hh`: for `G` commutative, two elements `g`, `h` with
  `g * g = 1` and `h * h = 1`, and `2` invertible in `k`, the flip precomposed with the operator
  `½(1 + g ⊗ 1 + 1 ⊗ h − g ⊗ h)` is a braiding. On two characters `χ`, `ψ` it is the flip times
  `½(1 + χ g + ψ h − χ g ψ h)`, so it need not be symmetric.
* `PrTensorLemmas.kleinBraiding k`: the case `G = ℤˣ × ℤˣ`, `g = (-1, 1)`, `h = (1, -1)`,
  which is not symmetric (`PrTensorLemmas.kleinBraiding_not_symmetric`).
* `PrTensorLemmas.trivialFunctor k G`, `PrTensorLemmas.trivTensor k G`: vector spaces with
  the trivial action, and the functor `(V, x) ↦ V ⊗ x`. Trivial representations have trivial
  double braiding with every representation, so that this functor carries the pairs of a flip
  and a twisted braiding to the twisted braiding (`PrTensorLemmas.isProdBraided_trivTensor`).
* `PrTensorLemmas.exists_not_iso_coproduct_unit_action`: if `G` is not trivial, some
  representation is not a coproduct of copies of the unit representation.
-/

open TensorProduct

universe u

namespace PrTensorLemmas

section Linear

variable {k : Type*} [Field k]
variable {M N P M' N' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup P] [Module k P] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- The flip `m ⊗ n ↦ n ⊗ m` of a tensor product of two vector spaces with endomorphisms
`γ` and `η`, precomposed with the operator `½(1 + γ ⊗ 1 + 1 ⊗ η − γ ⊗ η)`. -/
noncomputable def twistedFlipₗ (γ : M →ₗ[k] M) (η : N →ₗ[k] N) : M ⊗[k] N →ₗ[k] N ⊗[k] M :=
  (TensorProduct.comm k M N).toLinearMap ∘ₗ
    ((2 : k)⁻¹ • (LinearMap.id + γ.rTensor N + η.lTensor M - TensorProduct.map γ η))

/-- The twisted flip on pure tensors. -/
@[simp]
theorem twistedFlipₗ_tmul (γ : M →ₗ[k] M) (η : N →ₗ[k] N) (m : M) (n : N) :
    twistedFlipₗ γ η (m ⊗ₜ[k] n) =
      (2 : k)⁻¹ • (n ⊗ₜ[k] m + n ⊗ₜ[k] γ m + η n ⊗ₜ[k] m - η n ⊗ₜ[k] γ m) := by
  simp [twistedFlipₗ]

/-- For involutions `γ` and `η`, the twisted flip of `η`, `γ` is inverse to the twisted flip of
`γ`, `η`. -/
theorem twistedFlipₗ_comp_twistedFlipₗ [NeZero (2 : k)] {γ : M →ₗ[k] M} {η : N →ₗ[k] N}
    (hγ : γ ∘ₗ γ = LinearMap.id) (hη : η ∘ₗ η = LinearMap.id) :
    twistedFlipₗ η γ ∘ₗ twistedFlipₗ γ η = LinearMap.id := by
  have hγ' : ∀ m, γ (γ m) = m := fun m => congrArg (fun φ => φ m) hγ
  have hη' : ∀ n, η (η n) = n := fun n => congrArg (fun φ => φ n) hη
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, twistedFlipₗ_tmul, map_smul, map_add, map_sub, hγ', hη',
    LinearMap.id_apply]
  match_scalars <;> field_simp <;> ring

/-- The twisted flip is natural in linear maps commuting with the endomorphisms. -/
theorem twistedFlipₗ_naturality {γ : M →ₗ[k] M} {γ' : M' →ₗ[k] M'} {η : N →ₗ[k] N}
    {η' : N' →ₗ[k] N'} (f : M →ₗ[k] M') (f' : N →ₗ[k] N') (hf : f ∘ₗ γ = γ' ∘ₗ f)
    (hf' : f' ∘ₗ η = η' ∘ₗ f') :
    twistedFlipₗ γ' η' ∘ₗ TensorProduct.map f f' = TensorProduct.map f' f ∘ₗ twistedFlipₗ γ η := by
  have h₁ : ∀ m, f (γ m) = γ' (f m) := fun m => congrArg (fun φ => φ m) hf
  have h₂ : ∀ n, f' (η n) = η' (f' n) := fun n => congrArg (fun φ => φ n) hf'
  refine TensorProduct.ext' fun x y => ?_
  simp only [LinearMap.comp_apply, twistedFlipₗ_tmul, map_smul, map_add, map_sub,
    TensorProduct.map_tmul, h₁, h₂]

/-- The first hexagon identity for the twisted flip, `γ` being an involution. -/
theorem twistedFlipₗ_hexagon_forward [NeZero (2 : k)] {γ : M →ₗ[k] M} (η : N →ₗ[k] N)
    (θ : P →ₗ[k] P) (hγ : γ ∘ₗ γ = LinearMap.id) :
    (TensorProduct.assoc k N P M).toLinearMap ∘ₗ twistedFlipₗ γ (TensorProduct.map η θ) ∘ₗ
        (TensorProduct.assoc k M N P).toLinearMap =
      (twistedFlipₗ γ θ).lTensor N ∘ₗ (TensorProduct.assoc k N M P).toLinearMap ∘ₗ
        (twistedFlipₗ γ η).rTensor P := by
  have hγ' : ∀ m, γ (γ m) = m := fun m => congrArg (fun φ => φ m) hγ
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    twistedFlipₗ_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    map_smul, map_add, map_sub, hγ', ← smul_tmul', tmul_smul, add_tmul, tmul_add, sub_tmul,
    tmul_sub]
  match_scalars <;> field_simp <;> ring

/-- The second hexagon identity for the twisted flip, `θ` being an involution. -/
theorem twistedFlipₗ_hexagon_reverse [NeZero (2 : k)] (γ : M →ₗ[k] M) (η : N →ₗ[k] N)
    {θ : P →ₗ[k] P} (hθ : θ ∘ₗ θ = LinearMap.id) :
    (TensorProduct.assoc k P M N).symm.toLinearMap ∘ₗ twistedFlipₗ (TensorProduct.map γ η) θ ∘ₗ
        (TensorProduct.assoc k M N P).symm.toLinearMap =
      (twistedFlipₗ γ θ).rTensor N ∘ₗ (TensorProduct.assoc k M P N).symm.toLinearMap ∘ₗ
        (twistedFlipₗ η θ).lTensor M := by
  have hθ' : ∀ m, θ (θ m) = m := fun m => congrArg (fun φ => φ m) hθ
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext_threefold' fun x y z => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    twistedFlipₗ_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
    map_smul, map_add, map_sub, hθ', ← smul_tmul', tmul_smul, add_tmul, tmul_add, sub_tmul,
    tmul_sub]
  match_scalars <;> field_simp <;> ring

/-- With the identity on the first factor the twisted flip is the flip. -/
theorem twistedFlipₗ_id_left [NeZero (2 : k)] (η : N →ₗ[k] N) :
    twistedFlipₗ (LinearMap.id : M →ₗ[k] M) η = (TensorProduct.comm k M N).toLinearMap := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext' fun x y => ?_
  simp only [twistedFlipₗ_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  match_scalars <;> field_simp <;> ring

/-- With the identity on the second factor the twisted flip is the flip. -/
theorem twistedFlipₗ_id_right [NeZero (2 : k)] (γ : M →ₗ[k] M) :
    twistedFlipₗ γ (LinearMap.id : N →ₗ[k] N) = (TensorProduct.comm k M N).toLinearMap := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  refine TensorProduct.ext' fun x y => ?_
  simp only [twistedFlipₗ_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  match_scalars <;> field_simp <;> ring

/-- The composite of two twisted flips on a vector `x` with `γ x = -x`, `η x = x` and a
vector `y` with `γ' y = y`, `η' y = -y` is `-1`. -/
theorem twistedFlipₗ_twistedFlipₗ_tmul_of_neg [NeZero (2 : k)] {γ η : M →ₗ[k] M}
    {γ' η' : N →ₗ[k] N} {x : M} {y : N} (hx : γ x = -x) (hx' : η x = x) (hy : γ' y = y)
    (hy' : η' y = -y) :
    twistedFlipₗ γ' η (twistedFlipₗ γ η' (x ⊗ₜ[k] y)) = -(x ⊗ₜ[k] y) := by
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  simp only [twistedFlipₗ_tmul, hx, hy', map_smul, map_add, map_sub, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, map_neg, hx', hy]
  match_scalars
  field_simp
  ring

end Linear

section Action

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] {G : Type*} [CommMonoid G]

/-- An element `g` with `g * g = 1` acts as an involution on every representation. -/
theorem ρ_comp_ρ_self (X : Action (ModuleCat.{u} k) G) {g : G} (hg : g * g = 1) :
    (X.ρ g).hom ∘ₗ (X.ρ g).hom = LinearMap.id := by
  have h : X.ρ g ≫ X.ρ g = 𝟙 X.V := by
    have := X.ρ.map_mul g g
    rw [hg, map_one] at this
    exact this.symm
  exact congrArg ModuleCat.Hom.hom h

/-- The actions of two elements of a commutative monoid on a representation commute. -/
theorem ρ_comp_ρ_comm (X : Action (ModuleCat.{u} k) G) (a b : G) :
    (X.ρ a).hom ∘ₗ (X.ρ b).hom = (X.ρ b).hom ∘ₗ (X.ρ a).hom := by
  have h : X.ρ b ≫ X.ρ a = X.ρ a ≫ X.ρ b := by
    have h₁ := X.ρ.map_mul a b
    have h₂ := X.ρ.map_mul b a
    rw [mul_comm b a] at h₂
    exact h₁.symm.trans h₂
  exact congrArg ModuleCat.Hom.hom h

/-- The twisted braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` of two representations of a commutative
monoid `G` with two involutions `g` and `h`: the flip precomposed with the operator
`½(1 + g ⊗ 1 + 1 ⊗ h − g ⊗ h)`. -/
noncomputable def twistedBraid [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    (X Y : Action (ModuleCat.{u} k) G) : X ⊗ Y ≅ Y ⊗ X :=
  Action.mkIso
    { hom := ModuleCat.ofHom (twistedFlipₗ (X.ρ g).hom (Y.ρ h).hom)
      inv := ModuleCat.ofHom (twistedFlipₗ (Y.ρ h).hom (X.ρ g).hom)
      hom_inv_id := ModuleCat.hom_ext
        (twistedFlipₗ_comp_twistedFlipₗ (ρ_comp_ρ_self X hg) (ρ_comp_ρ_self Y hh))
      inv_hom_id := ModuleCat.hom_ext
        (twistedFlipₗ_comp_twistedFlipₗ (ρ_comp_ρ_self Y hh) (ρ_comp_ρ_self X hg)) }
    (fun a => ModuleCat.hom_ext
      (twistedFlipₗ_naturality (X.ρ a).hom (Y.ρ a).hom (ρ_comp_ρ_comm X a g)
        (ρ_comp_ρ_comm Y a h)))

/-- The twisted braiding of the category of representations of a commutative monoid `G` with
two involutions `g` and `h`, over a field in which `2` is invertible. -/
@[instance_reducible]
noncomputable def twistedBraiding [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1) :
    BraidedCategory (Action (ModuleCat.{u} k) G) where
  braiding := twistedBraid hg hh
  braiding_naturality_right X {Y Z} f := Action.Hom.ext <| ModuleCat.hom_ext <|
    twistedFlipₗ_naturality (γ := (X.ρ g).hom) (γ' := (X.ρ g).hom) LinearMap.id f.hom.hom rfl
      (congrArg ModuleCat.Hom.hom (f.comm h))
  braiding_naturality_left {X Y} f Z := Action.Hom.ext <| ModuleCat.hom_ext <|
    twistedFlipₗ_naturality (η := (Z.ρ h).hom) (η' := (Z.ρ h).hom) f.hom.hom LinearMap.id
      (congrArg ModuleCat.Hom.hom (f.comm g)) rfl
  hexagon_forward X Y Z := by
    ext : 1
    simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerLeft_hom,
      Action.whiskerRight_hom]
    exact ModuleCat.hom_ext
      (twistedFlipₗ_hexagon_forward (Y.ρ h).hom (Z.ρ h).hom (ρ_comp_ρ_self X hg))
  hexagon_reverse X Y Z := by
    ext : 1
    simp only [Action.comp_hom, Action.associator_inv_hom, Action.whiskerLeft_hom,
      Action.whiskerRight_hom]
    exact ModuleCat.hom_ext
      (twistedFlipₗ_hexagon_reverse (X.ρ g).hom (Y.ρ g).hom (ρ_comp_ρ_self Z hh))

end Action

section Presentable

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The category of representations of a monoid on vector spaces is locally presentable. -/
theorem isLocallyPresentable_action :
    IsLocallyPresentable.{u} (Action (ModuleCat.{u} k) G) := by
  have := isLocallyPresentable_moduleCat k
  have h₁ : IsLocallyPresentable.{u} ((AsSmall.{u} (SingleObj G))ᵒᵖᵒᵖ ⥤ ModuleCat.{u} k) :=
    inferInstance
  have e : ((AsSmall.{u} (SingleObj G))ᵒᵖᵒᵖ ⥤ ModuleCat.{u} k) ≌ Action (ModuleCat.{u} k) G :=
    ((opOpEquivalence (AsSmall.{u} (SingleObj G))).congrLeft.trans
      (AsSmall.equiv (C := SingleObj G)).congrLeft.symm).trans
      (Action.functorCategoryEquivalence (ModuleCat.{u} k) G).symm
  exact e.isLocallyPresentable

/-- The category of representations of a monoid on vector spaces, with the tensor product of
representations, is a tensor category in the presentable setting. -/
theorem isPrTensor_action : PrTensor.IsPrTensor k (Action (ModuleCat.{u} k) G) where
  locallyPresentable := isLocallyPresentable_action k G
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  preservesColimits_tensorLeft X := by
    have := PrTensor.preservesColimits_tensorLeft_moduleCat k X.V
    refine Action.preservesColimitsOfSize_of_preserves _ ?_
    exact (inferInstance :
      PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) G ⋙ tensorLeft X.V))
  preservesColimits_tensorRight X := by
    have := PrTensor.preservesColimits_tensorRight_moduleCat k X.V
    refine Action.preservesColimitsOfSize_of_preserves _ ?_
    exact (inferInstance :
      PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) G ⋙ tensorRight X.V))

end Presentable

section Characters

open CategoryTheory MonoidalCategory

variable {k : Type u} [Field k] {G : Type*} [CommMonoid G]

/-- The one-dimensional representation on which `a : G` acts as the scalar `χ a`. -/
noncomputable abbrev charRep (χ : G →* k) : Action (ModuleCat.{u} k) G where
  V := ModuleCat.of k k
  ρ :=
    { toFun a := ModuleCat.ofHom (χ a • LinearMap.id)
      map_one' := by
        rw [map_one, one_smul]
        rfl
      map_mul' a b := by
        rw [map_mul, End.mul_def]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        simp [mul_assoc] }

/-- The action of `a` on the representation of a character `χ` is multiplication by `χ a`. -/
theorem charRep_ρ_apply (χ : G →* k) (a : G) (x : k) :
    ((charRep χ).ρ a).hom x = χ a * x :=
  rfl

/-- The twisted braiding on pure tensors. -/
theorem twistedBraid_hom_tmul [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    (X Y : Action (ModuleCat.{u} k) G) (x : X.V) (y : Y.V) :
    (twistedBraid (k := k) hg hh X Y).hom.hom.hom (x ⊗ₜ[k] y) =
      (2 : k)⁻¹ • (y ⊗ₜ[k] x + y ⊗ₜ[k] (X.ρ g).hom x +
        (Y.ρ h).hom y ⊗ₜ[k] x - (Y.ρ h).hom y ⊗ₜ[k] (X.ρ g).hom x) :=
  twistedFlipₗ_tmul _ _ x y

/-- The twisted braiding of the representations of two characters `χ` and `ψ` is the flip
times the scalar `½(1 + χ g + ψ h − χ g ψ h)`. -/
theorem twistedBraid_charRep [NeZero (2 : k)] {g h : G} (hg : g * g = 1) (hh : h * h = 1)
    (χ ψ : G →* k) (x y : k) :
    (twistedBraid (k := k) hg hh (charRep χ) (charRep ψ)).hom.hom.hom (x ⊗ₜ[k] y) =
      ((2 : k)⁻¹ * (1 + χ g + ψ h - χ g * ψ h)) • (y ⊗ₜ[k] x) := by
  have e₁ : y ⊗ₜ[k] (χ g * x) = χ g • (y ⊗ₜ[k] x) := by
    rw [← smul_eq_mul, TensorProduct.tmul_smul]
  have e₂ : (ψ h * y) ⊗ₜ[k] x = ψ h • (y ⊗ₜ[k] x) := by
    rw [← smul_eq_mul, TensorProduct.smul_tmul']
  have e₃ : (ψ h * y) ⊗ₜ[k] (χ g * x) = (χ g * ψ h) • (y ⊗ₜ[k] x) := by
    rw [← smul_eq_mul, ← smul_eq_mul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul]
  rw [twistedBraid_hom_tmul, charRep_ρ_apply, charRep_ρ_apply, e₁, e₂, e₃]
  module

/-- The vector `1 ⊗ 1` of `k ⊗ k` is not zero. -/
theorem tmul_one_one_ne_zero : (1 : k) ⊗ₜ[k] (1 : k) ≠ 0 := by
  intro h
  have h' : TensorProduct.lid k k ((1 : k) ⊗ₜ[k] (1 : k)) = TensorProduct.lid k k 0 := by rw [h]
  rw [TensorProduct.lid_tmul, map_zero, one_smul] at h'
  exact one_ne_zero h'

/-- Two characters whose twisted braidings do not compose to the identity: the twisted
braiding is not symmetric. -/
theorem twistedBraid_charRep_comp_ne_id [NeZero (2 : k)] {g h : G} (hg : g * g = 1)
    (hh : h * h = 1) (χ ψ : G →* k)
    (hχψ : (1 + χ g + ψ h - χ g * ψ h) * (1 + ψ g + χ h - ψ g * χ h) ≠ 4) :
    (twistedBraid (k := k) hg hh (charRep χ) (charRep ψ)).hom ≫
      (twistedBraid (k := k) hg hh (charRep ψ) (charRep χ)).hom ≠ 𝟙 _ := by
  intro H
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  have H₁ := congrArg Action.Hom.hom H
  rw [Action.comp_hom, Action.id_hom] at H₁
  have H₂ := congrArg ModuleCat.Hom.hom H₁
  rw [ModuleCat.hom_comp, ModuleCat.hom_id] at H₂
  have key₁ := twistedBraid_charRep hg hh χ ψ 1 1
  have key₂ := twistedBraid_charRep hg hh ψ χ 1 1
  have H₃ := LinearMap.congr_fun H₂ ((1 : k) ⊗ₜ[k] (1 : k))
  rw [LinearMap.comp_apply, LinearMap.id_apply] at H₃
  rw [key₁, map_smul, key₂, smul_smul] at H₃
  have h0 := smul_left_injective k (tmul_one_one_ne_zero (k := k)) (a₁ := _) (a₂ := 1)
    (by simpa using H₃)
  apply hχψ
  field_simp at h0
  linear_combination h0

end Characters

section Trivial

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The functor sending a vector space to itself with the trivial action of `G`. -/
@[simps]
def trivialFunctor : ModuleCat.{u} k ⥤ Action (ModuleCat.{u} k) G where
  obj V := ⟨V, 1⟩
  map f := ⟨f, fun _ => by
    change 𝟙 _ ≫ f = f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]⟩

instance : (trivialFunctor k G).Additive where

instance : (trivialFunctor k G).Linear k where

/-- The trivial-action functor is monoidal, with identities as structure morphisms. -/
instance : (trivialFunctor k G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso := fun X Y => Action.mkIso (Iso.refl _) (fun a => by
        change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        simp)
      μIso_hom_natural_left := fun {X Y} f X' => by
        ext : 1
        change f ▷ X' ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ X'
        simp
      μIso_hom_natural_right := fun {X Y} X' f => by
        ext : 1
        change X' ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ X' ◁ f
        simp
      associativity := fun X Y Z => by
        ext : 1
        simp only [Action.comp_hom, Action.associator_hom_hom, Action.whiskerRight_hom,
          Action.whiskerLeft_hom]
        change (𝟙 (X ⊗ Y) ▷ Z) ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        ext : 1
        simp only [Action.comp_hom, Action.leftUnitor_hom_hom, Action.whiskerRight_hom]
        change (λ_ X).hom = 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        ext : 1
        simp only [Action.comp_hom, Action.rightUnitor_hom_hom, Action.whiskerLeft_hom]
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

/-- The trivial-action functor is cocontinuous linear. -/
theorem isCocontinuousLinear_trivialFunctor :
    PrTensor.IsCocontinuousLinear k (trivialFunctor k G) := by
  refine ⟨inferInstance, inferInstance, Action.preservesColimitsOfSize_of_preserves _ ?_⟩
  exact (inferInstance : PreservesColimitsOfSize.{u, u} (𝟭 (ModuleCat.{u} k)))

/-- The functor `(V, x) ↦ V ⊗ x` from pairs of a vector space and a representation to
representations, the group acting on the second factor only. -/
noncomputable def trivTensor :
    ModuleCat.{u} k × Action (ModuleCat.{u} k) G ⥤ Action (ModuleCat.{u} k) G :=
  (trivialFunctor k G).prod (𝟭 (Action (ModuleCat.{u} k) G)) ⋙
    tensor (Action (ModuleCat.{u} k) G)

/-- The functor `(V, x) ↦ V ⊗ x` is monoidal: the tensorator exchanges the two middle factors
by the flip. -/
noncomputable instance : (trivTensor k G).Monoidal :=
  inferInstanceAs (((trivialFunctor k G).prod (𝟭 (Action (ModuleCat.{u} k) G)) ⋙
    tensor (Action (ModuleCat.{u} k) G)).Monoidal)

/-- The functor `(V, x) ↦ V ⊗ x` is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_curry_trivTensor :
    PrTensor.IsCocontinuousBilinear k (Functor.curry.obj (trivTensor k G)) := by
  have hC := (isPrTensor_action k G).isCocontinuousBilinear_curriedTensor
  refine ⟨fun V => ?_, fun x => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hC.1 ((trivialFunctor k G).obj V)
    let e : (curriedTensor (Action (ModuleCat.{u} k) G)).obj ((trivialFunctor k G).obj V) ≅
        (Functor.curry.obj (trivTensor k G)).obj V :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
        simp [trivTensor])
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
  · obtain ⟨h₁, h₂, h₃⟩ := (isCocontinuousLinear_trivialFunctor k G).comp k (hC.2 x)
    let e : trivialFunctor k G ⋙ (curriedTensor (Action (ModuleCat.{u} k) G)).flip.obj x ≅
        (Functor.curry.obj (trivTensor k G)).flip.obj x :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
        simp [trivTensor])
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

/-- The isomorphism `k ⊗ x ≅ x`, natural in the representation `x`. -/
noncomputable def trivTensorUnitIso :
    (Functor.curry.obj (trivTensor k G)).obj (ModuleCat.of k k) ≅
      𝟭 (Action (ModuleCat.{u} k) G) :=
  NatIso.ofComponents
    (fun x => Action.mkIso (λ_ x.V) (fun a => by
      change (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ x.ρ a) ≫ (λ_ x.V).hom = (λ_ x.V).hom ≫ x.ρ a
      simp))
    (fun {x y} f => by
      ext : 1
      change (𝟙 (𝟙_ (ModuleCat.{u} k)) ⊗ₘ f.hom) ≫ (λ_ y.V).hom = (λ_ x.V).hom ≫ f.hom
      simp)

end Trivial

section TrivialTwisted

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type u) [Field k] {G : Type} [CommMonoid G] [NeZero (2 : k)] {g h : G}
  (hg : g * g = 1) (hh : h * h = 1)

/-- The twisted braiding of a representation with a trivial representation is the flip. -/
theorem twistedBraid_trivialFunctor_right (x : Action (ModuleCat.{u} k) G)
    (V : ModuleCat.{u} k) :
    (twistedBraid (k := k) hg hh x ((trivialFunctor k G).obj V)).hom.hom = (β_ x.V V).hom :=
  ModuleCat.hom_ext (twistedFlipₗ_id_right _)

/-- The twisted braiding of a trivial representation with a representation is the flip. -/
theorem twistedBraid_trivialFunctor_left (V : ModuleCat.{u} k)
    (x : Action (ModuleCat.{u} k) G) :
    (twistedBraid (k := k) hg hh ((trivialFunctor k G).obj V) x).hom.hom = (β_ V x.V).hom :=
  ModuleCat.hom_ext (twistedFlipₗ_id_left _)

/-- For the twisted braiding, the double braiding of a trivial representation with any
representation is the identity. -/
theorem twistedBraid_trivialFunctor_comp (V : ModuleCat.{u} k)
    (x : Action (ModuleCat.{u} k) G) :
    (twistedBraid (k := k) hg hh ((trivialFunctor k G).obj V) x).hom ≫
      (twistedBraid (k := k) hg hh x ((trivialFunctor k G).obj V)).hom = 𝟙 _ := by
  ext : 1
  rw [Action.comp_hom, twistedBraid_trivialFunctor_left, twistedBraid_trivialFunctor_right,
    Action.id_hom]
  exact SymmetricCategory.symmetry V x.V

/-- The trivial-action functor is braided for the twisted braiding of representations. -/
@[instance_reducible]
noncomputable def trivialFunctorBraided :
    letI : BraidedCategory (Action (ModuleCat.{u} k) G) := twistedBraiding hg hh
    (trivialFunctor k G).Braided :=
  letI : BraidedCategory (Action (ModuleCat.{u} k) G) := twistedBraiding hg hh
  { braided := fun V W => by
      ext : 1
      change (𝟙 (V ⊗ W) : V ⊗ W ⟶ V ⊗ W) ≫ (β_ V W).hom =
        (twistedBraid (k := k) hg hh ((trivialFunctor k G).obj V)
          ((trivialFunctor k G).obj W)).hom.hom ≫ 𝟙 (W ⊗ V)
      rw [twistedBraid_trivialFunctor_left, Category.id_comp]
      exact (Category.comp_id _).symm }

/-- The monoidal structure of the functor `(V, x) ↦ V ⊗ x` whose tensorator exchanges the two
middle factors by the twisted braiding. -/
@[instance_reducible]
noncomputable def trivTensorMonoidal : (trivTensor k G).Monoidal :=
  letI : BraidedCategory (Action (ModuleCat.{u} k) G) := twistedBraiding hg hh
  inferInstanceAs (((trivialFunctor k G).prod (𝟭 (Action (ModuleCat.{u} k) G)) ⋙
    tensor (Action (ModuleCat.{u} k) G)).Monoidal)

/-- The functor `(V, x) ↦ V ⊗ x` carries the pairs of the flip of two vector spaces and the
twisted braiding of two representations to the twisted braiding. -/
theorem isProdBraided_trivTensor :
    letI : BraidedCategory (Action (ModuleCat.{u} k) G) := twistedBraiding hg hh
    letI : (trivTensor k G).Monoidal := trivTensorMonoidal k hg hh
    TensorCat.IsProdBraided (trivTensor k G) := by
  let _ : BraidedCategory (Action (ModuleCat.{u} k) G) := twistedBraiding hg hh
  let _ : (trivialFunctor k G).Braided := trivialFunctorBraided k hg hh
  exact (TensorCat.prod_comp_tensor_braiding_iff (trivialFunctor k G)
    (𝟭 (Action (ModuleCat.{u} k) G))).2 fun V x => twistedBraid_trivialFunctor_comp k hg hh V x

end TrivialTwisted

section Regular

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The representation of `G` on the functions `G → k` by right translation of the
argument: `(a • f) x = f (x * a)`. -/
noncomputable def functionRep : Action (ModuleCat.{u} k) G where
  V := ModuleCat.of k (G → k)
  ρ :=
    { toFun a := ModuleCat.ofHom (LinearMap.funLeft k k fun x => x * a)
      map_one' := by
        refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun x => ?_)
        simp [LinearMap.funLeft_apply]
      map_mul' a b := by
        refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun x => ?_)
        simp [End.mul_def, LinearMap.funLeft_apply, mul_assoc] }

/-- The action on functions translates the argument on the right. -/
theorem functionRep_ρ_apply (a : G) (f : G → k) (x : G) :
    ((functionRep k G).ρ a).hom f x = f (x * a) :=
  rfl

variable {k G}

/-- On a coproduct of copies of the unit representation every element acts as the
identity. -/
theorem ρ_eq_id_of_isColimit_cofan_unit {ι : Type u}
    (c : Cofan fun _ : ι => 𝟙_ (Action (ModuleCat.{u} k) G)) (hc : IsColimit c) (a : G) :
    c.pt.ρ a = 𝟙 c.pt.V := by
  have hc' := isColimitOfPreserves (Action.forget (ModuleCat.{u} k) G) hc
  refine hc'.hom_ext fun j => ?_
  exact ((c.ι.app j).comm a).symm.trans ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- If `G` has an element other than `1`, some representation of `G` is not a coproduct of
copies of the unit representation. -/
theorem exists_not_iso_coproduct_unit_action {a : G} (ha : a ≠ 1) :
    ∃ x : Action (ModuleCat.{u} k) G, ¬ ∃ (ι : Type u)
      (c : Cofan fun _ : ι => 𝟙_ (Action (ModuleCat.{u} k) G)),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ x) := by
  classical
  refine ⟨functionRep k G, ?_⟩
  rintro ⟨ι, c, ⟨hc⟩, ⟨φ⟩⟩
  have h₁ := φ.hom.comm a
  rw [ρ_eq_id_of_isColimit_cofan_unit c hc a, Category.id_comp] at h₁
  have h₂ : (functionRep k G).ρ a = 𝟙 _ :=
    (cancel_epi φ.hom.hom).1 (h₁.symm.trans (Category.comp_id _).symm)
  have h₃ : ((functionRep k G).ρ a).hom (Pi.single (1 : G) (1 : k)) 1 =
      (Pi.single (1 : G) (1 : k) : G → k) 1 := by
    rw [h₂]
    rfl
  rw [functionRep_ρ_apply, one_mul, Pi.single_eq_same, Pi.single_eq_of_ne ha] at h₃
  exact zero_ne_one h₃

end Regular

section Klein

open CategoryTheory MonoidalCategory

variable (k : Type u) [Field k]

/-- The braiding of the category of representations of the Klein four-group `ℤˣ × ℤˣ`
twisted by the generators `(-1, 1)` and `(1, -1)`: the flip precomposed with
`½(1 + (-1, 1) ⊗ 1 + 1 ⊗ (1, -1) − (-1, 1) ⊗ (1, -1))`. -/
@[instance_reducible]
noncomputable def kleinBraiding [NeZero (2 : k)] :
    BraidedCategory (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :=
  twistedBraiding (g := (-1, 1)) (h := (1, -1)) (by decide) (by decide)

/-- The sign character of the first factor of `ℤˣ × ℤˣ`. -/
def kleinChar₁ : ℤˣ × ℤˣ →* k :=
  ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ)).comp (MonoidHom.fst ℤˣ ℤˣ)

/-- The sign character of the second factor of `ℤˣ × ℤˣ`. -/
def kleinChar₂ : ℤˣ × ℤˣ →* k :=
  ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ)).comp (MonoidHom.snd ℤˣ ℤˣ)

/-- The first sign character sends `(a, b)` to `a`. -/
theorem kleinChar₁_apply (a b : ℤˣ) : kleinChar₁ k (a, b) = ((a : ℤ) : k) :=
  rfl

/-- The second sign character sends `(a, b)` to `b`. -/
theorem kleinChar₂_apply (a b : ℤˣ) : kleinChar₂ k (a, b) = ((b : ℤ) : k) :=
  rfl

/-- The twisted braiding of the representations of the Klein four-group is not symmetric:
the double braiding of the two sign characters is `-1`. -/
theorem kleinBraiding_not_symmetric [NeZero (2 : k)] :
    ((kleinBraiding k).braiding (charRep (kleinChar₁ k)) (charRep (kleinChar₂ k))).hom ≫
      ((kleinBraiding k).braiding (charRep (kleinChar₂ k)) (charRep (kleinChar₁ k))).hom ≠
        𝟙 _ := by
  refine twistedBraid_charRep_comp_ne_id _ _ (kleinChar₁ k) (kleinChar₂ k) ?_
  have h2 : (2 : k) ≠ 0 := NeZero.ne _
  simp only [kleinChar₁_apply, kleinChar₂_apply]
  intro h
  have h8 : (2 : k) * 2 * 2 = 0 := by
    norm_num at h
    linear_combination (-1 : k) * h
  simp [h2] at h8

end Klein

end PrTensorLemmas
