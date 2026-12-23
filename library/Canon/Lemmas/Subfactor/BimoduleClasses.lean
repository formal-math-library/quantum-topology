import Canon.Subfactor.BimodCat
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Canon.Lemmas.Subfactor.EvenPartSemisimple
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Classes of bimodules closed under tensor products, finite direct sums and direct summands

Two classes of bimodules over an algebra `A` over `k`, each closed under the operations that
generate the even part of an inclusion of algebras, and the lemmas that bound a generated class
by them:

* the symmetric bimodules, on which the left and the right action of `A` agree;
* the bimodules that are finite-dimensional over a ground field.

A symmetric bimodule that is finitely generated is a quotient of a finite direct sum of copies of
the regular bimodule, and a direct summand of it when the regular bimodule is semisimple
(`Subfactor.prop_of_isSymmetricBimod_of_finite`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

universe w u

namespace Subfactor

/-! ### Symmetric bimodules -/

section Symmetric

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- A bimodule over `A` is symmetric when the left and the right action of every element of `A`
agree on it. -/
def IsSymmetricBimod (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) : Prop :=
  ∀ (a : A) (x : X), (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = ((1 : A) ⊗ₜ[k] op a) • x

variable (k A) in
/-- The class of the symmetric bimodules over `A`. -/
def symmetricBimod : ObjectProperty (BimodCatB k A) := fun X => IsSymmetricBimod (k := k) (A := A) X

theorem isSymmetricBimod_regularBimod (hA : ∀ a b : A, a * b = b * a) :
    IsSymmetricBimod (regularBimod k A) := by
  intro a x
  obtain ⟨c, rfl⟩ := (regularBimod.equiv k A).surjective x
  rw [regularBimod.smul_equiv, regularBimod.smul_equiv, MulOpposite.unop_one, MulOpposite.unop_op,
    mul_one, one_mul, hA]

theorem isSymmetricBimod_bimodTensor {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (hX : IsSymmetricBimod X) (hY : IsSymmetricBimod Y) :
    IsSymmetricBimod (bimodTensor (A := A) (B := A) (C := A) X Y) := by
  intro a t
  induction t using bimodTensor.induction with
  | h x y =>
    rw [bimodTensor.left_smul_tmul, hX, bimodTensor.tmul_balanced, hY,
      bimodTensor.right_smul_tmul]
  | hadd s t hs ht => rw [smul_add, smul_add, hs, ht]

theorem isSymmetricBimod_of_injective {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (f : X ⟶ Y)
    (hf : Function.Injective f) (hY : IsSymmetricBimod Y) : IsSymmetricBimod X := by
  intro a x
  apply hf
  rw [map_smul, map_smul, hY]

theorem symmetricBimod_isMonoidal (hA : ∀ a b : A, a * b = b * a) :
    (symmetricBimod k A).IsMonoidal where
  prop_unit := isSymmetricBimod_regularBimod hA
  prop_tensor _ _ hX hY := isSymmetricBimod_bimodTensor hX hY

theorem symmetricBimod_isStableUnderRetracts : (symmetricBimod k A).IsStableUnderRetracts where
  of_retract r hY :=
    isSymmetricBimod_of_injective r.i
      ((ModuleCat.mono_iff_injective r.i).1 (inferInstanceAs (Mono r.i))) hY

/-- A class of modules that passes from a finite family of modules to every module with a
jointly injective family of maps into them is closed under finite products. -/
theorem isClosedUnderFiniteProducts_of_jointly_injective {R : Type u} [Ring R]
    (P : ObjectProperty (ModuleCat.{u} R))
    (h : ∀ (J : Type) [Finite J] (X : ModuleCat.{u} R) (Y : J → ModuleCat.{u} R)
      (f : ∀ j, X ⟶ Y j), (∀ x y : X, (∀ j, f j x = f j y) → x = y) → (∀ j, P (Y j)) → P X) :
    P.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        exact h J X (fun j => p.diag.obj ⟨j⟩) (fun j => p.π.app ⟨j⟩)
          (fun x y hxy => Concrete.isLimit_ext p.diag p.isLimit x y (fun ⟨j⟩ => hxy j))
          (fun j => p.prop_diag_obj ⟨j⟩) }

theorem symmetricBimod_isClosedUnderFiniteProducts :
    (symmetricBimod k A).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_jointly_injective (R := A ⊗[k] Aᵐᵒᵖ) (symmetricBimod k A)
    (fun J _ X Y f hf hY a x => hf _ _ fun j => by
      rw [map_smul, map_smul, hY j a])

end Symmetric

/-! ### Finite-dimensional bimodules -/

section Finite

variable {k : Type w} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- The identification of `A` with its regular bimodule, as a linear map over the ground ring. -/
def regularBimod.linearEquiv : A ≃ₗ[k] regularBimod k A :=
  { regularBimod.equiv k A with
    map_smul' := fun c a => by
      apply (regularBimod.equiv k A).symm.injective
      rw [regularBimod.equiv_symm_base_smul]
      simp }

/-- The canonical linear surjection from the tensor product over the ground ring. -/
theorem bimodTensor.lift_tmulₗ_surjective (X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) :
    Function.Surjective
      (TensorProduct.lift (bimodTensor.tmulₗ (A := A) (B := A) (C := A) X Y)) := by
  intro t
  induction t using bimodTensor.induction with
  | h x y => exact ⟨x ⊗ₜ[k] y, by simp⟩
  | hadd s t hs ht =>
    obtain ⟨s', rfl⟩ := hs
    obtain ⟨t', rfl⟩ := ht
    exact ⟨s' + t', map_add _ _ _⟩

/-- A bimodule over `A` is finite when it is finite-dimensional over the ground field. -/
def IsFiniteBimod (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) : Prop :=
  Module.Finite k X

variable (k A) in
/-- The class of the bimodules over `A` that are finite-dimensional over the ground field. -/
def finiteBimod : ObjectProperty (BimodCatB k A) := fun X => IsFiniteBimod (k := k) (A := A) X

theorem isFiniteBimod_regularBimod [Module.Finite k A] : IsFiniteBimod (regularBimod k A) :=
  Module.Finite.equiv (regularBimod.linearEquiv (k := k) (A := A))

theorem isFiniteBimod_bimodTensor {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (hX : IsFiniteBimod X) (hY : IsFiniteBimod Y) :
    IsFiniteBimod (bimodTensor (A := A) (B := A) (C := A) X Y) := by
  have : Module.Finite k X := hX
  have : Module.Finite k Y := hY
  exact Module.Finite.of_surjective _ (bimodTensor.lift_tmulₗ_surjective X Y)

theorem isFiniteBimod_of_injective {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (f : X ⟶ Y)
    (hf : Function.Injective f) (hY : IsFiniteBimod Y) : IsFiniteBimod X := by
  have : Module.Finite k Y := hY
  exact Module.Finite.of_injective (bimodTensor.homK f) hf

theorem finiteBimod_isMonoidal [Module.Finite k A] : (finiteBimod k A).IsMonoidal where
  prop_unit := isFiniteBimod_regularBimod
  prop_tensor _ _ hX hY := isFiniteBimod_bimodTensor hX hY

theorem finiteBimod_isStableUnderRetracts : (finiteBimod k A).IsStableUnderRetracts where
  of_retract r hY :=
    isFiniteBimod_of_injective r.i
      ((ModuleCat.mono_iff_injective r.i).1 (inferInstanceAs (Mono r.i))) hY

theorem finiteBimod_isClosedUnderFiniteProducts :
    (finiteBimod k A).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_jointly_injective (R := A ⊗[k] Aᵐᵒᵖ) (finiteBimod k A)
    (fun J _ X Y f hf hY => by
      have : ∀ j, Module.Finite k (Y j) := hY
      refine Module.Finite.of_injective (LinearMap.pi fun j => bimodTensor.homK (f j))
        fun x y hxy => hf x y fun j => congrFun hxy j)

end Finite

/-! ### Vectors on which the two actions agree -/

section Central

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The map of bimodules `A ⟶ X`, `a ↦ a x`, for a vector `x` of a bimodule `X` on which the
left and the right action of every element of `A` agree. -/
def centralHom {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (x : X)
    (hx : ∀ a : A, (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = ((1 : A) ⊗ₜ[k] op a) • x) :
    regularBimod k A ⟶ X :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun c => ((regularBimod.equiv k A).symm c ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x)
      (fun c d => by rw [map_add, TensorProduct.add_tmul, add_smul]))
    (fun a b c => by
      simp only [AddMonoidHom.mk'_apply]
      rw [regularBimod.equiv_symm_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have h1 : ((a * (regularBimod.equiv k A).symm c) ⊗ₜ[k] b : A ⊗[k] Aᵐᵒᵖ) =
          ((a * (regularBimod.equiv k A).symm c) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) *
            ((1 : A) ⊗ₜ[k] op b.unop) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, MulOpposite.op_unop]
      rw [h1, mul_smul, ← hx, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one])

theorem centralHom_one {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (x : X)
    (hx : ∀ a : A, (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = ((1 : A) ⊗ₜ[k] op a) • x) :
    (centralHom x hx).hom (regularBimod.equiv k A 1) = x := by
  show ((regularBimod.equiv k A).symm (regularBimod.equiv k A 1) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = x
  rw [AddEquiv.symm_apply_apply, ← Algebra.TensorProduct.one_def, one_smul]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- If the regular bimodule is semisimple, then a bimodule generated over the enveloping algebra
by finitely many vectors on which the two actions of `A` agree lies in every class of bimodules
that contains the regular bimodule and is closed under finite products and retracts: it is a
quotient, hence a direct summand, of a finite direct sum of copies of the regular bimodule. -/
theorem prop_of_span_central (P : ObjectProperty (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)))
    (h2 : P.IsClosedUnderFiniteProducts) (h3 : P.IsStableUnderRetracts)
    (h1 : P (regularBimod k A))
    (hss : IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) (regularBimod k A))
    (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) {n : ℕ} (s : Fin n → X)
    (hc : ∀ (i : Fin n) (a : A), (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • s i = ((1 : A) ⊗ₜ[k] op a) • s i)
    (hs : Submodule.span (A ⊗[k] Aᵐᵒᵖ) (Set.range s) = ⊤) : P X := by
  let F : Fin n → ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ) := fun _ => regularBimod k A
  let φ : (⨁ F) ⟶ X := biproduct.desc fun i => centralHom (s i) (hc i)
  have hφ : Function.Surjective φ.hom := by
    have hr : LinearMap.range φ.hom = ⊤ := by
      rw [eq_top_iff, ← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨(biproduct.ι F i).hom (regularBimod.equiv k A 1), ?_⟩
      have : biproduct.ι F i ≫ φ = centralHom (s i) (hc i) := biproduct.ι_desc _ i
      rw [← centralHom_one (s i) (hc i), ← this]
      rfl
    exact LinearMap.range_eq_top.1 hr
  have hF : P (⨁ F) := P.prop_of_isLimit_fan (biproduct.isLimit F) (fun _ => h1)
  have hssF : IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) (⨁ F : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) :=
    isSemisimpleModule_biproduct F (fun _ => hss)
  obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property φ.hom hφ LinearMap.id
  exact P.prop_of_retract ⟨ModuleCat.ofHom g, φ, ModuleCat.hom_ext hg⟩ hF

/-- If the regular bimodule is semisimple, then a symmetric bimodule that is finitely generated
over the enveloping algebra lies in every class of bimodules that contains the regular bimodule
and is closed under finite products and retracts. -/
theorem prop_of_isSymmetricBimod_of_finite (P : ObjectProperty (ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)))
    (h2 : P.IsClosedUnderFiniteProducts) (h3 : P.IsStableUnderRetracts)
    (h1 : P (regularBimod k A))
    (hss : IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) (regularBimod k A))
    (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) (hX : IsSymmetricBimod X)
    [Module.Finite (A ⊗[k] Aᵐᵒᵖ) X] : P X := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A ⊗[k] Aᵐᵒᵖ) (M := X)
  exact prop_of_span_central P h2 h3 h1 hss X s (fun i a => hX a (s i)) hs

/-- Every bimodule over the image of the ground ring is symmetric. -/
theorem isSymmetricBimod_of_algebraMap_surjective
    (hA : Function.Surjective (algebraMap k A)) (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) :
    IsSymmetricBimod X := by
  intro a x
  obtain ⟨c, rfl⟩ := hA a
  have : (algebraMap k A c ⊗ₜ[k] (1 : Aᵐᵒᵖ) : A ⊗[k] Aᵐᵒᵖ) =
      (1 : A) ⊗ₜ[k] op (algebraMap k A c) := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, MulOpposite.op_smul,
      MulOpposite.op_one]
  rw [this]

end Central

/-! ### Bimodules over the image of a ground field -/

section Scalar

variable {k : Type w} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- If the ground field maps onto `A`, then every bimodule over `A` is semisimple: its
sub-bimodules are its subspaces over the ground field. -/
theorem isSemisimpleModule_of_algebraMap_surjective
    (hA : Function.Surjective (algebraMap k A)) (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) :
    IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) X := by
  have hB : Function.Surjective (algebraMap k (A ⊗[k] Aᵐᵒᵖ)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a b =>
      obtain ⟨c, rfl⟩ := hA a
      obtain ⟨d, hd⟩ := hA b.unop
      refine ⟨c * d, ?_⟩
      have hb : b = d • (1 : Aᵐᵒᵖ) := by
        apply MulOpposite.unop_injective
        rw [MulOpposite.unop_smul, MulOpposite.unop_one, ← hd, Algebra.algebraMap_eq_smul_one]
      rw [hb, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul_smul, Algebra.TensorProduct.one_def]
    | add s t hs ht =>
      obtain ⟨c, rfl⟩ := hs
      obtain ⟨d, rfl⟩ := ht
      exact ⟨c + d, map_add _ _ _⟩
  rw [isSemisimpleModule_iff,
    (Submodule.orderIsoOfAlgebraMapSurjective (M := X) hB).complementedLattice_iff]
  exact (isSemisimpleModule_iff k X).1 inferInstance

end Scalar

/-! ### Restriction, bimodules of dimension at most one, and the enveloping algebra -/

section Restrict

variable {k : Type w} [CommRing k] {A A' : Type u} [Ring A] [Ring A'] [Algebra k A]
  [Algebra k A']

/-- Restriction of a bimodule along algebra maps does not change the underlying module over the
ground ring. -/
def restrictBimod.linearEquiv (f g : A →ₐ[k] A') (X : ModuleCat.{u} (A' ⊗[k] A'ᵐᵒᵖ)) :
    X ≃ₗ[k] ((restrictBimod f g).obj X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) :=
  { AddEquiv.refl X with
    map_smul' := fun c x => by
      show c • x = (Algebra.TensorProduct.map f (AlgHom.op g)) (algebraMap k (A ⊗[k] Aᵐᵒᵖ) c) • x
      rw [AlgHom.commutes]
      rfl }

/-- An algebra `M`, as a bimodule over the subalgebra that is all of `M`, is isomorphic to the
regular bimodule of that subalgebra. -/
theorem nonempty_iso_restrictBimod_top {M : Type u} [Ring M] [Algebra k M] :
    Nonempty (regularBimod k (⊤ : Subalgebra k M) ≅
      (restrictBimod (⊤ : Subalgebra k M).val (⊤ : Subalgebra k M).val).obj
        (regularBimod k M)) := by
  let N : Subalgebra k M := ⊤
  let G : ModuleCat.{u} (N ⊗[k] Nᵐᵒᵖ) := (restrictBimod N.val N.val).obj (regularBimod k M)
  let x₀ : G := regularBimod.equiv k M 1
  have hx : ∀ a : N, (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x₀ = ((1 : N) ⊗ₜ[k] op a) • x₀ := by
    intro a
    have e1 := regularBimod.smul_equiv (k := k) (a : M) (op (1 : M)) 1
    have e2 := regularBimod.smul_equiv (k := k) (1 : M) (op (a : M)) 1
    rw [MulOpposite.unop_op, mul_one, mul_one] at e1
    rw [MulOpposite.unop_op, one_mul, one_mul] at e2
    exact e1.trans e2.symm
  let g : regularBimod k N ⟶ G := centralHom x₀ hx
  have hga : ∀ a : N, g.hom (regularBimod.equiv k N a) = regularBimod.equiv k M a := by
    intro a
    show ((regularBimod.equiv k N).symm (regularBimod.equiv k N a) ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x₀ = _
    rw [AddEquiv.symm_apply_apply]
    have e1 := regularBimod.smul_equiv (k := k) (a : M) (op (1 : M)) 1
    rw [MulOpposite.unop_op, mul_one, mul_one] at e1
    exact e1
  have hgb : Function.Bijective g.hom := by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective x
      obtain ⟨b, rfl⟩ := (regularBimod.equiv k N).surjective y
      rw [hga, hga] at hxy
      rw [Subtype.ext ((regularBimod.equiv k M).injective hxy)]
    · intro y
      obtain ⟨m, rfl⟩ := (regularBimod.equiv k M).surjective y
      exact ⟨regularBimod.equiv k N ⟨m, Algebra.mem_top⟩, hga _⟩
  exact ⟨(LinearEquiv.ofBijective g.hom hgb).toModuleIso⟩

end Restrict

section Separation

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- Two linear functionals that tell `a ⊗ 1` from `1 ⊗ a` show that `a ⊗ₜ 1 ≠ 1 ⊗ₜ op a` in the
enveloping algebra. -/
theorem tmul_one_ne_one_tmul_op (φ ψ : A →ₗ[k] k) (a : A) (h : φ a * ψ 1 ≠ φ 1 * ψ a) :
    (a ⊗ₜ[k] (1 : Aᵐᵒᵖ) : A ⊗[k] Aᵐᵒᵖ) ≠ (1 : A) ⊗ₜ[k] op a := by
  intro e
  have := congrArg (TensorProduct.lift
    ((LinearMap.mul k k).compl₁₂ φ (ψ.comp (MulOpposite.opLinearEquiv k).symm.toLinearMap))) e
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearMap.comp_apply, LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm,
    MulOpposite.unop_one, MulOpposite.unop_op] at this
  exact h this

end Separation

end Subfactor
