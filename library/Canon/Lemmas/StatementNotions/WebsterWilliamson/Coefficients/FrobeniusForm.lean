import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Contraction

/-!
# Extension of scalars along a Frobenius algebra

A commutative algebra `O` over `A` has a Frobenius form, if every linear form on it is `y ↦ t (x y)`
for one `x`, with a fixed linear form `t`. If `O` is also finite and projective, then `O ⊗ M` is
the module of the linear maps from `O` to `M`. So the extension of scalars is adjoint to the
restriction of scalars on both sides.

## Main definitions and results

* `StatementNotions.WebsterWilliamson.HasFrobeniusForm A O`
* `StatementNotions.WebsterWilliamson.coextendRestrictScalarsAdj`: the second adjunction.
-/

universe v

open CategoryTheory TensorProduct ModuleCat

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable (A O : Type) [CommRing A] [CommRing O] [Algebra A O]

/-- Every linear form on the algebra `O` is `y ↦ t (x y)` for one `x`. -/
class HasFrobeniusForm : Prop where
  exists_bijective : ∃ t : O →ₗ[A] A, Function.Bijective fun x ↦ t ∘ₗ LinearMap.mulLeft A x

/-- An algebra, as a module. -/
abbrev scalarModule : ModuleCat.{0} A := (restrictScalars (algebraMap A O)).obj (.of O O)

/-- An algebra, as a module, is the algebra. -/
def scalarModuleEquiv : scalarModule A O ≃ₗ[A] O where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' r (x : O) := (Algebra.smul_def r x).symm

variable {A O} (t : O →ₗ[A] A)

/-- An element of a module defines a map from an algebra with a linear form to the module. -/
def coextendMap (M : ModuleCat.{v} A) :
    M ⟶ (restrictScalars (algebraMap A O)).obj ((coextendScalars (algebraMap A O)).obj M) :=
  ModuleCat.ofHom
    (Y := (restrictScalars (algebraMap A O)).obj ((coextendScalars (algebraMap A O)).obj M))
    { toFun m := (CoextendScalars.equiv _ M).symm
        (LinearMap.toSpanSingleton A M m ∘ₗ t ∘ₗ (scalarModuleEquiv A O).toLinearMap)
      map_add' x y := LinearMap.ext fun s ↦ smul_add _ _ _
      map_smul' r x := LinearMap.ext fun (s : O) ↦ by
        change t s • r • x = t (s * algebraMap A O r) • x
        rw [mul_comm, ← Algebra.smul_def, map_smul, smul_smul, smul_eq_mul, mul_comm] }

/-- The map from the tensor product with an algebra to the linear maps from it. -/
def coextendHom :
    extendScalars.{0, 0, v} (algebraMap A O) ⟶ coextendScalars.{0, 0, v} (algebraMap A O) where
  app M := ((extendRestrictScalarsAdj (algebraMap A O)).homEquiv M _).symm (coextendMap t M)
  naturality M N f := by
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    ext m
    exact LinearMap.ext fun (s : O) ↦ (f.hom.map_smul (t s) m).symm

variable [Module.Finite A O] [Module.Projective A O]

theorem isIso_coextendHom (ht : Function.Bijective fun x ↦ t ∘ₗ LinearMap.mulLeft A x) :
    IsIso (coextendHom t) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun M ↦ (ConcreteCategory.isIso_iff_bijective _).2 ?_
  have : Module.Finite A (scalarModule A O) := .equiv (scalarModuleEquiv A O).symm
  have : Module.Projective A (scalarModule A O) := .of_equiv (scalarModuleEquiv A O).symm
  let d : O ≃ₗ[A] Module.Dual A O := .ofBijective
    { toFun x := t ∘ₗ LinearMap.mulLeft A x
      map_add' x y := by ext; simp [add_mul]
      map_smul' r x := by ext; simp } ht
  let e : scalarModule A O ⊗[A] M ≃ₗ[A] (scalarModule A O →ₗ[A] M) :=
    TensorProduct.congr (scalarModuleEquiv A O ≪≫ₗ d ≪≫ₗ (scalarModuleEquiv A O).dualMap)
      (LinearEquiv.refl A M) ≪≫ₗ dualTensorHomEquiv A _ M
  have he (x : O) (m : M) (y : O) : e (x ⊗ₜ m : scalarModule A O ⊗[A] M) y = t (x * y) • m := rfl
  refine (congrArg Function.Bijective (funext fun z ↦ ?_)).mp e.bijective
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero e).trans (map_zero ((coextendHom t).app M).hom).symm
  | add x y hx hy =>
    exact (map_add e _ _).trans
      ((congrArg₂ _ hx hy).trans (map_add ((coextendHom t).app M).hom _ _).symm)
  | tmul x m =>
    exact LinearMap.ext fun (y : O) ↦ (he x m y).trans (congrArg (t · • m) (mul_comm (G := O) x y))

variable (A O) [HasFrobeniusForm A O]

theorem nonempty_extendScalars_iso : Nonempty
    (extendScalars.{0, 0, v} (algebraMap A O) ≅ coextendScalars.{0, 0, v} (algebraMap A O)) := by
  obtain ⟨t, ht⟩ := HasFrobeniusForm.exists_bijective (A := A) (O := O)
  have := isIso_coextendHom t ht
  exact ⟨asIso (coextendHom t)⟩

/-- The linear maps from a Frobenius algebra to a module are also left adjoint to the restriction of
scalars. -/
def coextendRestrictScalarsAdj :
    coextendScalars.{0, 0, v} (algebraMap A O) ⊣ restrictScalars.{v} (algebraMap A O) :=
  (extendRestrictScalarsAdj (algebraMap A O)).ofNatIsoLeft (nonempty_extendScalars_iso A O).some

end StatementNotions.WebsterWilliamson
