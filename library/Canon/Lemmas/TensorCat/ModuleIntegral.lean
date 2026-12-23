/-
Integrals of bialgebras as morphisms of modules.
-/
import Canon.Hopf.Integral
import Canon.TensorCat.ThreeModular
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Two-sided integrals in the category of modules

## Main result

* `TensorCat.isTwoSidedIntegral_moduleCat_iff`: for a bialgebra, as an object of the category of
  modules, the two-sided integrals are its elements that are left and right integrals.
-/

universe u

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- **Two-sided integrals of a bialgebra.**  A morphism from the unit to a bialgebra `A`, in the
monoidal category of modules, is a two-sided integral exactly when its value `Λ` at `1` is a left
and a right integral in `A`: `x Λ = ε(x) Λ` and `Λ x = ε(x) Λ` for every `x`. -/
theorem isTwoSidedIntegral_moduleCat_iff {R A : Type u} [CommRing R] [Ring A] [Bialgebra R A]
    (σ : 𝟙_ (ModuleCat.{u} R) ⟶ ModuleCat.of R A) :
    IsTwoSidedIntegral (ModuleCat.ofHom (LinearMap.mul' R A))
        (ModuleCat.ofHom (Coalgebra.counit : A →ₗ[R] R)) σ ↔
      Hopf.IsLeftIntegral R (σ.hom (1 : R) : A) ∧ Hopf.IsRightIntegral R (σ.hom (1 : R) : A) := by
  have h (x : A) : (σ.hom (Coalgebra.counit (R := R) x) : A) =
      Coalgebra.counit (R := R) x • (σ.hom (1 : R) : A) :=
    (congrArg σ.hom (mul_one (Coalgebra.counit (R := R) x)).symm).trans
      (σ.hom.map_smul (Coalgebra.counit (R := R) x) (1 : R))
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun x => ?_, fun x => ?_⟩, fun ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₂) x).trans (h x)
  · exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₁) x).trans (h x)
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => (h₂ x).trans (h x).symm)
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => (h₁ x).trans (h x).symm)

end TensorCat
