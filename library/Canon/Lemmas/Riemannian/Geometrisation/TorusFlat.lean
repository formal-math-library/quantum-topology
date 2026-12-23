/-
Injective tori give free abelian subgroups of rank two.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Manifold3.Incompressible

/-!
# Tori and free abelian subgroups of rank two

A torus of a space that is injective on fundamental groups gives a free abelian subgroup of rank
two of the group of the space, at every base point that a path joins to the torus.

## Main results

* `Geometrisation.exists_injective_int_prod_of_isPi1Injective_torus`.
-/

open Function

namespace Geometrisation

/-- The group of the torus is free abelian of rank two. -/
theorem exists_mulEquiv_fundamentalGroup_torus (p : Circle × Circle) :
    Nonempty (Multiplicative (ℤ × ℤ) ≃* FundamentalGroup (Circle × Circle) p) :=
  ⟨((FundamentalGroup.prodMulEquiv p.1 p.2).trans
    (((Circle.fundamentalGroupEquiv p.1).prodCongr (Circle.fundamentalGroupEquiv p.2)).trans
      (MulEquiv.prodMultiplicative ℤ ℤ).symm)).symm⟩

/-- An injective torus gives a free abelian subgroup of rank two. -/
theorem exists_injective_int_prod_of_isPi1Injective_torus {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] {T : Set M} (e : T ≃ₜ Circle × Circle)
    (hT : Manifold3.IsPi1Injective T) (x : M) :
    ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup M x, Injective f := by
  obtain ⟨φ⟩ := exists_mulEquiv_fundamentalGroup_torus ((1, 1) : Circle × Circle)
  let t : T := e.symm (1, 1)
  let inc : C(T, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let θ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (t : M) x)
  let f₁ : FundamentalGroup (Circle × Circle) (1, 1) →* FundamentalGroup T t :=
    FundamentalGroup.map (e.symm : C(Circle × Circle, T)) (1, 1)
  have hf₁ : Injective f₁ := (FundamentalGroup.map_homeomorph_bijective e.symm _).1
  exact ⟨θ.toMonoidHom.comp ((FundamentalGroup.map inc t).comp (f₁.comp φ.toMonoidHom)),
    θ.injective.comp ((hT t).comp (hf₁.comp φ.injective))⟩

end Geometrisation
