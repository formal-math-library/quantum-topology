/-
The structure constants of the Tambara–Yamagami fusion ring.
-/
import Canon.TambaraYamagami.FSymbol
import Canon.TambaraYamagami.FusionRing

/-!
# The structure constants of the Tambara–Yamagami fusion ring

The structure constants of `TambaraYamagami.FusionRing G` in its basis are the
Tambara–Yamagami fusion rules `TambaraYamagami.fusion`.

* `TambaraYamagami.FusionRing.some_one`: the basis element of the unit of `G` is the unit.
* `TambaraYamagami.FusionRing.repr_mul`: the coefficient of `u` in the product of the basis
  elements `s` and `t` is `1` if `fusion s t u` holds and `0` otherwise.
-/

namespace TambaraYamagami

namespace FusionRing

universe u

variable (G : Type u) [Group G] [Finite G]

/-- The unit of `TY_G` is the basis element of the unit of `G`. -/
theorem some_one : (FusionRing G).basis (some 1) = 1 :=
  Carrier.basis_some_one G

/-- The structure constants of `TY_G` in its basis are the Tambara–Yamagami fusion rules:
the coefficient of `u` in the product of `s` and `t` is `1` if `u` occurs in `s ⊗ t` and `0`
otherwise. -/
theorem repr_mul [DecidableEq G] (s t u : Option G) :
    (FusionRing G).basis.repr ((FusionRing G).basis s * (FusionRing G).basis t) u =
      if fusion s t u then 1 else 0 := by
  change (Carrier.basis G).repr (Carrier.basis G s * Carrier.basis G t) u = _
  cases s with
  | some g =>
    cases t with
    | some h =>
      rw [Carrier.basis_some_mul_some, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr (by rw [fusion, eq_comm]) rfl rfl
    | none =>
      rw [Carrier.basis_some_mul_none, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr (by rw [fusion, eq_comm]) rfl rfl
  | none =>
    cases t with
    | some h =>
      rw [Carrier.basis_none_mul_some, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr (by rw [fusion, eq_comm]) rfl rfl
    | none =>
      rw [Carrier.basis_none_mul_none, Carrier.repr_finsum_basis_some]
      cases u <;> simp [fusion]

end FusionRing

end TambaraYamagami
