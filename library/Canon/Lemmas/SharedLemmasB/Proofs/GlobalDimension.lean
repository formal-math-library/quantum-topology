/-
The global dimension of a fusion category in the library's two forms.
-/
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.Lemmas.TensorCat.GlobalDimSpherical

/-!
# Global dimensions

`TensorCat.globalDim` is a sum over the simple objects of squared norms, each the one value that
all isomorphisms with the double dual give; `Canon.globalDim` takes one such isomorphism for each
simple object.  For fusion categories over an algebraically closed field, the only ones for which
the second is defined, the two agree; no pivotal structure is needed.

## Main results

* `SharedLemmasB.GlobalDim.squaredNorm_eq`: the squared norms agree.
* `SharedLemmasB.GlobalDim.globalDim_eq`: the global dimensions agree.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace SharedLemmasB.GlobalDim

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

variable {C} in
/-- The squared norms of a simple object of a fusion category agree. -/
theorem squaredNorm_eq [TensorCat.IsFusion k C] [Canon.IsFusionCategory k C] (X : C) [Simple X] :
    TensorCat.squaredNorm k X = Canon.squaredNorm k X := by
  rw [TensorCat.squaredNorm_eq_squaredNormOf k X (Canon.nonempty_doubleDual_iso k X).some]
  exact congrArg₂ (· * ·) (TensorCat.otherEndScalar_eq k _).symm
    (TensorCat.otherEndScalar_eq k _).symm

/-- **The two global dimensions agree** for every fusion category over an algebraically closed
field. -/
theorem globalDim_eq [Canon.IsFusionCategory k C] :
    TensorCat.globalDim k C = Canon.globalDim k C := by
  have := TensorCat.IsFusion.of_otherFusionCategory k C
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  have := Fintype.ofFinite (Canon.SimpleClass C)
  rw [TensorCat.globalDim_eq_finsum, Canon.globalDim,
    ← finsum_comp_equiv TensorCat.otherSimpleClassEquiv, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => squaredNorm_eq k s.rep

end SharedLemmasB.GlobalDim
