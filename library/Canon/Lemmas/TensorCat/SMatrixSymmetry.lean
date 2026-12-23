/-
Invariance of the S-matrix and of the dimensions of a pre-modular category under taking duals.
-/
import Canon.TensorCat.Modular
import Canon.Lemmas.TensorCat.RibbonDualClass

/-!
# The S-matrix and dimensions of dual classes

Let `θ` be a ribbon structure on a braided multifusion category with duals. On the classes of
simple objects, with the dual class `TensorCat.SimpleClass.dual`:

* `TensorCat.IsRibbon.ribbonScalarDim_dual_out`: `dim X^* = dim X`;
* `TensorCat.IsRibbon.sMatrix_dual_dual`: `s_{X^* Y^*} = s_{XY}`.

They are the scalars of `TensorCat.IsRibbon.ribbonDim_dual_out` and
`TensorCat.IsRibbon.sPairing_dual_out`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a ribbon structure, a class of simple objects and its dual class have the same
dimension: `dim X^* = dim X`. -/
theorem IsRibbon.ribbonScalarDim_dual_out [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x : SimpleClass C) :
    ribbonScalarDim k θ (SimpleClass.dual k x).out = ribbonScalarDim k θ x.out :=
  congrArg (endScalar k) (h.ribbonDim_dual_out k x)

/-- For a ribbon structure, the S-matrix is invariant under taking dual classes in both
arguments: `s_{X^* Y^*} = s_{XY}`. -/
theorem IsRibbon.sMatrix_dual_dual [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x y : SimpleClass C) :
    sMatrix k θ (SimpleClass.dual k x) (SimpleClass.dual k y) = sMatrix k θ x y :=
  congrArg (endScalar k) (h.sPairing_dual_out k x y)

end TensorCat
