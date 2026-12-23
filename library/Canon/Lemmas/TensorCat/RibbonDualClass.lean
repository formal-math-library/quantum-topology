/-
Dimensions and traces of double braidings on the dual classes of simple objects.
-/
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.RibbonDual

/-!
# The trace of a ribbon structure on dual classes of simple objects

Let `θ` be a ribbon structure on a braided multifusion category with duals. For the chosen
representatives `TensorCat.SimpleClass.out` of the classes of simple objects and the dual class
`TensorCat.SimpleClass.dual`, as endomorphisms of the unit object:

* `TensorCat.IsRibbon.ribbonDim_dual_out`: `dim X^* = dim X`;
* `TensorCat.IsRibbon.sPairing_dual_out`: `s_{X^* Y^*} = s_{XY}`.

These are the entries of the S-matrix and the dimensions of a pre-modular category before they
are read as scalars, so that the file sits below the definition of the S-matrix.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For a ribbon structure, the representatives of a class of simple objects and of its dual
class have the same dimension, as endomorphisms of the unit object: `dim X^* = dim X`. -/
theorem IsRibbon.ribbonDim_dual_out [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x : SimpleClass C) :
    ribbonDim θ (SimpleClass.dual k x).out = ribbonDim θ x.out := by
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k x ((x.out)ᘁ : C)
  rw [ribbonDim_eq_of_iso θ e, ribbonDim_rightDual h]

/-- For a ribbon structure, the trace of the double braiding of the representatives of two
classes of simple objects is the trace of the double braiding of the representatives of their
dual classes, as endomorphisms of the unit object: `s_{X^* Y^*} = s_{XY}`. -/
theorem IsRibbon.sPairing_dual_out [IsMultifusion k C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ)
    (x y : SimpleClass C) :
    sPairing θ (SimpleClass.dual k x).out (SimpleClass.dual k y).out =
      sPairing θ x.out y.out := by
  obtain ⟨ex⟩ := SimpleClass.nonempty_dual_out_iso k x ((x.out)ᘁ : C)
  obtain ⟨ey⟩ := SimpleClass.nonempty_dual_out_iso k y ((y.out)ᘁ : C)
  rw [sPairing_congr θ ex ey,
    sPairing_of_exactPairing h y.out ((y.out)ᘁ : C) x.out ((x.out)ᘁ : C), sPairing_symm]

end TensorCat
