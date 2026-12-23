/-
Invariants of spherical and modular categories on other representatives of the simple classes.
-/
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.TensorCat.GlobalDimension
import Canon.TensorCat.HigherGaussSum
import Canon.TensorCat.LabelQuantumDim

/-!
# Any representatives of the isomorphism classes of simple objects

Several invariants are defined with a chosen simple object `a.out` in every isomorphism class `a`.
They have the same values when other objects of the classes are taken.

* `TensorCat.SimpleClass.quantumDim_mk`: the quantum dimension of a label.
* `TensorCat.higherGaussSum_eq_finsum_of_iso`: the higher Gauss sums.
* `TensorCat.isGlobalDimension_iff_of_iso`: the global dimensions.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory
open PivotalCategoryB (scalarDim)

section Ribbon

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The quantum dimension of a label is the dimension of every simple object of its class. -/
theorem SimpleClass.quantumDim_mk (h : IsModular k θ) (X : C) [Simple X] :
    quantumDim k θ (mk X) = ribbonScalarDim k θ X :=
  (if_pos h).trans (ribbonScalarDim_eq_of_iso k θ (nonempty_out_mk_iso X).some)

/-- The higher Gauss sums may be computed on any simple objects `r a` in the classes `a`. -/
theorem higherGaussSum_eq_finsum_of_iso (h : IsPremodular k θ) (n : ℤ) {r : SimpleClass C → C}
    (hr : ∀ a, Nonempty (r a ≅ a.out)) :
    higherGaussSum k θ n =
      ∑ᶠ a : SimpleClass C, twistScalar k θ (r a) ^ n * ribbonScalarDim k θ (r a) ^ 2 :=
  (if_pos h).trans
    (finsum_twistScalar_ribbonScalarDim_eq_of_iso k θ (fun t d => t ^ n * d ^ 2) r hr)

end Ribbon

/-- The global dimensions are the square roots of the sum of the squares of the dimensions of any
simple objects `r a` in the classes `a`. -/
theorem isGlobalDimension_iff_of_iso {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]
    [PivotalCategoryB C] [IsSpherical C] {D : k} {r : SimpleClass C → C}
    (hr : ∀ a, Nonempty (r a ≅ a.out)) :
    IsGlobalDimension k C D ↔ D ^ 2 = ∑ᶠ a, scalarDim k (r a) ^ 2 := by
  simp_rw [fun a => PivotalCategoryB.scalarDim_eq_of_iso k (hr a).some]
  rfl

end TensorCat
