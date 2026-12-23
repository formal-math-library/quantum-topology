/-
Deligne products of non-degenerate braided fusion categories exist.
-/
import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.TensorCat.NondegenerateBraidedFusionCat

/-!
# Deligne products of non-degenerate braided fusion categories

* `TensorCat.NondegenerateBraidedFusionCat.exists_isProduct`: two non-degenerate braided fusion
  categories have a Deligne product among the non-degenerate braided fusion categories with
  objects in the same universe.
-/

universe w v

namespace TensorCat

open CategoryTheory MonoidalCategory

attribute [local instance] matCompletionLinear NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

/-- Two non-degenerate braided fusion categories over an algebraically closed field have a
Deligne product that is again a non-degenerate braided fusion category. -/
theorem NondegenerateBraidedFusionCat.exists_isProduct {k : Type w} [Field k] [IsAlgClosed k]
    (C D : NondegenerateBraidedFusionCat.{w, v} k) :
    ∃ P : NondegenerateBraidedFusionCat.{w, v} k, IsProduct C D P := by
  have hC : IsFusion k C.Obj := C.2.2.2.2.2.2.1
  have hD : IsFusion k D.Obj := D.2.2.2.2.2.2.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C.Obj)
  have := IsMultitensor.monoidalLinear (k := k) (C := C.Obj)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D.Obj)
  have := IsMultitensor.monoidalLinear (k := k) (C := D.Obj)
  let _ : RigidCategory C.Obj := IsMultitensor.rigidCategory k C.Obj
  let _ : RigidCategory D.Obj := IsMultitensor.rigidCategory k D.Obj
  have := IsLocallyFinite.hasFiniteBiproducts k C.Obj
  have := IsLocallyFinite.hasFiniteBiproducts k D.Obj
  have hT := DeligneProduct.isDeligneProduct_box k C.Obj D.Obj
  have hb := DeligneProduct.isProdBraided_box k C.Obj D.Obj
  have hF : IsFusion k (DeligneProduct k C.Obj D.Obj) := hT.isFusion
  let _ : RigidCategory (DeligneProduct k C.Obj D.Obj) := hT.nonempty_rigidCategory.some
  exact ⟨⟨DeligneProduct k C.Obj D.Obj, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, hF,
      hasTrivialMugerCenter_of_isDeligneProduct hT hb C.2.2.2.2.2.2.2 D.2.2.2.2.2.2.2⟩,
    DeligneProduct.box k C.Obj D.Obj, DeligneProduct.boxMonoidal k C.Obj D.Obj, hT, hb⟩

end TensorCat
