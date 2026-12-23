/-
The representations of a connected reductive group form a linear monoidal category.
-/
import Canon.QuantumGroup.ClassicalRepMonoidal
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The linear structure of `Rep(G)`

The morphisms between two objects of `Rep(G)` are a subspace of the linear maps, so `Rep(G)` is a
`k`-linear category, with the addition of linear maps, and the tensor product is bilinear.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace QuantumGroup.ClassicalRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] [CharZero k]

/-- The morphisms from `V` to `W`, as a subspace of the linear maps. -/
def homSubmodule (V W : ClassicalRep G k) : Submodule k (V.V →ₗ[k] W.V) where
  carrier := {f | Hopf.IsRepHom V.ρ W.ρ f}
  add_mem' hf hg a := by rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hg a]
  zero_mem' a := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c _ hf a := by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

instance preadditive : Preadditive (ClassicalRep G k) where
  homGroup V W := inferInstanceAs (AddCommGroup (homSubmodule V W))
  add_comp _ _ _ f f' g := hom_ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := hom_ext (LinearMap.add_comp f.1 g'.1 g.1)

instance linear : Linear k (ClassicalRep G k) where
  homModule V W := inferInstanceAs (Module k (homSubmodule V W))
  smul_comp _ _ _ r f g := hom_ext (LinearMap.comp_smul g.1 r f.1)
  comp_smul _ _ _ f r g := hom_ext (LinearMap.smul_comp r g.1 f.1)

instance additive_forget : (forget (G := G) (k := k)).Additive :=
  ⟨rfl⟩

instance linear_forget : (forget (G := G) (k := k)).Linear k :=
  ⟨fun _ _ => rfl⟩

instance monoidalPreadditive : MonoidalPreadditive (ClassicalRep G k) where
  whiskerLeft_zero := hom_ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := hom_ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.map_add_left _ _ _)

instance monoidalLinear : MonoidalLinear k (ClassicalRep G k) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (TensorProduct.map_smul_right _ _ _)
  smul_whiskerRight _ _ _ _ _ := hom_ext (TensorProduct.map_smul_left _ _ _)

end QuantumGroup.ClassicalRep

end
