/-
The fusion matrices as matrices of multiplications in the Grothendieck ring.
-/
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.TensorCat.Verlinde

/-!
# Fusion matrices

The fusion matrix of a simple object of a fusion category is the matrix of the multiplication by its
class on the Grothendieck ring, in the basis of the classes of the simple objects.

## Main results

* `TensorCat.fusionMatrix_eq_toMatrix`
-/

universe w v u

open CategoryTheory MonoidalCategory Module

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [Fintype (SimpleClass C)]

/-- **The fusion matrix** of a simple object is the matrix of the left multiplication by its class
on the Grothendieck ring, in the basis of the classes of the simple objects. -/
theorem fusionMatrix_eq_toMatrix [DecidableEq (SimpleClass C)] :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), (∀ a, b a = GrothendieckRing.mk a.out) ∧
      ∀ y : SimpleClass C, fusionMatrix k ℤ y =
        LinearMap.toMatrix b b (LinearMap.mul ℤ _ (GrothendieckRing.mk y.out)) := by
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  refine ⟨b, hb, fun y => ?_⟩
  ext c a
  rw [LinearMap.toMatrix_apply, LinearMap.mul_apply', hb a, ← GrothendieckRing.mk_tensor,
    GrothendieckRing.repr_mk_eq_finrank_hom k b (X := fun a => a.out) inferInstance hb]
  simp [fusionMatrix, fusionCoeff]

end TensorCat
