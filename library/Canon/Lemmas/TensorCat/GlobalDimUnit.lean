/-
The global dimension of a fusion category whose only simple object is the unit object.
-/
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Fusion categories of global dimension one

* `TensorCat.globalDim_eq_one_of_forall_iso_unit`: a fusion category over an algebraically
  closed field in which every simple object is isomorphic to the unit object, such as the
  category of finite-dimensional vector spaces, has global dimension `1`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C]

/-- A fusion category over an algebraically closed field in which every simple object is
isomorphic to the unit object has global dimension `1`: the unit object, dual to itself by the
unit constraint, has left and right dimension `1`. -/
theorem globalDim_eq_one_of_forall_iso_unit [IsFusion k C]
    (h : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) : globalDim k C = 1 := by
  have hs : Simple (𝟙_ C) := simple_unit_of_isSemisimple (k := k)
  have hL : Pivotal.leftTrace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (1 : k) • 𝟙 (𝟙_ C) := by
    unfold Pivotal.leftTrace
    change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = _
    simp
  have hR : Pivotal.rightTrace (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = (1 : k) • 𝟙 (𝟙_ C) := by
    unfold Pivotal.rightTrace
    change (ρ_ (𝟙_ C)).inv ≫ 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = _
    simp
  rw [@globalDim_eq_sum_of_complete k _ _ C _ _ _ _ _ _ Unit _ (fun _ => 𝟙_ C) (fun _ => 𝟙_ C)
    (fun _ => hs) (fun _ => inferInstance) (fun _ => inferInstance) (fun _ _ _ => rfl)
    (fun X hX => ⟨(), h X hX⟩) (fun _ => 1) (fun _ => 1) (fun _ => hL) (fun _ => hR)]
  simp

end TensorCat
