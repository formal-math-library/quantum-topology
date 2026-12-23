import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection

/-!
# Couniversal arrows and detection

Let `F` be a left adjoint from a triangulated category, and let a family of objects, closed under
shifts, detect zero there.  An arrow `w : F v ⟶ b` is couniversal if all arrows to `b` from the
values of `F` at the family factor uniquely through `w`.

## Main result

* `MainEquivalence.bijective_map_comp_of_detects`
-/

open CategoryTheory Limits

namespace MainEquivalence

/-- **Couniversal arrows are detected by a family detecting zero objects.** -/
theorem bijective_map_comp_of_detects {C D ι : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D]
    {F : C ⥤ D} [F.IsLeftAdjoint] (G : ι → C)
    (hG : ∀ (i : ι) (n : ℤ), ∃ j, Nonempty (G j ≅ (G i)⟦n⟧))
    (hG₀ : ∀ Z : C, (∀ (i : ι) (φ : G i ⟶ Z), φ = 0) → IsZero Z) {v : C} {b : D} {w : F.obj v ⟶ b}
    (hw : ∀ i, Function.Bijective fun φ : G i ⟶ v => F.map φ ≫ w) (N : C) :
    Function.Bijective fun φ : N ⟶ v => F.map φ ≫ w := by
  let adj := Adjunction.ofIsLeftAdjoint F
  let ω : v ⟶ F.rightAdjoint.obj b := adj.homEquiv _ _ w
  have h (N : C) : (fun φ : N ⟶ v => φ ≫ ω) = adj.homEquiv _ _ ∘ fun φ => F.map φ ≫ w :=
    funext fun φ => (adj.homEquiv_naturality_left φ w).symm
  have : IsIso ω := Triangulated.isIso_of_bijective_of_detects G hG hG₀ ω fun i =>
    (congrArg Function.Bijective (h (G i))).mpr ((adj.homEquiv _ _).bijective.comp (hw i))
  exact (Function.Bijective.of_comp_iff' (adj.homEquiv N b).bijective _).1
    ((congrArg Function.Bijective (h N)).mp (asIso ω).homToEquiv.bijective)

end MainEquivalence
