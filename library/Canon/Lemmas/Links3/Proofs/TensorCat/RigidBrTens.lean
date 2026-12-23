import Canon.Lemmas.PrTensor.RigidBrTensClosure

/-!
# The Morita theory of cp-rigid braided tensor categories

`PrTensorLemmas.rigidBrTens` is the sub-4-category of `BrTens` with the cp-rigid cells.  The
official `PrTensor.SubBrTens.IsRigidBrTens` is a condition on a sub-4-category of `BrTens`.  It
holds of that sub-4-category and of no other.

## Main results

* `Published3.Links.isRigidBrTens_iff_eq_rigidBrTens`: the condition singles out `rigidBrTens`.
-/

open PrTensor PrTensorLemmas

namespace Published3.Links

universe u

/-- **`RigidBrTens`.**  A sub-4-category of `BrTens` satisfies the official condition exactly when
it is `PrTensorLemmas.rigidBrTens`. -/
theorem isRigidBrTens_iff_eq_rigidBrTens {k : Type u} [Field k] (S : SubBrTens k) :
    S.IsRigidBrTens ↔ S = rigidBrTens k := by
  refine ⟨fun ⟨h₀, h₁, h₂, h₃⟩ => ?_, fun h => h ▸ isRigidBrTens_rigidBrTens k⟩
  have e₁ : ∀ {A B : BrTensCat k} (C : CentralAlg A B), S.one C ↔ IsRigidOneCell C := fun {A B} C =>
    ⟨fun h => ⟨(h₀ A).1 (S.obj_source h), (h₀ B).1 (S.obj_target h),
        (h₁ (X := ⟨A, S.obj_source h⟩) (Y := ⟨B, S.obj_target h⟩) C).1 h⟩,
      fun h => (h₁ (X := ⟨A, (h₀ A).2 h.1⟩) (Y := ⟨B, (h₀ B).2 h.2.1⟩) C).2 h.2.2⟩
  have e₂ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ IsRigidTwoCell M := fun {A B C D} M =>
    ⟨fun h =>
      have hC := S.one_source h
      ⟨(e₁ C).1 hC, (e₁ D).1 (S.one_target h), (h₂ (X := ⟨A, S.obj_source hC⟩)
        (Y := ⟨B, S.obj_target hC⟩) (C := ⟨C, hC⟩) (D := ⟨D, S.one_target h⟩) M).1 h⟩,
      fun h => (h₂ (X := ⟨A, (h₀ A).2 h.1.1⟩) (Y := ⟨B, (h₀ B).2 h.1.2.1⟩)
        (C := ⟨C, (e₁ C).2 h.1⟩) (D := ⟨D, (e₁ D).2 h.2.1⟩) M).2 h.2.2⟩
  have e₃ : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
      S.three f ↔ IsRigidTwoCell M ∧ IsRigidTwoCell N := fun {A B C D M N} f =>
    ⟨fun h => ⟨(e₂ M).1 (S.two_source h), (e₂ N).1 (S.two_target h)⟩,
      fun h => h₃ (X := ⟨A, (h₀ A).2 h.1.1.1⟩) (Y := ⟨B, (h₀ B).2 h.1.1.2.1⟩)
        (C := ⟨C, (e₁ C).2 h.1.1⟩) (D := ⟨D, (e₁ D).2 h.1.2.1⟩) (M := ⟨M, (e₂ M).2 h.1⟩)
        (N := ⟨N, (e₂ N).2 h.2⟩) f⟩
  obtain ⟨obj, one, two, three⟩ := S
  obtain rfl : obj = fun X => IsCpRigid k X.carrier := funext fun X => propext (h₀ X)
  obtain rfl : @one = @IsRigidOneCell k _ := by
    funext A B C
    exact propext (e₁ C)
  obtain rfl : @two = @IsRigidTwoCell k _ := by
    funext A B C D M
    exact propext (e₂ M)
  obtain rfl : @three = fun _ _ _ _ M N _ => IsRigidTwoCell M ∧ IsRigidTwoCell N := by
    funext A B C D M N f
    exact propext (e₃ f)
  rfl

end Published3.Links
