/-
The morphisms from the unit into a product of a simple object of the centre and a dual.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The colours of an annulus

An annulus with simple colours on its two circles has the morphisms from the unit into the
product of one colour with the dual of the other as its values: a line when the colours agree and
nothing otherwise.

## Main results

* `ShortProofs.TuraevViroExtended.finrank_unit_hom_out_tensor_rightDual`,
  `finrank_unit_hom_rightDual_out_tensor_out`: the two orders of the factors.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)

open Classical in
include hdim in
/-- Into a simple colour times a dual there is a line of morphisms from the unit or nothing. -/
theorem finrank_unit_hom_out_tensor_rightDual (z w : SimpleClass (DrinfeldCenter C)) :
    Module.finrank k (𝟙_ (DrinfeldCenter C) ⟶
        z.out ⊗ (HasRightDual.rightDual w.out : DrinfeldCenter C)) = if z = w then 1 else 0 := by
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) hdim
  have hs := TensorCat.isSplitSemisimple_out k hZ
  have := SimpleClass.simple_out z
  rw [finrank_hom_tensor_eq_finrank_hom_tensor_dual k z.out
      (HasRightDual.rightDual w.out : DrinfeldCenter C) w.out (𝟙_ _),
    (Linear.homCongr k (Iso.refl z.out) (λ_ w.out)).finrank_eq]
  split_ifs with h
  · subst h
    refine finrank_eq_one (𝟙 _) (SimpleClass.id_out_ne_zero z) fun g => ?_
    obtain ⟨c, hc⟩ := hs.scalar z g
    exact ⟨c, hc.symm⟩
  · have := hs.orth h
    exact Module.finrank_zero_of_subsingleton

open Classical in
include hdim in
/-- The other order of the factors. -/
theorem finrank_unit_hom_rightDual_out_tensor_out (z w : SimpleClass (DrinfeldCenter C)) :
    Module.finrank k (𝟙_ (DrinfeldCenter C) ⟶
        (HasRightDual.rightDual w.out : DrinfeldCenter C) ⊗ z.out) = if z = w then 1 else 0 :=
  (finrank_hom_tensor_comm k _ _ _).trans (finrank_unit_hom_out_tensor_rightDual k hdim z w)

end ShortProofs.TuraevViroExtended
