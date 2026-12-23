import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses

/-!
# Universal arrows from twists of sheaves

An arrow from the twist of a sheaf by an invertible class from the target that is universal to
pullback gives a universal arrow from the sheaf.

## Main results

* `SatakeTheory.MainEquivalence.exists_untwistedArrow`
* `SatakeTheory.MainEquivalence.nonempty_twist_iso`: pullbacks of twists, after another twist.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- **Universal arrows from the twist of a sheaf** give universal arrows from the sheaf. -/
theorem exists_untwistedArrow (p : Z ⟶ Y) (c : (SheafClasses Y)ˣ) {w : SheafClasses Z}
    (hw : w = pullbackClass p c.val) {M : StableHomotopy (isStableCategory_qcoh Z)}
    {N : StableHomotopy (isStableCategory_qcoh Y)} {η : (hoTensor w).obj M ⟶ (hoPull p).obj N}
    (hη : (hoPull p).IsUniversalArrowTo η) :
    ∃ θ : M ⟶ (hoPull p).obj ((hoTensor (c⁻¹).val).obj N), (hoPull p).IsUniversalArrowTo θ := by
  subst hw
  obtain ⟨θ, hθ, -⟩ := exists_twistedArrow p c⁻¹ hη
  obtain ⟨j⟩ :=
    Tori.nonempty_tensorClass_mul_iso (pullbackClass p c.val) (pullbackClass p (c⁻¹).val)
  obtain ⟨l⟩ := Tori.nonempty_tensorClass_one_iso (Y := Z)
  rw [← map_mul, c.mul_inv, map_one] at j
  exact ⟨_, (Functor.IsUniversalArrowTo.precomp_iff ((j ≪≫ l).app M).inv _).2 hθ⟩

/-- Inverse images of twists, after a twist. -/
theorem nonempty_twist_iso (p : Z ⟶ Y) (c : SheafClasses Y) (w : (SheafClasses Z)ˣ)
    (N : StableHomotopy (isStableCategory_qcoh Y)) :
    Nonempty ((hoTensor (w.val * pullbackClass p c)).obj
      ((hoTensor (w⁻¹).val).obj ((hoPull p).obj N)) ≅ (hoPull p).obj ((hoTensor c).obj N)) := by
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso p c
  obtain ⟨j⟩ := Tori.nonempty_tensorClass_mul_iso (w⁻¹).val (w.val * pullbackClass p c)
  rw [← mul_assoc, w.inv_mul, one_mul] at j
  exact ⟨j.app _ ≪≫ (i.app N).symm⟩

end SatakeTheory.MainEquivalence

end
