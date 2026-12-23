/-
A braided crossed extension whose lift is not trivial.
-/
import Canon.Lemmas.GroupCohomology.EvenCyclicDivisible
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionLift
import Canon.Lemmas.TensorCat.Picard.InversionLift

/-!
# An extension with lift inversion

The fourth obstruction of a lift over the group of order two lies in `H⁴(ℤ/2, ℂ^×) = 0`, so the
lift of inversion on the lines of `ℤ/3` has a braided crossed extension, and the translation of
that extension moves a line.

* `TensorCat.InversionExample.exists_liftedExtension_inversion`.
-/

noncomputable section

namespace TensorCat.InversionExample

open CategoryTheory MonoidalCategory

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- Every element of `ℂ^×`, written additively, is twice another. -/
theorem exists_two_nsmul (v : ULift.{1} (Additive ℂˣ)) :
    ∃ u : ULift.{1} (Additive ℂˣ), Fintype.card Two • u = v := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul v.down : ℂˣ) : ℂ) two_pos
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact (Additive.toMul v.down).ne_zero (hz.symm.trans (zero_pow two_ne_zero))
  refine ⟨⟨Additive.ofMul (Units.mk0 z hz0)⟩, ?_⟩
  rw [show Fintype.card Two = 2 from rfl]
  apply ULift.down_injective
  apply Additive.toMul.injective
  exact Units.ext (by simpa using hz)

/-- **An extension with a lift that is not trivial**: some lift of inversion on the lines of
`ℤ/3` has a braided crossed extension, in which the translation by the non-trivial element moves
a line of `C`. -/
theorem exists_liftedExtension_inversion :
    ∃ (L : MonoidalFunctor (Discrete Two) (BraidedAutGroupoid ℂ lines.carrier))
      (E : LiftedExtension L),
      IsEmpty ((E.extension.total.crossed.action.F Two.gen).obj
        (E.incl.obj (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1))) ≅
          E.incl.obj (VecG.single ℂ lineCocycle (Multiplicative.ofAdd 1))) := by
  obtain ⟨L, hL⟩ := exists_lift_inversion
  obtain ⟨x, -, hx⟩ := exists_fourthObstruction_liftedExtension_iff L lines_hasTrivialMugerCenter
  have hgen : ∀ g : Two, g ∈ Subgroup.zpowers Two.gen := fun g => by
    obtain rfl | rfl := (show ∀ g : Two, g = 1 ∨ g = Two.gen by decide) g
    · exact one_mem _
    · exact Subgroup.mem_zpowers _
  obtain ⟨E⟩ := hx.2 (groupCohomology.even_trivial_eq_zero Two.gen hgen 4 (by decide)
    exists_two_nsmul x)
  refine ⟨L, E, ⟨fun e => ?_⟩⟩
  have := E.extension.isEquivalence
  exact hL.false (E.incl.preimageIso
    ((((E.extension.total.crossed.grading.component 1).ι).mapIso
      ((E.liftIso _).app _)).symm ≪≫ e))

end TensorCat.InversionExample

end
