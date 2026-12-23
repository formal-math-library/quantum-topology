/-
The classifying space of the Picard 2-group: Kan nerve and homotopy groups.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwoGroupNerve
import Canon.TensorCat.Picard

/-!
# The homotopy type of the classifying space of the Picard 2-group

Let `C` be a non-degenerate braided fusion category. Its classifying simplicial set is the nerve of
the Picard 2-group that every braided fusion category has, whose homotopy groups are known.

* `TensorCat.kanComplex_picardSSet`, `TensorCat.pathConnectedSpace_picardSSet`.
* `TensorCat.exists_picardClasses_equiv_pi_one`: `π₁` is the Picard group.
* `TensorCat.nonempty_pi_two_picard_mulEquiv`: `π₂` is the group of invertible objects of `C`.
* `TensorCat.nonempty_pi_three_picard_mulEquiv`, `TensorCat.subsingleton_pi_picard_of_four_le`:
  `π₃` is the group of units of the field and the higher groups vanish.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Published5

open scoped Topology

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

/-- **The nerve of the Picard 2-group is a Kan complex.** -/
theorem kanComplex_picardSSet : SSet.KanComplex (picardSSet C hC) :=
  kanComplex_picardNerve C

/-- **The classifying space of the Picard 2-group is path connected.** -/
theorem pathConnectedSpace_picardSSet : PathConnectedSpace (SSet.toTop.obj (picardSSet C hC)) :=
  pathConnectedSpace_picardNerve C

/-- **The fundamental group is the Picard group**, with the product of module categories. -/
theorem exists_picardClasses_equiv_pi_one :
    ∃ φ : PicardClasses k C ≃
        π_ 1 (SSet.toTop.obj (picardSSet C hC)) (SSet.realizationPoint (picardVertex C hC)),
      ∀ M N Q : { M : SemisimpleModuleCat k C // M.IsInvertible },
        Nonempty (SemisimpleModuleCat.Product M.1 N.1 Q.1) →
          φ (Quot.mk _ Q) = φ (Quot.mk _ M) * φ (Quot.mk _ N) := by
  let := PicardClasses.group (k := k) (C := C)
  obtain ⟨e⟩ := nonempty_pi_one_picardNerve_mulEquiv C
  exact ⟨e.symm.toEquiv, fun M N Q ⟨c⟩ =>
    (congrArg e.symm (FurtherTheory.mk_mul_mk c).symm).trans (map_mul e.symm _ _)⟩

/-- **The second homotopy group is the group of invertible objects of `C`.** -/
theorem nonempty_pi_two_picard_mulEquiv :
    Nonempty (π_ 2 (SSet.toTop.obj (picardSSet C hC)) (SSet.realizationPoint (picardVertex C hC)) ≃*
      (Skeleton C.carrier)ˣ) :=
  nonempty_pi_two_picardNerve_mulEquiv C

/-- **The third homotopy group is the group of units of the field.** -/
theorem nonempty_pi_three_picard_mulEquiv :
    Nonempty (π_ 3 (SSet.toTop.obj (picardSSet C hC)) (SSet.realizationPoint (picardVertex C hC)) ≃*
      kˣ) :=
  nonempty_pi_three_picardNerve_mulEquiv C

/-- **The higher homotopy groups are trivial.** -/
theorem subsingleton_pi_picard_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Subsingleton
      (π_ n (SSet.toTop.obj (picardSSet C hC)) (SSet.realizationPoint (picardVertex C hC))) :=
  subsingleton_pi_picardNerve_of_four_le C hn

end TensorCat

end
