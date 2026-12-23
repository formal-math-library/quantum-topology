/-
The Witt group as the group of classes modulo Drinfeld centres.
-/
import Canon.Lemmas.TensorCat.WittGroup.Basic

/-!
# The Witt group and the classes modulo Drinfeld centres

Two non-degenerate braided fusion categories are Witt equivalent exactly when their classes up to
braided equivalence agree modulo those of the Drinfeld centres.  So the Witt group is the quotient
of the monoid of these classes by the submonoid of the centres.

* `TensorCat.NondegenerateBraidedFusionCat.wittClassHom k`: the homomorphism from the Witt group to
  this quotient that keeps the classes of the categories;
* `TensorCat.NondegenerateBraidedFusionCat.wittClassHom_bijective`: it is an isomorphism.
-/

universe w v

noncomputable section

namespace TensorCat.NondegenerateBraidedFusionCat

/-- The homomorphism from the Witt group to the classes modulo Drinfeld centres. -/
def wittClassHom (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k] :
    WittGroup.{w, v} k →* WittClass.{w, v} k :=
  WittGroup.lift wittClass (fun _ _ h => wittClass_eq_iff_isWittEquivalent.2 h)
    fun _ _ _ h => wittClass_eq_mul h

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k]

/-- The Witt class of `C` goes to the class of `C` modulo Drinfeld centres. -/
theorem wittClassHom_mk (C : NondegenerateBraidedFusionCat.{w, v} k) :
    wittClassHom k (WittGroup.mk C) = wittClass C :=
  rfl

/-- The Witt group is the group of classes modulo Drinfeld centres. -/
theorem wittClassHom_bijective (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Small.{v} k] :
    Function.Bijective (wittClassHom.{w, v} k) := by
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · obtain ⟨C, rfl⟩ := WittGroup.mk_surjective x
    obtain ⟨D, rfl⟩ := WittGroup.mk_surjective y
    exact WittGroup.mk_eq_mk_iff.2 (wittClass_eq_iff_isWittEquivalent.1 h)
  · obtain ⟨C, rfl⟩ := wittClass_surjective x
    exact ⟨_, wittClassHom_mk C⟩

end TensorCat.NondegenerateBraidedFusionCat
