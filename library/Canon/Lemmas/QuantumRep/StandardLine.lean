/-
The operator space of the standard closed surface of genus `g`: never zero, and a line at the
parameters where every link is a scalar.
-/
import Canon.Lemmas.QuantumRep.ThickenedStandard
import Canon.Lemmas.QuantumRep.LevelTwo
import Canon.Lemmas.QuantumRep.SixthRootRadical
import Canon.Lemmas.Skein.Bracket.Functional

/-!
# The operator space of the closed surface of genus `g`

The thickening of the standard closed surface of genus `g` has a smooth injective
orientation-preserving map into `ℝ³` (`QuantumRep.exists_embedding_thickened_standard`).  So the
Kauffman bracket of the image in `ℝ³` is a linear form on its skein module that vanishes on the
radical, and the class of the empty link in the operator space of the surface without marked
points is not zero, at every parameter.  At the parameters with `A ^ 4 = -1` and with
`A ^ 2 = A - 1` the operator space is spanned by the class of the empty link, so it is a line,
also with marked points whose colours have the scalar of a trivial component there.

## Main results

* `QuantumRep.OperatorSpace.mk_empty_ne_zero_standard`: without marked points the class of the
  empty link is not zero, at every parameter.
* `QuantumRep.OperatorSpace.finrank_standard_of_pow_four`: at `A ^ 4 = -1`, with marked points of
  even colours, the operator space has dimension `1`.
* `QuantumRep.OperatorSpace.finrank_standard_of_sq_eq_sub_one`: at `A ^ 2 = A - 1`, with marked
  points whose colours are not `2` modulo `3`, the operator space has dimension `1`.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep.OperatorSpace

variable (g : ℕ) (o : Manifold.Orientation (𝓡 2) (Surface.standard g))
  (c : ConnectedComponents ((𝓡 2).boundary (Surface.standard g)) → ℕ)
  (d : Surface.standard g → ℕ)

/-- The standard closed surface of genus `g` has no boundary point. -/
theorem isEmpty_boundary_standard : IsEmpty ((𝓡 2).boundary (Surface.standard g)) :=
  ⟨fun y => absurd ((congrArg (fun s : Set (Surface.standard g) => (y : Surface.standard g) ∈ s)
    (Surface.boundary_standard g)).mp y.2) (notMem_empty _)⟩

/-- **The operator space of the closed surface of genus `g` is not zero**: without marked points
the class of the empty link is not zero, at every parameter `A`.  The Kauffman bracket of the
image in `ℝ³` is a linear form which vanishes on the radical and is `1` on the empty link. -/
theorem mk_empty_ne_zero_standard (A : ℂˣ) :
    mk o (∅ : Set (Surface.standard g)) A c d ∅ ≠ 0 := by
  have := isEmpty_boundary_standard g
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_standard g o
  obtain ⟨j', hj', hinj', ho'⟩ :=
    exists_embedding_punctured (∅ : Set (Surface.standard g)) hj hinj ho
  rw [Ne, OperatorSpace.mk_eq_zero_iff, relations_eq_radical]
  refine mk_empty_notMem_radical_of_functional (Skein.SkeinModule.bracket A) ?_ hj' hinj' ho'
  rw [Skein.SkeinModule.bracket_mk, Skein.FramedLink.bracket_empty]
  exact one_ne_zero

/-- At `A ^ 4 = -1` the operator space of the closed surface of genus `g` with any set of marked
points of even colours has dimension `1`. -/
theorem finrank_standard_of_pow_four (P : Set (Surface.standard g)) {A : ℂˣ}
    (hA : (A : ℂ) ^ 4 = -1) (hd : ∀ p ∈ P, Even (d p)) :
    Module.finrank ℂ (OperatorSpace o P A c d) = 1 :=
  finrank_eq_one _ (mk_empty_ne_zero_standard_of_even g o P hA c d hd) fun w =>
    (exists_eq_smul_mk_empty_of_pow_four o P c d hA w).imp fun _ h => h.symm

/-- At `A ^ 2 = A - 1` the class of the empty link of the closed surface of genus `g` with any
set of marked points whose colours are not `2` modulo `3` is not zero. -/
theorem mk_empty_ne_zero_standard_of_sq_eq_sub_one (P : Set (Surface.standard g)) {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 = A - 1) (hd : ∀ p ∈ P, d p % 3 ≠ 2) : mk o P A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_standard g o
  exact mk_empty_ne_zero_of_peripheralValue_eq_one c d hA
    (fun b => (isEmpty_boundary_standard g).elim (ConnectedComponents.surjective_coe b).choose)
    (fun p hp => peripheralValue_eq_one_of_sq_eq_sub_one hA (hd p hp)) hj hinj ho

/-- At `A ^ 2 = A - 1` the operator space of the closed surface of genus `g` with any set of
marked points whose colours are not `2` modulo `3` has dimension `1`. -/
theorem finrank_standard_of_sq_eq_sub_one (P : Set (Surface.standard g)) {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 = A - 1) (hd : ∀ p ∈ P, d p % 3 ≠ 2) :
    Module.finrank ℂ (OperatorSpace o P A c d) = 1 :=
  finrank_eq_one _ (mk_empty_ne_zero_standard_of_sq_eq_sub_one g o c d P hA hd) fun w =>
    (exists_eq_smul_mk_empty_of_sq_eq_sub_one o P c d hA w).imp fun _ h => h.symm

end QuantumRep.OperatorSpace
