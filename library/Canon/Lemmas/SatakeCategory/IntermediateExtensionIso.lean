/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure
import Canon.Lemmas.SatakeTheory.IntermediateClauses

/-!
# Intermediate extensions up to isomorphism

A module isomorphic to an intermediate extension of the structure sheaf of a subvariety is one.

## Main results

* `ClassicalLanglands.IsIntermediateExtensionOfStructure.of_iso`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite SatakeTheory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- A module whose sections on `V` map isomorphically to those of a delta module is one there. -/
private theorem isDeltaOn_of_bijective {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {V : X.left.Opens} {hV : IsAffineOpen V} {n : ℕ}
    {c : CoordinateSystem k Γ(X.left, V) (Fin n)} {S : Set (Fin n)}
    (h : IsDeltaOn M' hV c S) (f : M ⟶ M') (hf : Function.Bijective (f.val.app (op V))) :
    IsDeltaOn M hV c S := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (LinearEquiv.ofBijective (dSectionsMap f V) hf).symm⟩

variable [Smooth X.hom] {Y : Set X.left} {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A module isomorphic to an intermediate extension is one. -/
theorem IsIntermediateExtensionOfStructure.of_iso (h : IsIntermediateExtensionOfStructure X Y M)
    (e : M ≅ M') : IsIntermediateExtensionOfStructure X Y M' := by
  obtain ⟨hhol, hzero, hfree, hchart⟩ := isIntermediateExtensionOfStructure_iff.1 h
  refine isIntermediateExtensionOfStructure_iff.2
    ⟨(IsHolonomicDModule (X := X)).prop_of_iso e hhol, fun V hV => ?_, fun N hN hN0 => ?_,
      fun x hx => ?_⟩
  · have := hzero V hV
    exact (Function.LeftInverse.injective (g := e.hom.val.app (op V)) fun z =>
      congrArg (fun q : M' ⟶ M' => q.val.app (op V) z) e.inv_hom_id).subsingleton
  · refine ⟨fun f => ?_, fun g => ?_⟩
    · exact (cancel_mono e.inv).1 (((hfree N hN hN0).1 (f ≫ e.inv)).trans
        Limits.zero_comp.symm)
    · exact (cancel_epi e.hom).1 (((hfree N hN hN0).2 (e.hom ≫ g)).trans
        Limits.comp_zero.symm)
  · obtain ⟨V, hV, n, c, S, hxV, hS, hφ⟩ := hchart x hx
    refine ⟨V, hV, n, c, S, hxV, hS, isDeltaOn_of_bijective hφ e.inv
      ⟨Function.LeftInverse.injective (g := e.hom.val.app (op V)) fun z =>
        congrArg (fun q : M' ⟶ M' => q.val.app (op V) z) e.inv_hom_id,
        fun z => ⟨e.hom.val.app (op V) z,
          congrArg (fun q : M ⟶ M => q.val.app (op V) z) e.hom_inv_id⟩⟩⟩

end ClassicalLanglands

end
