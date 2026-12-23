import Canon.Lemmas.ClassicalLanglands.DModule.ExtensionImage
import Canon.Lemmas.ClassicalLanglands.DModule.SimpleSupportedCover

/-!
# Modules generated along a subscheme in the classification

Let `B` be a quasi-coherent D-module generated along an immersion `f : Z → X` by a connection `L`
in adapted coordinates, as `f_* L` is. Then `B` has non-zero sections on the affine opens off the
boundary that meet `Z`, and for the closed subscheme of an affine open cut out by coordinates its
sections on the open have the global sections of `L` as kernel of the coordinates.

## Main results

* `ClassicalLanglands.nontrivial_sectionsModule_of_isGeneratedAlong`
-/

universe u

noncomputable section

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Nontrivial

variable {Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}
  {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}

variable [IsAlgClosed k] [Smooth X.hom] [Smooth Z.hom] [IsImmersion f.left]
  [IrreducibleSpace Z.left]

omit [IsAlgClosed k] in
/-- **Non-zero sections at the subscheme.** -/
theorem nontrivial_sectionsModule_of_isGeneratedAlong (hB : isQuasicoherentDModule X B)
    (hL : IsIntegrableConnection L) (hLs : IsSimpleDModule L)
    (hgen : ∀ U (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U)) (r d : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d)), U ≤ f.left.coborderRange →
      RingHom.ker (preimageSections f U) = c.subspaceIdeal → IsGeneratedAlong f B L hU hV c)
    (U : X.left.Opens) (hU : IsAffineOpen U) (hUW : U ≤ awayFromBoundary f)
    (hne : ((U : Set X.left) ∩ Set.range f.left).Nonempty) :
    Nontrivial (sectionsModule X B U) := by
  obtain ⟨x, hxU, z, hz⟩ := hne
  obtain ⟨U', hU', hxU', hle, h⟩ := exists_adapted_affineOpen f (W := U) hUW hxU
  have hz' : z ∈ f.left ⁻¹ᵁ U' := show f.left z ∈ U' from hz ▸ hxU'
  rcases h with hbot | ⟨hV, -, r, d, c, hc⟩
  · rw [hbot] at hz'
    exact hz'.elim
  · obtain ⟨j, hinj, -⟩ := hgen U' hU' hV r d c (hle.trans hUW) hc
    have := nontrivial_sectionsModule hLs hL hV ⟨z, hz'⟩
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have := subsingleton_sectionsModule_of_le hB hU hle
    exact not_subsingleton _ hinj.subsingleton

end Nontrivial

end SatakePackage.ClassicalLanglands
