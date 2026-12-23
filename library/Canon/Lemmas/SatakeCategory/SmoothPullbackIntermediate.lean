/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeCategory.SmoothPullbackQuotient
import Canon.Lemmas.SatakeCategory.SmoothPullbackSubobject
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.NoetherianSpace

/-!
# Inverse images of intermediate extensions along smooth morphisms

Smooth morphisms are open, so preimages commute with closures; their inverse images keep delta
modules, keep vanishing, and create no submodules or quotients on the boundary.  So the inverse
image of an intermediate extension of a structure sheaf is one of the preimage.

## Main results

* `ClassicalLanglands.IsIntermediateExtensionOfStructure.transferPullback`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [Smooth Y.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- The inverse image of a module vanishing on an open vanishes on its preimage. -/
theorem isZeroOn_transferPullback (hM : isQuasicoherentDModule Y M) {O : Y.left.Opens}
    (h : IsZeroOn M O) : IsZeroOn (transferPullback f M) (f.left ⁻¹ᵁ O) := fun W hW =>
  subsingleton_of_forall_eq (0 : DSections (transferPullback f M) W) fun s => by
    refine dSections_ext_nhds fun x hx => ?_
    obtain ⟨V, hV, hxV, hVO⟩ :=
      exists_isAffineOpen_mem_and_subset (show f.left x ∈ O from hW hx)
    obtain ⟨A, hA, hxA, hAW⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ W ⊓ f.left ⁻¹ᵁ V from ⟨hx, hxV⟩)
    have hA₁ : A ≤ W := fun y hy => (hAW hy).1
    have hA₂ : A ≤ f.left ⁻¹ᵁ V := fun y hy => (hAW hy).2
    refine ⟨A, hA₁, hxA, ?_⟩
    suffices H : ∀ t : DSections (transferPullback f M) A, t = 0 from (H _).trans (H _).symm
    intro t
    have ht := (closure_range_transferUnitOn f hM hV hA hA₂).ge (AddSubgroup.mem_top t)
    refine AddSubgroup.mem_bot.1 ((AddSubgroup.closure_le (K := ⊥)).2 ?_ ht)
    rintro _ ⟨⟨b, m⟩, rfl⟩
    show functionSMul (transferPullback f M) b (transferUnitOn f M hA₂ m) = 0
    rw [@Subsingleton.elim (dSections M V) (h V hVO) m (0 : DSections M V), map_zero]
    exact smul_zero (M := (differentialOperatorSheaf X).obj.obj (op A)) _

variable [Smooth X.hom] [Smooth f.left] [QuasiCompact f.left] [NoetherianSpace Y.left]

/-- **The inverse image of an intermediate extension along a smooth morphism** is the intermediate
extension of the preimage. -/
theorem IsIntermediateExtensionOfStructure.transferPullback {Z : Set Y.left}
    (h : IsIntermediateExtensionOfStructure Y Z M) :
    IsIntermediateExtensionOfStructure X (f.left ⁻¹' Z) (transferPullback f M) := by
  obtain ⟨hhol, hzero, hfree, hchart⟩ := h
  have hqc : isQuasicoherentDModule Y M := hhol.1.1
  have : QuasiSeparatedSpace Y.left := ⟨fun _ _ _ _ _ _ => NoetherianSpace.isCompact _⟩
  have hcl : ∀ S : Set Y.left, closure (f.left ⁻¹' S) = f.left ⁻¹' closure S := fun S =>
    (f.left.isOpenMap.preimage_closure_eq_closure_preimage f.left.continuous S).symm
  have hbd : closure (closure (f.left ⁻¹' Z) \ f.left ⁻¹' Z) =
      f.left ⁻¹' closure (closure Z \ Z) := by
    rw [hcl, ← Set.preimage_sdiff, hcl]
  let O : Y.left.Opens := ⟨(closure (closure Z \ Z))ᶜ, isClosed_closure.isOpen_compl⟩
  refine ⟨isHolonomicDModule_transferPullback f hhol, fun W hW => ?_, fun N hN hN0 => ?_,
    fun x hx => ?_⟩
  · exact isZeroOn_transferPullback f hqc hzero W fun y hy hy' => hW hy ((hcl Z).symm ▸ hy')
  · have hN0' : IsZeroOn N (f.left ⁻¹ᵁ O) := fun W hW =>
      hN0 W fun y hy hy' => hW hy (hbd.le hy')
    exact ⟨fun g => eq_zero_to_transferPullback_of_isZeroOn f hqc
        (fun A _ => NoetherianSpace.isCompact _) (fun P hP hP0 i => (hfree P hP hP0).1 i) hN0' g,
      fun g => eq_zero_of_isZeroOn_compl_preimage f g hqc isClosed_closure
        (fun Q hQ hQ0 φ => (hfree Q hQ hQ0).2 φ) hN hN0'⟩
  · obtain ⟨V, hV, n, c, S, hxV, hS, ⟨e⟩⟩ := hchart (f.left x) hx
    obtain ⟨W, hW, m, c', S', hxW, hS', he⟩ :=
      exists_deltaChart_transferPullback f hqc hV c S e hS hxV
    exact ⟨W, hW, m, c', S', hxW, hS', he⟩

end ClassicalLanglands

end
