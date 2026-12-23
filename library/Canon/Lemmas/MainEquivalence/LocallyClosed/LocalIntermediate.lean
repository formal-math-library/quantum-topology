import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProductCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.OpenIntermediate

/-!
# D-modules that are near each point an intermediate extension

A quasi-coherent D-module that is isomorphic to a holonomic one near each point is holonomic.  If
the second one is the intermediate extension of the structure sheaf of an irreducible subvariety,
they are isomorphic.

## Main results

* `MainEquivalence.isHolonomicDModule_of_forall_restrictDModules`
* `MainEquivalence.nonempty_iso_of_forall_restrictDModules`
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite SatakeTheory

namespace MainEquivalence

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (hN : isQuasicoherentDModule X N)
  (h : ∀ x, ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ X) (_ : IsOpenImmersion j.left),
    x ∈ j.left.opensRange ∧ Nonempty ((restrictDModules j).obj M ≅ (restrictDModules j).obj N))

include hN h

/-- **A module that is near each point a holonomic one** is holonomic. -/
theorem isHolonomicDModule_of_forall_restrictDModules (hM : IsHolonomicDModule M) :
    IsHolonomicDModule N := by
  refine isHolonomicDModule_of_injective_restriction hN (W := ⊤)
    (fun U hU => (inf_top_eq U).symm ▸ hU.isCompact) (fun U _ s t hst => ?_) fun x _ => ?_
  · exact dSections_ext_nhds fun x hx => ⟨U ⊓ ⊤, inf_le_left, ⟨hx, trivial⟩, hst⟩
  · obtain ⟨V, j, _, hx, ⟨i⟩⟩ := h x
    obtain ⟨U, hU, hxU, m, ⟨c⟩⟩ := exists_affineOpens_coordinateSystem_le (k := k) hx
    obtain ⟨W, hW⟩ : ∃ W, j.left ''ᵁ W = U.1 :=
      ⟨j.left ⁻¹ᵁ U.1, (j.left.image_preimage_eq_opensRange_inf U.1).trans (inf_eq_right.2 hU)⟩
    obtain ⟨U, hUa⟩ := U
    subst hW
    refine ⟨⟨_, hUa⟩, m, c, hxU, ((isHolonomicDModule_iff.1 hM).2 ⟨_, hUa⟩ m c).of_surjective
      { toFun := dSectionsMap i.hom W
        map_add' := map_add (dSectionsMap i.hom W)
        map_smul' := fun P s => ?_ } fun s => ?_⟩
    · have e := (openOperatorsEquiv j W).symm_apply_apply P
      let s' : dSections ((restrictDModules j).obj M) W := s
      let t : dSections N (j.left ''ᵁ W) := dSectionsMap i.hom W s'
      have h₁ : openOperatorsEquiv j W P • s' = P • s := congrArg (fun Q => Q • s) e
      exact (congrArg (dSectionsMap i.hom W) h₁).symm.trans ((map_smul (dSectionsMap i.hom W)
        (openOperatorsEquiv j W P) s').trans (congrArg (fun Q => Q • t) e))
    · exact ⟨dSectionsMap i.inv W s, congr($(i.inv_hom_id).val.app (op W) s)⟩

/-- **A module that is near each point an intermediate extension** is this extension. -/
theorem nonempty_iso_of_forall_restrictDModules [IsAlgClosed k] [CompactSpace X.left]
    {C : Set X.left} (hC : IsLocallyClosed C) (hCi : IsIrreducible C)
    (hM : IsIntermediateExtensionOfStructure X C M) : Nonempty (M ≅ N) :=
  hM.nonempty_iso hC hCi (isIntermediateExtensionOfStructure_of_forall_exists
    (isHolonomicDModule_of_forall_restrictDModules hN h (isHolonomic_of_isIntermediateExtension hM))
    fun x => by
      obtain ⟨V, j, _, hx, ⟨i⟩⟩ := h x
      have : Smooth V.hom := Over.w j ▸ inferInstance
      exact ⟨V, j, ‹_›, hx, (isIntermediateExtensionOfStructure_restrictDModules j hM).of_iso i⟩)

end MainEquivalence
