import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.PushFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FullSubcomplexFinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.SliceArrow

/-!
# Finality of composition with an arrow between slices on a class of objects

Composition with an arrow between the slices over its ends keeps colimit cocones when it is a weak
equivalence on the spaces of maps from the objects of the class.

## Main results

* `Canon.RelativeExtension.isColimitCylinder_slicePush_of_isWeakEquivalence`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] (Q : C → Prop)
  {v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}
  (φ : (point w ⟶[SSet.{0}] point v).obj (op ⦋0⦌))

/-- The simplices of the nerve on the objects of a class. -/
abbrev objPart : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).Subcomplex :=
  (SimplicialNerve (ForgetEnrichment SSet.{0} C)).fullSubcomplex_o fun z ↦ Q (point z)

variable (v) in
/-- The slice on the objects of a class is the slice over their simplices. -/
noncomputable def objSliceIso :
    SSet.uliftFunctor.{u, 0}.obj ((objPart Q).preimage (SSet.overVertex.forget v) : SSet.{0}) ≅
      (slice (X := SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)))
        (objProp Q) ⟨v⟩ : SSet.{u}) where
  hom :=
    { app := fun _ ↦ ↾fun σ ↦
        ⟨⟨⟨σ.down.1.1⟩, congrArg ULift.up σ.down.1.2⟩, fun i ↦ σ.down.2 i⟩
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ ↾fun σ ↦
        ⟨⟨⟨σ.1.1.down, congrArg ULift.down σ.1.2⟩, fun i ↦ σ.2 i⟩⟩
      naturality := fun _ _ _ ↦ rfl }

/-- Composition with an arrow on slices is the one on the simplices over the class. -/
theorem objSliceIso_hom_slicePush :
    (objSliceIso.{u} Q w).hom ≫ slicePush Q φ =
      SSet.uliftFunctor.{u, 0}.map (pushOver φ (objPart Q)) ≫ (objSliceIso Q v).hom :=
  rfl

variable [SSet.Quasicategory (SimplicialNerve (ForgetEnrichment SSet.{0} C))]
  [∀ A A' : C, SSet.KanComplex (A ⟶[SSet.{0}] A')]

open SSet in
/-- Composition with an arrow keeps colimit cocones when it is a weak equivalence on the maps from
the objects of the class. -/
theorem isColimitCylinder_slicePush_of_isWeakEquivalence
    (hQ : ∀ z, Q (point z) → IsWeakEquivalence (postcompHom (point z) φ))
    {T : SSet.{u}} [Quasicategory T] {l : T _⦋0⦌} {f : (slice (X := SSet.uliftFunctor.{u, 0}.obj
      (SimplicialNerve (ForgetEnrichment SSet.{0} C))) (objProp Q) ⟨v⟩ : SSet.{u}) ⊗ Δ[1] ⟶ T}
    (hf : IsColimitCylinder f l) :
    IsColimitCylinder (slicePush.{u} Q φ ▷ Δ[1] ≫ f) l := by
  have := quasicategory_fullSubcomplex
    (X := SimplicialNerve (ForgetEnrichment SSet.{0} C)) fun z ↦ Q (point z)
  let a := objSliceIso.{u} Q v
  let b := objSliceIso.{u} Q w
  obtain ⟨G, H, hH, -⟩ := id hf
  have hf₁ : ι₁ ≫ f = const l := hH ▸ H.h₁
  have hk : ι₁ ≫ a.hom ▷ Δ[1] ≫ f = const l := by rw [ι₁_comp_assoc, hf₁, comp_const]
  have hbφ : ι₁ ≫ slicePush.{u} Q φ ▷ Δ[1] ≫ f = const l := by
    rw [ι₁_comp_assoc, hf₁, comp_const]
  refine (IsColimitCylinder.precomp_iff_rightAnodyne hbφ b.hom (rightAnodyne.of_isIso _)).1 ?_
  rw [← comp_whiskerRight_assoc, objSliceIso_hom_slicePush, comp_whiskerRight_assoc]
  exact (precomp_iff_pushOver φ (fun z hz ↦ hQ z (SSet.prop_of_mem_fullSubcomplex hz)) hk).2
    ((IsColimitCylinder.precomp_iff_rightAnodyne hf₁ a.hom (rightAnodyne.of_isIso _)).2 hf)

end Canon.RelativeExtension
