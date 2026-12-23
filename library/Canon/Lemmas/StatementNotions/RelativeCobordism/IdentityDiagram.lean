/-
The admissible identity diagrams present the identity cobordisms.
-/
import Canon.Kirby.HandlebodyCategory
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.IdentityTensor
import Canon.Lemmas.StatementNotions.RelativeCobordism.ClaspInverse
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnErased
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugComposite
import Canon.Lemmas.StatementNotions.RelativeCobordism.EmptyDiagram
import Canon.Lemmas.StatementNotions.RelativeCobordism.Juxtaposed
import Canon.Lemmas.StatementNotions.RelativeCobordism.LinkedArcs
import Canon.Lemmas.StatementNotions.RelativeCobordism.MirrorHook

/-!
# What the identity diagrams present

A bottom arc and a top arc that pass together through one dotted unknot present the identity
cobordism of genus one, and `s` such pairs side by side that of genus `s`.  Erasing the dotted
unknot, which links the two arcs, leaves a clasp stacked on its mirror image.

## Main results

* `StatementNotions.drawsClass_idDiagramOne`: the framed tangles of the diagram of one pair.
* `StatementNotions.presentsCobordism_idDiagram`: the identity diagrams present the identities.
-/

open CategoryTheory MonoidalCategory Pivotal TangleB TangleB.RibbonCat FurtherTheory.CylinderValues
open FiniteTypeFoundations Kirby

noncomputable section

namespace StatementNotions

/-- Two arcs linked through a circle, bracketed as in the identity diagram. -/
theorem linkedArcsRight_eq {C : Type*} [Category C] [MonoidalCategory C] {A A' P P' : C}
    (η : 𝟙_ C ⟶ A ⊗ A') (m : P' ⊗ A ⟶ P' ⊗ A) (e : P ⊗ P' ⟶ 𝟙_ C) :
    linkedArcsRight η m e = ((ρ_ (P ⊗ P')).inv ≫ (𝟙 (P ⊗ P') ⊗ₘ η) ≫ (α_ P P' (A ⊗ A')).hom ≫
      P ◁ (α_ P' A A').inv ≫ (α_ P (P' ⊗ A) A').inv) ≫
        ((𝟙 P ⊗ₘ m) ≫ (α_ P P' A).inv ≫ (e ⊗ₘ 𝟙 A) ≫ (λ_ A).hom ⊗ₘ 𝟙 A') := by
  unfold linkedArcsRight
  monoidal

/-- **A circle that links two arcs**, erased, leaves a clasp stacked on its mirror image. -/
theorem linkedArcsRight_ringWord :
    linkedArcsRight (A := pt true) (A' := pt false) (P := pt true) (P' := pt false) (cup true)
      (RingClass.ringWord [false, true]) (cap false) = hook true true ≫ mirrorHook true true := by
  have h : RingClass.ringWord [false, true] = circleBetween (X := pt false) (Y := pt true)
      (R := pt true) (R' := pt false) (cup true) (monodromy (pt false) (pt true))
      ((β_ (pt true) (pt false)).inv ≫ (β_ (pt false) (pt true)).inv) (cap false) :=
    (ringLeft_eq_linkedCircle (W := ofList [false, true]) (R := pt true) (R' := pt false)
      (cup true) (cap false)).trans
      (circleBetween_monodromy_inv (X := pt false) (Y := pt true) _ _).symm
  rw [h]
  refine (linkedArcsRight_comp _ _ _ _ _ _).symm.trans ?_
  rw [linkedArcsRight_monodromy, linkedArcsRight_monodromy_inv]
  rfl

/-- **The framed tangles of the identity diagram** of one pair of ends. -/
theorem drawsClass_idDiagramOne : DrawsClass idDiagramOne (v := FT.of [true, false])
    (w := FT.of [true, false]) (FT.classFunctor.map (hook true true ≫ mirrorHook true true)) := by
  have h := ((DrawsClass.id [true, false]).tensor (.cup true)).comp
    ((((DrawsClass.id [true]).tensor (drawsClass_meridianCircle [false, true]).ring).comp
      ((DrawsClass.cap false).tensor (.id [true]))).tensor (.id [false]))
  have hc : ∀ {a b c : RibbonCat} {f : a ⟶ b} {g : b ⟶ c} {f' : FT.classFunctor.obj a ⟶ _}
      {g' : FT.classFunctor.obj b ⟶ _}, FT.classFunctor.map f = f' → FT.classFunctor.map g = g' →
      FT.classFunctor.map (f ≫ g) = f' ≫ g' := fun hf hg => by
    rw [Functor.map_comp, hf, hg]
  have e : FT.classFunctor.map (linkedArcsRight (A := pt true) (A' := pt false) (P := pt true)
      (P' := pt false) (RibbonCat.cup true) (RingClass.ringWord [false, true])
        (RibbonCat.cap false)) = _ :=
    (congrArg FT.classFunctor.map (linkedArcsRight_eq _ _ _)).trans
      (hc (hc (FT.classFunctor.map_id _) (hc ((FT.classFunctor_map_tensorHom _ _).trans
          (congrArg₂ (· ⊗ₘ ·) (FT.classFunctor.map_id _) (FT.classFunctor_map_cup true)))
          (FT.classFunctor.map_id _)))
        ((FT.classFunctor_map_tensorHom _ _).trans (congrArg₂ (· ⊗ₘ ·)
          (hc ((FT.classFunctor_map_tensorHom _ _).trans (congrArg₂ (· ⊗ₘ ·)
            (FT.classFunctor.map_id _) (RingClass.classFunctor_map_ringWord [false, true])))
            (hc (FT.classFunctor.map_id _) (hc ((FT.classFunctor_map_tensorHom _ _).trans
              (congrArg₂ (· ⊗ₘ ·) (FT.classFunctor_map_cap false) (FT.classFunctor.map_id _)))
              (FT.classFunctor.map_id _)))) (FT.classFunctor.map_id _))))
  have key : ∀ {A B D E F G : FT} (x : A ⟶ B ⊗ F) (y : B ⟶ D) (z : D ⟶ E) (w : F ⟶ G),
      (𝟙 A ≫ x ≫ 𝟙 (B ⊗ F)) ≫ (y ≫ 𝟙 D ≫ z ≫ 𝟙 E ⊗ₘ w) = x ≫ (y ≫ z ⊗ₘ w) := by
    intros
    simp
  refine Eq.mpr (congrArg (DrawsClass (v := FT.of [true, false]) (w := FT.of [true, false]) _)
    ((congrArg FT.classFunctor.map linkedArcsRight_ringWord.symm).trans (e.trans ?_))) h
  exact key (A := FT.of [true, false]) (B := FT.of [true, false, true]) (F := FT.of [false])
    (D := FT.of [true, false, true]) (E := FT.of [true]) (G := FT.of [false]) _ _ _ _

/-- The identity diagram of one pair of ends presents the identity of genus one. -/
theorem presentsCobordism_idDiagramOne : PresentsCobordism (s := 1) (t := 1) idDiagramOne
    (CobordismClass.mk (Cobordism.identity 1)) := by
  obtain ⟨S, hS, hc⟩ := exists_isClaspTangle 1
  obtain ⟨T, M, M', hT, hM, hM', e⟩ := exists_inverse_digs hS
  refine presentsCobordism_iff.2 ⟨_, _, _, drawsClass_idDiagramOne, ?_⟩
  have h := DugClass.comp
    ⟨0, S.mirror, T, M', isMember_claspTangle_mirror hc, hT, hM', rfl⟩
    ⟨0, S, _, M, isMember_claspTangle hc, isSurgeryPresentation_claspBottomTop hS, hM, rfl⟩
  exact e ▸ Eq.mpr (congrArg (DugClass · _) (FT.classFunctor.map_comp _ _)) h

/-- **The identity diagrams present the identity cobordisms.** -/
theorem presentsCobordism_idDiagram :
    ∀ s : ℕ, PresentsCobordism (idDiagram s) (CobordismClass.mk (Cobordism.identity s))
  | 0 => presentsCobordism_id_zero
  | s + 1 =>
    (congrArg (PresentsCobordism (idDiagram (s + 1)))
      (CobordismClass.tensor_mk (Cobordism.isTensor_identity s 1))).mp
        ((presentsCobordism_idDiagram s).tensor presentsCobordism_idDiagramOne .rfl)

end StatementNotions

end
