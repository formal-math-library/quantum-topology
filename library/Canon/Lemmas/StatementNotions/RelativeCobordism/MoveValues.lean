/-
Front boundary equivalent diagrams of Kirby tangles have the same value.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DiagramValue
import Canon.Lemmas.StatementNotions.RelativeCobordism.MarkedBundle

/-!
# Front boundary equivalence keeps the value

The parallels of a marked strand in a diagram of a Kirby tangle have a linked family for their
values.  So slides and cancelling pairs keep the value as soon as the strand is a surgery strand,
and the values of front boundary equivalent diagrams agree.

## Main results

* `CategoryTheory.WordCategory.Ends.isLinked_realize`: the parallels of a marked strand.
* `CategoryTheory.WordCategory.Ends.value_eq_of_frontBoundaryEquiv`: the values agree.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.LinkedFamily Pivotal
open Kirby

namespace CategoryTheory.WordCategory.Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [WordCategory C] [BraidedCategory C]
  [ExactPairing (Ends.mk 1 : Ends C) (Ends.mk 1 : Ends C)] [LeftRigidCategory (Ends C)]

variable {θ : 𝟭 (Ends C) ≅ 𝟭 (Ends C)}

/-- The parallels of a marked strand carry a marked bundle. -/
theorem isMarked_realize (hs : IsSurgeryStrand θ (Ends.mk 1) (Ends.mk 1))
    (hθ : TensorCat.IsTwist θ)
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C))
    (hc : (LinkedFamily.twist θ (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C))
    {l r l' r' : ℕ} (T : KirbyDiagram.MarkedStrand l r l' r') :
    IsMarked (L := Ends.mk l) (M := Ends.mk l') (R := Ends.mk r) (S := Ends.mk r')
      fun B : Ends C => value C (T.realize B.number) := by
  induction T
  case side f g => exact isMarked_side (value C f) (value C g)
  case comp S T ihS ihT => exact ihS.comp ihT
  case kink l r b =>
    cases b
    · refine (isMarked_whisker (Ends.mk l) (Ends.mk r)
        (hs.isLinked_twist_inv hθ _)).congr fun B => ?_
      refine Eq.trans ?_ (congrArg (fun f : B ⟶ B => ((𝟙 (Ends.mk l) ⊗ₘ f) ⊗ₘ 𝟙 (Ends.mk r)))
        (value_bundleKink_false hθ hX hc B.number).symm)
      rw [id_tensorHom, tensorHom_id]
    · refine (isMarked_whisker (Ends.mk l) (Ends.mk r) (hs.isLinked_twist hθ _)).congr fun B => ?_
      refine Eq.trans ?_ (congrArg (fun f : B ⟶ B => ((𝟙 (Ends.mk l) ⊗ₘ f) ⊗ₘ 𝟙 (Ends.mk r)))
        (value_bundleKink_true hθ hc B.number).symm)
      rw [id_tensorHom, tensorHom_id]
  case' passRight l r b =>
    have e : IsMarked (L := Ends.mk l) (R := Ends.mk (r + 1)) fun B : Ends C =>
        (𝟙 (Ends.mk l) ▷ B ⊗ₘ eqToHom (congrArg Ends.mk (Nat.add_comm r 1))) :=
      isMarked_side _ _
    rcases b with _ | _
    on_goal 1 => refine (e.comp (isMarked_passRight_inv (Ends.mk l) (Ends.mk 1)
      (Ends.mk r))).congr fun B => hom_ext ?_
    on_goal 2 => refine (e.comp (isMarked_passRight (Ends.mk l) (Ends.mk 1)
      (Ends.mk r))).congr fun B => hom_ext ?_
  case' passLeft l r b =>
    have e : IsMarked (M := Ends.mk l) (S := Ends.mk (r + 1)) fun B : Ends C =>
        (𝟙 (Ends.mk l) ▷ B ⊗ₘ eqToHom (congrArg Ends.mk (Nat.add_comm 1 r))) :=
      isMarked_side _ _
    rcases b with _ | _
    on_goal 1 => refine ((isMarked_passLeft (Ends.mk l) (Ends.mk 1)
      (Ends.mk r)).comp e).congr fun B => hom_ext ?_
    on_goal 2 => refine ((isMarked_passLeft_inv (Ends.mk l) (Ends.mk 1)
      (Ends.mk r)).comp e).congr fun B => hom_ext ?_
  case' ring l i j r =>
    refine (isMarked_ringLeft (X := Ends.mk 1) (Ends.mk l) (Ends.mk i) (Ends.mk j)
      (Ends.mk r)).congr fun B => hom_ext ?_
  all_goals
    simp only [monoidalComp, MonoidalCoherence.iso]
    simp only [KirbyDiagram.MarkedStrand.realize, KirbyDiagram.bundleCrossing, value,
      Category.assoc, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    simp only [↓val_identity_comp, ↓val_comp_identity, val_whiskerLeft, val_whiskerRight,
      val_tensor, val_id]
    exact (beside_assoc _ _ _).symm

/-- The parallels of a marked last strand are a linked family. -/
theorem isLinked_realize (hs : IsSurgeryStrand θ (Ends.mk 1) (Ends.mk 1))
    (hθ : TensorCat.IsTwist θ)
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C))
    (hc : (LinkedFamily.twist θ (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C))
    {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) :
    IsLinked (L := Ends.mk l) (M := Ends.mk l') fun B : Ends C => value C (T.realize B.number) := by
  have h : IsMarked (L := Ends.mk l) (M := Ends.mk l') (R := 𝟙_ (Ends C)) (S := 𝟙_ (Ends C))
    fun B : Ends C => value C (T.realize B.number) := isMarked_realize hs hθ hX hc T
  refine (((isLinked_whiskerRight (ρ_ (Ends.mk l)).inv).comp h).comp
    (isLinked_whiskerRight (ρ_ (Ends.mk l')).hom)).congr fun B => ?_
  refine hom_ext ?_
  simp only [passOut, braiding_tensorUnit_right, Iso.trans_hom, Iso.trans_inv, Category.assoc,
    whiskerLeftIso_hom, whiskerLeftIso_inv, braiding_inv_tensorUnit_right, Iso.symm_hom,
    Iso.symm_inv]
  simp only [↓val_identity_comp, ↓val_comp_identity]

omit [LeftRigidCategory (Ends C)] in
theorem value_closure {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) :
    value C T.closure = rightPartialTrace (V := Ends.mk l) (W := Ends.mk l') (Ends.mk 1)
      (Ends.mk 1) (value C (T.realize 1)) := by
  refine hom_ext ?_
  simp only [rightPartialTrace]
  simp only [KirbyDiagram.MarkedStrand.closure, value]
  simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight,
    val_tensor, val_id]

theorem value_ringedClosure (hs : IsSurgeryStrand θ (Ends.mk 1) (Ends.mk 1))
    (hθ : TensorCat.IsTwist θ)
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C))
    (hc : (LinkedFamily.twist θ (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C))
    {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) :
    value C T.ringedClosure = value C (T.realize 0) := by
  have h := hs.cancel hs hθ (isLinked_realize hs hθ hX hc T)
  refine hom_ext ((Eq.trans ?_ (congrArg val h)).trans ?_)
  · rw [ring_eq_ringLeft hX, rightPartialTrace_comp_whiskerLeft _ _ (ringLeft_turn hX _)]
    simp only [monoidalComp, MonoidalCoherence.iso]
    simp only [KirbyDiagram.MarkedStrand.ringedClosure, value, Category.assoc, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom]
    simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_tensor,
      val_id]
  · simp only [↓val_identity_comp, ↓val_comp_identity]
    rfl

omit [LeftRigidCategory (Ends C)] in
/-- The value of a strand which is slid over a closed strand. -/
theorem value_slid {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0)
    {F : Ends.mk l ⊗ (Ends.mk 1 ⊗ Ends.mk 1) ⟶ Ends.mk l' ⊗ (Ends.mk 1 ⊗ Ends.mk 1)}
    (hF : value C (T.realize 2) = F) : value C T.slid = rightPartialTrace (Ends.mk 1) (Ends.mk 1)
      ((α_ (Ends.mk l) (Ends.mk 1) (Ends.mk 1)).hom ≫ F ≫
        (α_ (Ends.mk l') (Ends.mk 1) (Ends.mk 1)).inv) := by
  refine hom_ext ?_
  rw [rightPartialTrace_two]
  simp only [monoidalComp, MonoidalCoherence.iso]
  simp only [KirbyDiagram.MarkedStrand.slid, value, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight,
    val_tensor, val_id, beside_assoc, val_nestedCup_succ 1, val_nestedCap_succ 1, val_nestedCup_one,
    val_nestedCap_one, hF]

theorem value_slide (hs : IsSurgeryStrand θ (Ends.mk 1) (Ends.mk 1))
    (hθ : TensorCat.IsTwist θ)
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C))
    (hc : (LinkedFamily.twist θ (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C))
    {l l' : ℕ} (T : KirbyDiagram.MarkedStrand l 0 l' 0) :
    value C (T.closure.tensor (KirbyDiagram.id 1)) = value C T.slid := by
  have h := hs.slide hθ (isLinked_realize hs hθ hX hc T) (Ends.mk 1)
  refine Eq.trans ?_ (h.symm.trans (value_slid T rfl).symm)
  rw [← value_closure]
  exact tensorHom_id _ _

omit [LeftRigidCategory (Ends C)] in
theorem value_framedUnknot (b : Bool) {f : Ends.mk 1 ⟶ (Ends.mk 1 : Ends C)}
    (hf : value C (KirbyDiagram.bundleKink b 1) = f) :
    value C (KirbyDiagram.framedUnknot b) = rightPartialTrace (Ends.mk 1) (Ends.mk 1)
      ((λ_ (Ends.mk 1)).hom ≫ f ≫ (λ_ (Ends.mk 1)).inv) := by
  refine hom_ext ?_
  simp only [rightPartialTrace]
  simp only [KirbyDiagram.framedUnknot, value, Category.assoc, comp_whiskerRight]
  simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight,
    val_tensor, val_id, hf]
  exact congrArg₂ stack (ids_zero_beside _).symm (congrArg _ (ids_zero_beside _).symm)

/-- **Front boundary equivalent diagrams have the same value.** -/
theorem value_eq_of_frontBoundaryEquiv (hs : IsSurgeryStrand θ (Ends.mk 1) (Ends.mk 1))
    (hθ : TensorCat.IsTwist θ)
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C))
    (hc : (LinkedFamily.twist θ (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C))
    {a b : ℕ} {f g : KirbyDiagram a b} (h : KirbyDiagram.FrontBoundaryEquiv f g) :
    value C f = value C g := by
  induction h with
  | deformation h =>
    exact value_eq_of_twoDeformation hX (value_ringedClosure hs hθ hX hc)
      (value_slide hs hθ hX hc) h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | tensor_congr _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | trade n => exact (value_meridianCircle n).symm
  | blowUp b =>
    cases b
    · exact (value_framedUnknot false (value_bundleKink_false hθ hX hc 1)).trans
        hs.trace_twist_inv
    · refine (value_framedUnknot true (value_bundleKink_true hθ hc 1)).trans ?_
      rw [← id_whiskerLeft]
      exact hs.trace_twist (𝟙_ (Ends C))

end CategoryTheory.WordCategory.Ends
