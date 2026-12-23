/-
The values of diagrams of Kirby tangles in the category of families of arrows between words.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.StatementNotions.RelativeCobordism.SelfDualRing
import Canon.Lemmas.StatementNotions.RelativeCobordism.WordFamilyBraiding

/-!
# Values of diagrams of Kirby tangles

A strand without a direction, paired with itself, gives every diagram of a Kirby tangle a value in
the category of families of arrows between words.  A curl of a bundle has the twist of the bundle
for its value.  Isotopic diagrams have the same value, and so have diagrams joined by the moves of
dotted circles, when a circle round a closed strand erases it and strands slide over closed strands.

## Main definitions

* `CategoryTheory.WordCategory.Ends.value`: the value of a diagram.

## Main results

* `CategoryTheory.WordCategory.Ends.value_bundleKink_true`: curls are twists.
* `CategoryTheory.WordCategory.Ends.value_eq_of_twoDeformation`: the moves keep the value.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.LinkedFamily
open Kirby

namespace CategoryTheory.WordCategory.Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [WordCategory C] [BraidedCategory C]
  [ExactPairing (Ends.mk 1 : Ends C) (Ends.mk 1 : Ends C)]

variable (C) in
/-- The value of a diagram of a Kirby tangle.  A dotted unknot round some strands has the value of a
circle of an undotted strand round them. -/
def value : {a b : ℕ} → KirbyDiagram a b → ((⟨a⟩ : Ends C) ⟶ ⟨b⟩)
  | _, _, .id a => 𝟙 (Ends.mk a)
  | _, _, .comp f g => value f ≫ value g
  | _, _, .tensor f g => value f ⊗ₘ value g
  | _, _, .crossing a b => (β_ (Ends.mk a) (Ends.mk b)).hom
  | _, _, .crossingInv a b => (β_ (Ends.mk a) (Ends.mk b)).inv
  | _, _, .cup => η_ (Ends.mk 1) (Ends.mk 1)
  | _, _, .cap => ε_ (Ends.mk 1) (Ends.mk 1)
  | _, _, .ring n => ringLeft (Ends.mk 1) (Ends.mk n)

instance {a b : ℕ} (h : a = b) : IsIdentity (value C (KirbyDiagram.strands h)) := by
  subst h
  exact ⟨rfl, rfl⟩

theorem value_meridianCircle (n : ℕ) :
    value C (KirbyDiagram.meridianCircle n) = ringLeft (Ends.mk 1) (Ends.mk n) := by
  refine hom_ext ?_
  simp only [ringLeft, monoidalComp, MonoidalCoherence.iso]
  simp only [KirbyDiagram.meridianCircle, value, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerRightIso_hom, clasp]
  simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight,
    val_tensor, val_id]

section Curls

omit [BraidedCategory C] [ExactPairing (Ends.mk 1 : Ends C) (Ends.mk 1 : Ends C)] in
theorem val_curl [BraidedCategory (Ends C)] {A A' : Ends C} (η : 𝟙_ (Ends C) ⟶ A ⊗ A')
    (e : A ⊗ A' ⟶ 𝟙_ (Ends C)) : val (Curl.curl η e) = stack (beside (ids C A.number) (val η))
      (stack (beside (val (β_ A A).hom) (ids C A'.number)) (beside (ids C A.number) (val e))) := by
  simp only [Curl.curl, monoidalComp, MonoidalCoherence.iso]
  simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom]
  simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight]

theorem value_bundleKink_true_eq_curl (n : ℕ) : value C (KirbyDiagram.bundleKink true n) =
    Curl.curl (A := Ends.mk n) (A' := Ends.mk n) (value C (KirbyDiagram.nestedCup n))
      (value C (KirbyDiagram.nestedCap n)) := by
  refine hom_ext ?_
  rw [val_curl]
  simp only [KirbyDiagram.bundleKink, value, Category.assoc]
  simp only [↓val_identity_comp, val_comp, val_tensor, val_id]
  rfl

theorem value_bundleKink_false_eq_curl (n : ℕ) : value C (KirbyDiagram.bundleKink false n) =
    @Curl.curl _ _ _ (reverseBraiding (Ends C)) (Ends.mk n) (Ends.mk n)
      (value C (KirbyDiagram.nestedCup n)) (value C (KirbyDiagram.nestedCap n)) := by
  refine hom_ext ?_
  rw [@val_curl _ _ _ _ (reverseBraiding (Ends C))]
  simp only [KirbyDiagram.bundleKink, value, Category.assoc]
  simp only [↓val_identity_comp, val_comp, val_tensor, val_id]
  rfl

theorem val_nestedCup_succ (n : ℕ) : val (value C (KirbyDiagram.nestedCup (n + 1))) =
    stack (val (value C (KirbyDiagram.nestedCup n)))
      (beside (beside (ids C n) (val (η_ (Ends.mk 1 : Ends C) (Ends.mk 1)))) (ids C n)) := by
  simp only [KirbyDiagram.nestedCup, value, Category.assoc]
  simp only [↓val_comp_identity, val_comp, val_tensor, val_id]

theorem val_nestedCap_succ (n : ℕ) : val (value C (KirbyDiagram.nestedCap (n + 1))) =
    stack (beside (beside (ids C n) (val (ε_ (Ends.mk 1 : Ends C) (Ends.mk 1)))) (ids C n))
      (val (value C (KirbyDiagram.nestedCap n))) := by
  simp only [KirbyDiagram.nestedCap, value]
  simp only [↓val_identity_comp, val_comp, val_tensor, val_id]

theorem val_nestedCup_one : val (value C (KirbyDiagram.nestedCup 1)) =
    val (η_ (Ends.mk 1 : Ends C) (Ends.mk 1)) := by
  rw [val_nestedCup_succ, ids_zero_beside, beside_ids_zero]
  exact ids_stack (Family.length_left (η_ (Ends.mk 1 : Ends C) (Ends.mk 1)))

theorem val_nestedCap_one : val (value C (KirbyDiagram.nestedCap 1)) =
    val (ε_ (Ends.mk 1 : Ends C) (Ends.mk 1)) := by
  rw [val_nestedCap_succ, ids_zero_beside, beside_ids_zero]
  exact stack_ids (Family.length_right (ε_ (Ends.mk 1 : Ends C) (Ends.mk 1)))

theorem curl_nested_zero [BraidedCategory (Ends C)] :
    Curl.curl (A := Ends.mk 0) (A' := Ends.mk 0) (value C (KirbyDiagram.nestedCup 0))
      (value C (KirbyDiagram.nestedCap 0)) = 𝟙 (Ends.mk 0 : Ends C) :=
  Curl.curl_unit (C := Ends C)

/-- The curl of a bundle is made of the curls of its parts and a full twist of the two. -/
theorem curl_nested_succ [BraidedCategory (Ends C)] (n : ℕ) :
    Curl.curl (A := Ends.mk (n + 1)) (A' := Ends.mk (n + 1))
      (value C (KirbyDiagram.nestedCup (n + 1))) (value C (KirbyDiagram.nestedCap (n + 1))) =
    (Ends.mk n ◁ Curl.curlRight (Ends.mk 1 : Ends C) ≫ (β_ (Ends.mk n) (Ends.mk 1)).hom ≫
      Ends.mk 1 ◁ Curl.curl (A := Ends.mk n) (A' := Ends.mk n) (value C (KirbyDiagram.nestedCup n))
        (value C (KirbyDiagram.nestedCap n)) ≫ (β_ (Ends.mk 1) (Ends.mk n)).hom :) := by
  have h := Curl.curl_tensor (A := Ends.mk n) (A' := Ends.mk n)
    (value C (KirbyDiagram.nestedCup n)) (value C (KirbyDiagram.nestedCap n))
    (η_ (Ends.mk 1) (Ends.mk 1)) (ε_ (Ends.mk 1) (Ends.mk 1))
  refine Eq.trans (hom_ext ?_) h
  rw [val_curl, val_curl, val_nestedCup_succ, val_nestedCap_succ]
  simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight]
  rw [show (Ends.mk 1 ⊗ Ends.mk n : Ends C).number = n + 1 from Nat.add_comm 1 n]

theorem value_bundleKink_true_one :
    value C (KirbyDiagram.bundleKink true 1) = Curl.curlRight (Ends.mk 1 : Ends C) := by
  refine hom_ext ?_
  rw [value_bundleKink_true_eq_curl, val_curl, val_nestedCup_one, val_nestedCap_one,
    Curl.curlRight, val_curl]

theorem value_kinkLeft : value C KirbyDiagram.kinkLeft = Curl.curlLeft (Ends.mk 1 : Ends C) := by
  refine hom_ext ?_
  simp only [Curl.curlLeft, monoidalComp, MonoidalCoherence.iso]
  simp only [KirbyDiagram.kinkLeft, value, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerRightIso_hom]
  simp only [↓val_identity_comp, ↓val_comp_identity, val_comp, val_whiskerLeft, val_whiskerRight,
    val_tensor, val_id]

variable {θ : 𝟭 (Ends C) ≅ 𝟭 (Ends C)}

/-- The positive curl of a bundle has the twist of the bundle for its value. -/
theorem value_bundleKink_true (hθ : TensorCat.IsTwist θ)
    (hc : (LinkedFamily.twist θ (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C)) (n : ℕ) :
    value C (KirbyDiagram.bundleKink true n) = (LinkedFamily.twist θ (Ends.mk n)).hom := by
  rw [value_bundleKink_true_eq_curl]
  induction n with
  | zero => exact curl_nested_zero.trans (TensorCat.IsTwist.app_unit hθ).symm
  | succ n ih =>
    rw [curl_nested_succ, ih, ← hc]
    change _ = (LinkedFamily.twist θ (Ends.mk n ⊗ Ends.mk 1)).hom
    have h := clasp_naturality_right (Ends.mk n) (LinkedFamily.twist θ (Ends.mk 1)).hom
    rw [twist_tensor hθ, BraidedCategory.braiding_naturality_right, tensorHom_def',
      ← reassoc_of% h, clasp]
    simp

/-- The negative curl of a bundle has the inverse twist for its value. -/
theorem value_bundleKink_false (hθ : TensorCat.IsTwist θ)
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C))
    (hc : (LinkedFamily.twist θ (Ends.mk 1)).hom = Curl.curlRight (Ends.mk 1 : Ends C)) (n : ℕ) :
    value C (KirbyDiagram.bundleKink false n) = (LinkedFamily.twist θ (Ends.mk n)).inv := by
  have h₁ : @Curl.curlRight _ _ _ (reverseBraiding (Ends C)) (Ends.mk 1) _ =
      (LinkedFamily.twist θ (Ends.mk 1)).inv := by
    have h := (Curl.curl_inverse hX _
      (@Curl.whiskerLeft_curlRight_evaluation _ _ _ (reverseBraiding (Ends C)) (Ends.mk 1) _)).1
    rw [← hc] at h
    rw [← cancel_epi (LinkedFamily.twist θ (Ends.mk 1)).hom, Iso.hom_inv_id]
    exact h
  rw [value_bundleKink_false_eq_curl]
  induction n with
  | zero =>
    refine (@curl_nested_zero _ _ _ _ _ _ (reverseBraiding (Ends C))).trans ?_
    have h := TensorCat.IsTwist.app_unit hθ
    change _ = (LinkedFamily.twist θ (𝟙_ (Ends C))).inv
    rw [← cancel_epi (LinkedFamily.twist θ (𝟙_ (Ends C))).hom, Iso.hom_inv_id]
    exact (Category.comp_id _).trans h
  | succ n ih =>
    rw [@curl_nested_succ _ _ _ _ _ _ (reverseBraiding (Ends C)), ih, h₁]
    change _ = (LinkedFamily.twist θ (Ends.mk n ⊗ Ends.mk 1)).inv
    rw [twist_tensor_inv hθ, tensorHom_def', Category.assoc]
    change Ends.mk n ◁ (LinkedFamily.twist θ (Ends.mk 1)).inv ≫ (β_ (Ends.mk 1) (Ends.mk n)).inv ≫
      Ends.mk 1 ◁ (LinkedFamily.twist θ (Ends.mk n)).inv ≫ (β_ (Ends.mk n) (Ends.mk 1)).inv = _
    rw [BraidedCategory.braiding_inv_naturality_right,
      BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_inv_naturality_left_assoc]

end Curls

open KirbyDiagram in
/-- Isotopies and the moves of dotted circles do not change the value. -/
theorem value_eq_of_twoDeformation
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C))
    (hcancel : ∀ {l l' : ℕ} (T : MarkedStrand l 0 l' 0),
      value C T.ringedClosure = value C (T.realize 0))
    (hslide : ∀ {l l' : ℕ} (T : MarkedStrand l 0 l' 0),
      value C (T.closure.tensor (KirbyDiagram.id 1)) = value C T.slid)
    {a b : ℕ} {f g : KirbyDiagram a b} (h : TwoDeformation f g) : value C f = value C g := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | tensor_congr _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_id a b => exact id_tensorHom_id _ _
  | tensor_comp f g f' g' => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | tensor_assoc f g h =>
    refine hom_ext ?_
    simp only [value]
    rw [val_comp_identity, val_identity_comp]
    exact beside_assoc _ _ _
  | zero_tensor f =>
    refine hom_ext ?_
    simp only [value]
    rw [val_comp_identity, val_identity_comp]
    exact ids_zero_beside _
  | tensor_zero f => exact hom_ext (beside_ids_zero _)
  | crossing_inv a b => exact Iso.hom_inv_id _
  | inv_crossing a b => exact Iso.inv_hom_id _
  | crossing_natural f g => exact BraidedCategory.braiding_naturality _ _
  | crossing_add_right a b c =>
    refine hom_ext ?_
    simp only [value, val_identity_comp]
    rw [val_comp, val_identity_comp, val_comp_identity]
    exact crossings_add_right _ _ _
  | crossing_add_left a b c =>
    refine hom_ext ?_
    simp only [value, val_identity_comp]
    rw [val_comp, val_identity_comp, val_comp_identity]
    exact crossings_add_left _ _ _
  | zigzag_left =>
    have h := congrArg val (ExactPairing.evaluation_coevaluation (Ends.mk 1 : Ends C) (Ends.mk 1))
    simp only [↓val_identity_comp, val_comp, val_whiskerLeft, val_whiskerRight] at h
    exact hom_ext h
  | zigzag_right =>
    have h := congrArg val (ExactPairing.coevaluation_evaluation (Ends.mk 1 : Ends C) (Ends.mk 1))
    simp only [↓val_identity_comp, val_comp, val_whiskerLeft, val_whiskerRight] at h
    exact hom_ext h
  | kink_side => rw [value_bundleKink_true_one, value_kinkLeft, hX]
  | ring_crossing a b => exact ringLeft_naturality _
  | ring_turn n => exact ringLeft_turn hX _
  | ring_push_cap a b => exact ringLeft_naturality _
  | ring_push_cup a b => exact (ringLeft_naturality _).symm
  | cancel_pair T => exact hcancel T
  | slide T => exact hslide T

end CategoryTheory.WordCategory.Ends
