import Canon.Lemmas.StringNet.BlockPairing
import Canon.Lemmas.StringNet.NegConvRotation

/-!
# Parallel strands taken as one

Two parallel strands of one sign that run side by side across an edge are taken as one strand,
coloured by the tensor product of their colours.  The evaluations of the new letters are the nested
evaluations of the old ones.

## Main definitions

* `StringNet.Bundle`: one strand, or two parallel strands.
* `StringNet.Bundle.iso`, `StringNet.Bundle.coIso`: the strands as one, from both sides.

## Main results

* `StringNet.Bundle.coIso_iso_evaluation`: the evaluations.
-/

universe v u

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Caps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type*} (g g' : L → C)
  (p : ∀ x, ExactPairing (g x) (g' x))

/-- The nested caps of one letter. -/
theorem wordEval_single (x : L) :
    wordEval g g' p [x] = ((ρ_ (g' x)).hom ⊗ₘ (ρ_ (g x)).hom) ≫ (p x).evaluation := by
  have h : (listObjReverseCons g' x []).hom = (λ_ (g' x ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (g' x)).hom := by
    simp only [listObjReverseCons, Iso.trans_hom, whiskerLeftIso_hom, castIso]
    exact Category.id_comp _
  rw [wordEval_cons, show wordEval g g' p [] = (ρ_ (𝟙_ C)).hom from rfl, h]
  dsimp only [nestCap, List.reverse_nil, List.reverse_cons, List.nil_append]
  rw [tensorHom_def]
  monoidal

/-- The nested caps of two letters. -/
theorem wordEval_pair (x y : L) :
    wordEval g g' p [x, y] = (g' y ◁ (ρ_ (g' x)).hom ⊗ₘ g x ◁ (ρ_ (g y)).hom) ≫
      nestCap (p x).evaluation (p y).evaluation := by
  have h : (listObjReverseCons g' x [y]).hom =
      (g' y ◁ (λ_ (g' x ⊗ 𝟙_ C)).inv ≫ (α_ (g' y) (𝟙_ C) (g' x ⊗ 𝟙_ C)).inv) ≫
        (g' y ⊗ 𝟙_ C) ◁ (ρ_ (g' x)).hom := by
    simp only [listObjReverseCons, Iso.trans_hom, whiskerLeftIso_hom, castIso]
    exact Category.id_comp _
  rw [wordEval_cons, wordEval_single, h]
  dsimp only [nestCap, List.reverse_nil, List.reverse_cons, List.nil_append, List.cons_append]
  rw [tensorHom_def, tensorHom_def]
  monoidal

end Caps

/-- One strand with its sign and its colour, or two parallel strands of one sign. -/
inductive Bundle (C : Type u) : Type u
  | single (b : Bool) (A : C)
  | double (b : Bool) (A B : C)

namespace Bundle

variable {C : Type u}

/-- The strands in the order in which they are met; seen from the other side of the edge the order
is reversed. -/
def strands : Bundle C → List (Bool × C)
  | single b A => [(b, A)]
  | double true A B => [(true, A), (true, B)]
  | double false A B => [(false, B), (false, A)]

/-- The bundle seen from the other side of the edge. -/
def opposite : Bundle C → Bundle C
  | single b A => single (!b) A
  | double b A B => double (!b) A B

/-- Seen from the other side, the strands are met in the opposite order with the opposite signs. -/
theorem strands_opposite (β : Bundle C) :
    β.opposite.strands = β.strands.reverse.map fun p => (!p.1, p.2) := by
  obtain ⟨b, A⟩ | ⟨_ | _, A, B⟩ := β <;> rfl

/-- A bundle is determined by its strands. -/
theorem strands_injective : Function.Injective (strands : Bundle C → List (Bool × C)) := by
  rintro (⟨b, A⟩ | ⟨_ | _, A, B⟩) (⟨b', A'⟩ | ⟨_ | _, A', B'⟩) h <;> simp_all [strands]

variable [Category.{v} C] [MonoidalCategory C]

/-- The strand that the bundle is taken for. -/
def strand : Bundle C → Bool × C
  | single b A => (b, A)
  | double b A B => (b, A ⊗ B)

theorem strand_opposite (β : Bundle C) : β.opposite.strand = (!β.strand.1, β.strand.2) := by
  obtain ⟨b, A⟩ | ⟨b, A, B⟩ := β <;> rfl

variable [RightRigidCategory C]

/-- The product of the signed colours of the strands is the signed colour of the bundle. -/
def iso : ∀ β : Bundle C,
    listObj (fun p : Bool × C => signed p.1 p.2) β.strands ≅ signed β.strand.1 β.strand.2
  | single b A => ρ_ (signed b A)
  | double true A B => whiskerLeftIso A (ρ_ B)
  | double false A B => whiskerLeftIso (Bᘁ : C) (ρ_ (Aᘁ : C)) ≪≫ (rightDualTensorIso A B).symm

/-- The same with the opposite signs, the strands in the opposite order. -/
def coIso : ∀ β : Bundle C, listObj (fun p : Bool × C => signed (!p.1) p.2) β.strands.reverse ≅
    signed (!β.strand.1) β.strand.2
  | single b A => ρ_ (signed (!b) A)
  | double true A B => whiskerLeftIso (Bᘁ : C) (ρ_ (Aᘁ : C)) ≪≫ (rightDualTensorIso A B).symm
  | double false A B => whiskerLeftIso A (ρ_ B)

/-- The strands seen from the other side. -/
theorem heq_iso_opposite (β : Bundle C) : HEq β.opposite.iso.hom β.coIso.hom := by
  obtain ⟨b, A⟩ | ⟨_ | _, A, B⟩ := β <;> rfl

variable [PivotalCategoryB C]

/-- **The evaluation of a bundle is the nested evaluation of its strands.** -/
theorem coIso_iso_evaluation (β : Bundle C) : (β.coIso.hom ⊗ₘ β.iso.hom) ≫
      (signedDuality β.strand.1 β.strand.2).evaluation =
    wordEval (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
      (fun p => signedDuality p.1 p.2) β.strands := by
  have h : ∀ {X Y X' Y' Z : C} (a : X' ⟶ X) (b : Y' ⟶ Y) (c : X ⟶ Z) (e : Z ⊗ Y ⟶ 𝟙_ C),
      ((a ≫ c) ⊗ₘ b) ≫ e = (a ⊗ₘ b) ≫ c ▷ Y ≫ e := fun a b c e => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h' : ∀ {X Y X' Y' Z : C} (a : X' ⟶ X) (b : Y' ⟶ Y) (c : Y ⟶ Z) (e : X ⊗ Z ⟶ 𝟙_ C),
      (a ⊗ₘ (b ≫ c)) ≫ e = (a ⊗ₘ b) ≫ X ◁ c ≫ e := fun a b c e => by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h₁ := wordEval_single (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
    fun p => signedDuality p.1 p.2
  have h₂ := wordEval_pair (fun p : Bool × C => signed p.1 p.2) (fun p => signed (!p.1) p.2)
    fun p => signedDuality p.1 p.2
  obtain ⟨b, A⟩ | ⟨_ | _, A, B⟩ := β
  · exact (h₁ (b, A)).symm
  · refine ((h' _ _ _ _).trans ?_).trans (h₂ (false, B) (false, A)).symm
    refine congrArg (_ ≫ ·) ((rightDualTensorIso_inv_comp_pivotalEvaluation A B).trans ?_)
    change _ = nestCap (pivotalEvaluation B) (pivotalEvaluation A)
    dsimp only [nestCap]
    monoidal
  · refine ((h _ _ _ _).trans ?_).trans (h₂ (true, A) (true, B)).symm
    refine congrArg (_ ≫ ·) ((rightDualTensorIso_inv_comp_evaluation A B).trans ?_)
    change _ = nestCap (ε_ A (Aᘁ : C)) (ε_ B (Bᘁ : C))
    dsimp only [nestCap, nestEval]
    monoidal

end Bundle

end StringNet
