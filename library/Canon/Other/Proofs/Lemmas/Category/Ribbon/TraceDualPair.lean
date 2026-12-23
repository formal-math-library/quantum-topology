import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace

/-!
# Two-sided duals compatible with the trace

A two-sided dual pair of a pivotal category whose four loops compute the trace: an object with
its dual, the dual with the object, and every transport of these along an isomorphism. Statements
about strands that turn round can then be made without naming a preferred dual.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- Objects `a` and `n`, each a dual of the other on the right, such that closing a strand of
either on either side does not change the trace. -/
structure TraceDualPair (a n : C) where
  /-- The coevaluation with `a` on the left. -/
  coev : 𝟙_ C ⟶ a ⊗ n
  /-- The evaluation with `n` on the left. -/
  ev : n ⊗ a ⟶ 𝟙_ C
  /-- The coevaluation with `n` on the left. -/
  coev' : 𝟙_ C ⟶ n ⊗ a
  /-- The evaluation with `a` on the left. -/
  ev' : a ⊗ n ⟶ 𝟙_ C
  zigzag : 𝟙 _ ⊗≫ coev ▷ a ⊗≫ a ◁ ev ⊗≫ 𝟙 _ = 𝟙 a
  zigzag_dual : 𝟙 _ ⊗≫ n ◁ coev ⊗≫ ev ▷ n ⊗≫ 𝟙 _ = 𝟙 n
  zigzag' : 𝟙 _ ⊗≫ coev' ▷ n ⊗≫ n ◁ ev' ⊗≫ 𝟙 _ = 𝟙 n
  zigzag_dual' : 𝟙 _ ⊗≫ a ◁ coev' ⊗≫ ev' ▷ a ⊗≫ 𝟙 _ = 𝟙 a
  trace_right : ∀ (W : C) (L : W ⊗ a ⟶ W ⊗ a), catTrace L =
    catTrace (𝟙 _ ⊗≫ W ◁ coev ⊗≫ L ▷ n ⊗≫ W ◁ ev' ⊗≫ 𝟙 W)
  trace_left : ∀ (W : C) (L : a ⊗ W ⟶ a ⊗ W), catTrace L =
    catTrace (𝟙 _ ⊗≫ coev' ▷ W ⊗≫ n ◁ L ⊗≫ ev ▷ W ⊗≫ 𝟙 W)
  trace_right' : ∀ (W : C) (L : W ⊗ n ⟶ W ⊗ n), catTrace L =
    catTrace (𝟙 _ ⊗≫ W ◁ coev' ⊗≫ L ▷ a ⊗≫ W ◁ ev ⊗≫ 𝟙 W)
  trace_left' : ∀ (W : C) (L : n ⊗ W ⟶ n ⊗ W), catTrace L =
    catTrace (𝟙 _ ⊗≫ coev ▷ W ⊗≫ a ◁ L ⊗≫ ev' ▷ W ⊗≫ 𝟙 W)

namespace TraceDualPair

/-- The same pair with the two objects exchanged. -/
def symm {a n : C} (p : TraceDualPair a n) : TraceDualPair n a where
  coev := p.coev'
  ev := p.ev'
  coev' := p.coev
  ev' := p.ev
  zigzag := p.zigzag'
  zigzag_dual := p.zigzag_dual'
  zigzag' := p.zigzag
  zigzag_dual' := p.zigzag_dual
  trace_right := p.trace_right'
  trace_left := p.trace_left'
  trace_right' := p.trace_right
  trace_left' := p.trace_left

@[simp] theorem symm_symm {a n : C} (p : TraceDualPair a n) : p.symm.symm = p := rfl

/-- A pair transported along an isomorphism of the second object. -/
def ofIso {a n n' : C} (p : TraceDualPair a n) (e : n ≅ n') : TraceDualPair a n' where
  coev := p.coev ≫ a ◁ e.hom
  ev := e.inv ▷ a ≫ p.ev
  coev' := p.coev' ≫ e.hom ▷ a
  ev' := a ◁ e.inv ≫ p.ev'
  zigzag := by
    calc
      _ = 𝟙 _ ⊗≫ p.coev ▷ a ⊗≫ a ◁ (e.hom ≫ e.inv) ▷ a ⊗≫ a ◁ p.ev ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ p.coev ▷ a ⊗≫ a ◁ p.ev ⊗≫ 𝟙 _ := by rw [e.hom_inv_id]; monoidal
      _ = _ := p.zigzag
  zigzag_dual := by
    calc
      _ = 𝟙 _ ⊗≫ n' ◁ p.coev ⊗≫ (((n' ⊗ a) ◁ e.hom) ≫ (e.inv ▷ a) ▷ n') ⊗≫ p.ev ▷ n' ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (n' ◁ p.coev ≫ e.inv ▷ (a ⊗ n)) ⊗≫ ((n ⊗ a) ◁ e.hom ≫ p.ev ▷ n') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (e.inv ▷ a) e.hom]; monoidal
      _ = e.inv ≫ (𝟙 _ ⊗≫ n ◁ p.coev ⊗≫ p.ev ▷ n ⊗≫ 𝟙 _) ≫ e.hom := by
        rw [whisker_exchange e.inv p.coev, whisker_exchange p.ev e.hom]; monoidal
      _ = _ := by rw [p.zigzag_dual]; simp
  zigzag' := by
    calc
      _ = 𝟙 _ ⊗≫ p.coev' ▷ n' ⊗≫ ((e.hom ▷ (a ⊗ n')) ≫ n' ◁ (a ◁ e.inv)) ⊗≫
          n' ◁ p.ev' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (p.coev' ▷ n' ≫ (n ⊗ a) ◁ e.inv) ⊗≫ (e.hom ▷ (a ⊗ n) ≫ n' ◁ p.ev') ⊗≫
          𝟙 _ := by rw [← whisker_exchange e.hom (a ◁ e.inv)]; monoidal
      _ = e.inv ≫ (𝟙 _ ⊗≫ p.coev' ▷ n ⊗≫ n ◁ p.ev' ⊗≫ 𝟙 _) ≫ e.hom := by
        rw [← whisker_exchange p.coev' e.inv, ← whisker_exchange e.hom p.ev']; monoidal
      _ = _ := by rw [p.zigzag']; simp
  zigzag_dual' := by
    calc
      _ = 𝟙 _ ⊗≫ a ◁ p.coev' ⊗≫ a ◁ (e.hom ≫ e.inv) ▷ a ⊗≫ p.ev' ▷ a ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ a ◁ p.coev' ⊗≫ p.ev' ▷ a ⊗≫ 𝟙 _ := by rw [e.hom_inv_id]; monoidal
      _ = _ := p.zigzag_dual'
  trace_right W L := by
    rw [p.trace_right W L]
    congr 1
    symm
    calc
      _ = 𝟙 _ ⊗≫ W ◁ p.coev ⊗≫ ((W ⊗ a) ◁ e.hom ≫ L ▷ n') ⊗≫ W ◁ a ◁ e.inv ⊗≫
          W ◁ p.ev' ⊗≫ 𝟙 W := by monoidal
      _ = 𝟙 _ ⊗≫ W ◁ p.coev ⊗≫ L ▷ n ⊗≫ W ◁ a ◁ (e.hom ≫ e.inv) ⊗≫ W ◁ p.ev' ⊗≫ 𝟙 W := by
        rw [whisker_exchange L e.hom]; monoidal
      _ = _ := by rw [e.hom_inv_id]; monoidal
  trace_left W L := by
    rw [p.trace_left W L]
    congr 1
    symm
    calc
      _ = 𝟙 _ ⊗≫ p.coev' ▷ W ⊗≫ (e.hom ▷ (a ⊗ W) ≫ n' ◁ L) ⊗≫ e.inv ▷ a ▷ W ⊗≫
          p.ev ▷ W ⊗≫ 𝟙 W := by monoidal
      _ = 𝟙 _ ⊗≫ p.coev' ▷ W ⊗≫ n ◁ L ⊗≫ (e.hom ≫ e.inv) ▷ (a ⊗ W) ⊗≫ p.ev ▷ W ⊗≫ 𝟙 W := by
        rw [← whisker_exchange e.hom L]; monoidal
      _ = _ := by rw [e.hom_inv_id]; monoidal
  trace_right' W L := by
    have h : catTrace L = catTrace (W ◁ e.hom ≫ L ≫ W ◁ e.inv) := by
      rw [catTrace_comp_comm (W ◁ e.hom), Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        e.inv_hom_id]
      simp
    rw [h, p.trace_right' W]
    congr 1
    monoidal
  trace_left' W L := by
    have h : catTrace L = catTrace (e.hom ▷ W ≫ L ≫ e.inv ▷ W) := by
      rw [catTrace_comp_comm (e.hom ▷ W), Category.assoc, ← comp_whiskerRight, e.inv_hom_id]
      simp
    rw [h, p.trace_left' W]
    congr 1
    monoidal


end TraceDualPair

section Ribbon

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D]

open PivotalCategory (pivotalIso)

/-- An object of a ribbon category and its dual, with the evaluation and coevaluation of the
opposite orientation given by the pivotal structure. -/
noncomputable def TraceDualPair.rightDual (a : D) : TraceDualPair a aᘁ where
  coev := η_ a aᘁ
  ev := ε_ a aᘁ
  coev' := pivotalCoevaluation a
  ev' := pivotalEvaluation a
  zigzag := by
    calc
      _ = 𝟙 _ ⊗≫ (η_ a aᘁ ▷ a ⊗≫ a ◁ ε_ a aᘁ) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  zigzag_dual := by
    calc
      _ = 𝟙 _ ⊗≫ ((aᘁ : D) ◁ η_ a aᘁ ⊗≫ ε_ a aᘁ ▷ (aᘁ : D)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  zigzag' := by
    let := RibbonCategory.leftExactPairing a
    rw [pivotalEvaluation_eq_leftEvaluation, pivotalCoevaluation_eq_leftCoevaluation,
      ← RibbonCategory.leftExactPairing_evaluation, ← RibbonCategory.leftExactPairing_coevaluation]
    calc
      _ = 𝟙 _ ⊗≫ (η_ aᘁ a ▷ aᘁ ⊗≫ aᘁ ◁ ε_ aᘁ a) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  zigzag_dual' := by
    let := RibbonCategory.leftExactPairing a
    rw [pivotalEvaluation_eq_leftEvaluation, pivotalCoevaluation_eq_leftCoevaluation,
      ← RibbonCategory.leftExactPairing_evaluation, ← RibbonCategory.leftExactPairing_coevaluation]
    calc
      _ = 𝟙 _ ⊗≫ (a ◁ η_ aᘁ a ⊗≫ ε_ aᘁ a ▷ a) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [coevaluation_evaluation'']; monoidal
  trace_right W L := by
    rw [catTrace_tensor_eq, rightPartialTrace_eq]
  trace_left W L := by
    rw [IsSpherical.trace_eq, rightCatTrace_tensor_eq, ← IsSpherical.trace_eq, leftPartialTrace_eq]
  trace_right' W L := by
    have h : pivotalEvaluation aᘁ = (aᘁ : D) ◁ (pivotalIso a).inv ≫ ε_ a aᘁ := by
      rw [pivotalEvaluation, pivotalIso_rightDual, rightAdjointMate_comp_evaluation]
    rw [catTrace_tensor_eq, rightPartialTrace_eq, h, pivotalCoevaluation]
    congr 1
    calc
      _ = 𝟙 _ ⊗≫ W ◁ η_ aᘁ (aᘁ)ᘁ ⊗≫ (L ▷ (aᘁ)ᘁ ≫ (W ⊗ aᘁ) ◁ (pivotalIso a).inv) ⊗≫
          W ◁ ε_ a aᘁ ⊗≫ 𝟙 W := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  trace_left' W L := by
    have h : pivotalCoevaluation aᘁ = η_ a aᘁ ≫ (pivotalIso a).hom ▷ (aᘁ : D) := by
      have hi : (pivotalIso (aᘁ : D)).inv = (pivotalIso a).homᘁ := by
        rw [← cancel_epi (pivotalIso (aᘁ : D)).hom, Iso.hom_inv_id, pivotalIso_rightDual,
          ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]
      rw [pivotalCoevaluation, hi, coevaluation_comp_rightAdjointMate]
    rw [IsSpherical.trace_eq, rightCatTrace_tensor_eq, ← IsSpherical.trace_eq, leftPartialTrace_eq,
      h, pivotalEvaluation]
    congr 1
    calc
      _ = 𝟙 _ ⊗≫ η_ a aᘁ ▷ W ⊗≫ ((pivotalIso a).hom ▷ (aᘁ ⊗ W) ≫ (aᘁ)ᘁ ◁ L) ⊗≫
          ε_ aᘁ (aᘁ)ᘁ ▷ W ⊗≫ 𝟙 W := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

end Ribbon

end Canon
