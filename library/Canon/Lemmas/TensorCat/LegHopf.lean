import Canon.Lemmas.TensorCat.AntipodeTangle
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.Lemmas.TensorCat.LegDescent
import Canon.Lemmas.TensorCat.NondegeneratePairing

/-!
# The Hopf algebra structure of a quotient of the coend

A quotient of the coend of `X ⊗ X∨` whose legs kill exactly what is linked trivially with every
leg has the pairing, the product, the counit, the coproduct and the antipode of the coend, and its
pairing is non-degenerate.

* `TensorCat.forall_whiskerRight_comp_coendPairingTangle_eq_zero_iff`: being linked trivially with
  every leg on the right is the same as on the left.
* `TensorCat.IsLegFamily.exists_pairing`: the pairing.
* `TensorCat.IsLegFamily.exists_structure`: the whole structure.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory Limits

section Link

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]

/-- What is linked trivially with every component on its right is linked trivially with every
component on its left, and conversely. -/
theorem forall_whiskerRight_comp_coendPairingTangle_eq_zero_iff {A M : C}
    (h : A ⟶ M ⊗ (ᘁM : C)) :
    (∀ Y : C, h ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle M Y = 0) ↔
      ∀ X : C, (X ⊗ (ᘁX : C)) ◁ h ≫ coendPairingTangle X M = 0 := by
  constructor
  · intro H X
    have e : (ᘁX : C) ◁ h ≫ monodromyRightAction (ᘁX : C) M = 0 := by
      rw [← cancel_epi (β_ (ᘁX : C) A).inv, comp_zero]
      refine eq_of_whiskerRight_comp_evaluation (X := (ᘁ(ᘁX : C) : C)) ?_
      rw [← cancel_epi (α_ _ _ _).inv, ← braiding_inv_naturality_left_assoc]
      calc _ = h ▷ ((ᘁX : C) ⊗ (ᘁ(ᘁX : C) : C)) ≫ (M ⊗ (ᘁM : C)) ◁
            dualCoendAntipodeTangle (ᘁX : C) ≫ coendPairingTangle M (ᘁ(ᘁX : C) : C) := by
            rw [whiskerLeft_dualCoendAntipodeTangle_comp_tangle_eq_monodromyRightAction]
            simp
        _ = _ := by
            rw [← whisker_exchange_assoc, H]
            simp
    rw [coendPairingTangle_eq_monodromyRightAction, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, e]
    simp
  · intro H Y
    obtain ⟨X, ⟨f⟩⟩ : ∃ X : C, Nonempty (Y ≅ (ᘁX : C)) :=
      ⟨(Yᘁ : C), ⟨leftDualIso HasRightDual.exact (LeftRigidCategory.leftDual (Yᘁ : C)).exact⟩⟩
    have e : h ▷ (ᘁX : C) ≫ monodromyAction M (ᘁX : C) = 0 := by
      rw [← cancel_epi (β_ A (ᘁX : C)).inv, comp_zero]
      refine eq_of_whiskerLeft_comp_evaluation (Y := X) ?_
      rw [← cancel_epi (α_ _ _ _).hom, ← braiding_inv_naturality_right_assoc]
      calc _ = (X ⊗ (ᘁX : C)) ◁ h ≫ dualCoendAntipodeTangle X ▷ (M ⊗ (ᘁM : C)) ≫
            coendPairingTangle (ᘁX : C) M := by
            rw [dualCoendAntipodeTangle_whiskerRight_comp_tangle_eq_monodromyAction]
            simp
        _ = _ := by
            rw [whisker_exchange_assoc, H]
            simp
    have e' : h ▷ Y ≫ monodromyAction M Y = 0 := by
      rw [← cancel_mono f.hom, Category.assoc, ← whiskerLeft_comp_monodromyAction,
        ← whisker_exchange_assoc, e, comp_zero, zero_comp]
    rw [coendPairingTangle_eq_monodromyAction, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, e']
    simp

end Link

namespace IsLegFamily

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  (hi : IsLegFamily i) [IsNoetherianObject F]
  (hker : ∀ {X A : C} (g : A ⟶ X ⊗ (ᘁX : C)), g ≫ i X = 0 ↔
    ∀ Y : C, g ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle X Y = 0)
include hi hker

/-- The counit of the coend descends. -/
theorem exists_counit : ∃ e : F ⟶ 𝟙_ C, ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X := by
  obtain ⟨E, u, hu⟩ := exists_point_comp_coendPairingTangle C
  refine hi.exists_comp_eq (fun f => (leftAdjointMate_comp_evaluation f).symm) fun {X A} a ha => ?_
  rw [← cancel_epi (ρ_ A).hom, ← rightUnitor_naturality_assoc, ← (hu X).2,
    ← whisker_exchange_assoc, (hker a).1 ha, comp_zero, comp_zero]

/-- The antipode of the coend descends. -/
theorem exists_antipode :
    ∃ γ : F ⟶ F, ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C) := by
  have hd : IsDinaturalDual (𝟭 C) i := fun _ _ f => hi.dinatural f
  refine hi.exists_comp_eq (fun f => hd.dualCoendAntipodeTangle f) fun {X A} a ha => ?_
  rw [← Category.assoc, hker]
  intro Y
  rw [comp_whiskerRight_assoc, dualCoendAntipodeTangle_whiskerRight_comp_tangle,
    ← whiskerLeft_dualCoendAntipodeTangle_comp_tangle, ← whisker_exchange_assoc, (hker a).1 ha,
    comp_zero]

variable [MonoidalPreadditive C]

/-- The pairing of the coend descends, and is then non-degenerate. -/
theorem exists_pairing : ∃ w : F ⊗ F ⟶ 𝟙_ C,
    (∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y) ∧ IsNondegeneratePairing w := by
  obtain ⟨w, hw⟩ := hi.exists_tensorHom_comp_eq whiskerRight_comp_coendPairingTangle
    (fun X _ _ f => whiskerLeft_comp_coendPairingTangle X f) (fun a ha => (hker a).1 ha)
    (fun a ha => (forall_whiskerRight_comp_coendPairingTangle_eq_zero_iff a).1 ((hker a).1 ha))
  refine ⟨w, hw, isNondegeneratePairing_of_eq_zero (fun a ha => hi.eq_zero_of_lift ?_)
    fun a ha => hi.eq_zero_of_lift ?_⟩
  · intro X B p q hpq
    refine (hker p).2 fun Y => ?_
    rw [← hw, MonoidalCategory.tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, hpq, comp_whiskerRight_assoc, ha, comp_zero, comp_zero]
  · intro X B p q hpq
    refine (hker p).2 ((forall_whiskerRight_comp_coendPairingTangle_eq_zero_iff p).2 fun Y => ?_)
    rw [← hw, MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hpq, MonoidalCategory.whiskerLeft_comp_assoc, ha,
      comp_zero, comp_zero]

/-- The multiplication of the coend descends. -/
theorem exists_isLegMul : ∃ m : F ⊗ F ⟶ F, IsLegMul i m := by
  have hd : IsDinaturalDual (𝟭 C) i := fun _ _ f => hi.dinatural f
  obtain ⟨m, hm⟩ := hi.exists_tensorHom_comp_eq
    (t := fun X Y => dualCoendBraidLM X Y ≫ i (X ⊗ Y))
    (fun f Y => by simpa using hd.dualCoendBraidLM_left f Y)
    (fun X _ _ f => by simpa using hd.dualCoendBraidLM_right X f)
    (fun {X A} a ha Y => by
      rw [← Category.assoc, hker]
      intro Z
      rw [comp_whiskerRight_assoc, braid_whiskerRight_comp_coendPairingTangle,
        associator_naturality_left_assoc, ← whisker_exchange_assoc, (hker a).1 ha, comp_zero,
        comp_zero])
    (fun {Y A} a ha X => by
      rw [← Category.assoc, hker]
      intro Z
      rw [comp_whiskerRight_assoc, braid_whiskerRight_comp_coendPairingTangle,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← coendComulLeg_comp_coendPairingTangle, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, (hker a).1 ha]
      simp)
  exact ⟨m, hm, fun X Y => (hm X Y).trans (hd.map_dualCoendBraidLM_comp X Y)⟩

/-- The comultiplication of the coend descends. -/
theorem exists_comul : ∃ Δ : F ⟶ F ⊗ F, ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X) := by
  have hd : IsDinaturalDual (𝟭 C) i := fun _ _ f => hi.dinatural f
  obtain ⟨w, hw, hnd⟩ := hi.exists_pairing hker
  have hc : IsDinaturalDual (𝟭 C) fun X => coendComulLeg X ≫ (i X ⊗ₘ i X) := by
    simpa using hd.coendComulLeg
  refine hi.exists_comp_eq (fun f => hc f) fun {X A} a ha =>
    hnd.eq_zero_of_tensor (hi.left_hom_ext fun M => ?_)
  have h0 : (a ▷ (M ⊗ (ᘁM : C)) ≫ (α_ X (ᘁX : C) (M ⊗ (ᘁM : C))).hom ≫
      X ◁ monodromyRightAction (ᘁX : C) M) ≫ i X = 0 := by
    rw [hker]
    intro N
    have e := whiskerLeft_braid_comp_coendPairingTangle X M N
    rw [Iso.eq_inv_comp] at e
    rw [comp_whiskerRight_assoc, ← e, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      (hker a).1 ha, comp_zero, comp_zero]
  have h1 : (i X ⊗ₘ (i X ⊗ₘ i M)) ≫ F ◁ w =
      (X ⊗ (ᘁX : C)) ◁ coendPairingTangle X M ≫ (ρ_ _).hom ≫ i X ≫ (ρ_ F).inv := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, hw, Category.comp_id,
      MonoidalCategory.tensorHom_def', whiskerRight_id]
  calc A ◁ i M ≫ (a ≫ coendComulLeg X ≫ (i X ⊗ₘ i X)) ▷ F ≫ (α_ F F F).hom ≫ F ◁ w
      = a ▷ (M ⊗ (ᘁM : C)) ≫ coendComulLeg X ▷ (M ⊗ (ᘁM : C)) ≫ ((i X ⊗ₘ i X) ⊗ₘ i M) ≫
          (α_ F F F).hom ≫ F ◁ w := by
        rw [MonoidalCategory.tensorHom_def' (i X ⊗ₘ i X), Category.assoc,
          ← whisker_exchange_assoc (coendComulLeg X), ← whisker_exchange_assoc a,
          comp_whiskerRight_assoc, comp_whiskerRight_assoc]
    _ = (a ▷ (M ⊗ (ᘁM : C)) ≫ (α_ X (ᘁX : C) (M ⊗ (ᘁM : C))).hom ≫
          X ◁ monodromyRightAction (ᘁX : C) M) ≫ i X ≫ (ρ_ F).inv := by
        rw [← coendComulLeg_whiskerRight_comp_coendPairingTangle, associator_naturality_assoc, h1]
        simp only [Category.assoc]
    _ = A ◁ i M ≫ 0 := by rw [← Category.assoc, h0, zero_comp, comp_zero]

/-- The pairing, the product, the counit, the coproduct and the antipode of the coend descend to a
quotient whose legs kill exactly what is linked trivially with every leg. -/
theorem exists_structure :
    ∃ (w : F ⊗ F ⟶ 𝟙_ C) (m : F ⊗ F ⟶ F) (e : F ⟶ 𝟙_ C) (Δ : F ⟶ F ⊗ F) (γ : F ⟶ F),
      (∀ X Y : C, (i X ⊗ₘ i Y) ≫ w = coendPairingTangle X Y) ∧ IsNondegeneratePairing w ∧
      IsLegMul i m ∧ (∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) ∧
      (∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X)) ∧
      ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C) := by
  obtain ⟨w, hw, hnd⟩ := hi.exists_pairing hker
  obtain ⟨m, hm⟩ := hi.exists_isLegMul hker
  obtain ⟨e, he⟩ := hi.exists_counit hker
  obtain ⟨Δ, hΔ⟩ := hi.exists_comul hker
  obtain ⟨γ, hγ⟩ := hi.exists_antipode hker
  exact ⟨w, m, e, Δ, γ, hw, hnd, hm, he, hΔ, hγ⟩

end IsLegFamily

end TensorCat
