import Canon.Other.Proofs.Category.Center.Ribbon
import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Trace

/-!
# Braidings and twists of induced objects

A transparent object of the centre crosses every object through the unit, so it is a sum of units.
The inverse balancing of the object induced from a member of the family has trace zero unless the
member is the unit.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace Canon.DrinfeldCenter

attribute [local instance 10000] unitChosenDual

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C] {ι : Type w} [Fintype ι] {s : ι → C} {h : IsSplittingFamily k s} {u : ι}
  {e : s u ≅ 𝟙_ C} {δ : ι → k}

omit [RigidCategory C] [PivotalCategory C] in
/-- At the unit `unitSwap` is made of the unitors. -/
theorem unitSwap_unit (h : IsSplittingFamily k s) (e : s u ≅ 𝟙_ C) (X : C) :
    unitSwap h e X (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv := by
  rw [← cancel_epi (X ◁ e.hom), unitSwap_naturality, unitSwap_self, crossUnit]
  simp [← comp_whiskerRight]

omit [PivotalCategory C] in
/-- If every object has an induced object, a transparent object of the centre is a sum of units
whose embeddings are morphisms of the centre. -/
theorem exists_total_of_muegerCentre {ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)}
    (hI : ∀ X : C, ∃ Y i p, IsInduced h e ψ δ X Y i p)
    (W : DrinfeldCenter C) (hW : muegerCentre (DrinfeldCenter C) W) :
    (∀ v : 𝟙_ C ⟶ W.1, ∃ f : 𝟙_ (DrinfeldCenter C) ⟶ W, f.f = v) ∧
      ∃ (n : ℕ) (a : Fin n → (W.1 ⟶ 𝟙_ C)) (v : Fin n → (𝟙_ C ⟶ W.1)),
        ∑ j, a j ≫ v j = 𝟙 W.1 := by
  have key : ∀ X : C, (W.2.β X).hom ≫ unitSwap h e X W.1 = 𝟙 _ := fun X => by
    obtain ⟨Y, i, p, H⟩ := hI X
    have hc : (W.2.β Y.1).hom ≫ (Y.2.β W.1).hom = 𝟙 _ :=
      congrArg (·.f) (show (β_ W Y).hom ≫ (β_ Y W).hom = 𝟙 _ from hW Y trivial)
    calc
      _ = W.1 ◁ i ≫ ((W.2.β Y.1).hom ≫ (Y.2.β W.1).hom) ≫ W.1 ◁ p := by
        rw [← H.braiding, Category.assoc, W.2.naturality_assoc]
      _ = _ := by rw [hc, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, H.incl_proj,
        MonoidalCategory.whiskerLeft_id]
  refine ⟨fun v => ⟨⟨v, fun U => ?_⟩, rfl⟩, _, fun b => h.proj W.1 u b ≫ e.hom,
    fun b => e.inv ≫ h.incl W.1 u b, ?_⟩
  · have hinv : unitSwap h e U W.1 ≫ (W.2.β U).hom = 𝟙 _ := by
      rw [← cancel_epi (W.2.β U).hom, reassoc_of% (key U), Category.comp_id]
    have : U ◁ v = (ρ_ U).hom ≫ (λ_ U).inv ≫ v ▷ U ≫ (W.2.β U).hom := by
      rw [← Category.comp_id (U ◁ v), ← hinv, reassoc_of% (unitSwap_naturality h e U v),
        unitSwap_unit]
      simp
    change v ▷ U ≫ (W.2.β U).hom = (λ_ U ≪≫ (ρ_ U).symm).hom ≫ U ◁ v
    rw [this]
    simp
  · have := key (𝟙_ C)
    rw [halfBraiding_unit] at this
    simp only [unitSwap, crossUnit, Preadditive.comp_sum] at this
    rw [← cancel_epi (ρ_ W.1).hom, ← cancel_mono (ρ_ W.1).inv]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.comp_id, Iso.hom_inv_id]
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [unitors_inv_equal]

variable [HasScalarEnd_o k (𝟙_ C)]

omit [HasScalarEnd_o k (𝟙_ C)] in
/-- A closed crossing through the unit of a member other than the unit is zero. -/
theorem coevaluation_unitSwap_evaluation_of_ne (h : IsSplittingFamily k s) (e : s u ≅ 𝟙_ C)
    {j : ι} (hj : j ≠ u) :
    η_ (s j) ((s j)ᘁ : C) ≫ unitSwap h e (s j) ((s j)ᘁ : C) ≫ ε_ (s j) ((s j)ᘁ : C) = 0 := by
  have hz : ∀ g : s u ⟶ ((s j)ᘁ : C), g = 0 := fun g => by
    let T : ((s u)ᘁ : C) ≅ s u := (rightDualMapIso e).symm ≪≫ unitRightDualIso C ≪≫ e.symm
    rw [← cancel_epi T.hom, comp_zero]
    exact h.comp_rightDual_eq_zero (fun i => PivotalCategory.pivotalIso (s i)) hj.symm _
  simp [unitSwap, crossUnit, hz (h.incl _ u _)]

omit [PivotalCategory C] [HasScalarEnd_o k (𝟙_ C)] in
/-- The closed crossing through the unit of the member at the unit is one. -/
theorem coevaluation_unitSwap_evaluation_self (h : IsSplittingFamily k s) (e : s u ≅ 𝟙_ C) :
    η_ (s u) ((s u)ᘁ : C) ≫ unitSwap h e (s u) ((s u)ᘁ : C) ≫ ε_ (s u) ((s u)ᘁ : C) =
      𝟙 _ := by
  set D : C := ((s u)ᘁ : C)
  let a : D ⟶ 𝟙_ C := e.invᘁ ≫ (unitRightDualIso C).hom
  let b : 𝟙_ C ⟶ D := (unitRightDualIso C).inv ≫ e.homᘁ
  have hab : a ≫ b = 𝟙 D := by simp [a, b, ← comp_rightAdjointMate, rightAdjointMate_id, D]
  have hswap : unitSwap h e (s u) D =
      s u ◁ a ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ b ▷ s u := by
    rw [← Category.id_comp (unitSwap h e (s u) D), ← MonoidalCategory.whiskerLeft_id, ← hab,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, unitSwap_naturality, unitSwap_unit]
    simp
  have ha : η_ (s u) D ≫ s u ◁ a ≫ (ρ_ _).hom = e.inv := by
    rw [show a = _ from rightAdjointMate_state e.inv]
    calc
      _ = 𝟙 _ ⊗≫ (η_ (s u) D ▷ 𝟙_ C ≫ (s u ⊗ D) ◁ e.inv) ⊗≫ s u ◁ ε_ (s u) D ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ e.inv ⊗≫ (η_ (s u) D ▷ s u ⊗≫ s u ◁ ε_ (s u) D) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  have hb : (λ_ (s u)).inv ≫ b ▷ s u ≫ ε_ (s u) D = e.hom := by
    simp only [b, comp_whiskerRight, Category.assoc]
    rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, evaluation_unit,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id]
    simp [unitors_inv_equal]
  rw [hswap]
  simp only [Category.assoc]
  change η_ (s u) D ≫ s u ◁ a ≫ (ρ_ (s u)).hom ≫ (λ_ (s u)).inv ≫ b ▷ s u ≫ ε_ (s u) D = _
  rw [hb, reassoc_of% ha, e.inv_hom_id]

variable {X : C} {Y : DrinfeldCenter C} {i : X ⟶ Y.1} {p : Y.1 ⟶ X}

/-- The trace of the inverse balancing of an induced object. -/
theorem IsInduced.endScalar_catTrace_balancing_inv
    (H : IsInduced h e (fun j => PivotalCategory.pivotalIso (s j)) δ X Y i p) :
    endScalar k (catTrace (balancing Y).inv.f) = (∑ j, δ j * qdim k (s j)) *
      endScalar k (η_ X (Xᘁ : C) ≫ unitSwap h e X (Xᘁ : C) ≫ ε_ X (Xᘁ : C)) := by
  rw [H.endScalar_catTrace, catTrace_comp_comm, Category.assoc, catTrace_comp_comm]
  congr 2
  rw [catTrace_eq_balancing, Category.assoc, show (balancing Y).inv.f ≫ (balancing Y).hom.f = 𝟙 _
    from congrArg (·.f) (balancing Y).inv_hom_id, Category.comp_id, comp_whiskerRight,
    Category.assoc, ← H.braiding, ← reassoc_of% (coevaluation_comp_rightAdjointMate p),
    whisker_exchange_assoc]
  simp only [Category.assoc]
  congr 2
  rw [Y.2.naturality_assoc, rightAdjointMate_comp_evaluation]

end Canon.DrinfeldCenter
