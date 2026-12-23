import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.CarriedActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.SheafEvaluation

/-!
# Symmetric colours that act on modules

Let a group act on a colour over maps of its labels.  Then it acts on the colour beside a module, and
on the value of the colour on the module.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SymmetricAction`: the values, with the action of the group.
* `SatakeTheory.MainEquivalence.nonempty_symmetricAction`: they exist.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement SatakeTheory.ModuleFibre LanglandsTheory
  SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  (P' : 𝒴 ⥤ PlainOperator.{u + 1}) (c : 𝒴 ⥤ 𝒳) {n : ℕ} {H : Type} [Group H]
  {ρ : H → (wholeObj.{u} n ⟶ wholeObj.{u} n)} (V : Deck.ActedOver P ρ)
  (ρ' : H → (PlainOperator.moduleObject.{u + 1} (n + 1) ⟶ PlainOperator.moduleObject (n + 1)))
  (v : 𝒴)

/-- **The action of a symmetric colour** `V` on a module `v` without labels: the value has an action
of the group. -/
structure SymmetricAction where
  /-- The colour beside the module. -/
  pair : Deck.ActedOver P' fun σ => PlainOperator.besideModule.map (ρ σ)
  /-- Its colour. -/
  colour : c.obj pair.obj ≅ V.obj
  isHomLift_colour : P.IsHomLift (𝟙 (wholeObj.{u} n)) colour.hom
  map_move (σ : H) : c.map (pair.move σ).hom ≫ colour.hom = colour.hom ≫ (V.move σ).hom
  /-- Its module. -/
  module : pair.obj ⟶ v
  isStronglyCocartesian_module : P'.IsStronglyCocartesian
    (PlainOperator.toModule ⟨wholeObj.{u} n, 0⟩) module
  move_module (σ : H) : (pair.move σ).hom ≫ module = module
  /-- The value. -/
  value : Deck.ActedOver P' ρ'
  /-- The action. -/
  act : pair.obj ⟶ value.obj
  isStronglyCocartesian_act : P'.IsStronglyCocartesian
    (actAt id (Fin.elim0 : Fin 0 → Fin (n + 1))) act
  move_act (σ : H) : (pair.move σ).hom ≫ act = act ≫ (value.move σ).hom

variable {P' c ρ' v}

private theorem eq_of_isHomLift {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {r s : D}
    {f g : r ⟶ s} {a b : C} {θ θ' : a ⟶ b} (hf : p.IsHomLift f θ) (hg : p.IsHomLift g θ')
    (h : θ = θ') : f = g := by
  subst h
  exact (IsHomLift.fac p f θ).trans (IsHomLift.fac p g θ).symm

/-- The colour beside the module is forgotten. -/
theorem besideModule_map_comp_toModule {A B : FactorisationOperad.{u + 1}} (f : A ⟶ B) :
    PlainOperator.besideModule.map f ≫ PlainOperator.toModule ⟨B, 0⟩ =
      PlainOperator.toModule ⟨A, 0⟩ :=
  (PlainOperator.forgetColours.naturality f).trans (Category.comp_id _)

/-- **Symmetric colours act** on modules without labels. -/
theorem nonempty_symmetricAction (hI : IsColouring P P' c)
    (hv : P'.obj v = PlainOperator.moduleObject 0) (h₁ : ρ' 1 = 𝟙 _)
    (hρ : ∀ σ τ, ρ' (σ * τ) = ρ' σ ≫ ρ' τ)
    (h : ∀ σ, PlainOperator.besideModule.map (ρ σ) ≫ actAt id (Fin.elim0 : Fin 0 → Fin (n + 1)) =
      actAt id Fin.elim0 ≫ ρ' σ) :
    Nonempty (SymmetricAction P' c V ρ' v) := by
  obtain ⟨a, m, γ, hm, hγ⟩ := hI.exists_pair ⟨wholeObj.{u} n, 0⟩ hv V.obj_eq
  have ha := @IsHomLift.domain_eq _ _ _ _ P' _ _ _ _ _ _ hm.toIsHomLift
  have hγ' : P.IsHomLift (𝟙 (wholeObj.{u} n)) γ.inv := IsHomLift.lift_id_inv P (wholeObj.{u} n) γ
  have hc (σ : H) : P.IsHomLift (PlainOperator.colours.map (PlainOperator.besideModule.map (ρ σ)))
      (γ.hom ≫ (V.move σ).hom ≫ γ.inv) :=
    ((V.isHomLift_move σ).comp_right_id hγ').comp_left_id hγ
  have hb (σ : H) : P'.IsHomLift (PlainOperator.besideModule.map (ρ σ) ≫
      PlainOperator.toModule ⟨wholeObj.{u} n, 0⟩) m := by
    rw [besideModule_map_comp_toModule]
    exact hm.toIsHomLift
  choose r hr using fun σ => (hI.existsUnique hm _ (hc σ) (hb σ)).exists
  have hu {σ : H} {f g : a ⟶ a} (hf : P'.IsHomLift (PlainOperator.besideModule.map (ρ σ)) f ∧
      c.map f = γ.hom ≫ (V.move σ).hom ≫ γ.inv ∧ f ≫ m = m)
      (hg : P'.IsHomLift (PlainOperator.besideModule.map (ρ σ)) g ∧
        c.map g = γ.hom ≫ (V.move σ).hom ≫ γ.inv ∧ g ≫ m = m) : f = g :=
    (hI.existsUnique hm _ (hc σ) (hb σ)).unique hf hg
  have h₂ (σ τ : H) : r (σ * τ) = r σ ≫ r τ := by
    have e : ρ (σ * τ) = ρ σ ≫ ρ τ := by
      have h₀ := V.isHomLift_move σ
      have h₁ := V.isHomLift_move τ
      exact eq_of_isHomLift (V.isHomLift_move (σ * τ)) inferInstance (V.move_mul σ τ)
    refine hu (hr _) ⟨?_, ?_, ?_⟩
    · have h₀ := (hr σ).1
      have h₁ := (hr τ).1
      rw [e, Functor.map_comp]
      exact @IsHomLift.comp _ _ _ _ P' _ _ _ _ _ _ _ _ _ _ h₀ h₁
    · rw [Functor.map_comp, (hr σ).2.1, (hr τ).2.1, V.move_mul]
      simp
    · rw [Category.assoc, (hr τ).2.2, (hr σ).2.2]
  have h₃ : r 1 = 𝟙 a := by
    have e : (V.move 1).hom = 𝟙 _ := (cancel_epi (V.move 1).hom).1 (by
      rw [← V.move_mul, one_mul, Category.comp_id])
    have e' : ρ 1 = 𝟙 _ := eq_of_isHomLift (V.isHomLift_move 1) (IsHomLift.id V.obj_eq) e
    refine hu (hr 1) ⟨?_, ?_, Category.id_comp m⟩
    · rw [e', CategoryTheory.Functor.map_id]
      exact IsHomLift.id ha
    · rw [e, CategoryTheory.Functor.map_id]
      simp
  let X : Deck.ActedOver P' fun σ => PlainOperator.besideModule.map (ρ σ) :=
    { obj := a
      obj_eq := ha
      move σ := ⟨r σ, r σ⁻¹, by rw [← h₂, mul_inv_cancel, h₃], by rw [← h₂, inv_mul_cancel, h₃]⟩
      isHomLift_move σ := (hr σ).1
      move_mul := h₂ }
  obtain ⟨b, z, hz⟩ := hI.exists_lift (actAt id (Fin.elim0 : Fin 0 → Fin (n + 1))) X.obj_eq
  obtain ⟨Y, rfl, hY⟩ := Deck.exists_carriedAction X hz h₁ hρ h
  exact ⟨⟨X, γ, hγ, fun σ => by simp [X, (hr σ).2.1], m, hm, fun σ => (hr σ).2.2, Y, z, hz, fun σ => by
    simpa using hY σ⟩⟩

end SatakeTheory.MainEquivalence
