/-
Rigid algebras with trivial twist are the condensable algebras.
-/
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.Lemmas.TensorCat.SeparableCopairing
import Canon.TensorCat.RigidAlgebra

/-!
# Rigid algebras and condensable algebras

* `TensorCat.IsRigidAlgebra.isCondensable`: a rigid algebra on which the twist is trivial is
  condensable; the copairing of its form, divided by the dimension, gives the section of the
  multiplication.
* `TensorCat.IsCondensable.isRigidAlgebra`: conversely, in a ribbon fusion category a condensable
  algebra on which the twist is trivial is rigid.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj BraidedCategory

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C} [MonObj A]

omit [RightRigidCategory C] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- For a duality of an algebra with itself whose evaluation is the multiplication followed by
some morphism to the unit, multiplying the copairing from the left and from the right agree. -/
private theorem copairing_central {e : A ⟶ 𝟙_ C} {κ : 𝟙_ C ⟶ A ⊗ A}
    (h₁ : A ◁ κ ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv)
    (h₂ : κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) = (λ_ A).hom ≫ (ρ_ A).inv) :
    (λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  have hinj : ∀ f : A ⟶ A ⊗ A, f = (λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫
      A ◁ (A ◁ f ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom) := by
    intro f
    calc f = f ⊗≫ ((λ_ A).hom ≫ (ρ_ A).inv) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = f ⊗≫ (κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e)) ▷ A ⊗≫ 𝟙 _ := by rw [h₂]
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ κ ▷ (A ⊗ A)) ⊗≫ A ◁ (μ[A] ≫ e) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have hl : A ◁ ((λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ (α_ A A A).inv ≫
      (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom = μ[A] := by
    calc _ = 𝟙 _ ⊗≫ A ◁ κ ▷ A ⊗≫ ((A ⊗ A) ◁ μ[A] ≫ (μ[A] ≫ e) ▷ A) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ κ ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A) ▷ A ⊗≫ μ[A] := by
        rw [whisker_exchange]; monoidal
      _ = μ[A] := by rw [h₁]; monoidal
  have hr : A ◁ ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (α_ A A A).inv ≫
      (μ[A] ≫ e) ▷ A ≫ (λ_ A).hom = μ[A] := by
    calc _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ κ ⊗≫ ((A ◁ μ[A] ≫ μ[A]) ≫ e) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ κ ≫ μ[A] ▷ (A ⊗ A)) ⊗≫ (μ[A] ≫ e) ▷ A ⊗≫ 𝟙 _ := by
        rw [mul_assoc_flip]; monoidal
      _ = μ[A] ⊗≫ (A ◁ κ ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = μ[A] := by rw [h₁]; monoidal
  rw [hinj ((λ_ A).inv ≫ κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]),
    hinj ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A A A).inv ≫ μ[A] ▷ A), hl, hr]

/-- A rigid algebra on which the twist is trivial is condensable. -/
theorem IsRigidAlgebra.isCondensable (h : IsRigidAlgebra k θ A) (hθA : θ.hom.app A = 𝟙 A) :
    IsCondensable k A := by
  obtain ⟨-, hc, h1, ⟨e, P, he, hP⟩, hd⟩ := h
  let κ : 𝟙_ C ⟶ A ⊗ A := P.coevaluation'
  have h₁ : A ◁ κ ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
    rw [← hP]; exact P.coevaluation_evaluation'
  have h₂ : κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e) = (λ_ A).hom ≫ (ρ_ A).inv := by
    rw [← hP]; exact P.evaluation_coevaluation'
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => by
    have : Subsingleton (𝟙_ C ⟶ A) :=
      ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h, zero_comp, zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  have hη : η[A] ≠ 0 := fun h => h0 (by rw [← he, h, zero_comp])
  obtain ⟨c, hcκ⟩ := (finrank_eq_one_iff_of_nonzero' _ hη).1 h1 (κ ≫ μ[A])
  have hdim : ribbonDim θ A = c • 𝟙 (𝟙_ C) :=
    calc ribbonDim θ A = κ ≫ θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ e :=
          ribbonDim_eq_of_zigzag θ κ (μ[A] ≫ e) h₂
      _ = c • 𝟙 (𝟙_ C) := by
          rw [hθA]
          erw [id_whiskerRight, Category.id_comp]
          rw [← Category.assoc (β_ A A).hom, IsCommMonObj.mul_comm, ← Category.assoc, ← hcκ,
            Linear.smul_comp, he]
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hd
    rw [ribbonScalarDim, hdim]
    exact endScalar_smul_id k h0 0
  refine ⟨hc, isSeparableAlgebra_of_copairing (c⁻¹ • κ) ?_ ?_, h1⟩
  · simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul]
    rw [copairing_central h₁ h₂]
  · rw [Linear.smul_comp, ← hcκ, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- In a ribbon fusion category a condensable algebra on which the twist is trivial is rigid. -/
theorem IsCondensable.isRigidAlgebra [IsFusion k C] (hθ : IsRibbon θ) (hA : IsCondensable k A)
    (hθA : θ.hom.app A = 𝟙 A) : IsRigidAlgebra k θ A := by
  obtain ⟨e, he⟩ := hA.exists_counit
  obtain ⟨κ, d, -, -, hcentral, hzig⟩ := hA.exists_copairing he
  obtain ⟨a, ha⟩ := hA.exists_smul_one_eq (κ ≫ e ▷ A ≫ (λ_ A).hom)
  have hright : κ ≫ A ◁ e ≫ (ρ_ A).hom = η[A] := by
    calc κ ≫ A ◁ e ≫ (ρ_ A).hom
        = κ ≫ A ◁ ((ρ_ A).inv ≫ A ◁ η[A] ≫ μ[A] ≫ e) ≫ (ρ_ A).hom := by
          rw [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
      _ = 𝟙 _ ⊗≫ (κ ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η[A]) ⊗≫ A ◁ (μ[A] ≫ e) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ η[A] ⊗≫ (κ ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ e)) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = η[A] := by rw [hzig]; monoidal
  have ha1 : a = 1 := by
    refine smul_left_injective k
      (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))) ?_
    change a • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C)
    conv_lhs => rw [← he, ← Linear.smul_comp, ha]
    conv_rhs => rw [one_smul, ← he, ← hright]
    calc (κ ≫ e ▷ A ≫ (λ_ A).hom) ≫ e
        = κ ⊗≫ (e ▷ A ≫ 𝟙_ C ◁ e) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  have hleft : A ◁ κ ≫ (α_ A A A).inv ≫ (μ[A] ≫ e) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
    rw [← cancel_epi (ρ_ A).inv, Iso.inv_hom_id_assoc, ← cancel_mono (λ_ A).hom, Iso.inv_hom_id,
      comp_whiskerRight, ← Category.assoc (α_ A A A).inv, ← Category.assoc (A ◁ κ),
      ← Category.assoc (ρ_ A).inv, hcentral]
    calc _ = 𝟙 _ ⊗≫ κ ▷ A ⊗≫ (A ◁ μ[A] ≫ e ▷ A) ⊗≫ 𝟙 _ := by monoidal
      _ = (λ_ A).inv ≫ (κ ≫ e ▷ A ≫ (λ_ A).hom) ▷ A ≫ μ[A] := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 A := by rw [← ha, ha1, one_smul, MonObj.one_mul, Iso.inv_hom_id]
  exact ⟨hθ, hA.1, hA.2.2, ⟨e, ⟨κ, μ[A] ≫ e, hleft, hzig⟩, he, rfl⟩,
    hA.ribbonScalarDim_ne_zero hθA⟩

end TensorCat
