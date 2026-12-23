/-
Products in the algebra of internal endomorphisms of an object with scalar endomorphisms.
-/
import Canon.Lemmas.Ostrik.Commutation
import Canon.Lemmas.Ostrik.InternalHom
import Canon.Lemmas.Ostrik.RightModule
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Products of components of internal endomorphisms

Let `A` be the algebra of internal endomorphisms of an object `m` of a semisimple module category
with scalar endomorphisms.

* `TensorCat.Ostrik.tensorHom_mul_ne_zero`: products of non-zero morphisms into `A` are not zero,
  as a non-zero morphism onto `m` has a section.
* `TensorCat.Ostrik.tensorHom_mul_ne_comp_one`: for `U` with scalar endomorphisms the product of
  `x : U ⟶ A` with itself does not lie in the unit alone when `U ⊗ U` is more than the unit.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.Ostrik

variable {k : Type w} [Field k]

section Split

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D]

/-- A non-zero morphism onto an object with scalar endomorphisms has a section. -/
theorem exists_section_of_ne_zero {m Z : D} (hm : ∀ f : m ⟶ m, ∃ r : k, f = r • 𝟙 m) (f : Z ⟶ m)
    (hf : f ≠ 0) : ∃ g : m ⟶ Z, g ≫ f = 𝟙 m := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
  obtain ⟨r, hr⟩ := hm (g ≫ f)
  rw [hr, Linear.comp_smul, Category.comp_id] at hg
  have h0 : (r - 1) • f = 0 := by rw [sub_smul, one_smul, hg, sub_self]
  exact ⟨g, by rw [hr, sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hf), one_smul]⟩

/-- A non-zero morphism out of an object with scalar endomorphisms has a retraction. -/
theorem exists_retraction_of_ne_zero {U Z : D} (hU : ∀ f : U ⟶ U, ∃ r : k, f = r • 𝟙 U)
    (f : U ⟶ Z) (hf : f ≠ 0) : ∃ g : Z ⟶ U, f ≫ g = 𝟙 U := by
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
  obtain ⟨r, hr⟩ := hU (f ≫ g)
  rw [← Category.assoc, hr, Linear.smul_comp, Category.id_comp] at hg
  have h0 : (r - 1) • f = 0 := by rw [sub_smul, one_smul, hg, sub_self]
  exact ⟨g, by rw [hr, sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hf), one_smul]⟩

end Split

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

omit [Preadditive C] [Linear k C] [Preadditive M] [Linear k M] [ActionLinear k C M] in
/-- A product of morphisms into the internal endomorphisms evaluates in two steps. -/
theorem tensorHom_comp_ev {X Y : C} (g : X ⟶ (ih m).obj) (h : Y ⟶ (ih m).obj) :
    ((g ⊗ₘ h) ≫ InternalHom.comp (ih m) (ih m) (ih m)) ⊵ₗ m ≫ (ih m).ev =
      (αₗ X Y m).hom ≫ X ⊴ₗ (h ⊵ₗ m ≫ (ih m).ev) ≫ g ⊵ₗ m ≫ (ih m).ev := by
  rw [comp_actionHomLeft, Category.assoc, InternalHom.comp_ev, tensorHom_def', comp_actionHomLeft,
    whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft, actionHomRight_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc]

include k in
/-- **Products of non-zero morphisms into the internal endomorphisms are not zero.** -/
theorem tensorHom_mul_ne_zero (hsec : ∀ {Z : M} (f : Z ⟶ m), f ≠ 0 → ∃ s : m ⟶ Z, s ≫ f = 𝟙 m)
    {X Y : C} {g : X ⟶ (endMon ih).X} {h : Y ⟶ (endMon ih).X} (hg : g ≠ 0) (hh : h ≠ 0) :
    (g ⊗ₘ h) ≫ μ[(endMon ih).X] ≠ 0 := by
  have hz : ∀ W : C, (ih m).homEquiv W 0 = 0 := fun W => by
    have := (ih m).homEquiv_add (Z := W)
      (fun a b => ActionLinear.add_actionHomLeft (k := k) a b m) 0 0
    simpa using this
  have hne : ∀ {W : C} {a : W ⟶ (ih m).obj}, a ≠ 0 → a ⊵ₗ m ≫ (ih m).ev ≠ 0 := fun {W a} ha e =>
    ha <| by
      rw [← InternalHom.homEquiv_symm_apply, Equiv.symm_apply_eq, hz] at e
      exact e
  have key : ∀ (g : X ⟶ (ih m).obj) (h : Y ⟶ (ih m).obj), g ≠ 0 → h ≠ 0 →
      (g ⊗ₘ h) ≫ InternalHom.comp (ih m) (ih m) (ih m) ≠ 0 := by
    intro g h hg hh e
    obtain ⟨t, ht⟩ := hsec _ (hne hh)
    have h0 := (tensorHom_comp_ev ih g h).symm
    rw [e, ← InternalHom.homEquiv_symm_apply (ih m) (0 : X ⊗ Y ⟶ (ih m).obj), ← hz (X ⊗ Y),
      Equiv.symm_apply_apply] at h0
    refine hne hg ?_
    calc g ⊵ₗ m ≫ (ih m).ev
        = X ⊴ₗ t ≫ (αₗ X Y m).inv ≫
            ((αₗ X Y m).hom ≫ X ⊴ₗ (h ⊵ₗ m ≫ (ih m).ev) ≫ g ⊵ₗ m ≫ (ih m).ev) := by
          rw [Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, ht, actionHomRight_id,
            Category.id_comp]
      _ = 0 := by rw [h0, Limits.comp_zero, Limits.comp_zero]
  exact key g h hg hh

section Square

variable [MonoidalPreadditive C] [RightRigidCategory C] {U : C}
  (hret : ∀ {Z : C} (f : U ⟶ Z), f ≠ 0 → ∃ r : Z ⟶ U, f ≫ r = 𝟙 U)

omit [Linear k C] in
include hret in
/-- A non-zero pairing of `U` with itself is non-degenerate on one side. -/
theorem whiskerRight_comp_whiskerLeft_ne_zero {φ : U ⊗ U ⟶ 𝟙_ C} (hφ : φ ≠ 0) {W : C}
    {f : W ⟶ U ⊗ U} (hf : f ≠ 0) : f ▷ U ≫ (α_ U U U).hom ≫ U ◁ φ ≠ 0 := by
  let ψ : U ⟶ (Uᘁ : C) := tensorRightHomEquiv U U (Uᘁ : C) (𝟙_ C) φ ≫ (λ_ (Uᘁ : C)).hom
  have hψ : φ = ψ ▷ U ≫ ε_ U (Uᘁ : C) := by
    conv_lhs => rw [← (tensorRightHomEquiv U U (Uᘁ : C) (𝟙_ C)).symm_apply_apply φ]
    change tensorRightHomEquiv U U (Uᘁ : C) (𝟙_ C) φ ▷ U ≫ (α_ _ _ _).hom ≫
      𝟙_ C ◁ ε_ U (Uᘁ : C) ≫ (ρ_ _).hom = _
    simp only [ψ, comp_whiskerRight]
    monoidal
  obtain ⟨r, hr⟩ := hret ψ fun e => hφ (by rw [hψ, e, MonoidalPreadditive.zero_whiskerRight,
    Limits.zero_comp])
  intro e
  have h1 : (tensorRightHomEquiv W U (Uᘁ : C) U).symm (f ≫ U ◁ ψ) = 0 := by
    change (f ≫ U ◁ ψ) ▷ U ≫ (α_ U (Uᘁ : C) U).hom ≫ U ◁ ε_ U (Uᘁ : C) ≫ (ρ_ U).hom = 0
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← hψ, reassoc_of% e, Limits.zero_comp]
  have h2 : f ≫ U ◁ ψ = 0 := by
    rw [Equiv.symm_apply_eq] at h1
    rw [h1]
    change (ρ_ W).inv ≫ W ◁ η_ U (Uᘁ : C) ≫ (α_ W U (Uᘁ : C)).inv ≫ (0 : W ⊗ U ⟶ U) ▷ (Uᘁ : C) = 0
    rw [MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero, Limits.comp_zero,
      Limits.comp_zero]
  refine hf ?_
  calc f = (f ≫ U ◁ ψ) ≫ U ◁ r := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hr,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = 0 := by rw [h2, Limits.zero_comp]

omit [Linear k C] in
include hret in
/-- The product of `x` with itself does not lie in the unit alone, if some non-zero morphism into
`U ⊗ U` is killed by the pairing. -/
theorem tensorHom_mul_ne_comp_one {A : C} [MonObj A] {x : U ⟶ A} (hx : x ≠ 0)
    {φ : U ⊗ U ⟶ 𝟙_ C} (hφ : φ ≠ 0) {W : C} {f : W ⟶ U ⊗ U} (hf : f ≠ 0) (hfφ : f ≫ φ = 0) :
    (x ⊗ₘ x) ≫ μ[A] ≠ φ ≫ η[A] := by
  intro e
  have hl : ((x ⊗ₘ x) ≫ μ[A] ⊗ₘ x) ≫ μ[A] = φ ▷ U ≫ (λ_ U).hom ≫ x := by
    rw [e, ← tensorHom_id, ← leftUnitor_naturality, ← id_tensorHom, ← MonObj.one_mul (X := A),
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id, Category.id_comp]
  have hr : (x ⊗ₘ (x ⊗ₘ x) ≫ μ[A]) ≫ μ[A] = U ◁ φ ≫ (ρ_ U).hom ≫ x := by
    rw [e, ← id_tensorHom, ← rightUnitor_naturality, ← tensorHom_id, ← MonObj.mul_one (X := A),
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Category.comp_id, Category.id_comp]
  have hassoc : ((x ⊗ₘ x) ≫ μ[A] ⊗ₘ x) ≫ μ[A] =
      (α_ U U U).hom ≫ (x ⊗ₘ (x ⊗ₘ x) ≫ μ[A]) ≫ μ[A] := by
    exact tensorHom_mul_assoc x x x
  rw [hl, hr] at hassoc
  obtain ⟨r, hxr⟩ := hret x hx
  have h0 : (f ▷ U ≫ (α_ U U U).hom ≫ U ◁ φ) ≫ (ρ_ U).hom = 0 := by
    have h := congrArg (fun t => f ▷ U ≫ t ≫ r) hassoc
    simp only [Category.assoc, hxr, Category.comp_id] at h
    rw [← comp_whiskerRight_assoc, hfφ, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp] at h
    simpa only [Category.assoc] using h.symm
  refine whiskerRight_comp_whiskerLeft_ne_zero hret hφ hf ?_
  rw [← cancel_mono (ρ_ U).hom, h0, Limits.zero_comp]

end Square

end TensorCat.Ostrik
