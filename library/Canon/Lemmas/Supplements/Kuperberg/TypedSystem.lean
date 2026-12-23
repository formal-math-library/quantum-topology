/-
The integrals of a Hopf object with values in an invertible object are unique.
-/
import Canon.Kuperberg.FramedObject.TypedIntegrals
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Automorphisms
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Integrals of any type are unique

Let `H` be a Hopf object of a symmetric monoidal category and `P` a system of integrals of `H` with
values in an invertible object `L`. In Sweedler notation, every right cointegral `e` satisfies
`e₁ x ⊗ e₂ = e₁ ⊗ e₂ 𝒮 x`. So `f(x) ⊗ l(e) = f(e) ⊗ l(𝒮 x)` for a right integral `f` and a left
integral `l`, whatever their types are. This one law has many consequences.

* The antipode is invertible, and so is the tilt.
* Every right integral, with values in any object, is a multiple of the right integral of `P`, and
  likewise for left integrals and for cointegrals. Two systems of integrals differ by one
  isomorphism of their types.
* A right integral and a right cointegral which pair to `1` belong to exactly one system: the two
  other normalisations can be reached in one way.
* The left integral is the right integral twisted by the phase element, and the left cointegral is
  the right cointegral twisted by the dual phase element.

## Main results

* `Supplements.TypedSystem.isIso_antipode`,
  `Supplements.TypedSystem.existsUnique_antipode_tilt`.
* `Supplements.TypedSystem.rightIntegral_unique`, `Supplements.TypedSystem.leftIntegral_unique`,
  `Supplements.TypedSystem.rightCointegral_unique`,
  `Supplements.TypedSystem.leftCointegral_unique`.
* `Supplements.TypedSystem.existsUnique_iso`, `Supplements.TypedSystem.existsUnique_system`.
* `Supplements.TypedSystem.twistedIntegral_one`,
  `Supplements.TypedSystem.twistedCointegral_one`.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open FurtherProofs.KuperbergFramed (endZPow_unit isBimonHom_coadjointEnd)
open scoped MonObj ComonObj HopfObj

universe v u

namespace Supplements.TypedSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Invertible

variable {L L' X Y : C}

/-- Two morphisms are equal if they are equal after the product with an invertible object. -/
theorem eq_of_whiskerRight_eq (i : L ⊗ L' ≅ 𝟙_ C) {f g : X ⟶ Y} (h : f ▷ L = g ▷ L) : f = g := by
  have h1 : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
    rw [← cancel_epi (X ◁ i.hom), whisker_exchange, whisker_exchange, whiskerRight_tensor,
      whiskerRight_tensor, h]
  simpa using h1

/-- A morphism is invertible if it is invertible after the product with an invertible object. -/
theorem isIso_of_whiskerRight (i : L ⊗ L' ≅ 𝟙_ C) (f : X ⟶ Y) [IsIso (f ▷ L)] : IsIso f := by
  have h : f = (ρ_ X).inv ≫ X ◁ i.inv ≫ (α_ X L L').inv ≫ f ▷ L ▷ L' ≫ (α_ Y L L').hom ≫
      Y ◁ i.hom ≫ (ρ_ Y).hom := by
    rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp
  rw [h]
  infer_instance

end Invertible

variable [SymmetricCategory C] {H : C} [HopfObj H]

/-- If `f(y ⊗ x₁) x₂ = ε(x) u(y)` for all `x` and `y`, then `f(y ⊗ x) = u(y) 𝒮 x`. -/
theorem eq_mul_antipode {Y Z : C} {f : Y ⊗ H ⟶ Z ⊗ H} {u : Y ⟶ Z ⊗ H}
    (h : Y ◁ Δ ≫ (α_ Y H H).inv ≫ f ▷ H ≫ (α_ Z H H).hom ≫ Z ◁ μ = Y ◁ ε ≫ (ρ_ Y).hom ≫ u) :
    f = Y ◁ 𝒮 ≫ u ▷ H ≫ (α_ Z H H).hom ≫ Z ◁ μ := by
  have slide {D : C} (g : D ⟶ H) : Y ◁ H ◁ g ≫ (α_ Y H H).inv ≫ f ▷ H ≫ (α_ Z H H).hom =
      (α_ Y H D).inv ≫ f ▷ D ≫ (α_ Z H D).hom ≫ Z ◁ H ◁ g := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
  have e1 : Y ◁ Δ ≫ (α_ Y H H).inv ≫ (Y ◁ Δ ≫ (α_ Y H H).inv ≫ f ▷ H ≫ (α_ Z H H).hom ≫
      Z ◁ μ) ▷ H ≫ (α_ Z H H).hom ≫ Z ◁ (H ◁ 𝒮 ≫ μ) = f := by
    calc _ = Y ◁ (Δ ≫ Δ ▷ H ≫ (α_ H H H).hom) ≫ (α_ Y H (H ⊗ H)).inv ≫ f ▷ (H ⊗ H) ≫
          (α_ Z H (H ⊗ H)).hom ≫ Z ◁ ((α_ H H H).inv ≫ μ ▷ H ≫ H ◁ 𝒮 ≫ μ) := by monoidal
      _ = Y ◁ (Δ ≫ H ◁ Δ) ≫ (α_ Y H (H ⊗ H)).inv ≫ f ▷ (H ⊗ H) ≫
          (α_ Z H (H ⊗ H)).hom ≫ Z ◁ H ◁ (H ◁ 𝒮 ≫ μ) ≫ Z ◁ μ := by
        rw [← ComonObj.comul_assoc, ← whisker_exchange_assoc, MonObj.mul_assoc]
        monoidal
      _ = Y ◁ (Δ ≫ H ◁ (Δ ≫ H ◁ 𝒮 ≫ μ)) ≫ (α_ Y H H).inv ≫ f ▷ H ≫ (α_ Z H H).hom ≫ Z ◁ μ := by
        rw [← reassoc_of% slide (H ◁ 𝒮 ≫ μ : H ⊗ H ⟶ H)]
        monoidal
      _ = Y ◁ (Δ ≫ H ◁ ε) ≫ Y ◁ H ◁ η ≫ (α_ Y H H).inv ≫ f ▷ H ≫ (α_ Z H H).hom ≫ Z ◁ μ := by
        rw [HopfObj.antipode_right]
        monoidal
      _ = f := by
        rw [reassoc_of% slide (η : 𝟙_ C ⟶ H), ComonObj.comul_counit, ← whiskerLeft_comp,
          MonObj.mul_one]
        monoidal
  rw [← e1, h]
  calc _ = Y ◁ (Δ ≫ ε ▷ H ≫ (λ_ H).hom) ≫ u ▷ H ≫ (Z ⊗ H) ◁ 𝒮 ≫ (α_ Z H H).hom ≫ Z ◁ μ := by
        monoidal
    _ = _ := by
        rw [ComonObj.counit_comul_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
          ← whisker_exchange_assoc]

section Laws

variable {L L' X : C} {e : L ⟶ H} {f : H ⟶ X} {l : H ⟶ L'}

/-- `e₁ x ⊗ e₂ = e₁ ⊗ e₂ 𝒮 x` for a right cointegral `e`. -/
theorem comul_mul_rightCointegral (he : e ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e) :
    (e ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫ μ ▷ H =
      L ◁ 𝒮 ≫ (e ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ := by
  refine eq_mul_antipode ?_
  calc _ = L ◁ Δ ≫ e ▷ (H ⊗ H) ≫ Δ ▷ (H ⊗ H) ≫ tensorμ H H H H ≫ (μ ⊗ₘ μ) := by
        rw [tensorHom_def, tensorμ]
        monoidal
    _ = (e ▷ H ≫ μ) ≫ Δ := by
        rw [whisker_exchange_assoc, Category.assoc, BimonObj.mul_comul, tensorHom_def' Δ Δ,
          Category.assoc]
    _ = _ := by
        rw [he]
        simp only [Category.assoc]

/-- `e₁ ⊗ l(e₂ 𝒮 x) = x ⊗ l(e)` for a right cointegral `e` and a left integral `l`. -/
theorem comul_leftIntegral_mul (he : e ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e)
    (hl : Δ ≫ H ◁ l = l ≫ (λ_ L').inv ≫ η ▷ L') :
    L ◁ 𝒮 ≫ (e ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ (μ ≫ l) = (e ≫ l) ▷ H ≫ (β_ L' H).hom := by
  have h := congrArg (fun t => t ≫ H ◁ l) (comul_mul_rightCointegral he)
  simp only [Category.assoc] at h
  rw [whiskerLeft_comp, ← h]
  calc _ = e ▷ H ≫ (Δ ≫ H ◁ l) ▷ H ≫ (α_ H L' H).hom ≫ H ◁ (β_ L' H).hom ≫ (α_ H H L').inv ≫
          μ ▷ L' := by
        rw [← whisker_exchange, ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          ← BraidedCategory.braiding_naturality_left]
        monoidal
    _ = _ := by
        rw [hl]
        simp only [comp_whiskerRight, Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, ← comp_whiskerRight (η ▷ H), MonObj.one_mul]
        monoidal

/-- `f(x) ⊗ l(e) = f(e) ⊗ l(𝒮 x)` for a right cointegral `e`, a right integral `f` and a left
integral `l`. -/
theorem rightIntegral_leftIntegral (he : e ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e)
    (hf : Δ ≫ f ▷ H = f ≫ (ρ_ X).inv ≫ X ◁ η) (hl : Δ ≫ H ◁ l = l ≫ (λ_ L').inv ≫ η ▷ L') :
    (e ≫ l) ▷ H ≫ (β_ L' H).hom ≫ f ▷ L' = (e ≫ f) ⊗ₘ (𝒮 ≫ l) := by
  rw [← reassoc_of% comul_leftIntegral_mul he hl]
  calc _ = L ◁ 𝒮 ≫ e ▷ H ≫ (Δ ≫ f ▷ H) ▷ H ≫ (α_ X H H).hom ≫ X ◁ (μ ≫ l) := by
        rw [whisker_exchange]
        monoidal
    _ = L ◁ 𝒮 ≫ (e ≫ f) ▷ H ≫ X ◁ (λ_ H).inv ≫ X ◁ (η ▷ H ≫ μ) ≫ X ◁ l := by
        rw [hf]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
          Category.id_comp, tensorHom_def', whiskerLeft_comp, Category.assoc, whisker_exchange]

end Laws

attribute [local instance] opHopfObj

variable {L X : C} (P : TypedIntegrals H L)

/-- The dual system of integrals of the dual Hopf object, in the opposite category: the integrals
and the cointegrals change places. -/
def opSystem : TypedIntegrals (op H) (op L) where
  rightIntegral := P.rightCointegral.op
  leftIntegral := P.leftCointegral.op
  rightCointegral := P.rightIntegral.op
  leftCointegral := P.leftIntegral.op
  exists_inverse := by
    obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
    exact ⟨op L', ⟨i.symm.op⟩⟩
  comul_rightIntegral := Quiver.Hom.unop_inj (by
    simpa [op_mul, op_one, op_comul, op_counit] using P.rightCointegral_mul)
  comul_leftIntegral := Quiver.Hom.unop_inj (by
    simpa [op_mul, op_one, op_comul, op_counit] using P.leftCointegral_mul)
  rightCointegral_mul := Quiver.Hom.unop_inj (by
    simpa [op_mul, op_one, op_comul, op_counit] using P.comul_rightIntegral)
  leftCointegral_mul := Quiver.Hom.unop_inj (by
    simpa [op_mul, op_one, op_comul, op_counit] using P.comul_leftIntegral)
  rightCointegral_rightIntegral := congrArg Quiver.Hom.op P.rightCointegral_rightIntegral
  leftCointegral_rightIntegral := congrArg Quiver.Hom.op P.rightCointegral_leftIntegral
  rightCointegral_leftIntegral := congrArg Quiver.Hom.op P.leftCointegral_rightIntegral

section Antipode

include P

/-- After the product with the type of the integrals the antipode has a left inverse. -/
theorem exists_antipode_comp : ∃ K : H ⊗ L ⟶ H ⊗ L, 𝒮 ▷ L ≫ K = 𝟙 (H ⊗ L) := by
  refine ⟨(β_ H L).hom ≫ (P.rightCointegral ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫
    H ◁ (μ ≫ P.leftIntegral), ?_⟩
  rw [BraidedCategory.braiding_naturality_left_assoc,
    comul_leftIntegral_mul P.rightCointegral_mul P.comul_leftIntegral,
    P.rightCointegral_leftIntegral, id_whiskerRight, Category.id_comp, SymmetricCategory.symmetry]

/-- The antipode of a Hopf object with a system of integrals of any type is invertible. -/
theorem isIso_antipode : IsIso (𝒮 : H ⟶ H) := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  obtain ⟨K, hK⟩ := exists_antipode_comp P
  obtain ⟨K', h⟩ : ∃ K' : H ⊗ L ⟶ H ⊗ L, K' ≫ 𝒮 ▷ L = 𝟙 (H ⊗ L) := by
    obtain ⟨K', h⟩ := exists_antipode_comp (opSystem P)
    exact ⟨K'.unop, congrArg Quiver.Hom.unop h⟩
  have h' : K' = K := by
    rw [← Category.comp_id K', ← hK, reassoc_of% h]
  have : IsIso ((𝒮 : H ⟶ H) ▷ L) := ⟨⟨K, hK, h' ▸ h⟩⟩
  exact isIso_of_whiskerRight i 𝒮

end Antipode

section Unique

/-- **Uniqueness of right integrals.** A right integral `f` with values in any object is `f(e_R)`
after the right integral of the system. -/
theorem rightIntegral_unique {f : H ⟶ X} (hf : Δ ≫ f ▷ H = f ≫ (ρ_ X).inv ≫ X ◁ η) :
    f = P.rightIntegral ≫ P.rightCointegral ≫ f := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  have hg : Δ ≫ (P.rightIntegral ≫ P.rightCointegral ≫ f) ▷ H =
      (P.rightIntegral ≫ P.rightCointegral ≫ f) ≫ (ρ_ X).inv ≫ X ◁ η := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight, reassoc_of% P.comul_rightIntegral, whisker_exchange,
      ← rightUnitor_inv_naturality_assoc, Category.assoc]
  have h1 := rightIntegral_leftIntegral P.rightCointegral_mul hf P.comul_leftIntegral
  have h2 := rightIntegral_leftIntegral P.rightCointegral_mul hg P.comul_leftIntegral
  rw [reassoc_of% P.rightCointegral_rightIntegral, ← h1, P.rightCointegral_leftIntegral,
    id_whiskerRight, Category.id_comp, Category.id_comp, cancel_epi] at h2
  exact (eq_of_whiskerRight_eq i h2).symm

/-- **Uniqueness of left integrals.** A left integral `f` with values in any object is `f(e_R)`
after the left integral of the system. -/
theorem leftIntegral_unique {f : H ⟶ X} (hf : Δ ≫ H ◁ f = f ≫ (λ_ X).inv ≫ η ▷ X) :
    f = P.leftIntegral ≫ P.rightCointegral ≫ f := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  have := isIso_antipode P
  have hg : Δ ≫ H ◁ (P.leftIntegral ≫ P.rightCointegral ≫ f) =
      (P.leftIntegral ≫ P.rightCointegral ≫ f) ≫ (λ_ X).inv ≫ η ▷ X := by
    simp only [whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp, reassoc_of% P.comul_leftIntegral, ← whisker_exchange,
      ← leftUnitor_inv_naturality_assoc, Category.assoc]
  have h1 := rightIntegral_leftIntegral P.rightCointegral_mul P.comul_rightIntegral hf
  have h2 := rightIntegral_leftIntegral P.rightCointegral_mul P.comul_rightIntegral hg
  rw [reassoc_of% P.rightCointegral_leftIntegral, h1, P.rightCointegral_rightIntegral,
    id_tensorHom, id_tensorHom] at h2
  have h3 : (𝒮 ≫ f) ▷ L = (𝒮 ≫ P.leftIntegral ≫ P.rightCointegral ≫ f) ▷ L := by
    rw [← cancel_epi (β_ L H).hom, ← BraidedCategory.braiding_naturality_right,
      ← BraidedCategory.braiding_naturality_right, h2]
  exact (cancel_epi 𝒮).1 (eq_of_whiskerRight_eq i h3)

/-- **Uniqueness of right cointegrals.** A right cointegral `g`, from any object, is `μ_R(g)`
followed by the right cointegral of the system. -/
theorem rightCointegral_unique {g : X ⟶ H} (hg : g ▷ H ≫ μ = X ◁ ε ≫ (ρ_ X).hom ≫ g) :
    g = g ≫ P.rightIntegral ≫ P.rightCointegral := by
  have h := rightIntegral_unique (opSystem P) (f := g.op)
    (Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using hg))
  have h' := congrArg Quiver.Hom.unop h
  simpa [opSystem] using h'

/-- **Uniqueness of left cointegrals.** A left cointegral `g`, from any object, is `μ_R(g)`
followed by the left cointegral of the system. -/
theorem leftCointegral_unique {g : X ⟶ H} (hg : H ◁ g ≫ μ = ε ▷ X ≫ (λ_ X).hom ≫ g) :
    g = g ≫ P.rightIntegral ≫ P.leftCointegral := by
  have h := leftIntegral_unique (opSystem P) (f := g.op)
    (Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using hg))
  have h' := congrArg Quiver.Hom.unop h
  simpa [opSystem] using h'

/-- **A Hopf object has at most one system of integrals**, up to an isomorphism of the types: two
systems `P` and `Q` of types `L` and `L'` are carried to each other by exactly one isomorphism
`L ≅ L'`. For `L = L'` it is an automorphism of `L`, that is a unit of the scalars. -/
theorem existsUnique_iso {L' : C} (Q : TypedIntegrals H L') :
    ∃! u : L ≅ L', Q.rightIntegral = P.rightIntegral ≫ u.hom ∧
      Q.leftIntegral = P.leftIntegral ≫ u.hom ∧ Q.rightCointegral = u.inv ≫ P.rightCointegral ∧
      Q.leftCointegral = u.inv ≫ P.leftCointegral := by
  have h1 := rightIntegral_unique P Q.comul_rightIntegral
  have h1' := rightIntegral_unique Q P.comul_rightIntegral
  have h2 := rightCointegral_unique P Q.rightCointegral_mul
  have h2' := rightCointegral_unique Q P.rightCointegral_mul
  refine ⟨⟨P.rightCointegral ≫ Q.rightIntegral, Q.rightCointegral ≫ P.rightIntegral, ?_, ?_⟩,
    ⟨h1, ?_, ?_, ?_⟩, fun u hu => ?_⟩
  · rw [Category.assoc, ← h1', P.rightCointegral_rightIntegral]
  · rw [Category.assoc, ← h1, Q.rightCointegral_rightIntegral]
  · have h3 := leftIntegral_unique P Q.comul_leftIntegral
    rw [h2', Category.assoc, Category.assoc, Q.rightCointegral_leftIntegral, Category.comp_id] at h3
    exact h3
  · rw [Category.assoc]
    exact h2
  · have h3 := leftCointegral_unique P Q.leftCointegral_mul
    rw [h1', Category.assoc, reassoc_of% Q.leftCointegral_rightIntegral] at h3
    exact h3
  · refine Iso.ext ?_
    change u.hom = P.rightCointegral ≫ Q.rightIntegral
    rw [hu.1, reassoc_of% P.rightCointegral_rightIntegral]

end Unique

section Phase

/-- A family of vectors moved by an endomorphism `τ` of monoid objects with the right inverse `τ'`
is multiplied from the left as the family is, after `τ'`. -/
theorem mul_comp_isMonHom (x : X ⟶ H) (τ τ' : H ⟶ H) [IsMonHom τ] (h : τ' ≫ τ = 𝟙 H) :
    H ◁ (x ≫ τ) ≫ μ = τ' ▷ X ≫ H ◁ x ≫ μ ≫ τ := by
  have e : τ' ▷ H ≫ (τ ⊗ₘ τ) = H ◁ τ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, h, id_tensorHom]
  rw [IsMonHom.mul_hom τ, ← whisker_exchange_assoc, reassoc_of% e, whiskerLeft_comp_assoc]

/-- A character times its composite with the antipode is the counit. -/
theorem formMul_antipode (f : H ⟶ 𝟙_ C) [IsMonHom f] : formMul f (𝒮 ≫ f) = ε := by
  have h : μ ≫ f = (f ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom := IsMonHom.mul_hom f
  have h' : η ≫ f = 𝟙 (𝟙_ C) := IsMonHom.one_hom f
  rw [formMul, ← Category.id_comp f, ← Category.assoc 𝒮, Category.comp_id,
    ← tensorHom_comp_tensorHom, Category.assoc, id_tensorHom, ← h, HopfObj.antipode_right_assoc, h',
    Category.comp_id]

/-- The composite of a character with the antipode times the character is the counit. -/
theorem antipode_formMul (f : H ⟶ 𝟙_ C) [IsMonHom f] : formMul (𝒮 ≫ f) f = ε := by
  have h : μ ≫ f = (f ⊗ₘ f) ≫ (λ_ (𝟙_ C)).hom := IsMonHom.mul_hom f
  have h' : η ≫ f = 𝟙 (𝟙_ C) := IsMonHom.one_hom f
  rw [formMul, ← Category.id_comp f, ← Category.assoc 𝒮, Category.comp_id,
    ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_id, ← h, HopfObj.antipode_left_assoc, h',
    Category.comp_id]

variable {α : H ⟶ 𝟙_ C} (hα : P.IsDualPhase α)

include hα

/-- `x e_R = α(x) e_R` for the dual phase element `α`. -/
theorem mul_rightCointegral :
    H ◁ P.rightCointegral ≫ μ = α ▷ L ≫ (λ_ L).hom ≫ P.rightCointegral := by
  have hα' : H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral = α ▷ L ≫ (λ_ L).hom := hα
  have hg : (H ◁ P.rightCointegral ≫ μ) ▷ H ≫ μ =
      (H ⊗ L) ◁ ε ≫ (ρ_ (H ⊗ L)).hom ≫ H ◁ P.rightCointegral ≫ μ := by
    calc _ = (α_ H L H).hom ≫ H ◁ (P.rightCointegral ▷ H ≫ μ) ≫ μ := by
          rw [comp_whiskerRight_assoc, MonObj.mul_assoc]
          monoidal
      _ = _ := by
          rw [P.rightCointegral_mul]
          monoidal
  have h := rightCointegral_unique P hg
  rwa [Category.assoc, reassoc_of% hα'] at h

/-- The dual phase element respects products and units. -/
theorem isMonHom_dualPhase : IsMonHom α := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  have hα' : H ◁ P.rightCointegral ≫ μ ≫ P.rightIntegral = α ▷ L ≫ (λ_ L).hom := hα
  refine ⟨eq_of_whiskerRight_eq i ?_, eq_of_whiskerRight_eq i ?_⟩
  · rw [← cancel_mono (λ_ L).hom, comp_whiskerRight, Category.assoc, ← hα',
      ← whisker_exchange_assoc, MonObj.one_mul_assoc, leftUnitor_naturality_assoc,
      P.rightCointegral_rightIntegral]
    change _ = 𝟙 (𝟙_ C) ▷ L ≫ _
    simp
  · rw [← cancel_mono (λ_ L).hom, comp_whiskerRight, Category.assoc, ← hα',
      ← whisker_exchange_assoc, MonObj.mul_assoc_assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, mul_rightCointegral P hα]
    change _ = ((α ⊗ₘ α) ≫ (λ_ (𝟙_ C)).hom) ▷ L ≫ (λ_ L).hom
    rw [← Category.assoc (α ▷ L), whiskerLeft_comp_assoc, hα', tensorHom_def']
    monoidal

/-- The left cointegral is the twisted cointegral of index `1`. -/
theorem twistedCointegral_one : P.twistedCointegral α 1 = P.leftCointegral := by
  have := isMonHom_dualPhase P hα
  have := isMonHom_rightSlice α
  have h1 : TypedIntegrals.formZPow α 1 = α := by
    change Δ ≫ (α ⊗ₘ ε) ≫ (λ_ (𝟙_ C)).hom = α
    exact (rightSlice_comp_form (ε : H ⟶ 𝟙_ C) α).symm.trans (by simp)
  have h2 : P.twistedCointegral α 1 = P.rightCointegral ≫ rightSlice α := by
    rw [TypedIntegrals.twistedCointegral, h1]
    rfl
  have h3 : H ◁ (P.rightCointegral ≫ rightSlice α) ≫ μ =
      ε ▷ L ≫ (λ_ L).hom ≫ P.rightCointegral ≫ rightSlice α := by
    rw [mul_comp_isMonHom _ _ (rightSlice (𝒮 ≫ α)) (by
      rw [rightSlice_comp_rightSlice, formMul_antipode, rightSlice_counit]),
      reassoc_of% mul_rightCointegral P hα, ← comp_whiskerRight_assoc, rightSlice_comp_form,
      formMul_antipode]
  have h4 : rightSlice α ≫ P.rightIntegral = P.rightIntegral := by
    rw [rightSlice, Category.assoc, Category.assoc, ← rightUnitor_naturality,
      whisker_exchange_assoc, reassoc_of% P.comul_rightIntegral, ← whiskerLeft_comp_assoc,
      show η ≫ α = 𝟙 (𝟙_ C) from IsMonHom.one_hom α]
    simp
  rw [h2, leftCointegral_unique P h3, Category.assoc, reassoc_of% h4,
    reassoc_of% P.rightCointegral_rightIntegral]

/-- **The antipode and the tilt are automorphisms**: exactly one automorphism `S` is the antipode,
and exactly one automorphism `T` is `Ad*_α` followed by `S⁻²`. -/
theorem existsUnique_antipode_tilt : ∃! F : Aut H × Aut H, F.1.hom = 𝒮 ∧
    F.2.hom = coadjointEnd α (𝒮 ≫ α) ≫ (F.1 ^ (-2 : ℤ)).hom := by
  have := isIso_antipode P
  have := isMonHom_dualPhase P hα
  have h1 : IsIso (rightSlice (𝒮 ≫ α)) :=
    ⟨⟨rightSlice α, by rw [rightSlice_comp_rightSlice, formMul_antipode, rightSlice_counit],
      by rw [rightSlice_comp_rightSlice, antipode_formMul, rightSlice_counit]⟩⟩
  have h2 : IsIso (leftSlice α) :=
    ⟨⟨leftSlice (𝒮 ≫ α), by rw [leftSlice_comp_leftSlice, formMul_antipode, leftSlice_counit],
      by rw [leftSlice_comp_leftSlice, antipode_formMul, leftSlice_counit]⟩⟩
  have h3 : IsIso (show H ⟶ H from coadjointEnd α (𝒮 ≫ α)) := by
    rw [coadjointEnd_eq]
    infer_instance
  let S : Aut H := asIso 𝒮
  refine ⟨(S, asIso (show H ⟶ H from coadjointEnd α (𝒮 ≫ α)) ≪≫ S ^ (-2 : ℤ)), ⟨rfl, rfl⟩,
    fun F hF => ?_⟩
  have h4 : F.1 = S := Iso.ext hF.1
  refine Prod.ext h4 (Iso.ext ?_)
  rw [hF.2, h4]
  rfl

variable {S T : Aut H} (hS : S.hom = 𝒮)
  (hT : T.hom = coadjointEnd α (𝒮 ≫ α) ≫ (S ^ (-2 : ℤ)).hom)

include hS hT

/-- The antipode and the tilt commute. -/
theorem commute_antipode_tilt : Commute S T := by
  have := isMonHom_dualPhase P hα
  have := isMonHom_antipode_comp α
  have := isBimonHom_coadjointEnd α (𝒮 ≫ α) (antipode_formMul α) (formMul_antipode α)
  have h1 : T = S ^ (-2 : ℤ) * (S ^ (2 : ℤ) * T) := by
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  have h2 : (S ^ (2 : ℤ) * T).hom = coadjointEnd α (𝒮 ≫ α) := by
    change T.hom ≫ (S ^ (2 : ℤ)).hom = _
    rw [hT, Category.assoc]
    change _ ≫ (S ^ (2 : ℤ) * S ^ (-2 : ℤ)).hom = _
    rw [← zpow_add, add_neg_cancel, zpow_zero]
    exact Category.comp_id _
  rw [h1]
  refine ((Commute.refl S).zpow_right _).mul_right (Iso.ext ?_)
  change (S ^ (2 : ℤ) * T).hom ≫ S.hom = S.hom ≫ (S ^ (2 : ℤ) * T).hom
  rw [h2, hS]
  exact HopfObj.hom_antipode _

omit hα in
/-- The map of a crossing as a product of powers in the ring of the endomorphisms of `H`. -/
theorem zpow_tilt_comp_zpow_antipode [Preadditive C] (n t : ℤ) : (T ^ t).hom ≫ (S ^ n).hom =
    endZPow (𝒮 : End H) n * endZPow (endZPow (𝒮 : End H) (-2) * coadjointEnd α (𝒮 ≫ α)) t := by
  have h (F : Aut H) (n : ℤ) : endZPow (F.hom : End H) n = (F ^ n).hom := by
    have h := endZPow_unit ((Aut.unitsEndEquivAut H).symm F) n
    rwa [← map_zpow] at h
  have hT' : endZPow (𝒮 : End H) (-2) * coadjointEnd α (𝒮 ≫ α) = T.hom := by
    rw [hT, ← h, hS]
    rfl
  rw [hT', h, ← hS, h]
  rfl

end Phase

/-- The left integral is the twisted integral of index `1`. -/
theorem twistedIntegral_one {a : 𝟙_ C ⟶ H} (ha : P.IsPhase a) :
    P.twistedIntegral a 1 = P.leftIntegral := by
  have ha' : P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral = (λ_ L).inv ≫ a ▷ L := ha
  have h := twistedCointegral_one (opSystem P) (α := a.op)
    (Quiver.Hom.unop_inj (by simpa [opSystem, op_mul] using ha'))
  have h1 : TypedIntegrals.elementZPow a 1 = a := by
    change (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ η) ≫ μ = a
    rw [tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality, ← unitors_equal,
      Iso.inv_hom_id_assoc]
  have h2 : TypedIntegrals.formZPow a.op 1 = a.op := by
    change Δ ≫ (a.op ⊗ₘ ε) ≫ (λ_ (𝟙_ Cᵒᵖ)).hom = a.op
    exact (rightSlice_comp_form (ε : op H ⟶ 𝟙_ Cᵒᵖ) a.op).symm.trans (by simp)
  rw [TypedIntegrals.twistedIntegral, h1]
  rw [TypedIntegrals.twistedCointegral, h2] at h
  exact .trans (by simp [opSystem, op_comul]) (congrArg Quiver.Hom.unop h)

section Exists

variable [IsIso (𝒮 : H ⟶ H)] {e : L ⟶ H} {r : H ⟶ L}

/-- A right integral after the inverse of the antipode is a left integral. -/
theorem comul_inv_antipode_rightIntegral (hr : Δ ≫ r ▷ H = r ≫ (ρ_ L).inv ≫ L ◁ η) :
    Δ ≫ H ◁ (inv 𝒮 ≫ r) = (inv 𝒮 ≫ r) ≫ (λ_ L).inv ≫ η ▷ L := by
  rw [← cancel_epi (𝒮 : H ⟶ H), reassoc_of% HopfObj.antipode_comul, tensorHom_def,
    Category.assoc, ← whiskerLeft_comp, IsIso.hom_inv_id_assoc, ← whisker_exchange,
    ← BraidedCategory.braiding_naturality_left_assoc, reassoc_of% hr,
    BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight, HopfObj.one_antipode]
  simp

/-- A right integral and a right cointegral which pair to `1` have a left integral which pairs to
`1` with the same right cointegral. -/
theorem exists_leftIntegral (i : L ⊗ X ≅ 𝟙_ C) (he : e ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e)
    (hr : Δ ≫ r ▷ H = r ≫ (ρ_ L).inv ≫ L ◁ η) (h : e ≫ r = 𝟙 L) :
    ∃ l : H ⟶ L, Δ ≫ H ◁ l = l ≫ (λ_ L).inv ≫ η ▷ L ∧ e ≫ l = 𝟙 L := by
  have h1 := comul_inv_antipode_rightIntegral hr
  have h2 : (e ≫ inv 𝒮 ≫ r) ▷ L ≫ (β_ L L).hom = 𝟙 (L ⊗ L) := by
    have h3 := congrArg (fun t => L ◁ e ≫ t) (rightIntegral_leftIntegral he hr h1)
    simp only [IsIso.hom_inv_id_assoc] at h3
    rwa [h, id_tensorHom, ← whiskerLeft_comp, h, whiskerLeft_id, whisker_exchange_assoc,
      BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight, h, id_whiskerRight,
      Category.comp_id] at h3
  have : IsIso (e ≫ inv 𝒮 ≫ r) := by
    have : IsIso ((e ≫ inv 𝒮 ≫ r) ▷ L) := by
      rw [← Category.comp_id (_ ▷ L), ← Iso.hom_inv_id (β_ L L), reassoc_of% h2]
      infer_instance
    exact isIso_of_whiskerRight i _
  refine ⟨(inv 𝒮 ≫ r) ≫ inv (e ≫ inv 𝒮 ≫ r), ?_, ?_⟩
  · rw [whiskerLeft_comp, reassoc_of% h1, ← whisker_exchange, ← leftUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
  · rw [← Category.assoc, IsIso.hom_inv_id]

/-- **The normalisations of a system of integrals can always be reached, in one way.** A right
integral `r` and a right cointegral `e` of the same invertible type with `r(e) = 1` belong to
exactly one system of integrals, if the antipode is invertible. -/
theorem existsUnique_system (i : L ⊗ X ≅ 𝟙_ C) (he : e ▷ H ≫ μ = L ◁ ε ≫ (ρ_ L).hom ≫ e)
    (hr : Δ ≫ r ▷ H = r ≫ (ρ_ L).inv ≫ L ◁ η) (h : e ≫ r = 𝟙 L) :
    ∃! P : TypedIntegrals H L, P.rightIntegral = r ∧ P.rightCointegral = e := by
  have : IsIso (𝒮 : op H ⟶ op H) := inferInstanceAs (IsIso (𝒮 : H ⟶ H).op)
  obtain ⟨l, hl, hel⟩ := exists_leftIntegral i he hr h
  obtain ⟨g, hg, hgr⟩ := exists_leftIntegral (H := op H) (L := op L) (X := op X) (e := r.op)
    (r := e.op) i.symm.op
    (Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using hr))
    (Quiver.Hom.unop_inj (by simpa [op_mul, op_one, op_comul, op_counit] using he))
    (congrArg Quiver.Hom.op h)
  have hg' := congrArg Quiver.Hom.unop hg
  refine ⟨⟨r, l, e, g.unop, ⟨X, ⟨i⟩⟩, hr, hl, he, by simpa [op_comul, op_one] using hg', h,
    congrArg Quiver.Hom.unop hgr, hel⟩, ⟨rfl, rfl⟩, fun Q hQ => ?_⟩
  obtain ⟨rfl, rfl⟩ := hQ
  have h1 := leftIntegral_unique Q hl
  have h2 := leftCointegral_unique Q (g := g.unop) (by simpa [op_comul, op_one] using hg')
  rw [hel, Category.comp_id] at h1
  rw [reassoc_of% show g.unop ≫ Q.rightIntegral = 𝟙 L from congrArg Quiver.Hom.unop hgr] at h2
  obtain ⟨r, l', e, g', _, _, _, _, _, _, _, _⟩ := Q
  obtain rfl : l = l' := h1
  obtain rfl : g.unop = g' := h2
  rfl

end Exists

end Supplements.TypedSystem
