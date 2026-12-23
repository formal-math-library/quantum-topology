import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Absorption
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Word
import Canon.Lemmas.StatementNotions.Supercohomology.Closed

/-!
# The passage of objects through a fermion

Let the objects of a braided category absorb the lines of a fermion.  Then an object of charge `b`
is isomorphic to its product with the line of `b`, such that this isomorphism, applied twice, is the
product of the lines up to the sign of `b`.

## Main definition

* `FurtherProofs.EmergentFermions.LineAbsorption.passage`: this isomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.LineAbsorption

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} (A : LineAbsorption F) {X Y : M} {b c d : ZMod 2}

/-- The scalar of the passage. -/
noncomputable def passageScalar (b : ZMod 2) : ℂˣ := if b = 0 then 1 else eighthRoot

theorem eighthRoot_mul_self : (eighthRoot * eighthRoot : ℂ) = Complex.I :=
  congrArg Units.val ((sq eighthRoot).symm.trans eighthRoot_sq)

theorem passageScalar_mul_self (b : ZMod 2) :
    (passageScalar b : ℂ) * passageScalar b * (if b = 0 then 1 else Complex.I) = sign b := by
  obtain rfl | rfl := bit_cases b
  · simp [passageScalar]
  · simp [passageScalar, eighthRoot_mul_self]

/-- An object of charge `b` is isomorphic to its product with the line of `b`. -/
noncomputable def passage (h : F.HasCharge b X) : X ≅ X ⊗ F.line b :=
  have := A.isIso_absorb h (one_mul b)
  { hom := (passageScalar b : ℂ)⁻¹ • inv (A.absorb 1 b X)
    inv := (passageScalar b : ℂ) • A.absorb 1 b X }

theorem inv_passage (h : F.HasCharge b X) :
    (A.passage h).inv = (passageScalar b : ℂ) • A.absorb 1 b X := rfl

theorem absorb_eq (h : F.HasCharge b X) :
    A.absorb 1 b X = (passageScalar b : ℂ)⁻¹ • (A.passage h).inv := by
  rw [inv_passage, inv_smul_smul₀ (Units.ne_zero _)]

theorem passage_natural (hX : F.HasCharge b X) (hY : F.HasCharge b Y) (f : X ⟶ Y) :
    f ≫ (A.passage hY).hom = (A.passage hX).hom ≫ f ▷ F.line b := by
  have h : f ▷ F.line b ≫ (A.passage hY).inv = (A.passage hX).inv ≫ f := by
    rw [inv_passage, inv_passage, Linear.comp_smul, Linear.smul_comp, A.natural]
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← h]
  simp

/-- The passage of a line is its sign. -/
theorem passage_line (a : ZMod 2) : (A.passage (F.hasCharge_line a)).hom =
    sign a • (ρ_ _).inv ≫ F.line a ◁ F.unit.hom := by
  have h : (A.passage (F.hasCharge_line a)).inv = sign a • F.line a ◁ F.unit.inv ≫ (ρ_ _).hom := by
    rw [inv_passage, A.line, F.mul_zero_right, one_mul]
    exact one_smul ℂ _
  rw [← cancel_mono (A.passage (F.hasCharge_line a)).inv, Iso.hom_inv_id, h]
  simp [smul_smul, sign_mul_self]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

theorem inv_passage_whiskerRight_comp (h : F.HasCharge b X) :
    (A.passage h).inv ▷ F.line b ≫ (A.passage h).inv =
      sign b • (α_ _ _ _).hom ≫ X ◁ (F.mul (CharTwo.add_self_eq_zero b)).hom ≫
        X ◁ F.unit.inv ≫ (ρ_ X).hom := by
  have h₁ := A.mul h (one_mul b) (one_mul b) (CharTwo.add_self_eq_zero b)
  rw [CharTwo.add_self_eq_zero, A.zero, mul_one, mul_one] at h₁
  rw [inv_passage, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, h₁,
    smul_smul, smul_smul, passageScalar_mul_self]

/-- The passage applied twice is the product of the lines, up to a sign. -/
theorem passage_passage (h : F.HasCharge b X) :
    (A.passage h).hom ≫ (A.passage h).hom ▷ F.line b ≫ (α_ _ _ _).hom ≫
      X ◁ (F.mul (CharTwo.add_self_eq_zero b)).hom =
        sign b • (ρ_ X).inv ≫ X ◁ F.unit.hom := by
  have h' := A.inv_passage_whiskerRight_comp h
  rw [← cancel_mono (X ◁ F.unit.inv ≫ (ρ_ X).hom)]
  simp only [Category.assoc]
  have h'' : (α_ _ _ _).hom ≫ X ◁ (F.mul (CharTwo.add_self_eq_zero b)).hom ≫
      X ◁ F.unit.inv ≫ (ρ_ X).hom =
        sign b • (A.passage h).inv ▷ F.line b ≫ (A.passage h).inv := by
    rw [h', smul_smul, sign_mul_self, one_smul]
  rw [h'']
  simp

theorem passageScalar_add (hd : c + b = d) : (if b * c = 0 then 1 else -Complex.I) *
    passageScalar d * ((passageScalar c : ℂ)⁻¹ * (passageScalar b : ℂ)⁻¹ * sign (c * b)) = 1 := by
  subst hd
  obtain rfl | rfl := bit_cases b <;> obtain rfl | rfl := bit_cases c
  · simp [passageScalar]
  · simp [passageScalar]
  · simp [passageScalar]
  · simp [passageScalar, CharTwo.add_self_eq_zero, ← mul_inv, eighthRoot_mul_self]

/-- The passage of a tensor product. -/
theorem passage_tensor (hX : F.HasCharge b X) (hY : F.HasCharge c Y) (h : F.HasCharge d (X ⊗ Y))
    (hd : c + b = d) : (A.passage h).hom = (if b * c = 0 then 1 else -Complex.I) •
      (A.passage hX).hom ▷ Y ≫ (α_ _ _ _).hom ≫ X ◁ ((β_ (F.line b) Y).hom ≫
        (A.passage hY).hom ▷ F.line b ≫ (α_ _ _ _).hom ≫ Y ◁ (F.mul hd).hom) ≫ (α_ _ _ _).inv := by
  have h₁ := A.tensor hX hY (one_mul b) (one_mul c) hd
  have h₂ := passageScalar_add hd
  generalize (if b * c = 0 then 1 else -Complex.I) = z at h₂ ⊢
  have h₃ : X ◁ (A.passage hY).hom ▷ F.line b ≫ X ◁ (A.passage hY).inv ▷ F.line b = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp]
    simp
  unfold AbsorbsTensor at h₁
  rw [A.absorb_eq hX, A.absorb_eq hY, hY.braiding_hom b] at h₁
  rw [← cancel_mono (A.passage h).inv, Iso.hom_inv_id, inv_passage]
  symm
  calc
    _ = (z * passageScalar d) • (A.passage hX).hom ▷ Y ≫
        (α_ _ _ _).hom ≫ X ◁ ((β_ (F.line b) Y).hom ≫ (A.passage hY).hom ▷ F.line b ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (X ⊗ Y) ◁ (F.mul hd).hom ≫ A.absorb 1 d (X ⊗ Y) := by
      simp [smul_smul, mul_comm]
    _ = (z * passageScalar d * ((passageScalar c : ℂ)⁻¹ * (passageScalar b : ℂ)⁻¹ *
        sign (c * b))) • 𝟙 _ := by
      rw [h₁]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, smul_smul, Linear.smul_comp,
        MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc, reassoc_of% h₃, Iso.hom_inv_id_assoc,
        hom_inv_whiskerRight]
      congr 1
      ring
    _ = _ := by rw [h₂, one_smul]

end FurtherProofs.EmergentFermions.LineAbsorption
