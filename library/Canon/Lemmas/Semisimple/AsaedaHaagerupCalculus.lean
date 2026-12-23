import Canon.Lemmas.Semisimple.AsaedaHaagerupCount
import Canon.Lemmas.Semisimple.SumEq

/-!
# Counting for the Asaeda–Haagerup pair: the calculus

Shared lemmas for the counting rows of the key lemma for index `(5 + √17) / 2`. In a Frobenius
class `K` with generator `G`, an object `S` of `K` with `S ⊗ S ≅ 𝟙` and the Temperley–Lieb
structure `G ≅ 𝟙 ⊞ Y`, `Y ⊗ Y ≅ 𝟙 ⊞ Y ⊞ Z`, `Z ⊗ Y ≅ Y ⊞ Z ⊞ V`, `Y ⊗ Z ≅ Y ⊞ Z ⊞ V'`:

* the decompositions of products with `G` and with `Y ⊗ Y` as formal sums
  (`TemperleyLieb.sumEq_tensor_gen`, `TemperleyLieb.sumEq_gen_tensor`,
  `TemperleyLieb.sumEq_tensor_sq`, `TemperleyLieb.sumEq_sq_tensor`);
* tensoring with `Y` on either side respects the equality of formal sums
  (`TemperleyLieb.isLeftCongr_Y`, `TemperleyLieb.isRightCongr_Y`), and `Y` satisfies Frobenius
  reciprocity (`TemperleyLieb.finrank_tensorRight_Y`, `TemperleyLieb.finrank_tensorLeft_Y`);
* cancellation of `S` in the dimensions of spaces of morphisms (`finrank_invol_hom_tensor`, …).
-/

open CategoryTheory Limits Module MonoidalCategory

universe v u

namespace CategoryTheory.AsaedaHaagerupCount

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasBinaryBiproducts C]

/-! ### Cancellation of an invertible object of order two -/

section Invol

variable {S : C} (e : S ⊗ S ≅ 𝟙_ C)

include e

omit [HasBinaryBiproducts C] in
/-- `dim Hom (S, S ⊗ B) = dim Hom (𝟙, B)`. -/
theorem finrank_invol_hom_tensor (B : C) :
    finrank k (S ⟶ S ⊗ B) = finrank k (𝟙_ C ⟶ B) := by
  rw [← ObjectProperty.finrank_invol_tensor_hom (k := k) e S B]
  exact ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e (Iso.refl B)

omit [HasBinaryBiproducts C] in
/-- `dim Hom (S ⊗ A, S) = dim Hom (A, 𝟙)`. -/
theorem finrank_tensor_hom_invol (A : C) :
    finrank k (S ⊗ A ⟶ S) = finrank k (A ⟶ 𝟙_ C) := by
  rw [ObjectProperty.finrank_invol_tensor_hom (k := k) e A S]
  exact ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (Iso.refl A) e

omit [HasBinaryBiproducts C] in
/-- `dim Hom (S, B ⊗ S) = dim Hom (𝟙, B)`. -/
theorem finrank_invol_hom_tensor' (B : C) :
    finrank k (S ⟶ B ⊗ S) = finrank k (𝟙_ C ⟶ B) := by
  rw [← ObjectProperty.finrank_tensor_invol_hom (k := k) e S B]
  exact ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) e (Iso.refl B)

omit [HasBinaryBiproducts C] in
/-- `dim Hom (S, S) = dim Hom (𝟙, 𝟙)`. -/
theorem finrank_invol_hom_invol : finrank k (S ⟶ S) = finrank k (𝟙_ C ⟶ 𝟙_ C) := by
  rw [← finrank_tensorLeft_hom (k := k) e e (𝟙_ C) (𝟙_ C)]
  exact ObjectProperty.IsSchurClass.finrank_hom_congr (k := k) (ρ_ S).symm (ρ_ S).symm

/-- `S ⊗ (S ⊗ A) ≅ A`. -/
def involTensorIso (A : C) : S ⊗ (S ⊗ A) ≅ A :=
  (α_ S S A).symm ≪≫ whiskerRightIso e A ≪≫ λ_ A

/-- `(A ⊗ S) ⊗ S ≅ A`. -/
def tensorInvolIso (A : C) : (A ⊗ S) ⊗ S ≅ A :=
  α_ A S S ≪≫ whiskerLeftIso A e ≪≫ ρ_ A

end Invol

/-! ### The Temperley–Lieb structure -/

namespace TemperleyLieb

variable {K : ObjectProperty C} {G Y Z V V' : C} (hK : K.IsFrobeniusClass k G)
  (h : TemperleyLieb k K G Y Z V V')

include hK h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `G` is the formal sum of `𝟙` and `Y`. -/
theorem sumEq_gen : K.SumEq k [G] [𝟙_ C, Y] := by
  obtain ⟨e⟩ := h.gen
  exact (ObjectProperty.SumEq.of_iso hK.toIsSchurClass hK.prop_gen e).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass hK.prop_unit h.prop_Y)

omit [MonoidalLinear k C] in
/-- `A ⊗ G` is the formal sum of `A` and `A ⊗ Y`. -/
theorem sumEq_tensor_gen {A : C} (hA : K A) : K.SumEq k [A ⊗ G] [A, A ⊗ Y] := by
  obtain ⟨e⟩ := h.gen
  exact (ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hA hK.prop_gen)
    (whiskerLeftIso A e ≪≫ HaagerupCount.whiskerLeftBiprodIso A (𝟙_ C) Y ≪≫
      biprod.mapIso (ρ_ A) (Iso.refl (A ⊗ Y)))).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass hA (hK.prop_tensor hA h.prop_Y))

omit [MonoidalLinear k C] in
/-- `G ⊗ A` is the formal sum of `A` and `Y ⊗ A`. -/
theorem sumEq_gen_tensor {A : C} (hA : K A) : K.SumEq k [G ⊗ A] [A, Y ⊗ A] := by
  obtain ⟨e⟩ := h.gen
  exact (ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor hK.prop_gen hA)
    (whiskerRightIso e A ≪≫ HaagerupCount.biprodWhiskerRightIso (𝟙_ C) Y A ≪≫
      biprod.mapIso (λ_ A) (Iso.refl (Y ⊗ A)))).trans
    (ObjectProperty.SumEq.biprod hK.toIsSchurClass hA (hK.prop_tensor h.prop_Y hA))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `Y ⊗ Y` is the formal sum of `𝟙`, `Y` and `Z`. -/
theorem sumEq_sq : K.SumEq k [Y ⊗ Y] [𝟙_ C, Y, Z] := by
  obtain ⟨e⟩ := h.sq
  have h1 := ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor h.prop_Y h.prop_Y) e
  have h2 := ObjectProperty.SumEq.biprod hK.toIsSchurClass
    (hK.prop_biprod hK.prop_unit h.prop_Y) h.prop_Z
  have h3 := ObjectProperty.SumEq.biprod hK.toIsSchurClass hK.prop_unit h.prop_Y
  exact (h1.trans h2).trans (h3.append (ObjectProperty.SumEq.singleton h.prop_Z))

omit [MonoidalLinear k C] in
/-- `A ⊗ (Y ⊗ Y)` is the formal sum of `A`, `A ⊗ Y` and `A ⊗ Z`. -/
theorem sumEq_tensor_sq {A : C} (hA : K A) : K.SumEq k [A ⊗ (Y ⊗ Y)] [A, A ⊗ Y, A ⊗ Z] := by
  obtain ⟨e⟩ := h.sq
  have hAY := hK.prop_tensor hA h.prop_Y
  have hAZ := hK.prop_tensor hA h.prop_Z
  have h1 := ObjectProperty.SumEq.of_iso hK.toIsSchurClass
    (hK.prop_tensor hA (hK.prop_tensor h.prop_Y h.prop_Y))
    (whiskerLeftIso A e ≪≫ HaagerupCount.whiskerLeftBiprodIso A (𝟙_ C ⊞ Y) Z ≪≫
      biprod.mapIso (HaagerupCount.whiskerLeftBiprodIso A (𝟙_ C) Y ≪≫
        biprod.mapIso (ρ_ A) (Iso.refl (A ⊗ Y))) (Iso.refl (A ⊗ Z)))
  have h2 := ObjectProperty.SumEq.biprod hK.toIsSchurClass (hK.prop_biprod hA hAY) hAZ
  have h3 := ObjectProperty.SumEq.biprod hK.toIsSchurClass hA hAY
  exact (h1.trans h2).trans (h3.append (ObjectProperty.SumEq.singleton hAZ))

omit [MonoidalLinear k C] in
/-- `(Y ⊗ Y) ⊗ A` is the formal sum of `A`, `Y ⊗ A` and `Z ⊗ A`. -/
theorem sumEq_sq_tensor {A : C} (hA : K A) : K.SumEq k [(Y ⊗ Y) ⊗ A] [A, Y ⊗ A, Z ⊗ A] := by
  obtain ⟨e⟩ := h.sq
  have hYA := hK.prop_tensor h.prop_Y hA
  have hZA := hK.prop_tensor h.prop_Z hA
  have h1 := ObjectProperty.SumEq.of_iso hK.toIsSchurClass
    (hK.prop_tensor (hK.prop_tensor h.prop_Y h.prop_Y) hA)
    (whiskerRightIso e A ≪≫ HaagerupCount.biprodWhiskerRightIso (𝟙_ C ⊞ Y) Z A ≪≫
      biprod.mapIso (HaagerupCount.biprodWhiskerRightIso (𝟙_ C) Y A ≪≫
        biprod.mapIso (λ_ A) (Iso.refl (Y ⊗ A))) (Iso.refl (Z ⊗ A)))
  have h2 := ObjectProperty.SumEq.biprod hK.toIsSchurClass (hK.prop_biprod hA hYA) hZA
  have h3 := ObjectProperty.SumEq.biprod hK.toIsSchurClass hA hYA
  exact (h1.trans h2).trans (h3.append (ObjectProperty.SumEq.singleton hZA))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `Z ⊗ Y` is the formal sum of `Y`, `Z` and `V`. -/
theorem sumEq_right : K.SumEq k [Z ⊗ Y] [Y, Z, V] := by
  obtain ⟨e⟩ := h.right
  have h1 := ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor h.prop_Z h.prop_Y) e
  have h2 := ObjectProperty.SumEq.biprod hK.toIsSchurClass
    (hK.prop_biprod h.prop_Y h.prop_Z) h.prop_V
  have h3 := ObjectProperty.SumEq.biprod hK.toIsSchurClass h.prop_Y h.prop_Z
  exact (h1.trans h2).trans (h3.append (ObjectProperty.SumEq.singleton h.prop_V))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `Y ⊗ Z` is the formal sum of `Y`, `Z` and `V'`. -/
theorem sumEq_left : K.SumEq k [Y ⊗ Z] [Y, Z, V'] := by
  obtain ⟨e⟩ := h.left
  have h1 := ObjectProperty.SumEq.of_iso hK.toIsSchurClass (hK.prop_tensor h.prop_Y h.prop_Z) e
  have h2 := ObjectProperty.SumEq.biprod hK.toIsSchurClass
    (hK.prop_biprod h.prop_Y h.prop_Z) h.prop_V'
  have h3 := ObjectProperty.SumEq.biprod hK.toIsSchurClass h.prop_Y h.prop_Z
  exact (h1.trans h2).trans (h3.append (ObjectProperty.SumEq.singleton h.prop_V'))

omit [MonoidalLinear k C] in
/-- Tensoring with `Y` on the left respects the equality of formal sums. -/
theorem isLeftCongr_Y : K.IsLeftCongr k Y := by
  obtain ⟨e⟩ := h.gen
  exact ((ObjectProperty.isLeftCongr_gen hK).of_iso hK e).of_biprod hK
    (ObjectProperty.isLeftCongr_unit hK) h.prop_Y

omit [MonoidalLinear k C] in
/-- Tensoring with `Y` on the right respects the equality of formal sums. -/
theorem isRightCongr_Y : K.IsRightCongr k Y := by
  obtain ⟨e⟩ := h.gen
  exact ((ObjectProperty.isRightCongr_gen hK).of_iso hK e).of_biprod hK
    (ObjectProperty.isRightCongr_unit hK) h.prop_Y

omit [MonoidalLinear k C] in
/-- Frobenius reciprocity for `Y` on the right: `dim Hom (A ⊗ Y, B) = dim Hom (A, B ⊗ Y)`. -/
theorem finrank_tensorRight_Y {A B : C} (hA : K A) (hB : K B) :
    finrank k (A ⊗ Y ⟶ B) = finrank k (A ⟶ B ⊗ Y) := by
  have h1 := (h.sumEq_tensor_gen hK hA).finrank_eq hB
  have h2 := (h.sumEq_tensor_gen hK hB).finrank_eq hA
  have h3 := hK.finrank_tensorRight hA hB
  have h4 := hK.finrank_comm hA (hK.prop_tensor hB hK.prop_gen)
  have h5 := hK.finrank_comm hA hB
  have h6 := hK.finrank_comm hA (hK.prop_tensor hB h.prop_Y)
  simp only [homSum_cons, homSum_nil, add_zero] at h1 h2
  omega

omit [MonoidalLinear k C] in
/-- Frobenius reciprocity for `Y` on the left: `dim Hom (Y ⊗ A, B) = dim Hom (A, Y ⊗ B)`. -/
theorem finrank_tensorLeft_Y {A B : C} (hA : K A) (hB : K B) :
    finrank k (Y ⊗ A ⟶ B) = finrank k (A ⟶ Y ⊗ B) := by
  have h1 := (h.sumEq_gen_tensor hK hA).finrank_eq hB
  have h2 := (h.sumEq_gen_tensor hK hB).finrank_eq hA
  have h3 := hK.finrank_tensorLeft hA hB
  have h4 := hK.finrank_comm hA (hK.prop_tensor hK.prop_gen hB)
  have h5 := hK.finrank_comm hA hB
  have h6 := hK.finrank_comm hA (hK.prop_tensor h.prop_Y hB)
  simp only [homSum_cons, homSum_nil, add_zero] at h1 h2
  omega

end TemperleyLieb

end CategoryTheory.AsaedaHaagerupCount
