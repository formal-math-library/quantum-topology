/-
Tensoring invertible 2-morphisms with an object equivalent to the unit.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit.UnitFactor

/-!
# Bijections between invertible 2-morphisms

Whiskering with an equivalence, pasting with a square whose end is an equivalence and tensoring with
an object equivalent to the unit are bijective on invertible 2-morphisms.

* `Supplements.bijective_whiskerLeftIso`, `Supplements.bijective_whiskerRightIso`
* `Supplements.bijective_pasteNat_left`, `Supplements.bijective_pasteNat_right`
* `Supplements.bijective_tensorHomIso_left`, `Supplements.bijective_tensorHomIso_right`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

/-- Composing invertible morphisms with fixed ones is bijective. -/
theorem bijective_trans {D : Type*} [Category D] {a b c d : D} (e : a ≅ b) (f : c ≅ d) :
    Function.Bijective fun i : b ≅ c => e ≪≫ i ≪≫ f := by
  refine ⟨fun i j h => Iso.ext ?_, fun k => ⟨e.symm ≪≫ k ≪≫ f.symm, by ext; simp⟩⟩
  simpa only [Iso.trans_hom, cancel_epi, cancel_mono] using congrArg Iso.hom h

variable {M : Type u} [Bicategory.{w, v} M]

section Paste

variable {a b c a' b' c' : M}

/-- Whiskering with an equivalence on the left is bijective on invertible 2-morphisms. -/
theorem bijective_whiskerLeftIso {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) (g h : b ⟶ c) :
    Function.Bijective fun i : g ≅ h => whiskerLeftIso f i := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact (whiskerLeftIsoEquiv η ε g h).bijective

/-- Whiskering with an equivalence on the right is bijective on invertible 2-morphisms. -/
theorem bijective_whiskerRightIso {f : a ⟶ b} (hf : Bicategory.IsEquivalence f) (g h : c ⟶ a) :
    Function.Bijective fun i : g ≅ h => whiskerRightIso i f := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hf
  exact (whiskerRightIsoEquiv η ε g h).bijective

variable {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c}
  {x₂' : b' ⟶ c'}

/-- Pasting behind a square that starts with an equivalence is bijective. -/
theorem bijective_pasteNat_left (hx : Bicategory.IsEquivalence x₁) (n : u ≫ x₁' ≅ x₁ ≫ v) :
    Function.Bijective fun m : v ≫ x₂' ≅ x₂ ≫ w => pasteNat n m := by
  have h := (bijective_trans ((α_ u x₁' x₂').symm ≪≫ whiskerRightIso n x₂' ≪≫ α_ x₁ v x₂')
    (α_ x₁ x₂ w).symm).comp (bijective_whiskerLeftIso hx (v ≫ x₂') (x₂ ≫ w))
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp h
  simp [pasteNat]

/-- Pasting in front of a square that ends with an equivalence is bijective. -/
theorem bijective_pasteNat_right (hx : Bicategory.IsEquivalence x₂') (m : v ≫ x₂' ≅ x₂ ≫ w) :
    Function.Bijective fun n : u ≫ x₁' ≅ x₁ ≫ v => pasteNat n m :=
  (bijective_trans (α_ u x₁' x₂').symm (α_ x₁ v x₂' ≪≫ whiskerLeftIso x₁ m ≪≫
    (α_ x₁ x₂ w).symm)).comp (bijective_whiskerRightIso hx (u ≫ x₁') (x₁ ≫ v))

end Paste

section Tensor

variable {S : TensorAssociator M} (U : TensorUnit S) {P : M} {z : U.unit ⟶ P}
  (hz : Bicategory.IsEquivalence z) {q q' : P ⟶ P} (j : q ≅ 𝟙 P) (k : q ≅ q') {a b : M}

include hz j

/-- Tensoring with an object equivalent to the unit on the right is bijective on invertible
2-morphisms. -/
theorem bijective_tensorHomIso_right (f g : a ⟶ b) :
    Function.Bijective fun i : f ≅ g => S.tensorHomIso i k := by
  have := U.isEquivalence_tensorRight hz a b
  have h := (bijective_trans (S.tensorHomIso (Iso.refl f) j)
    (S.tensorHomIso (Iso.refl g) (j.symm ≪≫ k))).comp (Functor.FullyFaithful.isoEquiv
      (.ofFullyFaithful ((tensorRightBy S P).mapFunctor a b)) (X := f) (Y := g)).bijective
  refine (congrArg Function.Bijective (funext fun i => Iso.ext ?_)).mp h
  refine (whisker_eq _ (S.tensor.map₂_comp _ _).symm).trans
    ((S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_)))
  · exact (Category.id_comp _).trans (Category.comp_id _)
  · exact (whisker_eq _ (Category.id_comp _)).trans (j.hom_inv_id_assoc k.hom)

/-- Tensoring with an object equivalent to the unit on the left is bijective on invertible
2-morphisms. -/
theorem bijective_tensorHomIso_left (f g : a ⟶ b) :
    Function.Bijective fun i : f ≅ g => S.tensorHomIso k i := by
  have := U.isEquivalence_tensorLeft hz a b
  have h := (bijective_trans (S.tensorHomIso j (Iso.refl f))
    (S.tensorHomIso (j.symm ≪≫ k) (Iso.refl g))).comp (Functor.FullyFaithful.isoEquiv
      (.ofFullyFaithful ((tensorLeftBy S P).mapFunctor a b)) (X := f) (Y := g)).bijective
  refine (congrArg Function.Bijective (funext fun i => Iso.ext ?_)).mp h
  refine (whisker_eq _ (S.tensor.map₂_comp _ _).symm).trans
    ((S.tensor.map₂_comp _ _).symm.trans (congrArg S.tensor.map₂ (Prod.ext ?_ ?_)))
  · exact (whisker_eq _ (Category.id_comp _)).trans (j.hom_inv_id_assoc k.hom)
  · exact (Category.id_comp _).trans (Category.comp_id _)

end Tensor

end Supplements
