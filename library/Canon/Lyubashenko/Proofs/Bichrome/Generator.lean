/-
A projective generator with epimorphic coend legs.
-/
import Canon.Lemmas.TensorCat.Finite.Morita
import Canon.Lemmas.TensorCat.ProjectiveLeftDual
import Canon.Lemmas.TensorCat.RadfordFourth.Presentation
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.TensorCat.FiniteTensorCategory
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# A projective generator for the colours of red curves

A finite tensor category has a projective object `G` such that the identity of every projective
object factors through finitely many copies of `G` and the legs of the coend at `G`, on either
side, are epimorphisms.  So blue curves of colour `G` can take the place of red ones next to
projective strands.

## Main results

* `Lyubashenko.Bichrome.exists_generator`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

universe v

namespace Lyubashenko.Bichrome

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]

section Abelian

variable [Abelian C] [Linear k C] [HasFiniteBiproducts C]

/-- Finitely many copies of a projective object that detects zero objects cover every object. -/
private theorem exists_cover (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {W : C} [Projective W]
    (hW : ∀ X : C, (∀ g : W ⟶ X, g = 0) → IsZero X) (X : C) :
    ∃ (n : ℕ) (g : Fin n → (W ⟶ X)), Epi (biproduct.desc g) := by
  have := hfin W X
  let b := Module.finBasis k (W ⟶ X)
  refine ⟨_, b, Preadditive.epi_of_isZero_cokernel _ (hW _ fun h => ?_)⟩
  have hp : ∀ f : W ⟶ X, f ≫ cokernel.π (biproduct.desc b) = 0 := fun f => by
    rw [← b.sum_repr f, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Linear.smul_comp, ← biproduct.ι_desc (⇑b) j, Category.assoc, cokernel.condition,
      comp_zero, smul_zero]
  rw [← Projective.factorThru_comp h (cokernel.π (biproduct.desc b))]
  exact hp _

/-- The leg of the coend at a projective object that detects zero objects is an epimorphism. -/
private theorem epi_leg [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y)) {W : C} [Projective W]
    (hW : ∀ X : C, (∀ g : W ⟶ X, g = 0) → IsZero X) : Epi (i W) :=
  Preadditive.epi_of_cancel_zero _ fun {Z} g hg => by
    have hz : ∀ X : C, i X ≫ g = 0 := fun X => by
      obtain ⟨n, f, hf⟩ := exists_cover hfin hW X
      have := (tensorRightAdjunction (ᘁX : C) ((ᘁX : C)ᘁ)).isLeftAdjoint
      have : Epi (biproduct.desc f ▷ (ᘁX : C)) := (tensorRight (ᘁX : C)).map_epi _
      rw [← cancel_epi (biproduct.desc f ▷ (ᘁX : C)), comp_zero, biproduct.desc_eq, sum_whiskerRight,
        Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hd := hF.1 (f j)
      simp only [Functor.id_map] at hd
      rw [comp_whiskerRight, Category.assoc, reassoc_of% hd, hg, comp_zero, comp_zero]
    obtain ⟨_, -, huniq⟩ := hF.2 (fun L => (0 : L ⊗ (ᘁL : C) ⟶ Z)) (fun A B f => by simp)
    exact (huniq g hz).trans (huniq 0 fun X => comp_zero).symm

end Abelian

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C]

/-- **A projective generator with epimorphic legs.** -/
theorem exists_generator (hC : TensorCat.IsFiniteTensorCategory k C) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i) :
    ∃ G : C, Projective G ∧ Epi (i G) ∧ Epi (TensorCat.toRightCoendLeg i G) ∧
      ∀ P : C, Projective P → ∃ (n : ℕ) (a : Fin n → (P ⟶ G)) (b : Fin n → (G ⟶ P)),
        ∑ j, a j ≫ b j = 𝟙 P := by
  obtain ⟨A, hA⟩ := hC.2.abelian
  subst hA
  have := hC.2
  have := hC.1.monoidalPreadditiveB
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have := TensorCat.IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨P₀, hP₀, hdet⟩ := TensorCat.exists_projective_detecting_isZero
    (TensorCat.IsLocallyFinite.hasFiniteLength (k := k) (C := C))
    (TensorCat.IsFiniteAbelian.finite_simples (k := k) (C := C))
  have : Projective (ᘁP₀ : C) := TensorCat.projective_of_exactPairing_left P₀ (ᘁP₀)
    ⟨P₀ᘁ, ⟨inferInstance⟩⟩ fun Z => ⟨(ᘁZ : C), ⟨inferInstance⟩⟩
  let G : C := P₀ ⊞ (ᘁP₀ : C)
  have hdetG : ∀ {W : C} (r : W ⟶ P₀) (s : P₀ ⟶ W), s ≫ r = 𝟙 P₀ →
      ∀ X : C, (∀ g : W ⟶ X, g = 0) → IsZero X := fun r s hsr X h => hdet X fun g => by
    rw [← Category.id_comp g, ← hsr, Category.assoc, h (r ≫ g), comp_zero]
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := TensorCat.IsLocallyFinite.finite_hom (k := k)
  have hG := hdetG (W := G) biprod.fst biprod.inl biprod.inl_fst
  refine ⟨G, inferInstance, epi_leg hF hfin hG, ?_, fun P hP => ?_⟩
  · have : Projective (Gᘁ : C) := TensorCat.projective_of_exactPairing G (Gᘁ)
      ⟨(ᘁG : C), ⟨inferInstance⟩⟩ fun Z => ⟨(Zᘁ : C), ⟨inferInstance⟩⟩
    let : HasRightDual (ᘁP₀ : C) := RightRigidCategory.rightDual _
    let e := TensorCat.rightDualOfLeftDualIso P₀
    have h₁ : (biprod.snd : G ⟶ (ᘁP₀ : C))ᘁ ≫ (biprod.inr : (ᘁP₀ : C) ⟶ G)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, biprod.inr_snd, rightAdjointMate_id]
    have : Epi (i (Gᘁ : C)) := epi_leg hF hfin (hdetG ((biprod.inr : (ᘁP₀ : C) ⟶ G)ᘁ ≫ e.hom)
      (e.inv ≫ (biprod.snd : G ⟶ (ᘁP₀ : C))ᘁ) (by
        rw [Category.assoc, reassoc_of% h₁, e.inv_hom_id]))
    dsimp only [TensorCat.toRightCoendLeg]
    infer_instance
  · obtain ⟨n, f, hf⟩ := exists_cover hfin hG P
    refine ⟨n, fun j => Projective.factorThru (𝟙 P) (biproduct.desc f) ≫ biproduct.π _ j, f, ?_⟩
    simp only [Category.assoc, ← Preadditive.comp_sum]
    rw [← biproduct.desc_eq, Projective.factorThru_comp]

end Lyubashenko.Bichrome

end
