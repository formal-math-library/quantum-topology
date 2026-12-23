/-
Pairings written as sums over a family of pairs of objects.
-/
import Canon.Lemmas.TensorCat.BakalovKirillov.Basic
import Canon.TensorCat.DeligneProduct
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Pairings through a family of pairs

Let `(V x, W x)` be a family of pairs of objects, each with a space `R x` of pairings of `W x` with
`V x`. A pairing of `Y` with `X` is obtained from an element of `R x` by morphisms `X ⟶ V x` and
`Y ⟶ W x`. Gluing spheres shows these sums to be all pairings, each in one way.

## Main definitions

* `TensorCat.pairSum`: the pairing given by such a sum.

## Main results

* `TensorCat.bijective_pairSum`: it is bijective if contracting words by such sums is.
* `TensorCat.bijective_of_bijective_pairSum`: then the pairings of two simple objects are those of
  the family.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct DirectSum

universe w v u

noncomputable section

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Vectors

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Contracting a vector `𝟙 ⟶ U ⊗ Y` with a vector `𝟙 ⟶ X ⊗ T` by a pairing of `Y` with `X`. -/
theorem contract_vectors {U X Y T : C} (c : 𝟙_ C ⟶ U ⊗ Y) (v : 𝟙_ C ⟶ X ⊗ T) (p : Y ⊗ X ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ ((c ≫ U ◁ (ρ_ Y).inv) ⊗ₘ v) ≫ (α_ U (Y ⊗ 𝟙_ C) (X ⊗ T)).hom ≫
        U ◁ ((ρ_ Y).hom ▷ (X ⊗ T) ≫ (α_ Y X T).inv ≫ p ▷ T ≫ (λ_ T).hom) =
      c ≫ U ◁ ((ρ_ Y).inv ≫ Y ◁ v ≫ (α_ Y X T).inv ≫ p ▷ T ≫ (λ_ T).hom) := by
  rw [MonoidalCategory.tensorHom_def]
  monoidal

variable [RightRigidCategory C]

/-- The vector `𝟙 ⟶ Z ⊗ T` of a morphism `X ⟶ Z`, for an object `T` isomorphic to `Xᘁ`. -/
def nameRight {X T : C} (w : (Xᘁ : C) ≅ T) (Z : C) : (X ⟶ Z) →ₗ[k] (𝟙_ C ⟶ Z ⊗ T) where
  toFun h := η_ X Xᘁ ≫ h ▷ (Xᘁ : C) ≫ Z ◁ w.hom
  map_add' f g := by simp
  map_smul' c f := by simp

theorem bijective_nameRight {X T : C} (w : (Xᘁ : C) ≅ T) (Z : C) :
    Function.Bijective (nameRight k w Z) := by
  have h : ⇑(nameRight k w Z) = (whiskerLeftIso Z w).homToEquiv ∘
      tensorRightHomEquiv (𝟙_ C) X (Xᘁ : C) Z ∘ (λ_ X).symm.homFromEquiv := by
    ext f
    simp [nameRight, tensorRightHomEquiv, unitors_equal]
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))

/-- The morphism `Y ⟶ T` of a pairing of `Y` with `X`, for an object `T` isomorphic to `Xᘁ`. -/
def pairingMate {X T : C} (w : (Xᘁ : C) ≅ T) (Y : C) : (Y ⊗ X ⟶ 𝟙_ C) →ₗ[k] (Y ⟶ T) where
  toFun p := (ρ_ Y).inv ≫ Y ◁ (η_ X Xᘁ ≫ X ◁ w.hom) ≫ (α_ Y X T).inv ≫ p ▷ T ≫ (λ_ T).hom
  map_add' f g := by simp
  map_smul' c f := by simp

theorem pairingMate_comp {X T : C} (w : (Xᘁ : C) ≅ T) {Y V W : C} (f : X ⟶ V) (g : Y ⟶ W)
    (p : W ⊗ V ⟶ 𝟙_ C) : pairingMate k w Y ((g ⊗ₘ f) ≫ p) =
      g ≫ (ρ_ W).inv ≫ W ◁ nameRight k w V f ≫ (α_ W V T).inv ≫ p ▷ T ≫ (λ_ T).hom := by
  simp only [pairingMate, nameRight, LinearMap.coe_mk, AddHom.coe_mk]
  rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc,
    ← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, whisker_exchange]

theorem bijective_pairingMate {X T : C} (w : (Xᘁ : C) ≅ T) (Y : C) :
    Function.Bijective (pairingMate k w Y) := by
  have h : ⇑(pairingMate k w Y) = ((λ_ (Xᘁ : C)) ≪≫ w).homToEquiv ∘
      tensorRightHomEquiv Y X (Xᘁ : C) (𝟙_ C) := by
    ext f
    have e : f ▷ (Xᘁ : C) ≫ (λ_ (Xᘁ : C)).hom ≫ w.hom =
        (Y ⊗ X) ◁ w.hom ≫ f ▷ T ≫ (λ_ T).hom := by
      rw [← leftUnitor_naturality, whisker_exchange_assoc]
    simp [pairingMate, tensorRightHomEquiv, e]
  rw [h]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

variable [BraidedCategory C]

/-- The vector `𝟙 ⟶ Yᘁ ⊗ Z` of a morphism `Y ⟶ Z`. -/
def nameLeft (Y Z : C) : (Y ⟶ Z) →ₗ[k] (𝟙_ C ⟶ (Yᘁ : C) ⊗ Z) where
  toFun h := η_ Y Yᘁ ≫ (β_ Yᘁ Y).inv ≫ (Yᘁ : C) ◁ h
  map_add' f g := by simp
  map_smul' c f := by simp

theorem bijective_nameLeft (Y Z : C) : Function.Bijective (nameLeft k Y Z) := by
  let := BraidedCategory.exactPairing_swap Y Yᘁ
  have h : ⇑(nameLeft k Y Z) =
      tensorLeftHomEquiv (𝟙_ C) (Yᘁ : C) Y Z ∘ (ρ_ Y).symm.homFromEquiv := by
    ext f
    have e : η_ (Yᘁ : C) Y = η_ Y Yᘁ ≫ (β_ Yᘁ Y).inv := rfl
    simp [nameLeft, tensorLeftHomEquiv, e, ← unitors_equal]
  rw [h]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

end Vectors

section Sum

variable {K : Type*} (V W : K → C) {R : K → Type*} [∀ x, AddCommGroup (R x)]
  [∀ x, Module k (R x)] (e : ∀ x, R x →ₗ[k] (W x ⊗ V x ⟶ 𝟙_ C))

/-- A sum of morphisms `f ⊗ g` from the pair `(X, Y)` to the pairs `(V x, W x)`, each followed by
a pairing of `W x` with `V x`. -/
def pairSum (X Y : C) :
    (⨁ x, R x ⊗[k] ((X ⟶ V x) ⊗[k] (Y ⟶ W x))) →ₗ[k] (Y ⊗ X ⟶ 𝟙_ C) := by
  classical
  exact DirectSum.toModule k K _ fun x => TensorProduct.lift
    ((Linear.comp (Y ⊗ X) (W x ⊗ V x) (𝟙_ C)).flip.compl₁₂ (e x)
      (TensorProduct.lift (tensorHomₗ k Y (W x) X (V x)).flip))

theorem pairSum_lof [DecidableEq K] {X Y : C} (x : K) (r : R x) (f : X ⟶ V x) (g : Y ⟶ W x) :
    pairSum k V W e X Y (DirectSum.lof k K (fun x => R x ⊗[k] ((X ⟶ V x) ⊗[k] (Y ⟶ W x))) x
      (r ⊗ₜ (f ⊗ₜ g))) = (g ⊗ₘ f) ≫ e x r := by
  rw [pairSum, Subsingleton.elim (fun a b : K => Classical.propDecidable (a = b)) ‹DecidableEq K›]
  exact DirectSum.toModule_lof k (φ := fun x => TensorProduct.lift
    ((Linear.comp (Y ⊗ X) (W x ⊗ V x) (𝟙_ C)).flip.compl₁₂ (e x)
      (TensorProduct.lift (tensorHomₗ k Y (W x) X (V x)).flip))) x (r ⊗ₜ (f ⊗ₜ g))

/-- **The sums over the pairs are all pairings, each in one way**, if contracting words by such
sums gives all vectors of the contracted word, each in one way. -/
theorem bijective_pairSum [BraidedCategory C] [RightRigidCategory C] [DecidableEq K]
    (H : ∀ A B : C, ∃ Φ : (⨁ x, R x ⊗[k] ((𝟙_ C ⟶ tensorWord ([A] ++ [W x])) ⊗[k]
        (𝟙_ C ⟶ tensorWord [V x, B, 𝟙_ C]))) →ₗ[k] (𝟙_ C ⟶ tensorWord [A, B, 𝟙_ C]),
      Function.Bijective Φ ∧ ∀ x r u v, Φ (DirectSum.lof k K (fun x => R x ⊗[k]
          ((𝟙_ C ⟶ tensorWord ([A] ++ [W x])) ⊗[k] (𝟙_ C ⟶ tensorWord [V x, B, 𝟙_ C]))) x
            (r ⊗ₜ (u ⊗ₜ v))) =
        (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ pairWord (e x r) [A] [B, 𝟙_ C]) (X Y : C) :
    Function.Bijective (pairSum k V W e X Y) := by
  obtain ⟨Φ, hΦ, hΦe⟩ := H (Yᘁ) (Xᘁ)
  let w : (Xᘁ : C) ≅ tensorWord [Xᘁ, 𝟙_ C] :=
    (ρ_ (Xᘁ : C)).symm ≪≫ whiskerLeftIso (Xᘁ : C) (ρ_ (𝟙_ C)).symm
  let a (x : K) : (Y ⟶ W x) ≃ₗ[k] (𝟙_ C ⟶ tensorWord ([(Yᘁ : C)] ++ [W x])) :=
    LinearEquiv.ofBijective (nameLeft k Y (W x ⊗ 𝟙_ C) ∘ₗ Linear.rightComp k Y (ρ_ (W x)).inv)
      ((bijective_nameLeft k Y (W x ⊗ 𝟙_ C)).comp (ρ_ (W x)).symm.homToEquiv.bijective)
  let b (x : K) : (X ⟶ V x) ≃ₗ[k] (𝟙_ C ⟶ tensorWord [V x, (Xᘁ : C), 𝟙_ C]) :=
    LinearEquiv.ofBijective (nameRight k w (V x)) (bijective_nameRight k w (V x))
  let ι := DFinsupp.mapRange.linearEquiv fun x => TensorProduct.congr (LinearEquiv.refl k (R x))
    ((TensorProduct.congr (b x) (a x)).trans (TensorProduct.comm k _ _))
  have h : (nameLeft k Y (tensorWord [(Xᘁ : C), 𝟙_ C]) ∘ₗ pairingMate k w Y) ∘ₗ
      pairSum k V W e X Y = Φ ∘ₗ ι.toLinearMap := by
    refine DirectSum.linearMap_ext k fun x => ?_
    refine TensorProduct.ext (LinearMap.ext fun r => TensorProduct.ext' fun f g => ?_)
    have hι : ι (DirectSum.lof k K (fun x => R x ⊗[k] ((X ⟶ V x) ⊗[k] (Y ⟶ W x))) x
        (r ⊗ₜ (f ⊗ₜ g))) = DirectSum.lof k K (fun x => R x ⊗[k]
          ((𝟙_ C ⟶ tensorWord ([(Yᘁ : C)] ++ [W x])) ⊗[k] (𝟙_ C ⟶ tensorWord [V x, Xᘁ, 𝟙_ C]))) x
            (r ⊗ₜ (a x g ⊗ₜ b x f)) :=
      DFinsupp.mapRange_single (hf := fun _ => map_zero _)
    change nameLeft k Y (tensorWord [(Xᘁ : C), 𝟙_ C]) (pairingMate k w Y (pairSum k V W e X Y
      (DirectSum.lof k K _ x (r ⊗ₜ (f ⊗ₜ g))))) = Φ (ι (DirectSum.lof k K _ x (r ⊗ₜ (f ⊗ₜ g))))
    rw [pairSum_lof, hι, hΦe]
    have ha : a x g = (η_ Y Yᘁ ≫ (β_ Yᘁ Y).inv ≫ (Yᘁ : C) ◁ g) ≫ (Yᘁ : C) ◁ (ρ_ (W x)).inv := by
      change nameLeft k Y (W x ⊗ 𝟙_ C) (g ≫ (ρ_ (W x)).inv) = _
      simp [nameLeft]
    rw [ha]
    refine Eq.trans ?_ (contract_vectors _ (b x f) (e x r)).symm
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp]
    exact congrArg (fun h => η_ Y Yᘁ ≫ (β_ Yᘁ Y).inv ≫ (Yᘁ : C) ◁ h) (pairingMate_comp k w f g _)
  have h' : Function.Bijective (pairSum k V W e X Y) := by
    have h1 : ⇑((nameLeft k Y (tensorWord [(Xᘁ : C), 𝟙_ C]) ∘ₗ pairingMate k w Y)) ∘
        pairSum k V W e X Y = Φ ∘ ι := congrArg DFunLike.coe h
    have h2 : Function.Bijective
        ⇑((nameLeft k Y (tensorWord [(Xᘁ : C), 𝟙_ C]) ∘ₗ pairingMate k w Y)) :=
      (bijective_nameLeft k Y _).comp (bijective_pairingMate k w Y)
    exact (h2.of_comp_iff' _).1 (h1 ▸ hΦ.comp ι.bijective)
  exact h'

/-- If all pairings of two simple objects are sums through the pairs, each in one way, and no
other pair meets the two objects, the pairings of the two are those given by `e`. -/
theorem bijective_of_bijective_pairSum [DecidableEq K] {x : K}
    (h : Function.Bijective (pairSum k V W e (V x) (W x))) (hV : 𝟙 (V x) ≠ 0) (hW : 𝟙 (W x) ≠ 0)
    (sV : ∀ f : V x ⟶ V x, ∃ c : k, f = c • 𝟙 (V x))
    (sW : ∀ g : W x ⟶ W x, ∃ c : k, g = c • 𝟙 (W x))
    (ho : ∀ y ≠ x, (∀ f : V x ⟶ V y, f = 0) ∨ ∀ g : W x ⟶ W y, g = 0) :
    Function.Bijective (e x) := by
  have he (r : R x) : e x r = pairSum k V W e (V x) (W x) (DirectSum.lof k K
      (fun y => R y ⊗[k] ((V x ⟶ V y) ⊗[k] (W x ⟶ W y))) x (r ⊗ₜ (𝟙 (V x) ⊗ₜ 𝟙 (W x)))) := by
    rw [pairSum_lof]
    simp
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun p => ?_⟩
  · obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one k hV
    obtain ⟨ν, hν⟩ := Module.Projective.exists_dual_eq_one k hW
    have h0 := DFinsupp.single_injective ((h.1 ((he r).symm.trans (hr.trans
      (map_zero _).symm))).trans (DFinsupp.single_zero x).symm)
    have h1 := congrArg (TensorProduct.rid k (R x) ∘
      ((TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map μ ν).lTensor (R x)) h0
    simpa [hμ, hν] using h1
  · obtain ⟨t, rfl⟩ := h.2 p
    change _ ∈ LinearMap.range (e x)
    induction t using DirectSum.induction_on with
    | zero => simp
    | add t t' ht ht' => exact map_add (pairSum k V W e _ _) t t' ▸ add_mem ht ht'
    | of y t =>
      change pairSum k V W e _ _ (DirectSum.lof k K _ y t) ∈ _
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' =>
        rw [map_add, map_add]
        exact add_mem ht ht'
      | tmul r t =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' =>
          rw [TensorProduct.tmul_add, map_add, map_add]
          exact add_mem ht ht'
        | tmul f g =>
          rw [pairSum_lof]
          by_cases hyx : y = x
          · subst hyx
            obtain ⟨c, rfl⟩ := sV f
            obtain ⟨d, rfl⟩ := sW g
            exact ⟨(c * d) • r, by simp [MonoidalCategory.tensorHom_def, smul_smul]⟩
          · rcases ho y hyx with h0 | h0 <;> simp [h0]

end Sum

end TensorCat
