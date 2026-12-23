/-
Parity of simple objects under a transparent fermion.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.Pivotal.BraidedMate
import Canon.Lemmas.Pivotal.Cabling
import Canon.Lemmas.SphericalCover.Simples
import Canon.Lemmas.SquaredNorm.Frame
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple

/-!
# Parity of simple objects under a transparent fermion

The self-braiding of a simple object, closed on one strand, divided by its dimension does not
depend on the duals used, agrees on a simple object and its dual, and changes sign when a
transparent fermion is tensored on. Thus no simple object has the fermion times itself as dual.

* `HigherFusion.doubleBraiding_eq_id_or_eq_neg_id`: the double braiding of an object squaring to
  the unit with a simple object is `±1`.
* `HigherFusion.not_nonempty_rightDual_iso_tensor`: the dual of a simple object `b` is not `f ⊗ b`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal TensorCat SquaredNorm
open CenterInduction

universe v u

namespace HigherFusion

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- When the left mate of `p` is `c` times the right one, moving `p` around a partial trace
multiplies it by `c`. -/
theorem rightPartialTrace_cyclic_smul (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing X' X]
    [ExactPairing Y Y'] [ExactPairing Y' Y] {V W : C} (p : X ⟶ Y) {c : k}
    (hp : leftMate X X' Y Y' p = c • rightMate X X' Y Y' p) (h : V ⊗ Y ⟶ W ⊗ X) :
    rightPartialTrace Y Y' (h ≫ W ◁ p) = c • rightPartialTrace X X' (V ◁ p ≫ h) := by
  dsimp only [rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ h ▷ Y' ⊗≫ W ◁ (p ▷ Y' ≫ ε_ Y' Y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ h ▷ Y' ⊗≫ W ◁ (X ◁ (c • rightMate X X' Y Y' p) ≫ ε_ X' X)
          ⊗≫ 𝟙 _ := by
      rw [← leftMate_evaluation X X' Y Y' p, hp]
    _ = c • (𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ h ▷ Y' ⊗≫ W ◁ (X ◁ rightMate X X' Y Y' p ≫ ε_ X' X)
          ⊗≫ 𝟙 _) := by
      simp [monoidalComp]
    _ = c • (𝟙 _ ⊗≫ V ◁ η_ Y Y' ⊗≫ ((V ⊗ Y) ◁ rightMate X X' Y Y' p ≫ h ▷ X') ⊗≫
          W ◁ ε_ X' X ⊗≫ 𝟙 _) := by
      rw [whisker_exchange]; congr 1; monoidal
    _ = c • (𝟙 _ ⊗≫ V ◁ (η_ Y Y' ≫ Y ◁ rightMate X X' Y Y' p) ⊗≫ h ▷ X' ⊗≫
          W ◁ ε_ X' X ⊗≫ 𝟙 _) := by
      congr 1; monoidal
    _ = _ := by
      rw [coevaluation_rightMate X X' Y Y' p]; congr 1; monoidal

section Kink

variable [BraidedCategory C]

/-- Scaled self-braidings pass to isomorphic objects, whatever the pairings, as soon as the dual
is split. -/
theorem kink_of_iso {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
    [ExactPairing Y' Y] (hY : IsSplit k Y') (e : X ≅ Y) {z : k}
    (h : rightPartialTrace X X' (β_ X X).hom = z • rightPartialTrace X X' (𝟙 (X ⊗ X))) :
    rightPartialTrace Y Y' (β_ Y Y).hom = z • rightPartialTrace Y Y' (𝟙 (Y ⊗ Y)) := by
  obtain ⟨c, hc⟩ := hY.exists_smul (leftMate X X' Y Y' e.hom ≫ rightMate Y Y' X X' e.inv)
  have hp : leftMate X X' Y Y' e.hom = c • rightMate X X' Y Y' e.hom := by
    calc _ = (leftMate X X' Y Y' e.hom ≫ rightMate Y Y' X X' e.inv) ≫
          rightMate X X' Y Y' e.hom := by
          rw [Category.assoc, ← rightMate_comp, e.hom_inv_id, rightMate_id, Category.comp_id]
      _ = _ := by rw [hc, Linear.smul_comp, Category.id_comp]
  have hk : ∀ g : Y ⊗ Y ⟶ Y ⊗ Y, rightPartialTrace Y Y' g =
      c • rightPartialTrace X X' (Y ◁ e.hom ≫ g ≫ Y ◁ e.inv) := fun g => by
    rw [← rightPartialTrace_cyclic_smul X X' Y Y' e.hom hp]
    simp [← MonoidalCategory.whiskerLeft_comp]
  have hβ : Y ◁ e.hom ≫ (β_ Y Y).hom ≫ Y ◁ e.inv =
      e.inv ▷ X ≫ (β_ X X).hom ≫ e.hom ▷ X := by
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc, whisker_exchange]
  have h1 : Y ◁ e.hom ≫ 𝟙 (Y ⊗ Y) ≫ Y ◁ e.inv =
      e.inv ▷ X ≫ 𝟙 (X ⊗ X) ≫ e.hom ▷ X := by
    simp [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
  rw [hk, hk, hβ, h1, rightPartialTrace_comp_left, rightPartialTrace_comp_left,
    rightPartialTrace_comp_right, rightPartialTrace_comp_right, h]
  simp [smul_comm c z]

/-- Tensoring on an object with self-braiding `-1` and trivial double braiding changes the sign
of the scaled self-braiding. -/
theorem kink_tensor {f f' b b' : C} [ExactPairing f f'] [ExactPairing f' f] [ExactPairing b b']
    [ExactPairing b' b] (hff : (β_ f f).hom = -𝟙 (f ⊗ f)) (hfb : Centralize f b) {z : k}
    (h : rightPartialTrace b b' (β_ b b).hom = z • rightPartialTrace b b' (𝟙 (b ⊗ b))) :
    rightPartialTrace (f ⊗ b) (b' ⊗ f') (β_ (f ⊗ b) (f ⊗ b)).hom =
      (-z) • rightPartialTrace (f ⊗ b) (b' ⊗ f') (𝟙 ((f ⊗ b) ⊗ (f ⊗ b))) := by
  have hinv : (β_ f b).hom = (β_ b f).inv := by
    rw [← Category.comp_id (β_ f b).hom, ← (β_ b f).hom_inv_id, ← Category.assoc]
    exact (congrArg (· ≫ (β_ b f).inv) hfb).trans (Category.id_comp _)
  let S : (f ⊗ b) ⊗ f ≅ (f ⊗ f) ⊗ b :=
    α_ f b f ≪≫ whiskerLeftIso f (β_ b f) ≪≫ (α_ f f b).symm
  have key : ∀ g : b ⊗ b ⟶ b ⊗ b,
      rightPartialTrace b b' (S.hom ▷ b ≫ ((α_ (f ⊗ f) b b).hom ≫ (f ⊗ f) ◁ g ≫
        (α_ (f ⊗ f) b b).inv) ≫ S.inv ▷ b) =
      S.hom ≫ (f ⊗ f) ◁ rightPartialTrace b b' g ≫ S.inv := fun g => by
    rw [rightPartialTrace_comp_left, rightPartialTrace_comp_right, rightPartialTrace_whiskerLeft]
  have hb : (α_ (f ⊗ b) f b).hom ≫ (β_ (f ⊗ b) (f ⊗ b)).hom ≫ (α_ (f ⊗ b) f b).inv =
      (-1 : k) • (S.hom ▷ b ≫ ((α_ (f ⊗ f) b b).hom ≫ (f ⊗ f) ◁ (β_ b b).hom ≫
        (α_ (f ⊗ f) b b).inv) ≫ S.inv ▷ b) := by
    simp only [BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom, hff, hinv, ← neg_one_smul k (𝟙 (f ⊗ f)),
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, id_whiskerRight, Category.id_comp]
    congr 1
    simp only [S, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      Iso.symm_hom, Iso.symm_inv]
    monoidal
  have h1 : (α_ (f ⊗ b) f b).hom ≫ 𝟙 ((f ⊗ b) ⊗ (f ⊗ b)) ≫ (α_ (f ⊗ b) f b).inv =
      S.hom ▷ b ≫ ((α_ (f ⊗ f) b b).hom ≫ (f ⊗ f) ◁ 𝟙 (b ⊗ b) ≫
        (α_ (f ⊗ f) b b).inv) ≫ S.inv ▷ b := by
    simp [← comp_whiskerRight]
  rw [rightPartialTrace_tensor, rightPartialTrace_tensor, hb, h1, rightPartialTrace_smul, key, key,
    h, rightPartialTrace_smul]
  simp [rightPartialTrace_smul]

end Kink

variable [IsAlgClosed k] [IsFusion k C] [BraidedCategory C]

variable (k) in
include k in
/-- An object squaring to the unit has double braiding `±1` with a simple object. -/
theorem doubleBraiding_eq_id_or_eq_neg_id {f w : C} (t : f ⊗ f ≅ 𝟙_ C) [Simple w] :
    (β_ f w).hom ≫ (β_ w f).hom = 𝟙 _ ∨ (β_ f w).hom ≫ (β_ w f).hom = -𝟙 _ := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (f ⊗ w) := IsInvertible.simple_tensor_left k (IsInvertible.of_tensorIso t t) w
  obtain ⟨s, hs⟩ := endomorphism_simple_eq_smul_id k ((β_ f w).hom ≫ (β_ w f).hom)
  have hs' : (β_ w f).hom ≫ (β_ f w).hom = s • 𝟙 (w ⊗ f) := by
    rw [← Category.comp_id ((β_ w f).hom ≫ (β_ f w).hom), ← (β_ w f).hom_inv_id, Category.assoc,
      ← Category.assoc (β_ f w).hom, ← hs]
    simp
  have h1 := doubleBraiding_of_retract_of_smul ⟨t.inv, t.hom, t.inv_hom_id⟩
    (doubleBraiding_tensor_right_of_smul hs' hs')
  rw [braiding_tensorUnit_right, braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id] at h1
  have hne : 𝟙 (w ⊗ 𝟙_ C) ≠ 0 := fun h0 => id_nonzero w (by
    rw [← (ρ_ w).inv_hom_id, ← Category.comp_id (ρ_ w).inv, h0, comp_zero, zero_comp])
  rcases mul_self_eq_one_iff.1 (smul_left_injective k hne ((one_smul k _).trans h1)).symm with
    rfl | rfl
  · exact Or.inl (hs.symm.trans (one_smul k _))
  · exact Or.inr (hs.symm.trans (neg_one_smul k _))

/-- A right dual of a simple object `b` is not `f ⊗ b`, for an object `f` of square one and
self-braiding `-1` that centralizes `b`. -/
theorem not_nonempty_rightDual_iso_tensor (h2 : (2 : k) ≠ 0) {f : C} (t : f ⊗ f ≅ 𝟙_ C)
    (hff : (β_ f f).hom = -𝟙 (f ⊗ f)) (hf : mugerCenter C f) (b b' : C) [Simple b]
    [ExactPairing b b'] : ¬ Nonempty (b' ≅ f ⊗ b) := by
  rintro ⟨e⟩
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := C)
  let a := SimpleClass.mk b
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_mk_iso b
  let e' : (a.outᘁ : C) ≅ f ⊗ a.out :=
    rightDualIso (HasRightDual.exact : ExactPairing a.out (a.outᘁ : C))
      (exactPairingCongrLeft ea : ExactPairing a.out b') ≪≫ e ≪≫ whiskerLeftIso f ea.symm
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out k (C := C)
  let _ := q a
  obtain ⟨pf⟩ : Nonempty (ExactPairing f f) :=
    ⟨(ExactPairing.exists_of_tensorIso t.symm t).choose⟩
  let X := a.out
  let X' : C := a.outᘁ
  have hX := hN.frame.split a
  have hX' := hN.splitDual a
  have hn : ∀ (A A' : C) [ExactPairing A A'] [ExactPairing A' A] (c : k),
      rightTrace A A' (𝟙 A) = c • 𝟙 (𝟙_ C) →
      rightPartialTrace A A' (𝟙 (A ⊗ A)) = c • 𝟙 A := fun A A' _ _ c hA => by
    rw [← id_tensorHom_id, rightPartialTrace_tensorHom, hA]
    simp
  have hd := hn X X' (d a) (hN.rightTrace_id a)
  have hd' := hn X' X (d a) (hN.rightTrace_id_dual a)
  have hex : ∀ (A A' : C) [ExactPairing A A'] [ExactPairing A' A], IsSplit k A →
      rightPartialTrace A A' (𝟙 (A ⊗ A)) = d a • 𝟙 A →
      ∃ z : k, rightPartialTrace A A' (β_ A A).hom = z • rightPartialTrace A A' (𝟙 (A ⊗ A)) :=
    fun A A' _ _ hA hA' => by
      obtain ⟨c, hc⟩ := hA.exists_smul (rightPartialTrace A A' (β_ A A).hom)
      exact ⟨c / d a, by rw [hc, hA', smul_smul, div_mul_cancel₀ _ (hN.ne_zero a)]⟩
  obtain ⟨z, hz⟩ := hex X X' hX hd
  obtain ⟨z', hz'⟩ := hex X' X hX' hd'
  have hz0 : z ≠ 0 := fun h0 => by
    subst h0
    have h := rightPartialTrace_braiding_self X X' (Iso.refl X)
    rw [@kink_of_iso k _ C _ _ _ _ _ _ _ X X' X X' _ _ _ (twistedSwap X X' (Iso.refl X)) hX'
      (Iso.refl X) 0 hz, zero_smul] at h
    exact hX.id_ne_zero h.symm
  have htr : ∀ (A A' : C) [ExactPairing A A'] [ExactPairing A' A] (c : k),
      rightPartialTrace A A' (β_ A A).hom = c • rightPartialTrace A A' (𝟙 (A ⊗ A)) →
      rightTrace (A ⊗ A) (A' ⊗ A') (β_ A A).hom =
        c • rightTrace (A ⊗ A) (A' ⊗ A') (𝟙 (A ⊗ A)) := fun A A' _ _ c hc => by
    rw [rightTrace_tensor A A', rightTrace_tensor A A', hc, rightTrace_smul]
  have hzz : z' = z := by
    have h := htr X' X z' hz'
    have hm : rightMate (X ⊗ X) (X' ⊗ X') (X ⊗ X) (X' ⊗ X') (β_ X X).hom = (β_ X' X').hom :=
      rightMate_braiding X X' X X'
    rw [← hm, ← rightMate_id (X := X ⊗ X) (X' := X' ⊗ X'), rightTrace_rightMate,
      rightTrace_rightMate, ← hN.rightTrace_eq_leftTrace_tensor a a,
      ← hN.rightTrace_eq_leftTrace_tensor a a, htr X X' z hz] at h
    rw [rightTrace_tensor X X', hd, Pivotal.rightTrace_smul, hN.rightTrace_id, smul_smul, smul_smul,
      smul_smul, smul_smul] at h
    exact mul_right_cancel₀ (hN.ne_zero a) (mul_right_cancel₀ (hN.ne_zero a)
      (hN.splitUnit.smul_id_injective h).symm)
  subst hzz
  have h1 := kink_tensor (f' := f) hff ((mugerCenter_iff C).1 hf X) hz
  have h3 := kink_of_iso (X' := X' ⊗ f) (Y' := X) hX e'.symm h1
  rw [hz', hd'] at h3
  simp only [smul_smul] at h3
  have h4 := mul_right_cancel₀ (hN.ne_zero a) (hX'.smul_id_injective h3)
  exact mul_ne_zero h2 hz0 (by linear_combination h4)

end HigherFusion
