import Canon.Other.Proofs.Lemmas.Category.Deformation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Transporting a formal deformation along automorphisms of the tensor product

A natural family of series endomorphisms of the tensor products which is the identity modulo `t`
is invertible, and transporting a formal deformation along it gives an equivalent deformation.
-/

open CategoryTheory MonoidalCategory Finset

namespace Canon

universe v u

open FormalSeriesCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace FormalSeriesCat

/-- The coefficients of a left inverse of a series with constant term the identity. -/
def invCoeff {X : C} (f : of X ⟶ of X) : ℕ → (X ⟶ X)
  | n => if n = 0 then 𝟙 X else -∑ i : Fin n, invCoeff f i.1 ≫ coeff f (n - i.1)

theorem exists_comp_eq_id {X : C} (f : of X ⟶ of X) (h : coeff f 0 = 𝟙 X) :
    ∃ g : of X ⟶ of X, g ≫ f = 𝟙 (of X) ∧ coeff g 0 = 𝟙 X := by
  refine ⟨invCoeff f, hom_ext fun n => ?_, by rw [coeff, invCoeff]; simp⟩
  rw [coeff_comp, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff (X := of X) (Y := of X) (invCoeff f) i ≫ coeff f j),
    sum_range_succ, Nat.sub_self, h, Category.comp_id, coeff_id]
  simp only [coeff]
  rcases n with _ | n
  · rw [invCoeff]; simp
  · have e : invCoeff f (n + 1) =
        -∑ i ∈ range (n + 1), invCoeff f i ≫ coeff f (n + 1 - i) := by
      rw [invCoeff, if_neg n.succ_ne_zero,
        ← Finset.sum_range (fun i => invCoeff f i ≫ coeff f (n + 1 - i))]
    rw [e, if_neg n.succ_ne_zero]
    exact add_neg_cancel _

/-- A series with constant term the identity is invertible. -/
theorem isIso_of_coeff_zero {X : C} (f : of X ⟶ of X) (h : coeff f 0 = 𝟙 X) : IsIso f := by
  obtain ⟨g, hgf, hg⟩ := exists_comp_eq_id f h
  obtain ⟨f', hfg, -⟩ := exists_comp_eq_id g hg
  have : f' = f := by
    rw [← Category.comp_id f', ← hgf, ← Category.assoc, hfg, Category.id_comp]
  exact ⟨g, this ▸ hfg, hgf⟩

variable [MonoidalCategory C]

/-- A family of series endomorphisms of tensor products commutes with the morphisms of `C`. -/
def IsNaturalFamily (M : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y)) : Prop :=
  ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'), const (f ⊗ₘ g) ≫ M X' Y' = M X Y ≫ const (f ⊗ₘ g)

variable {M : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y)}

theorem IsNaturalFamily.comm_whiskerRight (hM : IsNaturalFamily M) {X X' : C} (f : of X ⟶ of X')
    (Y : C) : whiskerRight f Y ≫ M X' Y = M X Y ≫ whiskerRight f Y :=
  comm_of_coeff _ _ _ _ fun i ↦ by simpa [coeff_whiskerRight] using hM (coeff f i) (𝟙 Y)

theorem IsNaturalFamily.comm_whiskerLeft (hM : IsNaturalFamily M) (X : C) {Y Y' : C}
    (f : of Y ⟶ of Y') : whiskerLeft X f ≫ M X Y' = M X Y ≫ whiskerLeft X f :=
  comm_of_coeff _ _ _ _ fun i ↦ by simpa [coeff_whiskerLeft] using hM (𝟙 X) (coeff f i)

variable [MonoidalPreadditive C]

end FormalSeriesCat

namespace FormalDeformation

variable [MonoidalCategory C] [MonoidalPreadditive C] (D : FormalDeformation C)
  (M : ∀ X Y : C, of (X ⊗ Y) ⟶ of (X ⊗ Y)) (h0 : ∀ X Y, coeff (M X Y) 0 = 𝟙 (X ⊗ Y))
  (hM : IsNaturalFamily M)

/-- A family which is the identity modulo `t`, as isomorphisms. -/
noncomputable def familyIso (X Y : C) : of (X ⊗ Y) ≅ of (X ⊗ Y) :=
  have := isIso_of_coeff_zero (M X Y) (h0 X Y)
  asIso (M X Y)

omit [MonoidalPreadditive C] in
theorem familyIso_hom (X Y : C) : (familyIso M h0 X Y).hom = M X Y := rfl

include hM in
omit [MonoidalPreadditive C] in
theorem familyIso_inv_naturality {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    const (f ⊗ₘ g) ≫ (familyIso M h0 X' Y').inv = (familyIso M h0 X Y).inv ≫ const (f ⊗ₘ g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, familyIso_hom, ← hM f g, Category.assoc,
    ← familyIso_hom M h0, Iso.hom_inv_id, Category.comp_id]

/-- The deformation obtained by transport along a natural family which is the identity
modulo `t`. -/
noncomputable def transport : FormalDeformation C where
  associator X Y Z := FormalSeriesCat.whiskerRightIso (familyIso M h0 X Y) Z ≪≫
    familyIso M h0 (X ⊗ Y) Z ≪≫ D.associator X Y Z ≪≫ (familyIso M h0 X (Y ⊗ Z)).symm ≪≫
    (FormalSeriesCat.whiskerLeftIso X (familyIso M h0 Y Z)).symm
  leftUnitor X := familyIso M h0 (𝟙_ C) X ≪≫ D.leftUnitor X
  rightUnitor X := familyIso M h0 X (𝟙_ C) ≪≫ D.rightUnitor X
  associator_coeff_zero X Y Z := by
    have h1 : ∀ X Y : C, coeff (familyIso M h0 X Y).hom 0 = 𝟙 (X ⊗ Y) := h0
    have h2 : ∀ X Y : C, coeff (familyIso M h0 X Y).inv 0 = 𝟙 (X ⊗ Y) :=
      fun X Y => coeff_zero_inv _ (h1 X Y)
    simp [FormalSeriesCat.whiskerRightIso, FormalSeriesCat.whiskerLeftIso, coeff_comp_zero,
      coeff_whiskerRight, coeff_whiskerLeft, h1, h2, D.associator_coeff_zero]
  leftUnitor_coeff_zero X := by
    simp [coeff_comp_zero, familyIso_hom, h0, D.leftUnitor_coeff_zero]
  rightUnitor_coeff_zero X := by
    simp [coeff_comp_zero, familyIso_hom, h0, D.rightUnitor_coeff_zero]
  associator_naturality {X X' Y Y' Z Z'} f g h := by
    simp only [Iso.trans_hom, Iso.symm_hom, FormalSeriesCat.whiskerRightIso,
      FormalSeriesCat.whiskerLeftIso]
    have hR : const ((f ⊗ₘ g) ⊗ₘ h) ≫ FormalSeriesCat.whiskerRight (familyIso M h0 X' Y').hom Z' =
        FormalSeriesCat.whiskerRight (familyIso M h0 X Y).hom Z ≫ const ((f ⊗ₘ g) ⊗ₘ h) := by
      ext i
      rw [coeff_const_comp, coeff_comp_const, coeff_whiskerRight, coeff_whiskerRight,
        familyIso_hom, familyIso_hom]
      have := congrArg (coeff · i) (hM f g)
      simp only [coeff_const_comp, coeff_comp_const] at this
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, this, Category.comp_id,
        Category.id_comp]
    have hL : const (f ⊗ₘ (g ⊗ₘ h)) ≫ FormalSeriesCat.whiskerLeft X' (familyIso M h0 Y' Z').inv =
        FormalSeriesCat.whiskerLeft X (familyIso M h0 Y Z).inv ≫ const (f ⊗ₘ (g ⊗ₘ h)) := by
      ext i
      rw [coeff_const_comp, coeff_comp_const, coeff_whiskerLeft, coeff_whiskerLeft]
      have := congrArg (coeff · i) (familyIso_inv_naturality M h0 hM g h)
      simp only [coeff_const_comp, coeff_comp_const] at this
      rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, this, Category.comp_id,
        Category.id_comp]
    rw [reassoc_of% hR]
    simp only [familyIso_hom]
    rw [reassoc_of% (hM (f ⊗ₘ g) h),
      reassoc_of% (D.associator_naturality f g h),
      reassoc_of% (familyIso_inv_naturality M h0 hM f (g ⊗ₘ h)), hL]
    simp only [Category.assoc]
  leftUnitor_naturality {X X'} f := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, familyIso_hom, familyIso_hom,
      ← id_tensorHom, hM, Category.assoc, id_tensorHom, D.leftUnitor_naturality, Category.assoc]
  rightUnitor_naturality {X X'} f := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, familyIso_hom, familyIso_hom,
      ← tensorHom_id, hM, Category.assoc, tensorHom_id, D.rightUnitor_naturality, Category.assoc]
  pentagon W X Y Z := by
    simp only [Iso.trans_hom, Iso.symm_hom, FormalSeriesCat.whiskerRightIso,
      FormalSeriesCat.whiskerLeftIso, familyIso_hom, ← whiskerRight_comp_whiskerRight,
      ← whiskerLeft_comp_whiskerLeft, Category.assoc]
    have hN : IsNaturalFamily fun X Y => (familyIso M h0 X Y).inv :=
      familyIso_inv_naturality M h0 hM
    have cancel : ∀ (A B : C), (familyIso M h0 A B).inv ≫ M A B = 𝟙 _ :=
      fun A B => (familyIso M h0 A B).inv_hom_id
    have cancel' : ∀ (A B : C), M A B ≫ (familyIso M h0 A B).inv = 𝟙 _ :=
      fun A B => (familyIso M h0 A B).hom_inv_id
    -- the middle comparisons of the left side cancel
    rw [reassoc_of% ((whiskerRight_comp_whiskerRight
      (FormalSeriesCat.whiskerLeft W (familyIso M h0 X Y).inv) (M W (X ⊗ Y)) Z).trans
      ((congrArg (FormalSeriesCat.whiskerRight · Z) (hM.comm_whiskerLeft W _)).trans
        (whiskerRight_comp_whiskerRight _ _ Z).symm))]
    rw [reassoc_of% (hM.comm_whiskerRight (FormalSeriesCat.whiskerLeft W
      (familyIso M h0 X Y).inv) Z)]
    rw [reassoc_of% (D.associator_natural (𝟙 (of W)) (familyIso M h0 X Y).inv (𝟙 (of Z))).2.1]
    rw [reassoc_of% (hN.comm_whiskerLeft W
      (FormalSeriesCat.whiskerRight (familyIso M h0 X Y).inv Z))]
    rw [reassoc_of% (whiskerLeft_comp_whiskerLeft W
      (FormalSeriesCat.whiskerRight (familyIso M h0 X Y).inv Z) (familyIso M h0 (X ⊗ Y) Z).inv),
      reassoc_of% (whiskerLeft_comp_whiskerLeft W _ (FormalSeriesCat.whiskerRight (M X Y) Z))]
    rw [reassoc_of% (whiskerRight_comp_whiskerRight _ (M W (X ⊗ Y)) Z), cancel,
      FormalSeriesCat.whiskerRight_id, Category.id_comp]
    rw [hN.comm_whiskerRight (familyIso M h0 X Y).inv Z, Category.assoc,
      whiskerRight_comp_whiskerRight, cancel, FormalSeriesCat.whiskerRight_id, Category.comp_id,
      reassoc_of% (whiskerLeft_comp_whiskerLeft W _ (M (X ⊗ Y) Z)), cancel,
      FormalSeriesCat.whiskerLeft_id, Category.id_comp]
    -- the associators of `D` meet
    rw [reassoc_of% (hM.comm_whiskerRight (D.associator W X Y).hom Z)]
    rw [reassoc_of% (hN.comm_whiskerLeft W (D.associator X Y Z).hom).symm]
    rw [reassoc_of% (D.pentagon W X Y Z)]
    rw [reassoc_of% (FormalSeriesCat.whisker_exchange (M W X) (familyIso M h0 Y Z).inv),
      reassoc_of% (hM.comm_whiskerLeft (W ⊗ X) (familyIso M h0 Y Z).inv),
      reassoc_of% (D.associator_natural (𝟙 (of W)) (𝟙 (of X)) (familyIso M h0 Y Z).inv).2.2,
      reassoc_of% (hN.comm_whiskerLeft W
        (FormalSeriesCat.whiskerLeft X (familyIso M h0 Y Z).inv))]
    rw [whiskerLeft_comp_whiskerLeft, whiskerLeft_comp_whiskerLeft,
      hN.comm_whiskerLeft X (familyIso M h0 Y Z).inv]
    rw [← reassoc_of% (hN.comm_whiskerRight (M W X) (Y ⊗ Z)), reassoc_of% (cancel (W ⊗ X) (Y ⊗ Z))]
    rw [← reassoc_of% (D.associator_natural (M W X) (𝟙 (of Y)) (𝟙 (of Z))).1,
      ← reassoc_of% (hM.comm_whiskerRight (FormalSeriesCat.whiskerRight (M W X) Y) Z),
      reassoc_of% (whiskerRight_comp_whiskerRight (M (W ⊗ X) Y)
        (FormalSeriesCat.whiskerRight (M W X) Y) Z), ← hM.comm_whiskerRight (M W X) Y,
      ← whiskerRight_comp_whiskerRight, Category.assoc]
  triangle X Y := by
    simp only [Iso.trans_hom, Iso.symm_hom, FormalSeriesCat.whiskerRightIso,
      FormalSeriesCat.whiskerLeftIso, familyIso_hom, Category.assoc,
      ← whiskerRight_comp_whiskerRight, ← whiskerLeft_comp_whiskerLeft]
    rw [reassoc_of% (whiskerLeft_comp_whiskerLeft X (familyIso M h0 (𝟙_ C) Y).inv (M (𝟙_ C) Y)),
      show (familyIso M h0 (𝟙_ C) Y).inv ≫ M (𝟙_ C) Y = 𝟙 _ from
        (familyIso M h0 (𝟙_ C) Y).inv_hom_id, FormalSeriesCat.whiskerLeft_id, Category.id_comp]
    have hN : IsNaturalFamily fun X Y => (familyIso M h0 X Y).inv :=
      familyIso_inv_naturality M h0 hM
    rw [← hN.comm_whiskerLeft X (D.leftUnitor Y).hom, reassoc_of% (D.triangle X Y),
      ← reassoc_of% (hM.comm_whiskerRight (D.rightUnitor X).hom Y)]
    simp [← familyIso_hom M h0]

end FormalDeformation

end Canon
