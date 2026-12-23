/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Homology/SpectralObject/Basic.lean
  Copyright (c) 2026 Joël Riou. Authors: Joël Riou
-/
import Canon.StatementNotions.WebsterWilliamson.FiltrationSpectralSequence
import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# The second page of the spectral sequence of a filtration

The graded pieces of a filtration form a complex. The values of a homological functor on the shifts
of this complex are the rows of the first page of the spectral sequence of the filtration. So their
homology is the second page.

## Main definitions and results

* `WebsterWilliamson.SpectralObject.gradedComplex`: the complex of the graded pieces.
* `WebsterWilliamson.SpectralObject.firstPageIso`,
  `WebsterWilliamson.SpectralObject.secondPageIso`: the first two pages.
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated

noncomputable section

namespace WebsterWilliamson.SpectralObject

instance : Abelian.SpectralObject.coreE₁.HasFirstPageComputation where
  hi₀₁ _ := rfl
  hi₂₃ _ := congrArg WithBotTop.coe (by lia)

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Boundary

variable {ι : Type*} [Category* ι] (W : SpectralObject C ι)

theorem δ_naturality {i j k i' j' k' : ι} (f : i ⟶ j) (g : j ⟶ k) (f' : i' ⟶ j') (g' : j' ⟶ k')
    (α : mk₁ f ⟶ mk₁ f') (β : mk₁ g ⟶ mk₁ g') (hαβ : α.app 1 = β.app 0 := by cat_disch) :
    W.ω₁.map β ≫ W.δ f' g' = W.δ f g ≫ (W.ω₁.map α)⟦(1 : ℤ)⟧' := by
  have h := W.δ'.naturality
    (homMk₂ (α.app 0) (α.app 1) (β.app 1) (naturality' α 0 1)
      (by simpa only [hαβ] using! naturality' β 0 1) : mk₂ f g ⟶ mk₂ f' g')
  dsimp at h
  convert! h <;> cat_disch

theorem δ_δ {i j k l : ι} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) :
    W.δ g h ≫ (W.δ f g)⟦(1 : ℤ)⟧' = 0 := by
  have eq := δ_naturality W f g f (g ≫ h) (𝟙 _) (twoδ₂Toδ₁ g h _ rfl)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at eq
  have h₁ : W.δ g h ≫ (W.ω₁.map (twoδ₂Toδ₁ g h _ rfl))⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ (W.triangle_distinguished g h)
  rw [← eq, Functor.map_comp, reassoc_of% h₁, zero_comp]

end Boundary

section Complex

variable {ι : Type*} [Preorder ι] (W : SpectralObject C ι) {a : ℤ → ι} (ha : Antitone a)

/-- The boundary map between neighbouring graded pieces of a filtration. -/
def gradedδ (p : ℤ) : W.quotient (ha (Int.le.intro 1 rfl : p ≤ p + 1)) ⟶
    (W.quotient (ha (Int.le.intro 1 rfl : p + 1 ≤ p + 1 + 1)))⟦(1 : ℤ)⟧ :=
  W.δ _ _

/-- The complex of the graded pieces of a filtration. -/
def gradedComplex : CochainComplex C ℤ :=
  CochainComplex.of (fun p ↦ (W.quotient (ha (Int.le.intro 1 rfl : p ≤ p + 1)))⟦p⟧)
    (fun p ↦ (gradedδ W ha p)⟦p⟧' ≫ (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.app _)
    fun p ↦ by
      have h : gradedδ W ha p ≫ (gradedδ W ha (p + 1))⟦(1 : ℤ)⟧' = 0 := δ_δ W _ _ _
      have nat := (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.naturality (gradedδ W ha (p + 1))
      dsimp only [Functor.comp_map] at nat
      rw [Category.assoc, ← reassoc_of% nat, ← Functor.map_comp_assoc, h, Functor.map_zero,
        zero_comp]

theorem shiftMap_gradedδ {A : Type*} [Category* A] (F : C ⥤ A) [F.ShiftSequence ℤ] (p q : ℤ) :
    F.shiftMap (gradedδ W ha p) (p + q) (p + 1 + q) (by lia) ≫
        (F.shiftIso (p + 1) q (p + 1 + q) rfl).inv.app _ =
      (F.shiftIso p q (p + q) rfl).inv.app _ ≫
        (F.shift q).map ((gradedComplex W ha).d p (p + 1)) := by
  have h := F.shiftIso_hom_app_comp_shiftMap (gradedδ W ha p) p (p + 1) (by lia) q (p + q)
    (p + 1 + q) rfl (by lia)
  dsimp only [gradedComplex]
  rw [CochainComplex.of_d, ← cancel_epi ((F.shiftIso p q (p + q) rfl).hom.app _), reassoc_of% h,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, Functor.map_comp]
  simp

end Complex

section Pages

variable {A : Type*} [Category* A] [Abelian A] (W : SpectralObject C EInt) (F : C ⥤ A)
  [F.IsHomological] [F.ShiftSequence ℤ]

theorem antitone_coe_neg : Antitone fun p : ℤ ↦ ((-p : ℤ) : EInt) := fun _ _ h ↦
  WithBotTop.coe_le_coe.2 (neg_le_neg h)

/-- The first page of the spectral sequence of a filtration. -/
def firstPageIso (p q : ℤ) :
    (((W.mapHomologicalFunctor F).spectralSequence Abelian.SpectralObject.coreE₁).page 1).X (p, q) ≅
      (F.shift q).obj ((gradedComplex W antitone_coe_neg).X p) :=
  (W.mapHomologicalFunctor F).spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₁ (p, q)
    ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt) (congrArg WithBotTop.coe (by dsimp; lia)) rfl (p + q)
      rfl ≪≫ ((F.shiftIso p q (p + q) rfl).app (W.quotient _)).symm

theorem firstPageIso_comm {p p' : ℤ} (hp : p + 1 = p') (q : ℤ) :
    (firstPageIso W F p q).hom ≫ (F.shift q).map ((gradedComplex W antitone_coe_neg).d p p') =
      (((W.mapHomologicalFunctor F).spectralSequence Abelian.SpectralObject.coreE₁).page 1).d
        (p, q) (p', q) ≫ (firstPageIso W F p' q).hom := by
  subst hp
  have h := (W.mapHomologicalFunctor F).spectralSequence_first_page_d_eq
    Abelian.SpectralObject.coreE₁ (p, q) (p + 1, q) (by simp) ((-(p + 1 + 1) : ℤ) : EInt)
    ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt) (congrArg WithBotTop.coe (by dsimp; lia))
    (congrArg WithBotTop.coe (by dsimp; lia)) rfl (p + q) (p + 1 + q) rfl (by lia)
  have key {X X' Y Y' Z : A} (a : X ⟶ Y) (d : Y ⟶ Y') (b : X' ≅ Y') (s : Y' ≅ Z) :
      (a ≫ d ≫ b.inv) ≫ (b ≪≫ s).hom = a ≫ d ≫ s.hom := by simp
  rw [h]
  exact ((key _ _ _ _).trans <| (congrArg (_ ≫ ·) (shiftMap_gradedδ W antitone_coe_neg F p q)).trans
    (Category.assoc ..).symm).symm

/-- **The second page** of the spectral sequence of a filtration: the homology of the values of the
functor on the complex of the graded pieces. -/
def secondPageIso (p q : ℤ) :
    (((W.mapHomologicalFunctor F).spectralSequence Abelian.SpectralObject.coreE₁).page 2).X (p, q) ≅
      (((F.shift q).mapHomologicalComplex _).obj (gradedComplex W antitone_coe_neg)).homology p :=
  letI S := (W.mapHomologicalFunctor F).spectralSequence Abelian.SpectralObject.coreE₁
  letI K := ((F.shift q).mapHomologicalComplex _).obj (gradedComplex W antitone_coe_neg)
  letI e : (S.page 1).sc' (p - 1, q) (p, q) (p + 1, q) ≅ K.sc' (p - 1) p (p + 1) :=
    ShortComplex.isoMk (firstPageIso W F (p - 1) q) (firstPageIso W F p q)
      (firstPageIso W F (p + 1) q) (firstPageIso_comm W F (by simp) q) (firstPageIso_comm W F rfl q)
  (S.iso 1 2 (p, q)).symm ≪≫ ShortComplex.homologyMapIso
    ((S.page 1).isoSc' (p - 1, q) (p, q) (p + 1, q) (ComplexShape.prev_eq' _ (by simp))
      (ComplexShape.next_eq' _ (by simp)) ≪≫ e ≪≫
        (K.isoSc' (p - 1) p (p + 1) (by simp) (by simp)).symm)

end Pages

end WebsterWilliamson.SpectralObject
