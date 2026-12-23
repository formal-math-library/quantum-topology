import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Modular.DeligneGaussSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Traces, positivity and modularity of a ribbon Deligne product

A ribbon Deligne product multiplies traces, so its S-matrix is the Kronecker product of those of
the factors: it is modular when they are, and its dimensions are positive when theirs are.
-/

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u v₁ u₁ v₂ u₂

section Trace

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory k C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear k C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory k C₂]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory k C]
  {F : C₁ × C₂ ⥤ C} [F.Monoidal] (hF : IsRibbonDeligneProduct k F)

include hF

omit [IsAlgClosed k] in
/-- The trace of the image of a pair of endomorphisms is the product of the traces. -/
theorem catTrace_map_pair {X : C₁} {Y : C₂} (f : X ⟶ X) (g : Y ⟶ Y) :
    endScalar k (catTrace (F.map (Prod.mkHom f g : (X, Y) ⟶ (X, Y)))) =
      endScalar k (catTrace f) * endScalar k (catTrace g) := by
  let := prodExactPairing X (Xᘁ : C₁) Y (Yᘁ : C₂)
  let := mapExactPairing F (X, Y) ((Xᘁ : C₁), (Yᘁ : C₂))
  have ht : F.map (Prod.mkHom (RibbonCategory.twist X).inv (RibbonCategory.twist Y).inv :
      (X, Y) ⟶ (X, Y)) = (RibbonCategory.twist (F.obj (X, Y))).inv := by
    rw [← Iso.comp_hom_eq_id, ← hF.map_twist (X, Y), ← F.map_comp, ← F.map_id]
    exact congrArg F.map (Prod.ext (Iso.inv_hom_id _) (Iso.inv_hom_id _))
  have hb : (β_ (F.obj ((Xᘁ : C₁), (Yᘁ : C₂))) (F.obj (X, Y))).inv ≫
      μ F ((Xᘁ : C₁), (Yᘁ : C₂)) (X, Y) = μ F (X, Y) ((Xᘁ : C₁), (Yᘁ : C₂)) ≫
        F.map (Prod.mkHom (β_ (Xᘁ : C₁) X).inv (β_ (Yᘁ : C₂) Y).inv) := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hF.map_braiding, Category.assoc, ← F.map_comp]
    refine (Category.comp_id _).symm.trans (congrArg _ ((F.map_id _).symm.trans ?_))
    exact congrArg F.map (Prod.ext (Iso.hom_inv_id _).symm (Iso.hom_inv_id _).symm)
  have htr : ∀ {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
      [RightRigidCategory E] [RibbonCategory E] {Z : E} (h : Z ⟶ Z),
      catTrace h = braidedTrace ((RibbonCategory.twist Z).inv ≫ h) := fun h => by
    rw [IsSpherical.trace_eq, RibbonCategory.rightCatTrace_eq]; rfl
  rw [htr, IsSpherical.trace_eq f, IsSpherical.trace_eq g, RibbonCategory.rightCatTrace_eq,
    RibbonCategory.rightCatTrace_eq, endScalar_eq_iff,
    braidedTrace_eq_closure (F.obj ((Xᘁ : C₁), (Yᘁ : C₂)))]
  change _ = (endScalar k (braidedTrace ((RibbonCategory.twist X).inv ≫ f)) *
    endScalar k (braidedTrace ((RibbonCategory.twist Y).inv ≫ g))) • _
  set t₁ := braidedTrace ((RibbonCategory.twist X).inv ≫ f)
  set t₂ := braidedTrace ((RibbonCategory.twist Y).inv ≫ g)
  calc braidedClosure (F.obj (X, Y)) (F.obj ((Xᘁ : C₁), (Yᘁ : C₂)))
        ((RibbonCategory.twist (F.obj (X, Y))).inv ≫ F.map (Prod.mkHom f g : (X, Y) ⟶ (X, Y)))
      = ε F ≫ F.map (Prod.mkHom t₁ t₂) ≫ η F := by
        rw [braidedClosure, ← ht, ← F.map_comp]
        change (ε F ≫ F.map _ ≫ δ F _ _) ≫ F.map _ ▷ _ ≫ _ ≫ μ F _ _ ≫ F.map _ ≫ η F = _
        simp only [Category.assoc]
        rw [reassoc_of% hb, ← Functor.Monoidal.map_whiskerRight_assoc, ← F.map_comp_assoc,
          ← F.map_comp_assoc, ← F.map_comp_assoc]
        simp only [Category.assoc]
        rfl
    _ = _ := by
        rw [← endScalar_smul_id (k := k) t₁, ← endScalar_smul_id (k := k) t₂,
          map_pair_smul hF.isDeligneProduct, endScalar_smul_id, endScalar_smul_id,
          Linear.smul_comp, Linear.comp_smul]
        refine congrArg _ ?_
        erw [F.map_id, Category.id_comp, Functor.Monoidal.ε_η]

omit [IsAlgClosed k] in
/-- The Hopf link scalars of images of pairs are products of those of the components. -/
theorem hopfLinkScalar_map_pair (A B : C₁ × C₂) :
    hopfLinkScalar k (F.obj A) (F.obj B) =
      hopfLinkScalar k A.1 B.1 * hopfLinkScalar k A.2 B.2 := by
  have hm : (β_ (F.obj A) (F.obj B)).hom ≫ (β_ (F.obj B) (F.obj A)).hom = μ F A B ≫
      F.map (Prod.mkHom ((β_ A.1 B.1).hom ≫ (β_ B.1 A.1).hom)
        ((β_ A.2 B.2).hom ≫ (β_ B.2 A.2).hom) : A ⊗ B ⟶ A ⊗ B) ≫ δ F A B := by
    rw [← cancel_mono (μ F A B)]
    simp only [Category.assoc, Functor.Monoidal.δ_μ]
    rw [← hF.map_braiding, ← Category.assoc, ← hF.map_braiding, Category.assoc, ← F.map_comp]
    exact congrArg (μ F A B ≫ ·) (Category.comp_id _).symm
  rw [hopfLinkScalar, hm, catTrace_comp_comm, Category.assoc, Functor.Monoidal.δ_μ]
  exact (congrArg (fun z => endScalar k (catTrace z)) (Category.comp_id _)).trans
    (catTrace_map_pair hF _ _)

/-- A ribbon Deligne product of modular categories is modular. -/
theorem isModularCategory_deligneProduct (h₁ : IsModularCategory k C₁)
    (h₂ : IsModularCategory k C₂) : IsModularCategory k C where
  isUnit_sMatrix {_} := by
    classical
    have : Finite (SimpleClass C₁) := IsMultifusionCategory.finite_simpleClass (k := k)
    have : Finite (SimpleClass C₂) := IsMultifusionCategory.finite_simpleClass (k := k)
    obtain ⟨e, he⟩ := exists_equiv_simpleClass hF.isDeligneProduct
    have hS : sMatrix k C =
        (Matrix.kroneckerMap (· * ·) (sMatrix k C₁) (sMatrix k C₂)).submatrix e.symm e.symm := by
      ext s t
      obtain ⟨p, rfl⟩ := e.surjective s
      obtain ⟨q, rfl⟩ := e.surjective t
      simp only [sMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        e.symm_apply_apply]
      rw [hopfLinkScalar_congr (he p).some (he q).some]
      exact hopfLinkScalar_map_pair hF _ _
    rw [hS, Matrix.isUnit_submatrix_equiv, Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h₁.isUnit_sMatrix |>.pow _).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 h₂.isUnit_sMatrix |>.pow _)

end Trace

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C]
  {F : C₁ × C₂ ⥤ C} [F.Monoidal]

/-- A ribbon Deligne product of categories with positive dimensions has positive dimensions. -/
theorem hasPositiveDimensions_deligneProduct (hF : IsRibbonDeligneProduct ℂ F)
    (h₁ : HasPositiveDimensions C₁) (h₂ : HasPositiveDimensions C₂) :
    HasPositiveDimensions C := fun X _ => by
  obtain ⟨e, he⟩ := exists_equiv_simpleClass hF.isDeligneProduct
  obtain ⟨p, hp⟩ := e.surjective (SimpleClass.mk X)
  obtain ⟨a, ha, hea⟩ := h₁ p.1.rep inferInstance
  obtain ⟨b, hb, heb⟩ := h₂ p.2.rep inferInstance
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  have i : X ≅ pairObj F p :=
    (SimpleClass.rep_mk X).some.symm ≪≫ eqToIso (by rw [hp]) ≪≫ (he p).some
  have : qdim ℂ X = (a : ℂ) * b := by
    rw [qdim_congr i, qdim_map_pair hF, qdim, qdim, endScalar_eq_iff.2 hea,
      endScalar_eq_iff.2 heb]
  rw [Complex.ofReal_mul]
  exact endScalar_eq_iff.1 this

end Canon
