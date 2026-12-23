/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Triangulated/Subcategory.lean
  Copyright (c) 2024 Joël Riou. Authors: Joël Riou
-/
import Canon.StatementNotions.WebsterWilliamson.ScalarExtensionTriangles
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Extensions of direct summands

Let a triangulated category be linear over a domain, and let `A` be an algebraic field extension of
its fraction field, of characteristic zero. A map in the extension of scalars to `A` is a direct
summand of a map of the category between powers of the same objects. So an extension of direct
summands of objects of the category is a direct summand of an extension of their powers.

## Main results

* `Supplements.WebsterWilliamson.exists_retractArrow_powers`: the maps.
* `Supplements.WebsterWilliamson.isTriangulatedClosed₂_retractClosure`: the extensions.
-/

open CategoryTheory Limits Idempotents Pretriangulated TensorProduct WebsterWilliamson

namespace Supplements.WebsterWilliamson

/-- If the third map of a distinguished triangle is a direct summand of that of another one, then so
is its middle term. -/
theorem nonempty_retract_obj₂ {K : Type*} [Category* K] [HasZeroObject K] [HasShift K ℤ]
    [Preadditive K] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] {T T' : Triangle K}
    (hT : T ∈ distTriang K) (hT' : T' ∈ distTriang K) (r : RetractArrow T.mor₃ T'.mor₃) :
    Nonempty (Retract T.obj₂ T'.obj₂) := by
  obtain ⟨a₁, ha₁⟩ := (shiftFunctor K (1 : ℤ)).map_surjective r.i.right
  obtain ⟨b₁, hb₁⟩ := (shiftFunctor K (1 : ℤ)).map_surjective r.r.right
  obtain ⟨a₂, ha, ha'⟩ := complete_distinguished_triangle_morphism₂ _ _ hT hT' a₁ r.i.left
    ((congrArg (T.mor₃ ≫ ·) ha₁).trans r.i_w.symm)
  obtain ⟨b₂, hb, hb'⟩ := complete_distinguished_triangle_morphism₂ _ _ hT' hT b₁ r.r.left
    ((congrArg (T'.mor₃ ≫ ·) hb₁).trans r.r_w.symm)
  have h₁ : a₁ ≫ b₁ = 𝟙 _ := (shiftFunctor K (1 : ℤ)).map_injective (by
    rw [Functor.map_comp, ha₁, hb₁, CategoryTheory.Functor.map_id]
    exact r.retract_right)
  have h₃ : r.i.left ≫ r.r.left = 𝟙 T.obj₃ := r.retract_left
  let φ : T ⟶ T := ⟨𝟙 _, a₂ ≫ b₂, 𝟙 _, by rw [reassoc_of% ha, hb, reassoc_of% h₁, Category.id_comp],
    by rw [Category.comp_id, Category.assoc, ← hb', ← reassoc_of% ha', h₃, Category.comp_id],
    by rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]⟩
  have : IsIso (a₂ ≫ b₂) := isIso₂_of_isIso₁₃ φ hT hT (IsIso.id _) (IsIso.id _)
  exact ⟨a₂, b₂ ≫ inv (a₂ ≫ b₂), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

open WebsterWilliamson.ScalarExtension

variable {R A C : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A] [FaithfulSMul R A]
  [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C]

/-- Each map of the extension of scalars to an algebraic field extension is a direct summand of a
map of the category between powers of the same objects. -/
theorem exists_retractArrow_powers [HasFiniteBiproducts C] {X Y : ScalarExtension R A C}
    (f : X ⟶ Y) : ∃ (n : ℕ) (g : (⨁ fun _ : Fin n ↦ X.obj) ⟶ ⨁ fun _ : Fin n ↦ Y.obj),
      Nonempty (RetractArrow f ((of R A C).map g)) := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset f
  obtain ⟨n, N, b, c, hN, hbc, h⟩ := exists_matrix_smul_eq R (S.image Prod.fst)
  choose M hM₁ hM₂ using fun x : S ↦ h x.1.1 (Finset.mem_image_of_mem _ x.2)
  let u := Units.mk0 (algebraMap R A N) hN
  have hf : u • f = ∑ x : S, homMk (u * x.1.1) x.1.2 := by
    simp_rw [← smul_homMk, ← Finset.smul_sum]
    exact congrArg _ (hS.trans (Finset.sum_coe_sort S fun x ↦ x.1 ⊗ₜ x.2).symm)
  let g := ∑ x, matrixMap (M x) x.1.2
  have hg : (of R A C).map g = ∑ x, (of R A C).map (matrixMap (M x) x.1.2) :=
    Functor.map_sum _ _ _
  have h₁ : vecι X c ≫ (of R A C).map g = (u • f) ≫ vecι Y c := by
    rw [hg, hf, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun x _ ↦ vecι_comp_matrixMap c (M x) x.1.2 _ fun j ↦ by
      rw [hM₂, Algebra.smul_def, mul_assoc]; rfl
  have h₂ : (of R A C).map g ≫ vecπ Y b = vecπ X b ≫ (u • f) := by
    rw [hg, hf, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun x _ ↦ matrixMap_comp_vecπ b (M x) x.1.2 _ fun j ↦ by
      rw [hM₁, Algebra.smul_def, mul_assoc]; rfl
  have h₃ (X : ScalarExtension R A C) : vecι X c ≫ vecπ X b = 𝟙 X := by
    simp_rw [vecι_comp_vecπ, mul_comm, hbc, one_smul]
  refine ⟨n, g, ⟨Arrow.homMk (u⁻¹ • vecι X c) (vecι Y c) ?_,
    Arrow.homMk (u • vecπ X b) (vecπ Y b) ?_, ?_⟩⟩
  · refine (Linear.units_smul_comp _ _ _).trans ((congrArg _ h₁).trans ?_)
    rw [Linear.units_smul_comp, inv_smul_smul]
    rfl
  · exact (Linear.units_smul_comp _ _ _).trans ((Linear.comp_units_smul _ _ _).symm.trans h₂.symm)
  · ext
    · refine (Linear.units_smul_comp _ _ _).trans ((congrArg _
        (Linear.comp_units_smul _ _ _)).trans ?_)
      exact (inv_smul_smul _ _).trans (h₃ X)
    · exact h₃ Y

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [Linear R C] in
/-- A property that is closed under extensions passes to powers. -/
theorem prop_power (P : ObjectProperty C) [P.IsTriangulatedClosed₂] [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] {X : C} (hX : P X) (n : ℕ) : P (⨁ fun _ : Fin n ↦ X) := by
  have : P.IsClosedUnderBinaryProducts := ⟨by
    rintro X ⟨p⟩
    refine P.prop_of_iso ?_ (P.ext_of_isTriangulatedClosed₂ _
      (binaryProductTriangle_distinguished _ _)
      (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))
    exact IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit)⟩
  have : P.IsClosedUnderFiniteProducts := .mk'
  exact P.prop_of_isLimit_fan (biproduct.isLimit fun _ : Fin n ↦ X) fun _ ↦ hX

variable [∀ n : ℤ, (shiftFunctor C n).Linear R]

/-- **Extensions of direct summands.**  A property of the objects of the category that is closed
under extensions gives one of the direct summands after the extension of scalars. -/
theorem isTriangulatedClosed₂_retractClosure (P : ObjectProperty C) [P.IsTriangulatedClosed₂]
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] :
    (P.map (of R A C ⋙ toKaroubi _)).retractClosure.IsTriangulatedClosed₂ := by
  let F := of R A C ⋙ toKaroubi _
  refine .mk' fun T hT h₁ h₃ ↦ (ObjectProperty.retractClosure_le_iff _ _).2 ?_ _
    (ObjectProperty.extensionProduct_retractClosure_retractClosure_le _ _ _
      ⟨_, _, _, _, _, hT, h₁, h₃⟩)
  rintro X ⟨Y, Z, u, v, w, hT, ⟨L₁, h₁, ⟨e₁⟩⟩, ⟨L₃, h₃, ⟨e₃⟩⟩⟩
  let i₁ : Y⟦(1 : ℤ)⟧ ≅ F.obj (L₁⟦(1 : ℤ)⟧) :=
    (shiftFunctor _ (1 : ℤ)).mapIso e₁.symm ≪≫ (F.commShiftIso (1 : ℤ)).symm.app L₁
  obtain ⟨f, hf⟩ := (toKaroubi (ScalarExtension R A C)).map_surjective (e₃.hom ≫ w ≫ i₁.hom)
  obtain ⟨n, g, ⟨r⟩⟩ := exists_retractArrow_powers f
  let s := (shiftFunctor C (1 : ℤ)).mapBiproduct fun _ : Fin n ↦ L₁
  obtain ⟨L₂, h₂, a, b, hU⟩ := P.distinguished_cocone_triangle₂ (g ≫ s.inv) (prop_power P h₁ n)
    (prop_power P h₃ n)
  have r₁ : RetractArrow w ((toKaroubi (ScalarExtension R A C)).map f) :=
    .ofIso (Arrow.isoMk e₃.symm i₁ (by rw [hf]; simp))
  have r₂ : RetractArrow (F.map g) (F.mapTriangle.obj (.mk a b (g ≫ s.inv))).mor₃ :=
    .ofIso (Arrow.isoMk (Iso.refl _) (F.mapIso s.symm ≪≫ (F.commShiftIso (1 : ℤ)).app _)
      ((Category.id_comp _).trans ((congrArg (· ≫ _) (F.map_comp g s.inv)).trans
        (Category.assoc _ _ _))))
  obtain ⟨r'⟩ := nonempty_retract_obj₂ hT (F.map_distinguished _ hU)
    (r₁.trans ((r.map (toKaroubi _)).trans r₂))
  exact ⟨_, P.prop_map_obj F h₂, ⟨r'⟩⟩

end Supplements.WebsterWilliamson
