import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.TraceDual
import Canon.StatementNotions.WebsterWilliamson.ScalarExtension
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Retract

/-!
# The maps of an extension of scalars

Let `C` be a category that is linear over a ring `R`, and `A` a field that is algebraic over `R`. A
map of the extension of scalars of `C` to `A` has coefficients in a finite extension of the fraction
field of `R`. So it is a direct summand of a map of `C`, which is given by matrices.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_retractArrow`: each map of the extension of scalars is a
  direct summand of a map of `C`.
-/

open CategoryTheory Idempotents Limits TensorProduct

/-- Each map of an idempotent completion is a direct summand of a map of the category. -/
def WebsterWilliamson.Karoubi.retractArrow {C : Type*} [Category* C] {P Q : Karoubi C}
    (f : P ⟶ Q) : RetractArrow f ((toKaroubi C).map f.f) where
  i := Arrow.homMk P.decompId_i Q.decompId_i (by ext; simp)
  r := Arrow.homMk P.decompId_p Q.decompId_p (by ext; simp)
  retract := by
    ext
    · exact congrArg Karoubi.Hom.f P.decompId.symm
    · exact congrArg Karoubi.Hom.f Q.decompId.symm

namespace WebsterWilliamson.ScalarExtension

section

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C]

theorem homMk_smul {X Y : ScalarExtension R A C} (a : A) (r : R) (f : X.obj ⟶ Y.obj) :
    homMk a (r • f) = homMk (r • a) f :=
  (TensorProduct.smul_tmul r a f).symm

theorem homMk_sum {X Y : ScalarExtension R A C} {ι : Type*} (s : Finset ι) (a : A)
    (f : ι → (X.obj ⟶ Y.obj)) : homMk a (∑ i ∈ s, f i) = ∑ i ∈ s, homMk a (f i) :=
  TensorProduct.tmul_sum a s f

theorem sum_homMk {X Y : ScalarExtension R A C} {ι : Type*} (s : Finset ι) (a : ι → A)
    (f : X.obj ⟶ Y.obj) : homMk (∑ i ∈ s, a i) f = ∑ i ∈ s, homMk (a i) f :=
  TensorProduct.sum_tmul s a f

variable [HasFiniteBiproducts C] {n : ℕ}

/-- The map between powers of two objects that is given by a matrix and a map of the objects. -/
noncomputable def matrixMap {X Y : C} (M : Fin n → Fin n → R) (f : X ⟶ Y) :
    (⨁ fun _ : Fin n ↦ X) ⟶ ⨁ fun _ : Fin n ↦ Y :=
  ∑ j, ∑ l, M j l • (biproduct.π _ l ≫ f ≫ biproduct.ι _ j)

theorem ι_matrixMap {X Y : C} (M : Fin n → Fin n → R) (f : X ⟶ Y) (l : Fin n) :
    biproduct.ι _ l ≫ matrixMap M f =
      ∑ j, M j l • (f ≫ biproduct.ι (fun _ : Fin n ↦ Y) j) := by
  rw [matrixMap, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single l]
  · rw [Linear.comp_smul, biproduct.ι_π_self_assoc]
  · intro m _ hm
    rw [Linear.comp_smul, biproduct.ι_π_ne_assoc _ hm.symm, zero_comp, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ l)).elim

theorem matrixMap_π {X Y : C} (M : Fin n → Fin n → R) (f : X ⟶ Y) (j : Fin n) :
    matrixMap M f ≫ biproduct.π _ j = ∑ l, M j l • (biproduct.π _ l ≫ f) := by
  rw [matrixMap, Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Linear.smul_comp, Category.assoc, Category.assoc, biproduct.ι_π_self, Category.comp_id]
  · intro m _ hm
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Linear.smul_comp, Category.assoc, Category.assoc, biproduct.ι_π_ne _ hm, comp_zero,
      comp_zero, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

/-- The map from an object to a power of it that is given by a vector. -/
noncomputable def vecι (X : ScalarExtension R A C) (x : Fin n → A) :
    X ⟶ (of R A C).obj (⨁ fun _ : Fin n ↦ X.obj) :=
  ∑ l, homMk (x l) (biproduct.ι (fun _ : Fin n ↦ X.obj) l)

/-- The map from a power of an object to the object that is given by a vector. -/
noncomputable def vecπ (X : ScalarExtension R A C) (x : Fin n → A) :
    (of R A C).obj (⨁ fun _ : Fin n ↦ X.obj) ⟶ X :=
  ∑ l, homMk (x l) (biproduct.π (fun _ : Fin n ↦ X.obj) l)

theorem vecι_comp_matrixMap {X Y : ScalarExtension R A C} (x : Fin n → A) (M : Fin n → Fin n → R)
    (f : X.obj ⟶ Y.obj) (a : A) (h : ∀ j, ∑ l, M j l • x l = a * x j) :
    vecι X x ≫ (of R A C).map (matrixMap M f) = homMk a f ≫ vecι Y x := by
  rw [vecι, vecι, Preadditive.sum_comp, Preadditive.comp_sum]
  calc _ = ∑ l, ∑ j, homMk (Y := (of R A C).obj _) (M j l • x l)
          (f ≫ biproduct.ι (fun _ : Fin n ↦ Y.obj) j) := by
        refine Finset.sum_congr rfl fun l _ ↦ (homMk_comp_homMk _ _ _ _).trans ?_
        rw [mul_one, ι_matrixMap]
        exact (homMk_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ homMk_smul _ _ _)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (sum_homMk _ _ _).symm.trans ?_
        rw [h]
        exact (homMk_comp_homMk _ _ _ _).symm

theorem matrixMap_comp_vecπ {X Y : ScalarExtension R A C} (x : Fin n → A) (M : Fin n → Fin n → R)
    (f : X.obj ⟶ Y.obj) (a : A) (h : ∀ l, ∑ j, M j l • x j = a * x l) :
    (of R A C).map (matrixMap M f) ≫ vecπ Y x = vecπ X x ≫ homMk a f := by
  rw [vecπ, vecπ, Preadditive.sum_comp, Preadditive.comp_sum]
  calc _ = ∑ j, ∑ l, homMk (X := (of R A C).obj _) (M j l • x j)
          (biproduct.π (fun _ : Fin n ↦ X.obj) l ≫ f) := by
        refine Finset.sum_congr rfl fun j _ ↦ (homMk_comp_homMk _ _ _ _).trans ?_
        rw [one_mul, matrixMap_π]
        exact (homMk_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ homMk_smul _ _ _)
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ (sum_homMk _ _ _).symm.trans ?_
        rw [h, mul_comm]
        exact (homMk_comp_homMk _ _ _ _).symm

theorem vecι_comp_vecπ (X : ScalarExtension R A C) (x y : Fin n → A) :
    vecι X x ≫ vecπ X y = (∑ j, x j * y j) • 𝟙 X := by
  rw [vecι, vecπ, Preadditive.sum_comp, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single l]
  · refine (homMk_comp_homMk _ _ _ _).trans ?_
    rw [biproduct.ι_π_self]
    exact congrArg (homMk · (𝟙 X.obj)) (mul_one _).symm
  · intro m _ hm
    refine (homMk_comp_homMk _ _ _ _).trans ?_
    rw [biproduct.ι_π_ne _ hm.symm]
    exact TensorProduct.tmul_zero _ _
  · exact fun h ↦ (h (Finset.mem_univ l)).elim

end

/-- Each map of the extension of scalars to an algebraic field extension is a direct summand of a
map of the category. -/
theorem exists_retractArrow {R A C : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C]
    [HasFiniteBiproducts C] {X Y : ScalarExtension R A C} (f : X ⟶ Y) :
    ∃ (X' Y' : C) (g : X' ⟶ Y'), Nonempty (RetractArrow f ((of R A C).map g)) := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset f
  obtain ⟨n, N, b, c, hN, hbc, h⟩ := exists_matrix_smul_eq R (S.image Prod.fst)
  choose M hM₁ hM₂ using fun x : S ↦ h x.1.1 (Finset.mem_image_of_mem _ x.2)
  let N' := algebraMap R A N
  have hf : ∑ x : S, homMk (N' * x.1.1) x.1.2 = N' • f := by
    simp_rw [← smul_homMk, ← Finset.smul_sum]
    exact congrArg _ ((Finset.sum_coe_sort S fun x ↦ x.1 ⊗ₜ x.2).trans hS.symm)
  let g := ∑ x, matrixMap (M x) x.1.2
  have hg : (of R A C).map g = ∑ x, (of R A C).map (matrixMap (M x) x.1.2) :=
    Functor.map_sum _ _ _
  have h₁ : vecι X c ≫ (of R A C).map g = (N' • f) ≫ vecι Y c := by
    rw [hg, Preadditive.comp_sum, ← hf, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ vecι_comp_matrixMap c (M x) x.1.2 _ fun j ↦ ?_
    rw [hM₂, Algebra.smul_def, mul_assoc]
  have h₂ : (of R A C).map g ≫ vecπ Y b = vecπ X b ≫ (N' • f) := by
    rw [hg, Preadditive.sum_comp, ← hf, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun x _ ↦ matrixMap_comp_vecπ b (M x) x.1.2 _ fun j ↦ ?_
    rw [hM₁, Algebra.smul_def, mul_assoc]
  have h₃ (X : ScalarExtension R A C) : vecι X c ≫ vecπ X b = 𝟙 X := by
    simp_rw [vecι_comp_vecπ, mul_comm, hbc, one_smul]
  refine ⟨_, _, g, ⟨⟨Arrow.homMk (N'⁻¹ • vecι X c) (vecι Y c) ?_,
    Arrow.homMk (N' • vecπ X b) (vecπ Y b) ?_, ?_⟩⟩⟩
  · refine (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg _ h₁).trans ?_)
    rw [Linear.smul_comp, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rfl
  · refine (Linear.smul_comp _ _ _ _ _ _).trans ?_
    rw [← Linear.comp_smul]
    exact h₂.symm
  · ext
    · refine (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg _
        ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ (h₃ X)))).trans ?_)
      rw [smul_smul, inv_mul_cancel₀ hN, one_smul]
      rfl
    · exact h₃ Y

end WebsterWilliamson.ScalarExtension
