/-
The centre of a Deligne product of indecomposable multifusion categories.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.KongZheng.ProductCentre.Diagonal
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim

/-!
# The centre of a Deligne product of multifusion categories

Let a monoidal functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two multifusion
categories over an algebraically closed field, and let `U`, `V` be simple summands of the unit
objects whose columns meet every component. Then every component of the unit object of `E` is the
image of a pair of components, so the column of the simple summand `T (U, V)` meets every
component of `E`. In characteristic zero the centre of `E` is therefore the centre of a fusion
category that is the Deligne product of the diagonal components of `U` and `V`, and its
Frobenius–Perron dimension is the product of those of the two centres.

* `TensorCat.IsDeligneProduct.exists_unitComponent_eq_prod`: the components of `E`.
* `TensorCat.IsDeligneProduct.exists_mem_prodRetract`: the column of `T (U, V)`.
* `TensorCat.IsDeligneProduct.FPdimCat_center_eq_mul`: the dimension of the centre.
* `TensorCat.IsDeligneProduct.FPdimCat_center_eq_mul_of_isIndecomposable`: the same for two
  indecomposable multifusion categories.
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorCat

/-- The endomorphism made by a monoidal functor of a composite is the composite. -/
theorem mapUnitEnd_comp {C : Type u₁} [Category.{v} C] [MonoidalCategory C] {E : Type u₃}
    [Category.{v} E] [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal] (p q : 𝟙_ C ⟶ 𝟙_ C) :
    mapUnitEnd F p ≫ mapUnitEnd F q = mapUnitEnd F (p ≫ q) := by
  simp only [mapUnitEnd, Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.map_comp]

namespace IsDeligneProduct

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultifusion k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T)

include hT in
/-- The components of the unit object of a Deligne product are the images of the pairs of
components of the two unit objects. -/
theorem exists_unitComponent_eq_prod (c : UnitComponent E) :
    ∃ (a : UnitComponent C) (b : UnitComponent D),
      c.idem = mapUnitEnd T (Prod.mkHom a.idem b.idem) := by
  classical
  have := hT.isMultifusion
  obtain ⟨n, cC, -, hC, -⟩ := exists_fin_unitComponent k (C := C)
  obtain ⟨m, cD, -, hD, -⟩ := exists_fin_unitComponent k (C := D)
  let t : Fin n → Fin m → (𝟙_ E ⟶ 𝟙_ E) := fun a b =>
    mapUnitEnd T (Prod.mkHom (cC a).idem (cD b).idem)
  have hsum : ∑ a, ∑ b, t a b = 𝟙 (𝟙_ E) := by
    have h := hT.map_sum_sum (T := T) Finset.univ Finset.univ (fun a => (cC a).idem)
      (fun b => (cD b).idem)
    rw [hC, hD] at h
    replace h := (T.map_id (𝟙_ C, 𝟙_ D)).symm.trans h
    calc ∑ a, ∑ b, t a b
        = ε T ≫ (∑ a, ∑ b, T.map (Prod.mkHom (cC a).idem (cD b).idem)) ≫ η T := by
          simp only [t, mapUnitEnd, Preadditive.comp_sum, Preadditive.sum_comp]
      _ = ε T ≫ η T := by rw [← h]; exact congrArg (ε T ≫ ·) (Category.id_comp (η T))
      _ = 𝟙 _ := Functor.Monoidal.ε_η T
  obtain ⟨a, b, hab⟩ : ∃ a b, c.idem ≫ t a b ≠ 0 := by
    by_contra! h
    apply c.idem_ne_zero
    rw [← Category.comp_id c.idem, ← hsum]
    simp only [Preadditive.comp_sum, h, Finset.sum_const_zero]
  refine ⟨cC a, cD b, ?_⟩
  have htt : t a b ≫ t a b = t a b := by
    rw [mapUnitEnd_comp]
    exact congrArg (mapUnitEnd T)
      (Prod.hom_ext (cC a).idem_comp_idem (cD b).idem_comp_idem)
  have hct : c.idem ≫ t a b = c.idem :=
    (c.idem_comp_eq_zero_or_eq _ htt).resolve_left hab
  -- the image of the pair of components is a simple summand
  let R : Retract (cC a).obj (𝟙_ C) := ⟨(cC a).ι, (cC a).π, (cC a).ι_comp_π⟩
  let S : Retract (cD b).obj (𝟙_ D) := ⟨(cD b).ι, (cD b).π, (cD b).ι_comp_π⟩
  have hW : (prodRetract T R S).r ≫ (prodRetract T R S).i = t a b := by
    rw [prodRetract_idem]
    exact congrArg (mapUnitEnd T) (Prod.hom_ext (cC a).π_comp_ι (cD b).π_comp_ι)
  have : Simple (cC a).obj := (cC a).simple_obj k
  have : Simple (cD b).obj := (cD b).simple_obj k
  have : Simple (T.obj ((cC a).obj, (cD b).obj)) := hT.simple_obj_multifusion
  obtain ⟨s, hs⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k
    (T.obj ((cC a).obj, (cD b).obj)) inferInstance
    ((prodRetract T R S).i ≫ c.idem ≫ (prodRetract T R S).r)
  have hcs : c.idem = s • t a b := by
    have h := congrArg (fun f => (prodRetract T R S).r ≫ f ≫ (prodRetract T R S).i) hs
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Category.id_comp] at h
    rw [hW, ← Category.assoc _ _ (_ ≫ _), hW, hct, unit_end_comm] at h
    exact hct.symm.trans h
  have hs2 : (s * s) • t a b = s • t a b := by
    conv_rhs => rw [← hcs, ← c.idem_comp_idem, hcs, Linear.smul_comp, Linear.comp_smul, htt]
    rw [smul_smul]
  have hs0 : s ≠ 0 := fun h => c.idem_ne_zero (by rw [hcs, h, zero_smul])
  have ht0 : t a b ≠ 0 := fun h => hab (by rw [h, comp_zero])
  rw [hcs, (mul_eq_left₀ hs0).1 (smul_left_injective k ht0 hs2), one_smul]

include hT in
/-- If the columns of `U` and `V` meet every component, so does the column of `T (U, V)`. -/
theorem exists_mem_prodRetract {U : C} (R : Retract U (𝟙_ C)) {V : D} (S : Retract V (𝟙_ D))
    (hR : ∀ c : UnitComponent C, ∃ X, componentSubcategory c.idem (R.r ≫ R.i) X ∧ ¬ IsZero X)
    (hS : ∀ c : UnitComponent D, ∃ Y, componentSubcategory c.idem (S.r ≫ S.i) Y ∧ ¬ IsZero Y)
    (c : UnitComponent E) :
    ∃ Z, componentSubcategory c.idem ((prodRetract T R S).r ≫ (prodRetract T R S).i) Z ∧
      ¬ IsZero Z := by
  obtain ⟨a, b, hc⟩ := hT.exists_unitComponent_eq_prod c
  obtain ⟨X, hX, hX0⟩ := hR a
  obtain ⟨Y, hY, hY0⟩ := hS b
  refine ⟨T.obj (X, Y), ?_, fun h => ?_⟩
  · rw [hc, prodRetract_idem]
    exact componentSubcategory_map T (componentSubcategory_prodMk hX hY)
  · rw [IsZero.iff_id_eq_zero] at h hX0 hY0
    exact hT.id_ne_zero hX0 hY0 h

variable [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D]
  [MonoidalLinear k D] [MonoidalPreadditive E] [MonoidalLinear k E]
  [IsFusion k (DrinfeldCenter C)] [IsFusion k (DrinfeldCenter D)] [IsFusion k (DrinfeldCenter E)]

include hT in
/-- **The dimension of the centre of a Deligne product of connected multifusion categories is
the product of the dimensions of the centres.** -/
theorem FPdimCat_center_eq_mul {U : C} [Simple U] (R : Retract U (𝟙_ C)) {V : D} [Simple V]
    (S : Retract V (𝟙_ D))
    (hR : ∀ c : UnitComponent C, ∃ X, componentSubcategory c.idem (R.r ≫ R.i) X ∧ ¬ IsZero X)
    (hS : ∀ c : UnitComponent D, ∃ Y, componentSubcategory c.idem (S.r ≫ S.i) Y ∧ ¬ IsZero Y) :
    FPdimCat k (DrinfeldCenter E) =
      FPdimCat k (DrinfeldCenter C) * FPdimCat k (DrinfeldCenter D) := by
  have := hT.isMultifusion
  have hW : Simple (T.obj (U, V)) := hT.simple_obj_multifusion
  have hE := hT.exists_mem_prodRetract R S hR hS
  have hfR : IsFusion k (Column.Diag R) := isFusion_component k R inferInstance
  have hfS : IsFusion k (Column.Diag S) := isFusion_component k S inferInstance
  have hfW : IsFusion k (Column.Diag (prodRetract T R S)) :=
    isFusion_component k (prodRetract T R S) hW
  let _ : RigidCategory (Column.Diag R) := IsMultitensor.rigidCategory k _
  let _ : RigidCategory (Column.Diag S) := IsMultitensor.rigidCategory k _
  let _ : RigidCategory (Column.Diag (prodRetract T R S)) := IsMultitensor.rigidCategory k _
  have : IsFusion k (DrinfeldCenter (Column.Diag R)) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k (DrinfeldCenter (Column.Diag S)) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k (DrinfeldCenter (Column.Diag (prodRetract T R S))) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  rw [FPdimCat_eq_of_isTensorEquivalent k
      (Column.isBraidedEquivalent_center_diag k _ hE).isTensorEquivalent,
    FPdimCat_eq_of_isTensorEquivalent k
      (Column.isBraidedEquivalent_center_diag k R hR).isTensorEquivalent,
    FPdimCat_eq_of_isTensorEquivalent k
      (Column.isBraidedEquivalent_center_diag k S hS).isTensorEquivalent,
    DrinfeldCenter.FPdimCat_eq_sq, DrinfeldCenter.FPdimCat_eq_sq, DrinfeldCenter.FPdimCat_eq_sq,
    (hT.isDeligneProduct_diagProd R S).FPdimCat_eq_mul, mul_pow]

include hT in
/-- The dimension of the centre of a Deligne product of two indecomposable multifusion
categories is the product of the dimensions of the centres. -/
theorem FPdimCat_center_eq_mul_of_isIndecomposable
    (hC : MonoidalCategory.IsIndecomposable C) (hD : MonoidalCategory.IsIndecomposable D) :
    FPdimCat k (DrinfeldCenter E) =
      FPdimCat k (DrinfeldCenter C) * FPdimCat k (DrinfeldCenter D) := by
  obtain ⟨U, R, hU⟩ := exists_simple_retract_unit k hC.1
  obtain ⟨V, S, hV⟩ := exists_simple_retract_unit k hD.1
  exact hT.FPdimCat_center_eq_mul R S (Column.exists_mem_of_isIndecomposable k R hC)
    (Column.exists_mem_of_isIndecomposable k S hD)

end IsDeligneProduct

end TensorCat
