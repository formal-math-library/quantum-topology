import Canon.Other.Proofs.Lemmas.Category.FusionBases.Basic
import Canon.Other.Proofs.Lemmas.Category.GradedVect

/-!
# The standard bases of a category of 6j-symbols

In the category of a system of 6j-symbols the lines have evident bases of their fusion spaces,
and their 6j-symbols are those of the system.
-/

open CategoryTheory MonoidalCategory

namespace Canon.FusionBases

universe v u

open GradedVect (matrix homMk)

variable {k : Type v} [Field k] {L : Type u} (S : FusionSymbols k L)

open scoped Classical in
/-- The inclusion of the line `z` into the product of the lines `x` and `y`. -/
noncomputable def standardIncl (x y z : L) :
    (GradedVect.single z : GradedVect k L) ⟶
      S.tensor (GradedVect.single x) (GradedVect.single y) :=
  homMk (fun _ a => if a.2.1 = z then 1 else 0) fun _ _ h => if_neg fun e => h e.symm

open scoped Classical in
/-- The projection of the product of the lines `x` and `y` to the line `z`. -/
noncomputable def standardProj (x y z : L) :
    S.tensor (GradedVect.single x) (GradedVect.single y) ⟶
      (GradedVect.single z : GradedVect k L) :=
  homMk (fun a _ => if a.2.1 = z then 1 else 0) fun _ _ h => if_neg fun e => h e

theorem standardIncl_proj {x y z : L} (hz : z ∈ S.fusion x y) :
    standardIncl S x y z ≫ standardProj S x y z = 𝟙 _ := by
  classical
  ext s t
  rw [GradedVect.matrix_comp, GradedVect.matrix_id_apply, if_pos (Subsingleton.elim s t),
    Matrix.mul_apply]
  simp only [standardIncl, standardProj, GradedVect.matrix_homMk]
  rw [FusionSymbols.sum_tensor_index (S := S) (X := GradedVect.single x) (Y := GradedVect.single y)
    fun _ _ q => (if q = z then (1 : k) else 0) * if q = z then 1 else 0]
  simp [hz]

theorem standard_total (x y : L) :
    ∑ z ∈ S.fusion x y, standardProj S x y z ≫ standardIncl S x y z =
      𝟙 (S.tensor (GradedVect.single x) (GradedVect.single y)) := by
  classical
  ext a b
  rw [GradedVect.matrix_sum, Matrix.sum_apply, FusionSymbols.matrix_id_tensor]
  simp only [GradedVect.matrix_comp, Matrix.mul_apply, standardIncl, standardProj,
    GradedVect.matrix_homMk, Finset.univ_unique, Finset.sum_singleton, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos a.2.2, eq_comm (a := b.2.1)]
  refine if_congr ?_ rfl rfl
  exact ⟨fun h => ⟨trivial, trivial, h⟩, fun h => h.2.2⟩

/-- The standard bases of the category of a system of 6j-symbols. -/
@[simps obj]
noncomputable def standard : FusionBases k S.Cat S.fusion S.unit where
  obj x := (GradedVect.single x : GradedVect k L)
  incl := standardIncl S
  proj := standardProj S
  isSplittingFamily := GradedVect.isSplittingFamily_single
  incl_proj _ _ _ hz := standardIncl_proj S hz
  total := standard_total S
  unitIso := Iso.refl _
  incl_unit_left x := by
    classical
    change standardIncl S S.unit x x ≫ S.tensorMap (𝟙 _) (𝟙 _) ≫ S.leftUnitorHom _ =
      𝟙 (GradedVect.single x : GradedVect k L)
    rw [S.tensorMap_id, Category.id_comp]
    ext s t
    rw [GradedVect.matrix_comp, GradedVect.matrix_id_apply, if_pos (Subsingleton.elim s t),
      Matrix.mul_apply]
    simp only [standardIncl, FusionSymbols.leftUnitorHom, GradedVect.matrix_homMk, if_true, mul_one]
    rw [FusionSymbols.sum_tensor_index (S := S) (X := GradedVect.single S.unit)
      (Y := GradedVect.single x)
      fun _ _ q => if q = x then (1 : k) else 0]
    simp [S.unit_fusion]
  incl_unit_right x := by
    classical
    change standardIncl S x S.unit x ≫ S.tensorMap (𝟙 _) (𝟙 _) ≫ S.rightUnitorHom _ =
      𝟙 (GradedVect.single x : GradedVect k L)
    rw [S.tensorMap_id, Category.id_comp]
    ext s t
    rw [GradedVect.matrix_comp, GradedVect.matrix_id_apply, if_pos (Subsingleton.elim s t),
      Matrix.mul_apply]
    simp only [standardIncl, FusionSymbols.rightUnitorHom, GradedVect.matrix_homMk, if_true,
      mul_one]
    rw [FusionSymbols.sum_tensor_index (S := S) (X := GradedVect.single x)
      (Y := GradedVect.single S.unit)
      fun _ _ q => if q = x then (1 : k) else 0]
    simp [S.fusion_unit]

open scoped Classical in
theorem matrix_standard_inclLeft (x y z w p : L) (s : PUnit.{u + 1})
    (a : (S.tensor (S.tensor (GradedVect.single x : GradedVect k L) (GradedVect.single y))
      (GradedVect.single z)).Index) :
    matrix (standardIncl S p z w ≫ S.tensorMap (standardIncl S x y p) (𝟙 _)) s a =
      if a.1.1.2.1 = p ∧ a.2.1 = w then 1 else 0 := by
  rw [GradedVect.matrix_comp, Matrix.mul_apply]
  simp only [standardIncl, FusionSymbols.tensorMap, GradedVect.matrix_homMk,
    GradedVect.matrix_id_apply, if_true, mul_one]
  rw [FusionSymbols.sum_tensor_index (S := S) (X := GradedVect.single p) (Y := GradedVect.single z)
    fun _ _ q => (if q = w then (1 : k) else 0) *
      if q = a.2.1 then (if a.1.1.2.1 = p then 1 else 0) else 0]
  simp only [Finset.univ_unique, Finset.sum_singleton, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq']
  have ha : a.2.1 ∈ S.fusion a.1.1.2.1 z := a.2.2
  by_cases h₁ : a.1.1.2.1 = p
  · by_cases h₂ : a.2.1 = w
    · rw [h₁] at ha
      simp [h₁, ← h₂, ha]
    · simp [h₁, h₂, Ne.symm h₂]
  · simp [h₁]

open scoped Classical in
theorem matrix_standard_projRight (x y z w q : L)
    (b : (S.tensor (GradedVect.single x : GradedVect k L)
      (S.tensor (GradedVect.single y) (GradedVect.single z))).Index) (t : PUnit.{u + 1}) :
    matrix (S.tensorMap (𝟙 _) (standardProj S y z q) ≫ standardProj S x q w) b t =
      if b.1.2.2.1 = q ∧ b.2.1 = w then 1 else 0 := by
  rw [GradedVect.matrix_comp, Matrix.mul_apply]
  simp only [standardProj, FusionSymbols.tensorMap, GradedVect.matrix_homMk,
    GradedVect.matrix_id_apply, if_true, one_mul]
  rw [FusionSymbols.sum_tensor_index (S := S) (X := GradedVect.single x) (Y := GradedVect.single q)
    fun _ _ r => (if b.2.1 = r then (if b.1.2.2.1 = q then (1 : k) else 0) else 0) *
      if r = w then 1 else 0]
  simp only [Finset.univ_unique, Finset.sum_singleton, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  have hb : b.2.1 ∈ S.fusion x b.1.2.2.1 := b.2.2
  by_cases h₁ : b.1.2.2.1 = q
  · by_cases h₂ : b.2.1 = w
    · rw [h₁] at hb
      simp [h₁, ← h₂, hb]
    · simp [h₁, h₂]
  · simp [h₁]

theorem symbol_standard (x y z w p q : L) :
    (standard S).symbol x y z w p q = S.F x y z w p q := by
  classical
  by_cases h : p ∈ S.fusion x y ∧ w ∈ S.fusion p z ∧ q ∈ S.fusion y z ∧ w ∈ S.fusion x q
  · obtain ⟨hp, hpw, hq, hqw⟩ := h
    refine GradedVect.isSplittingFamily_single.eq_of_smul_id_eq (i := w) ?_
    refine ((standard S).inclLeft_projRight (p := p) hq hqw).symm.trans ?_
    let u : S.tensor (S.tensor (GradedVect.single x : GradedVect k L) (GradedVect.single y))
        (GradedVect.single z) ⟶ S.tensor (GradedVect.single x)
          (S.tensor (GradedVect.single y) (GradedVect.single z)) := S.associatorHom _ _ _
    change (standardIncl S p z w ≫ S.tensorMap (standardIncl S x y p) (𝟙 _)) ≫ u ≫
      (S.tensorMap (𝟙 _) (standardProj S y z q) ≫ standardProj S x q w) =
        S.F x y z w p q • 𝟙 (GradedVect.single w : GradedVect k L)
    ext s t
    rw [GradedVect.matrix_smul, Matrix.smul_apply, GradedVect.matrix_id_apply,
      if_pos (Subsingleton.elim s t), GradedVect.matrix_comp _ (u ≫ _), GradedVect.matrix_comp u,
      Matrix.mul_apply]
    have ha : ∀ a, matrix (standardIncl S p z w ≫ S.tensorMap (standardIncl S x y p) (𝟙 _)) s a =
        if a = ⟨(⟨(PUnit.unit, PUnit.unit), p, hp⟩, PUnit.unit), w, hpw⟩ then (1 : k) else 0 := by
      intro a
      rw [matrix_standard_inclLeft S x y z w p]
      refine if_congr ⟨fun e => ?_, fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩ rfl rfl
      exact FusionSymbols.tensor_index_ext.2 ⟨FusionSymbols.tensor_index_ext.2
        ⟨rfl, rfl, e.1⟩, Subsingleton.elim _ _, e.2⟩
    have hb : ∀ b, matrix (S.tensorMap (𝟙 _) (standardProj S y z q) ≫ standardProj S x q w) b t =
        if b = ⟨(PUnit.unit, ⟨(PUnit.unit, PUnit.unit), q, hq⟩), w, hqw⟩ then (1 : k) else 0 := by
      intro b
      rw [matrix_standard_projRight S x y z w q]
      refine if_congr ⟨fun e => ?_, fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩ rfl rfl
      exact FusionSymbols.tensor_index_ext.2 ⟨Subsingleton.elim _ _,
        FusionSymbols.tensor_index_ext.2 ⟨rfl, rfl, e.1⟩, e.2⟩
    simp only [ha, Matrix.mul_apply, hb, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [u, FusionSymbols.associatorHom]
  · rw [(standard S).symbol_eq_zero _ _ _ _ _ _ h, S.F_eq_zero _ _ _ _ _ _ h]

end Canon.FusionBases
