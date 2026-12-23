/-
The objects of the Young diagrams in a Hecke tower, and the Pieri rule.
-/
import Canon.Lemmas.Published5.HeckeTower
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The objects of a Hecke tower

Let `H` be a Hecke tower with at most `n` rows on an object `X` of an idempotent complete linear
monoidal category, and `H.obj μ` the object of a Young diagram `μ`.

* `Published5.KazhdanWenzl.HeckeTower.nonempty_obj_iso`: every standard tableau of shape `μ` and
  every splitting of its path idempotent gives the same object, up to isomorphism.
* `Published5.KazhdanWenzl.HeckeTower.isZero_obj_iff`: the object of `μ` is zero exactly when `μ`
  has more than `n` rows.
* `Published5.KazhdanWenzl.HeckeTower.exists_obj_eq_smul_id`, `eq_zero_of_ne`: the endomorphisms of
  the object of `μ` are scalars, and there are no morphisms between the objects of two diagrams
  with the same number of cells.
* `Published5.KazhdanWenzl.HeckeTower.nonempty_obj_tensor_iso`: the **Pieri rule**, the product of
  the object of `μ` with `X` is the direct sum of the objects of the diagrams with at most `n` rows
  that have one cell more.
-/

namespace Published5.KazhdanWenzl

open CategoryTheory Limits MonoidalCategory BraidRep FrobeniusSchur HeckeAlgebraB.Seminormal

universe w v u

section Split

variable {C : Type u} [Category.{v} C] {P P' Y Y' : C}

/-- Equivalent idempotents have isomorphic images. -/
def retractIso (s : Retract Y P) (s' : Retract Y' P') (a : P ⟶ P') (b : P' ⟶ P)
    (h : a ≫ b = s.r ≫ s.i) (h' : b ≫ a = s'.r ≫ s'.i) : Y ≅ Y' where
  hom := s.i ≫ a ≫ s'.r
  inv := s'.i ≫ b ≫ s.r
  hom_inv_id := by
    have h1 : a ≫ (s'.r ≫ s'.i) ≫ b = (s.r ≫ s.i) ≫ s.r ≫ s.i := by
      rw [← h', ← h]
      simp only [Category.assoc]
    calc (s.i ≫ a ≫ s'.r) ≫ s'.i ≫ b ≫ s.r = s.i ≫ (a ≫ (s'.r ≫ s'.i) ≫ b) ≫ s.r := by
          simp only [Category.assoc]
      _ = 𝟙 Y := by
          rw [h1]
          simp
  inv_hom_id := by
    have h1 : b ≫ (s.r ≫ s.i) ≫ a = (s'.r ≫ s'.i) ≫ s'.r ≫ s'.i := by
      rw [← h', ← h]
      simp only [Category.assoc]
    calc (s'.i ≫ b ≫ s.r) ≫ s.i ≫ a ≫ s'.r = s'.i ≫ (b ≫ (s.r ≫ s.i) ≫ a) ≫ s'.r := by
          simp only [Category.assoc]
      _ = 𝟙 Y' := by
          rw [h1]
          simp

/-- The image of a sum of orthogonal idempotents is the direct sum of their images. -/
noncomputable def retractSumIso [Preadditive C] [HasFiniteBiproducts C] {J : Type} [Fintype J]
    {Z : J → C} (s : Retract Y P) (t : ∀ j, Retract (Z j) P)
    (h : s.r ≫ s.i = ∑ j, (t j).r ≫ (t j).i) (ho : ∀ i j, i ≠ j → (t i).i ≫ (t j).r = 0) :
    Y ≅ ⨁ Z where
  hom := biproduct.lift fun j => s.i ≫ (t j).r
  inv := biproduct.desc fun j => (t j).i ≫ s.r
  hom_inv_id := by
    have h1 : ∀ j, (s.i ≫ (t j).r) ≫ (t j).i ≫ s.r = s.i ≫ ((t j).r ≫ (t j).i) ≫ s.r := by simp
    rw [biproduct.lift_desc]
    simp only [h1, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← h]
    simp
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    have h1 : ((t i).i ≫ s.r) ≫ s.i ≫ (t j).r = (t i).i ≫ (s.r ≫ s.i) ≫ (t j).r := by simp
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, h1, h, Preadditive.sum_comp,
      Preadditive.comp_sum, Finset.sum_eq_single i]
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [ho i j hij, biproduct.ι_π_ne _ hij]
    · intro l _ hl
      simp only [Category.assoc]
      rw [← Category.assoc, ho i l hl.symm, zero_comp]
    · exact fun hi => absurd (Finset.mem_univ i) hi

end Split

namespace YoungGraph

open Quiver

/-- Every standard sequence of cells that forms a diagram with at most `n` rows comes from a path in
Young's graph. -/
theorem exists_cellSeq_eq {n m : ℕ} (U : YoungDiagram.Std m) (h : U.shape.colLen 0 ≤ n) :
    ∃ (μ : YoungGraph n) (t : Path (root n) μ) (ht : t.length = m), cellSeq t ht = U := by
  induction m with
  | zero => exact ⟨root n, .nil, rfl, Subsingleton.elim (α := YoungDiagram.Std 0) _ _⟩
  | succ m ih =>
    have hU := U.shape_trunc_covBy
    obtain ⟨μ, t, ht, h1⟩ := ih U.trunc (not_lt.1 fun hn => not_lt.2 h
      (YoungDiagram.mem_iff_lt_colLen.1 (hU.le (YoungDiagram.mem_iff_lt_colLen.2 hn))))
    have h2 : μ.diagram ⋖ U.shape := by
      rw [← shape_cellSeq t ht, h1]
      exact hU
    exact ⟨⟨U.shape, h⟩, t.cons ⟨h2⟩, congrArg (· + 1) ht,
      YoungDiagram.Std.ext_trunc_shape ((trunc_cellSeq_cons t ht _ _).trans h1)
        (shape_cellSeq _ _)⟩

end YoungGraph

namespace HeckeTower

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {q : k} {hq : IsGeneric q}
  {n : ℕ} {X : C} (H : HeckeTower hq n X)
  [IsIdempotentComplete C] {m : ℕ} {μ : YoungDiagram}

/-- Every splitting of the path idempotent of every standard tableau of shape `μ` is isomorphic to
the object of `μ`. -/
theorem nonempty_obj_iso (hμ : μ.card = m) (T : StandardYoungTableau μ) {Y : C}
    (s : Retract Y (tensorPow X m)) (hs : s.r ≫ s.i = H.hom m (matrixUnit hq.isUnit hμ T T)) :
    Nonempty (H.obj μ ≅ Y) := by
  subst hμ
  refine ⟨retractIso (H.retract μ) s (H.hom _ (matrixUnit hq.isUnit rfl T μ.rowReadingTableau))
    (H.hom _ (matrixUnit hq.isUnit rfl μ.rowReadingTableau T)) ?_ ?_⟩
  · rw [← H.hom_mul, matrixUnit_mul_matrixUnit hq, retract_r_comp_i]
  · rw [← H.hom_mul, matrixUnit_mul_matrixUnit hq, hs]

/-- The object of a Young diagram with `m` cells is a retract of the `m`-th tensor power, the image
of the path idempotent of any standard tableau of its shape. -/
theorem exists_retract_obj (hμ : μ.card = m) (T : StandardYoungTableau μ) :
    ∃ s : Retract (H.obj μ) (tensorPow X m), s.r ≫ s.i = H.hom m (matrixUnit hq.isUnit hμ T T) := by
  obtain ⟨Y, i, r, h, h'⟩ := IsIdempotentComplete.idempotents_split (tensorPow X m)
    (H.hom m (matrixUnit hq.isUnit hμ T T)) (by rw [← hom_mul, matrixUnit_mul_matrixUnit hq])
  obtain ⟨e⟩ := H.nonempty_obj_iso hμ T ⟨i, r, h⟩ h'
  exact ⟨⟨e.hom ≫ i, r ≫ e.inv, by simp [reassoc_of% h]⟩, by simpa using h'⟩

/-- The object of a Young diagram is zero exactly when the diagram has more than `n` rows. -/
theorem isZero_obj_iff : IsZero (H.obj μ) ↔ n < μ.colLen 0 := by
  rw [← H.hom_matrixUnit_self_eq_zero_iff rfl μ.rowReadingTableau, ← retract_r_comp_i]
  constructor
  · intro h
    rw [h.eq_zero_of_tgt (H.retract μ).r, zero_comp]
  · intro h
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have h1 : (H.retract μ).i ≫ ((H.retract μ).r ≫ (H.retract μ).i) ≫ (H.retract μ).r = 𝟙 _ := by
      simp
    rw [← h1, h, zero_comp, comp_zero]

/-- The inclusion of the object of a Young diagram, followed by its path idempotent. -/
theorem retract_i_comp_hom : (H.retract μ).i ≫
    H.hom μ.card (matrixUnit hq.isUnit rfl μ.rowReadingTableau μ.rowReadingTableau) =
      (H.retract μ).i := by
  rw [← retract_r_comp_i, Retract.retract_assoc]

/-- On the object of a row every generator of the Hecke algebra acts as `q`. -/
theorem retract_i_comp_hom_T_of_row (h : μ.colLen 0 ≤ 1) (i : Fin (μ.card - 1)) :
    (H.retract μ).i ≫ H.hom μ.card (HeckeAlgebraB.T (q - 1) q i) = q • (H.retract μ).i := by
  have h1 := congrArg (H.hom μ.card) (T_mul_matrixUnit_of_row hq rfl h μ.rowReadingTableau i)
  rw [H.hom_mul, map_smul] at h1
  rw [← H.retract_i_comp_hom, Category.assoc, h1]
  exact Linear.comp_smul _ _ _ _ _ _

/-- On the object of a column every generator of the Hecke algebra acts as `-1`. -/
theorem retract_i_comp_hom_T_of_column (h : μ.rowLen 0 ≤ 1) (i : Fin (μ.card - 1)) :
    (H.retract μ).i ≫ H.hom μ.card (HeckeAlgebraB.T (q - 1) q i) = -(H.retract μ).i := by
  have h1 := congrArg (H.hom μ.card) (T_mul_matrixUnit_of_column hq rfl h μ.rowReadingTableau i)
  rw [H.hom_mul, map_neg] at h1
  rw [← H.retract_i_comp_hom, Category.assoc, h1]
  exact Preadditive.comp_neg _ _

/-- Every endomorphism of the object of a Young diagram is a scalar. -/
theorem exists_obj_eq_smul_id (f : H.obj μ ⟶ H.obj μ) : ∃ c : k, f = c • 𝟙 (H.obj μ) := by
  obtain ⟨x, hx⟩ := H.surjective μ.card ((H.retract μ).r ≫ f ≫ (H.retract μ).i)
  obtain ⟨c, hc⟩ := exists_pathIdempotent_mul_mul_eq_smul hq
    (Tableau.cellSeq rfl μ.rowReadingTableau) x
  refine ⟨c, ?_⟩
  have h1 := congrArg (H.hom μ.card) hc
  rw [pathIdempotent_cellSeq, hom_mul, hom_mul, map_smul, ← retract_r_comp_i, hx] at h1
  have h2 : ∀ {P Y : C} (s : Retract Y P) (f : Y ⟶ Y),
      (s.r ≫ s.i) ≫ (s.r ≫ f ≫ s.i) ≫ s.r ≫ s.i = c • (s.r ≫ s.i) → f = c • 𝟙 Y := by
    intro P Y s f h
    have h3 := congrArg (fun g => s.i ≫ g ≫ s.r) h
    simpa using h3
  exact h2 _ f h1

/-- There are no morphisms between the objects of two different Young diagrams with the same number
of cells. -/
theorem eq_zero_of_ne {ν : YoungDiagram} (h : μ ≠ ν) (hμν : μ.card = ν.card)
    (f : H.obj μ ⟶ H.obj ν) : f = 0 := by
  obtain ⟨s, hs⟩ := H.exists_retract_obj hμν μ.rowReadingTableau
  obtain ⟨s', hs'⟩ := H.exists_retract_obj rfl ν.rowReadingTableau
  obtain ⟨x, hx⟩ := H.surjective ν.card (s.r ≫ f ≫ s'.i)
  have h1 := congrArg (H.hom ν.card) (pathIdempotent_mul_mul_of_shape_ne hq
    (U := Tableau.cellSeq rfl ν.rowReadingTableau) (V := Tableau.cellSeq hμν μ.rowReadingTableau)
    (by rw [Tableau.shape_cellSeq, Tableau.shape_cellSeq]; exact h.symm) x)
  rw [pathIdempotent_cellSeq, pathIdempotent_cellSeq, hom_mul, hom_mul, map_zero, ← hs, ← hs',
    hx] at h1
  have h3 := congrArg (fun g => s.i ≫ g ≫ s'.r) h1
  simpa using h3

/-- The object of the empty Young diagram is the unit object. -/
theorem nonempty_obj_bot_iso : Nonempty (H.obj ⊥ ≅ 𝟙_ C) := by
  obtain ⟨s, hs⟩ := H.exists_retract_obj (m := 0) YoungDiagram.card_bot
    (⊥ : YoungDiagram).rowReadingTableau
  rw [← pathIdempotent_cellSeq hq, pathIdempotent_eq_one hq zero_le_one, map_one] at hs
  exact ⟨⟨s.i, s.r, s.retract, hs⟩⟩

/-- The object of the Young diagram with one cell is `X`. -/
theorem nonempty_obj_cell_iso (hμ : μ.card = 1) : Nonempty (H.obj μ ≅ X) := by
  obtain ⟨s, hs⟩ := H.exists_retract_obj hμ μ.rowReadingTableau
  rw [← pathIdempotent_cellSeq hq, pathIdempotent_eq_one hq le_rfl, map_one] at hs
  exact ⟨(⟨s.i, s.r, s.retract, hs⟩ : H.obj μ ≅ X ⊗ 𝟙_ C) ≪≫ ρ_ X⟩

omit [Preadditive C] [IsIdempotentComplete C] in
/-- A retract of a tensor power, with one more factor on the right. -/
theorem exists_retract_tensor {Y : C} (s : Retract Y (tensorPow X m)) :
    ∃ s' : Retract (Y ⊗ X) (tensorPow X (m + 1)), s'.r ≫ s'.i = addStrand (s.r ≫ s.i) := by
  have key : ∀ {P Q : C} (e : P ⊗ X ≅ Q) (s : Retract Y P), ∃ s' : Retract (Y ⊗ X) Q,
      s'.r ≫ s'.i = e.inv ≫ (s.r ≫ s.i) ▷ X ≫ e.hom := by
    intro P Q e s
    refine ⟨⟨s.i ▷ X ≫ e.hom, e.inv ≫ s.r ▷ X, ?_⟩, by simp⟩
    rw [Category.assoc, e.hom_inv_id_assoc, ← comp_whiskerRight, s.retract, id_whiskerRight]
  exact key (tensorPowShift X m) s

/-- **The Pieri rule.** The product of the object of a Young diagram with `X` is the direct sum of
the objects of the Young diagrams with at most `n` rows that have one cell more. -/
theorem nonempty_obj_tensor_iso [HasFiniteBiproducts C]
    (μ : YoungGraph n) : Nonempty (H.obj μ.diagram ⊗ X ≅
      ⨁ fun e : Quiver.Star μ => H.obj e.1.diagram) := by
  have hU := Tableau.shape_cellSeq (μ := μ.diagram) rfl μ.diagram.rowReadingTableau
  obtain ⟨ν, t, ht, h⟩ := YoungGraph.exists_cellSeq_eq
    (Tableau.cellSeq rfl μ.diagram.rowReadingTableau) (hU.symm ▸ μ.colLen_le)
  obtain rfl : ν = μ := YoungGraph.ext (by rw [← YoungGraph.shape_cellSeq t ht, h, hU])
  obtain ⟨s, hs⟩ := exists_retract_tensor (H.retract ν.diagram)
  rw [retract_r_comp_i, ← pathIdempotent_cellSeq hq, ← h, H.addStrand_hom_pathIdempotent] at hs
  have hT : ∀ e : Quiver.Star ν, ∃ s : Retract (H.obj e.1.diagram)
      (tensorPow X (ν.diagram.card + 1)), s.r ≫ s.i = H.hom _ (pathIdempotent hq
        (YoungGraph.cellSeq (t.cons e.2) (congrArg (· + 1) ht))) := by
    intro e
    rw [← YoungGraph.shape_cellSeq (t.cons e.2) (congrArg (· + 1) ht)]
    exact H.exists_retract_obj _ _
  choose r hr using hT
  refine ⟨retractSumIso s r (hs.trans (Finset.sum_congr rfl fun e _ => (hr e).symm)) ?_⟩
  intro e e' hne
  have h1 : (r e).i ≫ ((r e).r ≫ (r e).i) ≫ ((r e').r ≫ (r e').i) ≫ (r e').r =
      (r e).i ≫ (r e').r := by simp
  have h2 : ((r e).r ≫ (r e).i) ≫ (r e').r ≫ (r e').i = 0 := by
    rw [hr, hr, ← H.hom_mul, pathIdempotent_mul_of_ne, map_zero]
    exact fun h3 => hne (YoungGraph.star_ext ((YoungGraph.shape_cellSeq (t.cons e.2) _).symm.trans
      ((congrArg YoungDiagram.Std.shape h3.symm).trans (YoungGraph.shape_cellSeq _ _))))
  rw [← h1, ← Category.assoc ((r e).r ≫ (r e).i), h2, zero_comp, comp_zero]

end HeckeTower

end Published5.KazhdanWenzl
