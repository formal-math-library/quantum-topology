/-
Differential graded categories as A∞ categories of intervals.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Category
import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Differential graded categories

A differential graded category gives an A∞ `1`-category whose complexes of morphisms do not depend
on the interval.

## Main results

* `PLBlob.AInfinityCategory.exists_of_enriched`: the A∞ `1`-category of a differential graded
  category.
* `PLBlob.AInfinityCategory.exists_unit`: all complexes of morphisms may be the unit complex.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace PLBlob

namespace GluingMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {F G : C}

/-- Gluing a right unit on above is the identity. -/
theorem padAbove_const {m : F ⊗ G ⟶ F} {u : 𝟙_ C ⟶ G} (h : (ρ_ F).inv ≫ F ◁ u ≫ m = 𝟙 F)
    {a b c : ℝ} (hab : a < b) (hbc : b ≤ c) :
    padAbove (F := (Functor.const OneBall).obj F) (G := (Functor.const OneBall).obj G)
      (fun _ _ _ _ _ => m) (fun _ => u) hab hbc = 𝟙 F := by
  rw [padAbove]
  split_ifs
  exacts [h, rfl]

/-- Gluing a left unit on below is the identity. -/
theorem padBelow_const {m : G ⊗ F ⟶ F} {u : 𝟙_ C ⟶ G} (h : (λ_ F).inv ≫ u ▷ F ≫ m = 𝟙 F)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) :
    padBelow (F := (Functor.const OneBall).obj F) (G := (Functor.const OneBall).obj G)
      (fun _ _ _ _ _ => m) (fun _ => u) hab hbc = 𝟙 F := by
  rw [padBelow]
  split_ifs
  exacts [h, rfl]

/-- Gluing maps that do not depend on the intervals are natural. -/
theorem isNatural_const {H : C} (m : F ⊗ G ⟶ H) :
    IsNatural (F := (Functor.const OneBall).obj F) (G := (Functor.const OneBall).obj G)
      (H := (Functor.const OneBall).obj H) fun _ _ _ _ _ => m := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact (Category.comp_id _).trans (by simp)

end GluingMap

variable {K : Type w} [CommRing K]

/-- A differential graded category gives an A∞ `1`-category whose complexes of morphisms do not
depend on the interval. -/
theorem AInfinityCategory.exists_of_enriched (C : Type)
    [EnrichedCategory (ChainComplex (ModuleCat.{w} K) ℕ) C] :
    ∃ A : AInfinityCategory fun x y : C => (Functor.const OneBall).obj
      (x ⟶[ChainComplex (ModuleCat.{w} K) ℕ] y),
      (A.comp = fun x y z _ _ _ _ _ => eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z) ∧
        A.product = fun x _ => eId (ChainComplex (ModuleCat.{w} K) ℕ) x := by
  refine exists_of_homotopy _ (fun x y z => ?_) (fun x y z t _ _ _ _ _ _ _ => ?_) _
    (fun _ _ _ _ => Category.comp_id _) (fun x _ _ _ _ _ => ?_) fun x y a b ha hab hb f => ?_
  · exact GluingMap.isNatural_const (eComp (ChainComplex (ModuleCat.{w} K) ℕ) x y z)
  · exact (e_assoc' _ x y z t).symm
  · rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
    exact (congrArg _ (e_id_comp _ x x)).trans (Category.comp_id _)
  · exact ⟨.ofEq ((Category.id_comp _).trans
      ((congrArg₂ _ (GluingMap.padAbove_const (e_comp_id _ x y) hab hb)
        (GluingMap.padBelow_const (e_id_comp _ x y) ha _)).trans (Category.comp_id _)))⟩

variable (K) in
/-- There is an A∞ `1`-category with any given objects in which all complexes of morphisms are the
unit complex. -/
theorem AInfinityCategory.exists_unit (Obj : Type) :
    ∃ A : AInfinityCategory fun _ _ : Obj =>
        (Functor.const OneBall).obj (𝟙_ (ChainComplex (ModuleCat.{w} K) ℕ)),
      (A.comp = fun _ _ _ _ _ _ _ _ => (λ_ _).hom) ∧ A.product = fun _ _ => 𝟙 _ :=
  let : EnrichedCategory (ChainComplex (ModuleCat.{w} K) ℕ) Obj :=
    { Hom _ _ := 𝟙_ _
      id _ := 𝟙 _
      comp _ _ _ := (λ_ _).hom
      id_comp _ _ := by simp
      comp_id _ _ := by simp [unitors_equal]
      assoc _ _ _ _ := by simp [unitors_equal] }
  exists_of_enriched Obj

end PLBlob

end
