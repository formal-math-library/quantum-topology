import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TelescopeHomology
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Retracts of the terms of a telescope

A compact object of a triangulated category is a retract of a term of each sequence of which it is
the telescope.  An object that compact objects approximate, for a t-structure, has this property for
the sequences that are bounded below.

## Main results

* `SatakeTheory.MainEquivalence.exists_sigmaRestrict_eq`: maps to a coproduct that is bounded below
  factor through finitely many summands.
* `SatakeTheory.MainEquivalence.exists_comp_telescope_eq`: maps to a telescope factor through a term.
* `SatakeTheory.MainEquivalence.exists_retract_of_telescope`: a value of an exact functor is a retract
  of the value of a term.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Triangulated Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Maps to coproducts that are bounded below** factor through finitely many summands, if compact
objects approximate the source. -/
theorem exists_sigmaRestrict_eq (t : TStructure C) {M P N : C} {p : P ⟶ M} {q : M ⟶ N}
    {δ : N ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk p q δ ∈ distTriang C) (hP : factorsFiniteSums.{w} C P)
    {n : ℤ} (hN : t.le n N) {J : Type w} {Y : J → C} [HasCoproduct Y] (hY : t.ge (n + 1) (∐ Y))
    (f : M ⟶ ∐ Y) : ∃ s, f ≫ sigmaRestrict Y s = f := by
  obtain ⟨s, hs⟩ := hP Y (p ≫ f)
  refine ⟨s, sub_eq_zero.1 ?_⟩
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT (f ≫ sigmaRestrict Y s - f)
    ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 ((Category.assoc _ _ _).symm.trans hs)))
  exact hg.trans ((congrArg _ (t.zero_of_isLE_of_isGE g n (n + 1) (by lia) ⟨hN⟩ ⟨hY⟩)).trans
    comp_zero)

variable [HasCoproducts.{w} C] {W : ℕ → C} {s : ∀ n, W n ⟶ W (n + 1)} {Z : C}
  {a : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ Z}
  {b : Z ⟶ (∐ fun n : ULift.{w} ℕ => W n.down)⟦(1 : ℤ)⟧}

/-- **Maps to a telescope factor through a term**, if the maps to the coproduct of the terms factor
through finitely many summands. -/
theorem exists_comp_telescope_eq (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C) {M : C}
    (h₀ : ∀ f : M ⟶ ∐ fun n : ULift.{w} ℕ => W n.down, ∃ t, f ≫ sigmaRestrict _ t = f)
    (h₁ : ∀ f : M⟦(-1 : ℤ)⟧ ⟶ ∐ fun n : ULift.{w} ℕ => W n.down, ∃ t, f ≫ sigmaRestrict _ t = f)
    (f : M ⟶ Z) :
    ∃ n, ∃ g : M ⟶ W n, g ≫ Sigma.ι (fun n : ULift.{w} ℕ => W n.down) ⟨n⟩ ≫ a = f := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  -- the map lifts to the coproduct
  have hb : f ≫ b = 0 := by
    obtain ⟨g, hg⟩ := (shiftFunctor C (1 : ℤ)).map_surjective
      ((shiftNegShift M (1 : ℤ)).hom ≫ f ≫ b)
    have h2 : g ≫ telescopeMap W s = 0 := (shiftFunctor C (1 : ℤ)).map_injective (by
      rw [Functor.map_comp, hg, Functor.map_zero, Category.assoc, Category.assoc]
      exact (congrArg (_ ≫ f ≫ ·) (comp_distTriang_mor_zero₃₁ _ hT)).trans
        ((congrArg _ comp_zero).trans comp_zero))
    obtain ⟨t, ht⟩ := h₁ g
    have h3 : g = 0 := by
      rw [← ht, sigmaRestrict, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [← telescopeMap_telescopeTo W s n.down, Category.assoc, reassoc_of% h2, zero_comp]
    rw [← cancel_epi (shiftNegShift M (1 : ℤ)).hom, ← hg, h3, Functor.map_zero, comp_zero]
  obtain ⟨g, rfl⟩ : ∃ g : M ⟶ ∐ Y, f = g ≫ a := Triangle.coyoneda_exact₃ _ hT f hb
  obtain ⟨t, ht⟩ := h₀ g
  refine ⟨t.sup ULift.down, ∑ j ∈ t, g ≫ sigmaProj Y j ≫ stepTo W s j.down _, ?_⟩
  refine Eq.trans ?_ (congrArg (· ≫ a) ht)
  simp only [sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_congr rfl fun j hj => congrArg (g ≫ sigmaProj Y j ≫ ·)
    (CoarseFunctor.stepTo_ι_comp (comp_distTriang_mor_zero₁₂ _ hT) (Finset.le_sup hj))

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{w} D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]

/-- The image of a telescope under an exact functor that keeps coproducts. -/
theorem map_telescope_distinguished (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C) :
    Triangle.mk (Z := F.obj Z) (telescopeMap.{w} (fun n => F.obj (W n)) fun n => F.map (s n))
      ((PreservesCoproduct.iso F fun n : ULift.{w} ℕ => W n.down).inv ≫ F.map a)
      (F.map b ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫
        (shiftFunctor D (1 : ℤ)).map (PreservesCoproduct.iso F _).hom) ∈ distTriang D := by
  let e := PreservesCoproduct.iso F fun n : ULift.{w} ℕ => W n.down
  have he (n : ULift.{w} ℕ) : Sigma.ι (fun n : ULift.{w} ℕ => F.obj (W n.down)) n ≫ e.inv =
      F.map (Sigma.ι (fun n : ULift.{w} ℕ => W n.down) n) := by
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  have ht : telescopeMap.{w} (fun n => F.obj (W n)) (fun n => F.map (s n)) ≫ e.inv =
      e.inv ≫ F.map (telescopeMap W s) := by
    refine Sigma.hom_ext _ _ fun n => ?_
    rw [reassoc_of% he, ← F.map_comp, telescopeMap, telescopeMap, Sigma.ι_desc_assoc, Sigma.ι_desc,
      Preadditive.sub_comp, he, Category.assoc, he, F.map_sub, F.map_comp]
  let S := shiftFunctor D (1 : ℤ)
  refine isomorphic_distinguished _ (F.map_distinguished _ hT) _
    (Triangle.isoMk _ _ e.symm e.symm (Iso.refl _) ht (Category.comp_id _) ?_)
  change (F.map b ≫ _ ≫ S.map e.hom) ≫ S.map e.inv = 𝟙 _ ≫ F.map b ≫ _
  rw [Category.assoc, Category.assoc, ← S.map_comp, e.hom_inv_id, S.map_id, Category.comp_id,
    Category.id_comp]
  rfl

/-- Exact functors that keep coproducts keep telescopes. -/
theorem exists_telescope_map (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C) :
    ∃ p δ, Triangle.mk (Z := F.obj Z)
      (telescopeMap.{w} (fun n => F.obj (W n)) fun n => F.map (s n)) p δ ∈ distTriang D :=
  ⟨_, _, map_telescope_distinguished F hT⟩

/-- **Retracts of the terms of a telescope.**  If an exact functor is bounded below on the terms,
and compact objects approximate its value on the telescope, then this value is a retract of the
value of a term. -/
theorem exists_retract_of_telescope (hT : Triangle.mk (telescopeMap W s) a b ∈ distTriang C)
    (t : TStructure D) {n : ℤ} (hW : t.ge (n + 2) (∐ fun n : ULift.{w} ℕ => F.obj (W n.down)))
    {P N : D} {p : P ⟶ F.obj Z} {q : F.obj Z ⟶ N} {δ : N ⟶ P⟦(1 : ℤ)⟧}
    (hZ : Triangle.mk p q δ ∈ distTriang D) (hP : factorsFiniteSums.{w} D P) (hN : t.le n N) :
    ∃ n, Nonempty (Retract (F.obj Z) (F.obj (W n))) := by
  have : t.IsLE N n := ⟨hN⟩
  obtain ⟨a', b', hT'⟩ := exists_telescope_map F hT
  obtain ⟨m, g, hg⟩ := exists_comp_telescope_eq hT'
    (exists_sigmaRestrict_eq t hZ hP hN (t.ge_antitone (by lia) _ hW))
    (exists_sigmaRestrict_eq t (Triangle.shift_distinguished _ hZ (-1))
      ((factorsFiniteSums.{w} D).le_shift (-1 : ℤ) _ hP) (t.isLE_shift N n (-1) (n + 1) (by lia)).le
      (by rwa [add_assoc])) (𝟙 _)
  exact ⟨m, ⟨⟨g, _, hg⟩⟩⟩

end SatakeTheory.MainEquivalence
