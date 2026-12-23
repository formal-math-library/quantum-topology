/-
A linear functor between semisimple C*-categories is isomorphic to a functor that commutes with
the daggers.
-/
import Canon.Lemmas.TensorCat.CStar.Polar
import Canon.Lemmas.TensorCat.Unitarise.Conjugate

/-!
# Linear functors between C*-categories are isomorphic to dagger functors

Let `C` and `D` be semisimple locally finite `ℂ`-linear categories with daggers satisfying the
two positivity laws (`TensorCat.IsCStarCat`), and let `F : C ⥤ D` be an additive `ℂ`-linear
functor.  For an isometric decomposition `d` of an object `X`, with summands `v a`, put

`Q = ∑ a, F (v a)† ≫ (F (v a)†)†`,

an endomorphism of `F X` (`TensorCat.IsometricDecomposition.gram`).  It is self-adjoint,
invertible, positive on the morphisms out of simple objects, and it intertwines the two
adjoints: `F (f†) ≫ Q_X = Q_Y ≫ (F f)†` for every `f : X ⟶ Y`.  So `Q = w ≫ w†` for an
automorphism `w` of `F X`, and `F` conjugated by these automorphisms commutes with the daggers
(`TensorCat.exists_isDaggerFunctor_conjFunctor`).
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [IsLocallyFinite ℂ C]
  [DaggerCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  (F : C ⥤ D) [F.Additive] [F.Linear ℂ]

/-- A linear functor commutes with the adjoints of the morphisms between the chosen simple
objects: these are scalars, or zero. -/
theorem map_dagger_hom_out {i j : SimpleClass C} (m : i.out ⟶ j.out) :
    F.map (dagger m) = dagger (F.map m) := by
  by_cases hij : i = j
  · subst hij
    obtain ⟨c, rfl⟩ := exists_smul_id_eq (bijective_algebraMap_end_of_simple' i.out) m
    rw [dagger_smul, dagger_id, F.map_smul, F.map_id, F.map_smul, F.map_id, dagger_smul,
      dagger_id]
  · rw [SimpleClass.hom_out_eq_zero_of_ne hij m, map_zero, F.map_zero, F.map_zero, map_zero]

namespace IsometricDecomposition

variable {F} {X Y : C} (d : IsometricDecomposition X)

/-- The endomorphism `∑ a, F (v a)† ≫ (F (v a)†)†` of `F X`, for an isometric decomposition of
`X` with summands `v a`. -/
noncomputable def gram (F : C ⥤ D) (d : IsometricDecomposition X) : F.obj X ⟶ F.obj X :=
  ∑ a, F.map (dagger (d.v a)) ≫ dagger (F.map (dagger (d.v a)))

omit [IsLocallyFinite ℂ C] [F.Additive] [F.Linear ℂ] in
/-- The endomorphism `gram` is self-adjoint. -/
theorem dagger_gram : dagger (d.gram F) = d.gram F := by
  unfold gram
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [dagger_comp, dagger_dagger]

omit [IsLocallyFinite ℂ C] [F.Linear ℂ] in
/-- The endomorphism `gram` is invertible: its inverse is `∑ a, (F (v a))† ≫ F (v a)`. -/
theorem isIso_gram : IsIso (d.gram F) := by
  have hδ : ∀ a, F.map (d.v a) ≫ F.map (dagger (d.v a)) = 𝟙 _ := fun a => by
    rw [← F.map_comp, d.comp_dagger_self, F.map_id]
  have hδ₀ : ∀ a b, a ≠ b → F.map (d.v a) ≫ F.map (dagger (d.v b)) = 0 := fun a b hab => by
    rw [← F.map_comp, d.comp_dagger_of_ne a b hab, F.map_zero]
  have hδ' : ∀ a, dagger (F.map (dagger (d.v a))) ≫ dagger (F.map (d.v a)) = 𝟙 _ := fun a => by
    rw [← dagger_comp, hδ a, dagger_id]
  have hδ₀' : ∀ a b, a ≠ b → dagger (F.map (dagger (d.v a))) ≫ dagger (F.map (d.v b)) = 0 :=
    fun a b hab => by rw [← dagger_comp, hδ₀ b a (Ne.symm hab), map_zero]
  have hsum : ∑ a, F.map (dagger (d.v a)) ≫ F.map (d.v a) = 𝟙 (F.obj X) := by
    simp only [← F.map_comp]
    rw [← F.map_sum, d.sum_dagger_comp, F.map_id]
  refine ⟨⟨∑ a, dagger (F.map (d.v a)) ≫ F.map (d.v a), ?_, ?_⟩⟩
  · unfold gram
    rw [Preadditive.sum_comp]
    calc ∑ a, (F.map (dagger (d.v a)) ≫ dagger (F.map (dagger (d.v a)))) ≫
          ∑ b, dagger (F.map (d.v b)) ≫ F.map (d.v b)
        = ∑ a, F.map (dagger (d.v a)) ≫ F.map (d.v a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Preadditive.comp_sum, Finset.sum_eq_single a]
          · rw [Category.assoc, reassoc_of% (hδ' a)]
          · intro b _ hb
            rw [Category.assoc, reassoc_of% (hδ₀' a b (Ne.symm hb)), Limits.zero_comp,
              Limits.comp_zero]
          · intro h
            exact absurd (Finset.mem_univ a) h
      _ = 𝟙 (F.obj X) := hsum
  · unfold gram
    rw [Preadditive.sum_comp]
    calc ∑ b, (dagger (F.map (d.v b)) ≫ F.map (d.v b)) ≫
          ∑ a, F.map (dagger (d.v a)) ≫ dagger (F.map (dagger (d.v a)))
        = ∑ b, dagger (F.map (d.v b)) ≫ dagger (F.map (dagger (d.v b))) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Preadditive.comp_sum, Finset.sum_eq_single b]
          · rw [Category.assoc, reassoc_of% (hδ b)]
          · intro a _ ha
            rw [Category.assoc, reassoc_of% (hδ₀ b a (Ne.symm ha)), Limits.zero_comp,
              Limits.comp_zero]
          · intro h
            exact absurd (Finset.mem_univ b) h
      _ = dagger (∑ b, F.map (dagger (d.v b)) ≫ F.map (d.v b)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [dagger_comp]
      _ = 𝟙 (F.obj X) := by rw [hsum, dagger_id]

omit [IsLocallyFinite ℂ C] [F.Additive] [F.Linear ℂ] in
/-- The endomorphism `gram` is positive on the morphisms out of a simple object. -/
theorem gram_nonneg [IsLocallyFinite ℂ D] [IsCStarCat D] (S : D) [Simple S]
    (u : S ⟶ F.obj X) : ∃ r : ℝ, 0 ≤ r ∧ u ≫ d.gram F ≫ dagger u = (r : ℂ) • 𝟙 S := by
  have hterm : ∀ a, u ≫ (F.map (dagger (d.v a)) ≫ dagger (F.map (dagger (d.v a)))) ≫ dagger u =
      ((daggerInner (u ≫ F.map (dagger (d.v a))) (u ≫ F.map (dagger (d.v a)))).re : ℂ) • 𝟙 S := by
    intro a
    have h0 := daggerInner_self_nonneg (u ≫ F.map (dagger (d.v a)))
    obtain ⟨-, him⟩ := Complex.nonneg_iff.mp h0
    have hre : daggerInner (u ≫ F.map (dagger (d.v a))) (u ≫ F.map (dagger (d.v a))) =
        ((daggerInner (u ≫ F.map (dagger (d.v a))) (u ≫ F.map (dagger (d.v a)))).re : ℂ) :=
      Complex.ext rfl (by simpa using him.symm)
    rw [← hre, ← comp_dagger_eq_daggerInner_smul, dagger_comp]
    simp only [Category.assoc]
  refine ⟨∑ a, (daggerInner (u ≫ F.map (dagger (d.v a))) (u ≫ F.map (dagger (d.v a)))).re,
    Finset.sum_nonneg fun a _ => (Complex.nonneg_iff.mp (daggerInner_self_nonneg _)).1, ?_⟩
  unfold gram
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => hterm a

/-- The endomorphisms `gram` intertwine the two adjoints of a morphism:
`F (f†) ≫ Q_X = Q_Y ≫ (F f)†`. -/
theorem map_dagger_comp_gram (d' : IsometricDecomposition Y) (f : X ⟶ Y) :
    F.map (dagger f) ≫ d.gram F = d'.gram F ≫ dagger (F.map f) := by
  -- the matrix coefficients of `f`
  have h1 : ∀ a, d.v a ≫ f = ∑ b, (d.v a ≫ f ≫ dagger (d'.v b)) ≫ d'.v b := by
    intro a
    calc d.v a ≫ f = (d.v a ≫ f) ≫ ∑ b, dagger (d'.v b) ≫ d'.v b := by
          rw [d'.sum_dagger_comp, Category.comp_id]
      _ = ∑ b, (d.v a ≫ f ≫ dagger (d'.v b)) ≫ d'.v b := by
          rw [Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun b _ => by simp only [Category.assoc]
  have h2 : ∀ b, f ≫ dagger (d'.v b) = ∑ a, dagger (d.v a) ≫ d.v a ≫ f ≫ dagger (d'.v b) := by
    intro b
    calc f ≫ dagger (d'.v b) = (∑ a, dagger (d.v a) ≫ d.v a) ≫ f ≫ dagger (d'.v b) := by
          rw [d.sum_dagger_comp, Category.id_comp]
      _ = ∑ a, dagger (d.v a) ≫ d.v a ≫ f ≫ dagger (d'.v b) := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun a _ => by simp only [Category.assoc]
  have hL : ∀ a, F.map (dagger f) ≫ F.map (dagger (d.v a)) =
      ∑ b, F.map (dagger (d'.v b)) ≫ dagger (F.map (d.v a ≫ f ≫ dagger (d'.v b))) := by
    intro a
    rw [← F.map_comp, ← dagger_comp, h1 a, map_sum, F.map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [dagger_comp, F.map_comp, map_dagger_hom_out]
  have hR' : ∀ b, F.map f ≫ F.map (dagger (d'.v b)) =
      ∑ a, F.map (dagger (d.v a)) ≫ F.map (d.v a ≫ f ≫ dagger (d'.v b)) := by
    intro b
    rw [← F.map_comp]
    conv_lhs => rw [h2 b]
    rw [F.map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [F.map_comp]
  have hR : ∀ b, dagger (F.map (dagger (d'.v b))) ≫ dagger (F.map f) =
      ∑ a, dagger (F.map (d.v a ≫ f ≫ dagger (d'.v b))) ≫ dagger (F.map (dagger (d.v a))) := by
    intro b
    rw [← dagger_comp, hR' b, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [dagger_comp]
  unfold gram
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  calc ∑ a, F.map (dagger f) ≫ F.map (dagger (d.v a)) ≫ dagger (F.map (dagger (d.v a)))
      = ∑ a, ∑ b, F.map (dagger (d'.v b)) ≫ dagger (F.map (d.v a ≫ f ≫ dagger (d'.v b))) ≫
          dagger (F.map (dagger (d.v a))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Category.assoc, hL a, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun b _ => by simp only [Category.assoc]
    _ = ∑ b, ∑ a, F.map (dagger (d'.v b)) ≫ dagger (F.map (d.v a ≫ f ≫ dagger (d'.v b))) ≫
          dagger (F.map (dagger (d.v a))) := Finset.sum_comm
    _ = ∑ b, (F.map (dagger (d'.v b)) ≫ dagger (F.map (dagger (d'.v b)))) ≫
          dagger (F.map f) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Category.assoc, hR b, Preadditive.comp_sum]

end IsometricDecomposition

variable [IsSemisimple C] [IsCStarCat C] [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D]

/-- An additive linear functor between semisimple C*-categories becomes a dagger functor after
conjugation by a family of automorphisms of its values. -/
theorem exists_isDaggerFunctor_conjFunctor :
    ∃ w : ∀ X, F.obj X ≅ F.obj X, IsDaggerFunctor (conjFunctor F w) := by
  let d : ∀ X : C, IsometricDecomposition X := fun X => (nonempty_isometricDecomposition X).some
  have hg : ∀ X : C, ∃ g : F.obj X ⟶ F.obj X, IsIso g ∧ (d X).gram F = g ≫ dagger g := by
    intro X
    have := (d X).isIso_gram (F := F)
    exact exists_isIso_eq_comp_dagger_of_forall_simple ((d X).gram F) (d X).dagger_gram
      fun S _ u => (d X).gram_nonneg S u
  choose g hg₁ hg₂ using hg
  refine ⟨fun X => @asIso _ _ _ _ (g X) (hg₁ X), isDaggerFunctor_conjFunctor F _ ?_⟩
  intro X Y f
  change F.map (dagger f) ≫ g X ≫ dagger (g X) = g Y ≫ dagger (g Y) ≫ dagger (F.map f)
  rw [← hg₂ X, (d X).map_dagger_comp_gram (d Y) f, hg₂ Y, Category.assoc]

end TensorCat
