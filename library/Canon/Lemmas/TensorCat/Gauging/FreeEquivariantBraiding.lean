/-
The free module functor to the equivariant modules is braided.
-/
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariant
import Canon.TensorCat.Functor

/-!
# The braiding of free equivariant modules

Let a braiding of the equivariant modules be given, on the homogeneous parts, by the braiding of
`D` followed by the equivariant structure.  Then the free module functor carries the braiding of
`D` to it, so `D` is braided equivalent to the equivariant modules.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj

universe v₁ u₁ u

namespace TensorCat.Gauging

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Fintype G] [DecidableEq G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  [BraidedCategory D] [Preadditive D] [MonoidalPreadditive D]
  {T : CentralFunctor (Rep.FinDim k G) D}

omit [DecidableEq G] [IsIdempotentComplete D] [BraidedCategory D] in
/-- Out of a module tested on pieces that sum to it, morphisms whiskered by an object of `D` are
determined by the pieces. -/
theorem whiskerRight_hom_ext_of_sum {M : Mod D T.regularAlgebra.X} {n : ℕ}
    {W : Fin n → Mod D T.regularAlgebra.X} {ι : ∀ i, W i ⟶ M} {p : ∀ i, M ⟶ W i}
    (hs : ∑ i, p i ≫ ι i = 𝟙 M) {Y Z : D} {f f' : M.X ⊗ Y ⟶ Z}
    (h : ∀ i, (ι i).hom ▷ Y ≫ f = (ι i).hom ▷ Y ≫ f') : f = f' := by
  have e : ∑ i, (p i).hom ≫ (ι i).hom = 𝟙 M.X := by
    have := congrArg (Mod.forget (D := D) T.regularAlgebra.X).map hs
    rwa [Functor.map_sum] at this
  rw [← Category.id_comp f, ← Category.id_comp f', ← id_whiskerRight, ← e, sum_whiskerRight,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [comp_whiskerRight, Category.assoc, h]

variable (b : BraidedCategory (Equivariant T.deEquivAction))
  (P : G → Mod D T.regularAlgebra.X → Prop)
  (hdec : ∀ M : Mod D T.regularAlgebra.X, ∃ (n : ℕ) (g : Fin n → G)
    (W : Fin n → Mod D T.regularAlgebra.X) (ι : ∀ i, W i ⟶ M) (p : ∀ i, M ⟶ W i),
      (∀ i, P (g i) (W i)) ∧ ∑ i, p i ≫ ι i = 𝟙 M)
  (hrule : ∀ (X Y : Equivariant T.deEquivAction) (g : G) (W : Mod D T.regularAlgebra.X),
    P g W → ∀ j : W ⟶ X.obj, ∃ c : W ⊗ Y.obj ⟶ (T.translationFunctor g).obj Y.obj ⊗ W,
      proj T W Y.obj ≫ c.hom = (β_ W.X Y.obj.X).hom ≫ tproj T g Y.obj W ∧
        j ▷ Y.obj ≫ (b.braiding X Y).hom.1 = c ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j)

/-- The braiding of two free equivariant modules, as a morphism of modules. -/
noncomputable def freeFlip (X Y : D) :
    (freeModule T).obj X ⊗ (freeModule T).obj Y ⟶ (freeModule T).obj Y ⊗ (freeModule T).obj X :=
  (b.braiding ((freeEquivariant T).obj X) ((freeEquivariant T).obj Y)).hom.1

omit [DecidableEq G] in
include hdec hrule in
/-- The braiding of two free modules on the generating object of the second. -/
theorem freeUnit_proj_braiding (X Y : D) :
    ((freeModule T).obj X).X ◁ freeUnit T.regularAlgebra.X Y ≫
        proj T ((freeModule T).obj X) ((freeModule T).obj Y) ≫ (freeFlip b X Y).hom =
      (β_ ((freeModule T).obj X).X Y).hom ≫
        freeUnit T.regularAlgebra.X Y ▷ ((freeModule T).obj X).X ≫
          proj T ((freeModule T).obj Y) ((freeModule T).obj X) := by
  obtain ⟨n, g, W, ι, p, hW, hs⟩ := hdec ((freeModule T).obj X)
  refine whiskerRight_hom_ext_of_sum hs fun i => ?_
  obtain ⟨c, hc, hj⟩ : ∃ c : W i ⊗ (freeModule T).obj Y ⟶
      (T.translationFunctor (g i)).obj ((freeModule T).obj Y) ⊗ W i,
      proj T (W i) ((freeModule T).obj Y) ≫ c.hom =
          (β_ (W i).X ((freeModule T).obj Y).X).hom ≫ tproj T (g i) ((freeModule T).obj Y) (W i) ∧
        ι i ▷ (freeModule T).obj Y ≫ freeFlip b X Y =
          c ≫ (freeTranslate T (g i) Y).hom ▷ W i ≫ (freeModule T).obj Y ◁ ι i :=
    hrule ((freeEquivariant T).obj X) ((freeEquivariant T).obj Y) (g i) (W i) (hW i) (ι i)
  have hj' : (ι i ▷ (freeModule T).obj Y).hom ≫ (freeFlip b X Y).hom =
      c.hom ≫ ((freeTranslate T (g i) Y).hom ▷ W i).hom ≫
        ((freeModule T).obj Y ◁ ι i).hom := congrArg Mod.Hom.hom hj
  have h1 : tproj T (g i) ((freeModule T).obj Y) (W i) ≫
      ((freeTranslate T (g i) Y).hom ▷ W i).hom ≫ ((freeModule T).obj Y ◁ ι i).hom =
        (freeTranslate T (g i) Y).hom.hom ▷ (W i).X ≫
          ((freeModule T).obj Y).X ◁ (ι i).hom ≫
            proj T ((freeModule T).obj Y) ((freeModule T).obj X) := by
    change proj T _ _ ≫ _ = _
    rw [← Category.assoc, proj_whiskerRight, Category.assoc, proj_whiskerLeft]
  rw [← whisker_exchange_assoc, ← reassoc_of% proj_whiskerRight (ι i) ((freeModule T).obj Y), hj',
    reassoc_of% hc, h1, braiding_naturality_left_assoc]
  erw [braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, freeUnit_freeTranslate]
  rw [whisker_exchange_assoc]

variable [IsCommMonObj T.regularAlgebra.X]
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)

include hdec hrule in
omit [IsCommMonObj T.regularAlgebra.X] [DecidableEq G] in
/-- The comparison of free modules carries the braiding of `D` to that of the equivariant
modules. -/
theorem freeDelta_braiding (X Y : D) :
    freeDelta T X Y ≫ freeFlip b X Y =
      (freeModule T).map (β_ X Y).hom ≫ freeDelta T Y X := by
  refine free_hom_ext _ ?_
  have e : ∀ X Y : D, freeUnit T.regularAlgebra.X (X ⊗ Y) ≫ (freeDelta T X Y).hom =
      (freeUnit T.regularAlgebra.X X ⊗ₘ freeUnit T.regularAlgebra.X Y) ≫
        proj T ((freeModule T).obj X) ((freeModule T).obj Y) := fun X Y =>
    (freeHomEquiv _ _ _).apply_symm_apply _
  rw [Mod.comp_hom', Mod.comp_hom', reassoc_of% e]
  refine Eq.trans ?_ ((congrArg ((β_ X Y).hom ≫ ·) (e Y X)).symm.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (freeDelta T Y X).hom)
      (freeUnit_naturality _ (β_ X Y).hom)).trans (Category.assoc _ _ _))))
  rw [MonoidalCategory.tensorHom_def, Category.assoc,
    freeUnit_proj_braiding b P hdec hrule, braiding_naturality_left_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]

/-- The functor to the equivariant modules is braided. -/
@[instance_reducible]
noncomputable def freeEquivariantBraided :
    letI := b
    (freeEquivariant T).Braided :=
  letI := b
  { freeEquivariantMonoidal T hβ with
    braided := fun X Y => by
      let _ := freeEquivariantMonoidal T hβ
      change Functor.LaxMonoidal.μ (freeEquivariant T) X Y ≫
          (freeEquivariant T).map (β_ X Y).hom =
        (β_ ((freeEquivariant T).obj X) ((freeEquivariant T).obj Y)).hom ≫
          Functor.LaxMonoidal.μ (freeEquivariant T) Y X
      rw [← cancel_epi (Functor.OplaxMonoidal.δ (freeEquivariant T) X Y),
        Functor.Monoidal.δ_μ_assoc,
        ← cancel_mono (Functor.OplaxMonoidal.δ (freeEquivariant T) Y X)]
      simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
      refine Equivariant.hom_ext ?_
      exact ((congrArg (fun d => (freeModule T).map (β_ X Y).hom ≫ d)
        (freeModOplax_delta Y X)).trans ((freeDelta_braiding b P hdec hrule X Y).symm.trans
          (congrArg (· ≫ _) (freeModOplax_delta X Y).symm))) }

variable [Linear k D] [MonoidalLinear k D]

end TensorCat.Gauging
