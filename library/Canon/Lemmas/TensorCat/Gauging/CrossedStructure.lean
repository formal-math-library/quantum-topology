/-
The braided crossed structure of a de-equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.CrossedBraiding
import Canon.TensorCat.GCrossed

/-!
# De-equivariantizations are braided crossed categories

Let `T` be a central functor from the representations of a finite group `G` to an idempotent
complete linear braided category `D`, with the braidings of `D` as half-braidings at the regular
algebra `A`, which is commutative, centralizes itself and has a splitting of `A ⊗ A` for the
translations.  The modules over `A`, with the relative tensor product and the translations, have
a braided `G`-crossed structure: the degree of a module is the translation by which it is
twisted, and the crossed braiding lies over the braiding of `D`.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits

universe v₁ u₁ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] {D : Type u₁} [Category.{v₁} D]
  [MonoidalCategory D] [BraidedCategory D]

section

variable [Finite G] {T : CentralFunctor (Rep.FinDim k G) D}

/-- Translating a module by `a` conjugates its degree by `a`. -/
theorem isTwisted_translationFunctor
    (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X) (a : G) {g : G}
    {M : Mod D T.regularAlgebra.X}
    (hM : IsTwisted (translationEnd T g) (T.regularRightAction M)) :
    IsTwisted (translationEnd T (a * g * a⁻¹))
      (T.regularRightAction ((T.translationFunctor a).obj M)) := by
  have hτ : translationEnd T a⁻¹ ≫ translationEnd T a = 𝟙 T.regularAlgebra.X := by
    rw [translationEnd_comp, inv_mul_cancel, translationEnd_one]
  rw [regularRightAction_translationFunctor hβ, ← translationEnd_comp, ← translationEnd_comp,
    Category.assoc]
  exact hM.comap hτ

end

/-- A braided crossed structure `S` on the modules over the regular algebra of `T` is the one of
`D` when the group acts by translations, the degree of a module is the translation by which it is
twisted, and the crossed braiding lies over the braiding of `D`. -/
structure IsModuleCrossed [Finite G] [Preadditive D] [MonoidalPreadditive D] [Linear k D]
    [MonoidalLinear k D] [IsIdempotentComplete D] (T : CentralFunctor (Rep.FinDim k G) D)
    (S : @BraidedGCrossed k _ G _ (Mod D T.regularAlgebra.X) _ _ _ T.tensorCategory) : Prop where
  /-- The group acts by translations. -/
  action_eq :
    letI := T.tensorCategory
    S.action = T.deEquivAction
  /-- The degree of a module is the translation by which it is twisted. -/
  component_iff :
    letI := T.tensorCategory
    ∀ (g : G) (M : Mod D T.regularAlgebra.X), S.grading.component g M ↔
      IsTwisted (translationEnd T g) (T.regularRightAction M)
  /-- The crossed braiding lies over the braiding of `D`. -/
  braiding_eq :
    letI := T.tensorCategory
    letI := T.tensorProjection
    ∀ (g : G) (M : Mod D T.regularAlgebra.X) (hM : S.grading.component g M)
      (N : Mod D T.regularAlgebra.X),
      proj T M N ≫
          ((S.braiding g M hM N).hom ≫
            eqToHom (congrArg (fun a => (a.F g).obj N) action_eq) ▷ M).hom =
        (β_ M.X N.X).hom ≫ tproj T g N M

variable [Fintype G] [DecidableEq G] [Preadditive D] [MonoidalPreadditive D] [Linear k D]
  [MonoidalLinear k D] [IsIdempotentComplete D] {T : CentralFunctor (Rep.FinDim k G) D}
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  [IsCommMonObj T.regularAlgebra.X]
  (hA : Pivotal.monodromy T.regularAlgebra.X T.regularAlgebra.X =
    𝟙 (T.regularAlgebra.X ⊗ T.regularAlgebra.X))
  (S : GaloisSplitting (translationEnd T))

include hβ hA S in
/-- The modules over a Galois algebra form a braided crossed category. -/
theorem exists_isModuleCrossed :
    letI := T.tensorCategory
    ∃ X : BraidedGCrossed k G (Mod D T.regularAlgebra.X), IsModuleCrossed T X := by
  let _ := T.tensorCategory
  let _ := T.tensorProjection
  let _ : ∀ a : G, (T.translationFunctor a).Monoidal := T.translationMonoidal
  have hspec := T.tensorCategory_spec
  have h : T.IsRelativeTensor inferInstance inferInstance := hspec.1
  have hs : ∀ a : G, T.IsTranslationMonoidal inferInstance inferInstance a inferInstance :=
    hspec.2.1
  obtain ⟨Γ, hΓ⟩ := exists_moduleGrading hβ hA S h
    (fun M N => epi_proj_whiskerRight h M N T.regularAlgebra.X)
  let c : ∀ (g : G) (M : Mod D T.regularAlgebra.X), Γ.component g M →
      ∀ N : Mod D T.regularAlgebra.X, M ⊗ N ≅ (T.translationFunctor g).obj N ⊗ M :=
    fun g M hM N => crossedBraiding hβ h ((hΓ g M).1 hM) N
  refine ⟨
    { grading := Γ
      action := T.deEquivAction
      braiding := c
      map_add := fun _ _ _ _ _ => rfl
      map_smul := fun _ _ _ _ _ => rfl
      map_component := fun a g M hM =>
        (hΓ _ _).2 (isTwisted_translationFunctor hβ a ((hΓ g M).1 hM))
      braiding_naturality_left := fun g M M' hM hM' f N => ?_
      braiding_naturality_right := fun g M hM N N' f => ?_
      hexagon_forward := fun g M hM N P =>
        crossedBraiding_hexagon_forward hβ h ((hΓ g M).1 hM) hs N P
      hexagon_reverse := fun g g' M N hM hN P =>
        crossedBraiding_hexagon_reverse hβ h ((hΓ g M).1 hM) ((hΓ g' N).1 hN)
          ((hΓ _ _).1 (Γ.tensor_mem hM hN)) P
      braiding_action := fun a g M hM N =>
        crossedBraiding_action hβ h ((hΓ g M).1 hM) hs a _ N },
    { action_eq := rfl
      component_iff := hΓ
      braiding_eq := fun g M hM N => ?_ }⟩
  · have e := crossedBraiding_naturality hβ h ((hΓ g M).1 hM) ((hΓ g M').1 hM') f (𝟙 N)
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom] at e
    exact e
  · have e := crossedBraiding_naturality hβ h ((hΓ g M).1 hM) ((hΓ g M).1 hM) (𝟙 M) f
    rw [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] at e
    exact e
  · simp only [eqToHom_refl, MonoidalCategory.id_whiskerRight]
    exact (congrArg (proj T M N ≫ ·) (congrArg Mod.Hom.hom (Category.comp_id _))).trans
      (proj_crossedBraiding hβ h ((hΓ g M).1 hM) N)

end TensorCat.Gauging
