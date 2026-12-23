/-
A realisation of the trivial lift sees the double braiding.
-/
import Canon.TensorCat.Picard.LiftRealisation
import Canon.Lemmas.TensorCat.Picard.LinesDoubleBraiding
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic

/-!
# Realisations of the trivial lift see the double braiding

* `TensorCat.LiftRealisation.doubleBraiding_eq_id`: if the regular module category with
  identities realises a degree of the trivial lift then all double braidings are trivial.
* `TensorCat.InversionExample.isEmpty_trivialTwists`: so the lines of `ℤ/3` have no such
  realisation.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

universe w v u t

/-- A regular degree with trivial twists forces trivial double braidings. -/
theorem LiftRealisation.doubleBraiding_eq_id {k : Type w} [Field k]
    {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier] [IsSemisimple C.carrier]
    {G : Type t} [Group G]
    (R : LiftRealisation (MonoidalFunctor.trivial (Discrete G) (BraidedAutGroupoid k C.carrier)))
    (g : G) (hR : R.module g = SemisimpleModuleCat.self C)
    (h : ∀ (b : C.carrier) (m : (R.module g).carrier), (R.twist g b m).hom = 𝟙 _)
    (b a : C.carrier) : (β_ b a).hom ≫ (β_ a b).hom = 𝟙 (b ⊗ a) := by
  have key : ∀ (M : SemisimpleModuleCat k C), M = SemisimpleModuleCat.self C →
      (∀ m : M.carrier, ((β_ b a).hom ≫ (β_ a b).hom) ⊵ₗ m = 𝟙 ((b ⊗ a) ⊙ₗ m)) →
        (β_ b a).hom ≫ (β_ a b).hom = 𝟙 (b ⊗ a) := by
    rintro _ rfl hM
    have e : ((β_ b a).hom ≫ (β_ a b).hom) ▷ 𝟙_ C.carrier = 𝟙 (b ⊗ a) ▷ 𝟙_ C.carrier :=
      (hM (𝟙_ C.carrier)).trans (id_whiskerRight _ _).symm
    exact (whiskerRight_iff _ _).1 e
  refine key _ hR fun m => ?_
  have e := R.twist_action g b a m
  rw [h, h] at e
  change 𝟙 (b ⊙ₗ a ⊙ₗ m) = (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫
    a ⊴ₗ 𝟙 (b ⊙ₗ m) ≫ (αₗ a b m).inv ≫ (β_ a b).hom ⊵ₗ m ≫ (αₗ b a m).hom at e
  simp only [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc] at e
  rw [MonoidalLeftAction.comp_actionHomLeft, ← cancel_epi (αₗ b a m).inv,
    ← cancel_mono (αₗ b a m).hom]
  simpa using e.symm

namespace InversionExample

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- **No realisation by identities.** In no degree is the trivial lift of the lines of `ℤ/3`
realised by the regular module category with trivial twists. -/
theorem isEmpty_trivialTwists {G : Type t} [Group G] (g : G) :
    IsEmpty { R : LiftRealisation
        (MonoidalFunctor.trivial (Discrete G) (BraidedAutGroupoid ℂ lines.carrier)) //
      R.module g = SemisimpleModuleCat.self lines ∧
        ∀ (b : lines.carrier) (m : (R.module g).carrier), (R.twist g b m).hom = 𝟙 _ } := by
  exact ⟨fun R => doubleBraiding_single_ne_id (R.1.doubleBraiding_eq_id g R.2.1 R.2.2 _ _)⟩

end InversionExample

end TensorCat

end
