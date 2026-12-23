/-
Natural endomorphisms of a semisimple category with a dagger.
-/
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.TensorCat.Unitary

/-!
# Unitary natural endomorphisms of semisimple dagger categories

A natural endomorphism of the identity functor of a semisimple `ℂ`-linear category with a dagger
is unitary when it is a scalar of modulus one on every simple object. No positivity of the dagger
and no tensor product is needed.

* `TensorCat.DaggerCategory.comp_dagger_eq_id_of_natural`: this statement.
* `TensorCat.DaggerCategory.dagger_app_eq_inv`: for an automorphism of the identity functor.
-/

universe v u

namespace TensorCat.DaggerCategory

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [IsSemisimple C]
  [DaggerCategory C]

/-- A natural endomorphism of the identity functor of a semisimple dagger category which is a
scalar of modulus one on every simple object is unitary. -/
theorem comp_dagger_eq_id_of_natural (t : ∀ X : C, X ⟶ X)
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f)
    (ht : ∀ S : C, Simple S → ∃ c : ℂ, ‖c‖ = 1 ∧ t S = c • 𝟙 S) (X : C) :
    t X ≫ dagger (t X) = 𝟙 X := by
  have hnat' : ∀ {X Y : C} (f : X ⟶ Y), f ≫ dagger (t Y) = dagger (t X) ≫ f := fun {X Y} f => by
    have h := congrArg (fun g => dagger g) (hnat (dagger f))
    simp only [dagger_comp, dagger_dagger] at h
    exact h.symm
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
  rw [← cancel_epi e.inv]
  refine hb.isColimit.hom_ext fun ⟨i⟩ => ?_
  obtain ⟨c, hc, hi⟩ := ht (S i) (hS i)
  have hone : t (S i) ≫ dagger (t (S i)) = 𝟙 (S i) := by
    rw [hi, map_smulₛₗ, dagger_id, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.comp_id,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  change b.ι i ≫ e.inv ≫ t X ≫ dagger (t X) = b.ι i ≫ e.inv ≫ 𝟙 X
  rw [← Category.assoc, ← Category.assoc (b.ι i ≫ e.inv), hnat, Category.assoc, hnat',
    ← Category.assoc, hone, Category.id_comp, Category.comp_id]

/-- An automorphism of the identity functor of a semisimple dagger category which is a scalar of
modulus one on every simple object has its inverse as its adjoint. -/
theorem dagger_app_eq_inv (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ S : C, Simple S → ∃ c : ℂ, ‖c‖ = 1 ∧ θ.hom.app S = c • 𝟙 S) (X : C) :
    dagger (θ.hom.app X) = θ.inv.app X :=
  ((θ.app X).hom_comp_eq_id.1 (comp_dagger_eq_id_of_natural (fun X => θ.hom.app X)
    (fun f => θ.hom.naturality f) hθ X))

omit [IsSemisimple C] [DaggerCategory C] in
/-- An endomorphism of the identity functor which is the scalar `c` on an object is `c` on every
object isomorphic to it. -/
theorem app_eq_smul_id_of_iso (t : 𝟭 C ⟶ 𝟭 C) {X Y : C} (e : X ≅ Y) {c : ℂ}
    (h : t.app Y = c • 𝟙 Y) : t.app X = c • 𝟙 X := by
  have hn : e.hom ≫ t.app Y = t.app X ≫ e.hom := t.naturality e.hom
  rw [← cancel_mono e.hom, ← hn, h]
  exact ((Linear.comp_smul _ _ _ e.hom c (𝟙 Y)).trans (congrArg _ (Category.comp_id _))).trans
    ((congrArg _ (Category.id_comp _)).symm.trans (Linear.smul_comp _ _ _ c (𝟙 X) e.hom).symm)

end TensorCat.DaggerCategory
