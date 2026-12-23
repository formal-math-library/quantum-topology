import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.Semisimple.Multiplicity

/-!
# C*-categories: orthogonal sums of simple objects

In a semisimple locally finite `ℂ`-linear category with a positive dagger, a finite family of
classes of simple objects has an orthogonal sum: an object with isometries from the chosen
objects of the classes, with orthogonal ranges, that add up to the identity
(`TensorCat.exists_isometries_of_simpleClass`).  The object is a direct sum of the chosen objects,
and the isometries are those of an isometric decomposition of it, matched with the family by
counting the summands of each class.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

/-- Orthogonal sums of chosen simple objects exist: for a finite family of classes of simple
objects there are an object `Y` and isometries from the chosen objects of the classes to `Y` with
orthogonal ranges that add up to the identity of `Y`. -/
theorem exists_isometries_of_simpleClass {J : Type} [Fintype J] (c : J → SimpleClass D) :
    ∃ (Y : D) (v : ∀ j, (c j).out ⟶ Y), (∀ j, v j ≫ dagger (v j) = 𝟙 _) ∧
      (∀ j k, j ≠ k → v j ≫ dagger (v k) = 0) ∧ ∑ j, dagger (v j) ≫ v j = 𝟙 Y := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts ℂ D
  have := IsLocallyFinite.hasKernels ℂ D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := ℂ) X Y
  obtain ⟨d⟩ := nonempty_isometricDecomposition (⨁ fun j => (c j).out)
  have hcard : ∀ i : SimpleClass D,
      Fintype.card {j : J // c j = i} = Fintype.card {a : d.J // d.cls a = i} := by
    intro i
    have h1 := d.card_cls i
    have h2 := CategoryTheory.Semisimple.finrank_hom_biproduct (k := ℂ) (fun j => (c j).out) i.out
    rw [← Nat.card_eq_fintype_card (α := {a : d.J // d.cls a = i}), h1, h2, Fintype.card_subtype]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨eqToIso (by rw [h])⟩, fun h => (SimpleClass.eq_of_nonempty_out_iso h).symm⟩
  let σ : J ≃ d.J := Equiv.ofFiberEquiv (f := c) (g := d.cls)
    fun i => Fintype.equivOfCardEq (hcard i)
  have hσ : ∀ j, d.cls (σ j) = c j := fun j => Equiv.ofFiberEquiv_map _ j
  have hobj : ∀ j, (c j).out = (d.cls (σ j)).out := fun j => by rw [hσ j]
  refine ⟨_, fun j => eqToHom (hobj j) ≫ d.v (σ j), fun j => ?_, fun j k hjk => ?_, ?_⟩
  · rw [dagger_comp, dagger_eqToHom, Category.assoc, ← Category.assoc (d.v (σ j)),
      d.comp_dagger_self, Category.id_comp, eqToHom_trans, eqToHom_refl]
  · rw [dagger_comp, Category.assoc, ← Category.assoc (d.v (σ j)),
      d.comp_dagger_of_ne _ _ (fun h => hjk (σ.injective h)), Limits.zero_comp, Limits.comp_zero]
  · rw [← d.sum_dagger_comp, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dagger_comp, dagger_eqToHom, Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
      eqToHom_refl, Category.id_comp]

end TensorCat
