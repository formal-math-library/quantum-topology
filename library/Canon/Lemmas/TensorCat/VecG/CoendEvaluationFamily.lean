/-
The evaluations as a family into the unit object.
-/
import Canon.Lemmas.TensorCat.CoendRightDual
import Canon.Lemmas.TensorCat.VecG.DualCoend

/-!
# The evaluations are no coend in graded vector spaces

* `TensorCat.VecG.eq_of_evaluation_comp`: the evaluations `X* ⊗ X ⟶ 𝟙` are jointly epimorphic.
* `TensorCat.VecG.not_exists_evaluation_comp_eq`: for a non-trivial group the legs of the coend
  do not factor through them.
-/

universe u

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- A morphism out of the unit object is determined by its composites with the evaluations. -/
theorem eq_of_evaluation_comp {Z : VecG k ω} {h h' : 𝟙_ (VecG k ω) ⟶ Z}
    (e : ∀ X : VecG k ω, ε_ X (Xᘁ : VecG k ω) ≫ h = ε_ X (Xᘁ : VecG k ω) ≫ h') : h = h' := by
  apply hom_ext
  rintro ⟨⟩ z
  have he := congrArg
    (fun φ => mat φ ((PUnit.unit, PUnit.unit) : PUnit × PUnit) z) (e (single k ω 1))
  change mat (ev (single k ω 1) ≫ h) _ z = mat (ev (single k ω 1) ≫ h') _ z at he
  rw [mat_comp_apply, mat_comp_apply] at he
  change ∑ _u : PUnit, _ = ∑ _u : PUnit, _ at he
  rw [Fintype.sum_unique, Fintype.sum_unique, mat_ev, if_pos rfl] at he
  exact (Units.isUnit _).mul_left_cancel he

variable [Fintype G] [DecidableEq G]

/-- For a non-trivial group the legs of the coend are not the evaluations followed by a morphism
out of the unit object: the coend has a basis vector for every element of the group. -/
theorem not_exists_evaluation_comp_eq [Nontrivial k] [Nontrivial G] :
    ¬ ∃ h : 𝟙_ (VecG k ω) ⟶ coendObj k ω,
      ∀ X : VecG k ω, ε_ X (Xᘁ : VecG k ω) ≫ h = rightCoendLeg coendι X := by
  rintro ⟨h, hh⟩
  obtain ⟨hdin, huniv⟩ := (isDualCoend_coendObj (k := k) (ω := ω)).rightCoendLeg_universal
  obtain ⟨u, hu, -⟩ := huniv (fun X : VecG k ω => ε_ X (Xᘁ : VecG k ω))
    fun _ _ f => rightAdjointMate_comp_evaluation f
  have huh : u ≫ h = 𝟙 _ :=
    (huniv _ hdin).unique (fun X => by rw [← Category.assoc, hu, hh]) fun X => Category.comp_id _
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  have e : ∀ x y : G,
      mat u x PUnit.unit * mat h PUnit.unit y = if x = y then (1 : k) else 0 := fun x y => by
    have e' := congrArg (fun φ => mat φ x y) huh
    rw [mat_comp_apply, mat_id_apply] at e'
    change ∑ _u : PUnit, _ = _ at e'
    rwa [Fintype.sum_unique] at e'
  have h1 := e a a
  have h2 := e b b
  have h3 := e a b
  rw [if_pos rfl] at h1 h2
  rw [if_neg hab] at h3
  refine one_ne_zero (α := k) ?_
  calc (1 : k) = (mat u a PUnit.unit * mat h PUnit.unit a) *
        (mat u b PUnit.unit * mat h PUnit.unit b) := by rw [h1, h2, mul_one]
    _ = (mat u a PUnit.unit * mat h PUnit.unit b) *
        (mat u b PUnit.unit * mat h PUnit.unit a) := by ring
    _ = 0 := by rw [h3, zero_mul]

end VecG

end TensorCat
