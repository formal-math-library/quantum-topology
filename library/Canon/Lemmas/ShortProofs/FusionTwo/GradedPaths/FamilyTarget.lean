import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.UnitEnd
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Countable families of endomorphisms of the unit

Countable families of endomorphisms of the unit of 2-vector spaces form a braided linear category
with infinite dimensional spaces of morphisms.  Constant families give a braided functor to it,
and evaluation at one index is a braided linear functor back that is essentially surjective onto
the transparent objects, though not faithful, and splits the constant families monoidally.

## Main definitions

* `ShortProofs.GradedPaths.Family`: countable families of endomorphisms of the unit.
* `ShortProofs.GradedPaths.evalFamily`: evaluation at the first index.

## Main results

* `ShortProofs.GradedPaths.essImage_evalFamily`: the essential image is the Müger centre.
* `ShortProofs.GradedPaths.exists_monoidal_iso_evalFamily`: constant families are split.
* `ShortProofs.GradedPaths.not_finite_hom_family`: morphisms of families are infinite dimensional.
-/

open CategoryTheory MonoidalCategory HigherFusion TensorCat

noncomputable section

namespace ShortProofs.GradedPaths

variable (k : Type) [Field k]

/-- Countable families of endomorphisms of the unit of 2-vector spaces. -/
abbrev Family : Type := Discrete ℕ ⥤ UnitEnd k PUnit.{1}

/-- The constant family. -/
abbrev constFamily : UnitEnd k PUnit.{1} ⥤ Family k := Functor.const (Discrete ℕ)

/-- Evaluation at the first index. -/
abbrev evalFamily : Family k ⥤ UnitEnd k PUnit.{1} := (evaluation _ _).obj ⟨0⟩

instance constFamilyBraided : (constFamily k).Braided where
  ε := { app := fun _ => 𝟙 _ }
  μ _ _ := { app := fun _ => 𝟙 _ }
  η := { app := fun _ => 𝟙 _ }
  δ _ _ := { app := fun _ => 𝟙 _ }
  braided X Y := NatTrans.ext (funext fun _ =>
    (Category.id_comp (β_ X Y).hom).trans (Category.comp_id _).symm)

instance evalFamilyBraided : (evalFamily k).Braided where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  η := 𝟙 _
  δ _ _ := 𝟙 _
  braided X Y := (Category.id_comp ((β_ X Y).hom.app ⟨0⟩)).trans (Category.comp_id _).symm

theorem additive_linear_evalFamily : (evalFamily k).Additive ∧ (evalFamily k).Linear k :=
  ⟨⟨fun {_ _ _ _} => rfl⟩, ⟨fun _ _ => rfl⟩⟩

/-- The essential image of evaluation is the whole Müger centre. -/
theorem essImage_evalFamily :
    (evalFamily k).essImage = mugerCenter (UnitEnd k PUnit.{1}) :=
  funext fun z => propext ⟨fun _ y _ => braiding_comp_braiding z y,
    fun _ => ⟨(constFamily k).obj z, ⟨Iso.refl z⟩⟩⟩

/-- Evaluation splits the constant families, monoidally. -/
theorem exists_monoidal_iso_evalFamily :
    ∃ e : 𝟭 (UnitEnd k PUnit.{1}) ≅ constFamily k ⋙ evalFamily k, NatTrans.IsMonoidal e.hom :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id f).trans (Category.id_comp f).symm,
   { unit := (Category.comp_id _).trans (Category.comp_id (𝟙 _)).symm
     tensor := fun X Y => by
      change 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)
      rw [MonoidalCategory.id_tensorHom_id, Category.comp_id, Category.comp_id] }⟩

/-- The unit of the endomorphisms of the unit is not zero. -/
theorem unitEnd_id_ne_zero : 𝟙 (𝟙_ (UnitEnd k PUnit.{1})) ≠ 0 := by
  intro h
  obtain ⟨p, hp⟩ : ∃ p, p ∈ (𝟙 (unitSpace k PUnit.{1}) : unitSpace k PUnit.{1} ⟶ _).paths :=
    ⟨([], []), mem_id.2 ⟨mem_unit_pts.2 rfl, rfl⟩⟩
  have h' : mat (𝟙 (𝟙 (unitSpace k PUnit.{1}))) p p = (0 : k) :=
    (congrArg (fun η => mat η p p) h).trans (mat_zero p p)
  rw [mat_id, if_pos ⟨rfl, hp⟩] at h'
  exact one_ne_zero h'

/-- The endomorphisms of the unit family are infinite dimensional. -/
theorem not_finite_hom_family :
    ¬ Module.Finite k (𝟙_ (Family k) ⟶ 𝟙_ (Family k)) := fun _ => by
  let φ : (ℕ → k) →ₗ[k] (𝟙_ (Family k) ⟶ 𝟙_ (Family k)) :=
    { toFun := fun a => Discrete.natTrans fun n => a n.as • 𝟙 (𝟙_ (UnitEnd k PUnit.{1}))
      map_add' := fun a b => NatTrans.ext (funext fun n => add_smul _ _ _)
      map_smul' := fun c a => NatTrans.ext (funext fun n => mul_smul _ _ _) }
  have hφ : Function.Injective φ := fun a b h => funext fun n =>
    smul_left_injective k (unitEnd_id_ne_zero k) (congr_app h ⟨n⟩)
  have hn : Module.Finite k (ℕ → k) := Module.Finite.of_injective φ hφ
  have hli : LinearIndependent k fun i : ℕ => (Pi.single i 1 : ℕ → k) :=
    Pi.linearIndependent_single_one ℕ k
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

end ShortProofs.GradedPaths
