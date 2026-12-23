/-
Mapping spaces of a simplicial space as strict and as homotopy fibres.
-/
import Canon.Export.Higher.FibreMappingSpace
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.Export.Higher.FibreMappingSpaceExamples
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Mapping spaces as strict and as homotopy fibres

The strict fibre of the source and target map of a simplicial space lies in its homotopy fibre, by
constant paths. When this map is a Kan fibration, as for Reedy fibrant simplicial spaces, the two
mapping spaces are weakly equivalent.

* `SharedLemmasB.toMapSpace`: the map of the mapping spaces.
* `SharedLemmasB.isWeakEquivalence_toMapSpace`: it is a weak equivalence for fibrant spaces.
* `SharedLemmasB.exists_isEmpty_fibreMappingSpace`: without the fibration the two can differ.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace SharedLemmasB

open Export HigherCat

variable (X : SimplicialObject SSet.{u}) (x y : (X _⦋0⦌) _⦋0⦌)

/-- The source and target map in its two notations. -/
theorem lift_const_eq_lift_δ :
    lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      lift (X.δ (1 : Fin 2)) (X.δ 0) := by
  have h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext i
    fin_cases i
    rfl
  have h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext i
    fin_cases i
    rfl
  rw [h₀, h₁]
  rfl

/-- The strict fibre lies in the homotopy fibre, by constant paths. -/
def toMapSpace : fibreMappingSpace X x y ⟶ mapSpace X x y :=
  hoPullback.lift (a := pullback.fst _ _) (b := pullback.snd _ _) (by
    rw [lift_const_eq_lift_δ]
    exact pullback.condition)

/-- **The two mapping spaces are weakly equivalent** when the source and target map is a Kan
fibration. -/
theorem isWeakEquivalence_toMapSpace [Fibration (lift (X.δ (1 : Fin 2)) (X.δ 0))] :
    IsWeakEquivalence (toMapSpace X x y) := by
  have key : ∀ {f : X _⦋1⦌ ⟶ X _⦋0⦌ ⊗ X _⦋0⦌}, f = lift (X.δ (1 : Fin 2)) (X.δ 0) →
      ∀ w : (pullback.fst _ _ : fibreMappingSpace X x y ⟶ _) ≫ f =
        pullback.snd _ _ ≫ lift (const x) (const y), IsWeakEquivalence (hoPullback.lift w) := by
    rintro _ rfl w
    exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback _ _)
  exact key (lift_const_eq_lift_δ X) _

/-- A path from the image of a point to the base point is a point of the homotopy fibre. -/
theorem nonempty_hoPullback {Y Z : SSet.{u}} {f : Y ⟶ Z} {g : Δ[0] ⟶ Z} (a : Δ[0] ⟶ Y)
    (γ : Δ[1] ⟶ Z) (h₀ : a ≫ f = const (stdSimplex.obj₀Equiv.symm 0) ≫ γ)
    (h₁ : g = const (stdSimplex.obj₀Equiv.symm 1) ≫ γ) : Nonempty ((hoPullback f g) _⦋0⦌) := by
  have hγ : ∀ i : Fin 2, MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ γ) ≫ pathSpace.ev _ i =
      const (stdSimplex.obj₀Equiv.symm i) ≫ γ := fun i => by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl, lift_fst_assoc]
  refine ⟨yonedaEquiv (pullback.lift (lift a (𝟙 _))
    (MonoidalClosed.curry (fst Δ[1] Δ[0] ≫ γ)) ?_)⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, hγ, lift_fst_assoc, h₀]
  · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, hγ, lift_snd_assoc, Category.id_comp,
      h₁]

/-- **The fibration is needed**: on the constant simplicial space of the simplicial interval there
is no point of the strict fibre from `0` to `1`, but one of the homotopy fibre. -/
theorem exists_isEmpty_fibreMappingSpace : ∃ (X : SimplicialObject SSet.{0}) (x y : (X _⦋0⦌) _⦋0⦌),
    IsEmpty ((fibreMappingSpace X x y) _⦋0⦌) ∧ Nonempty ((mapSpace X x y) _⦋0⦌) := by
  refine ⟨(Functor.const _).obj Δ[1], stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1,
    ⟨fun p => ?_⟩, ?_⟩
  · obtain ⟨e, -⟩ := exists_equiv_fibreMappingSpace_vertices
      ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[1] : SSet.{0})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1)
    have h : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) = stdSimplex.obj₀Equiv.symm 1 :=
      (e p).2.1.symm.trans (e p).2.2
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (by decide)
  · refine nonempty_hoPullback (const (stdSimplex.obj₀Equiv.symm 0))
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{0}))) ?_ ?_
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, lift_fst, lift_fst]
        exact (Category.comp_id _).trans (comp_const _ _).symm
      · rw [Category.assoc, Category.assoc, lift_snd, lift_snd]
        rfl
    · apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst]
        exact (comp_const _ _).symm
      · rw [Category.assoc, lift_snd, lift_snd]
        exact (Category.comp_id _).symm

end SharedLemmasB
