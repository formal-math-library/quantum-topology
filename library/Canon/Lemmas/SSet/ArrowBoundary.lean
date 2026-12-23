/-
The ends of arrows are the restriction to the boundary.
-/
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CommaGroupoid

/-!
# The ends of arrows and the boundary of an edge

The maps from the boundary of an edge to a simplicial set `B` are the pairs of simplices of `B`.

## Main result

* `SSet.exists_evVertex_eq_restriction`: the two evaluations of arrows at their ends are the
  restriction to the boundary.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial

universe u

noncomputable section

namespace SSet

/-- The maps from the boundary of an edge are the pairs of their values at the two vertices. -/
theorem isIso_lift_boundary (B : SSet.{u}) :
    IsIso (lift (eHomWhiskerRight SSet (boundary.ι 1 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1]) B)
      (eHomWhiskerRight SSet (boundary.ι 0 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1]) B)) := by
  have key {W : SSet.{u}} (f : (∂Δ[1] : SSet.{u}) ⊗ W ⟶ B) :
      curry f ≫ lift (eHomWhiskerRight SSet (boundary.ι 1 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1]) B)
        (eHomWhiskerRight SSet (boundary.ι 0 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1]) B) =
      lift (curry (boundary.ι 1 ▷ W ≫ f)) (curry (boundary.ι 0 ▷ W ≫ f)) :=
    (comp_lift _ _ _).trans (congrArg₂ lift (curry_comp_eHomWhiskerRight_eq _ _)
      (curry_comp_eHomWhiskerRight_eq _ _))
  refine isIso_of_yoneda_map_bijective _ fun W => ⟨fun g g' h => ?_, fun k => ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ f : (∂Δ[1] : SSet.{u}) ⊗ W ⟶ B, g = curry f := ⟨_, (curry_uncurry g).symm⟩
    obtain ⟨f', rfl⟩ : ∃ f' : (∂Δ[1] : SSet.{u}) ⊗ W ⟶ B, g' = curry f' :=
      ⟨_, (curry_uncurry g').symm⟩
    have h1 := (key f).symm.trans (Eq.trans h (key f'))
    have h2 : ∀ j : Fin 2, boundary.ι j ▷ W ≫ f = boundary.ι j ▷ W ≫ f' := Fin.forall_fin_two.2
      ⟨curry_injective (by simpa only [lift_snd] using congrArg (· ≫ snd _ _) h1),
        curry_injective (by simpa only [lift_fst] using congrArg (· ≫ fst _ _) h1)⟩
    refine congrArg curry ?_
    rw [← cancel_epi (β_ W _).hom]
    refine curry_injective (boundary.hom_ext fun j => ?_)
    rw [← curry_natural_left, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc, h2]
  · obtain ⟨φ, hφ⟩ := boundary.exists_desc₁
      ![curry ((β_ W _).hom ≫ uncurry (k ≫ snd _ _)), curry ((β_ W _).hom ≫ uncurry (k ≫ fst _ _))]
    refine ⟨curry ((β_ _ W).hom ≫ uncurry φ), (key _).trans ?_⟩
    have h1 (j : Fin 2) : boundary.ι j ▷ W ≫ (β_ _ W).hom ≫ uncurry φ =
        (β_ _ W).hom ≫ uncurry (boundary.ι j ≫ φ) := by
      rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]
    rw [h1, h1, hφ, hφ]
    refine CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans ?_)
      ((lift_snd _ _).trans ?_) <;>
    · refine (congrArg (fun f => curry ((β_ _ W).hom ≫ f)) (uncurry_curry _)).trans ?_
      rw [SymmetricCategory.symmetry_assoc]
      exact curry_uncurry _

/-- **The ends of arrows.**  The pair of the evaluations of `B ^ Δ[1]` at the two vertices is the
restriction along the inclusion of the boundary of `Δ[1]`, if the maps from the boundary are read as
pairs of simplices of `B`. -/
theorem exists_evVertex_eq_restriction (B : SSet.{u}) :
    ∃ e : (sHom (∂Δ[1] : SSet.{u}) B) ≅ B ⊗ B,
      lift (B.evVertex 0) (B.evVertex 1) = eHomWhiskerRight SSet ∂Δ[1].ι B ≫ e.hom ≫
        (B.toEHomStdSimplexZero ⊗ₘ B.toEHomStdSimplexZero) := by
  have h1 := isIso_lift_boundary B
  have h2 := FieldTheoryResults.DefectTriple.isIso_toEHomStdSimplexZero B
  refine ⟨asIso (lift (eHomWhiskerRight SSet (boundary.ι 1 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1]) B)
      (eHomWhiskerRight SSet (boundary.ι 0 : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1]) B)) ≪≫
        (asIso (B.toEHomStdSimplexZero ⊗ₘ B.toEHomStdSimplexZero)).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
    asIso_hom, comp_lift, ← eHomWhiskerRight_comp, ← eHomWhiskerRight_comp, boundary.ι_ι,
    boundary.ι_ι, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const]
  rfl

end SSet
