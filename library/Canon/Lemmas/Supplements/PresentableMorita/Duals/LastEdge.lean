import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.Supplements.PresentableMorita.Duals.SideBySide

/-!
# Triangles with a given first edge

In a simplicial infinity-category with the Segal condition a triangle with a given first edge is
given by its last edge.

## Main definitions and results

* `Supplements.lastEdge f c`: the last edge of the triangles that begin with `f` and end at `c`.
* `Supplements.IsSegalFamily.rlp_lastEdge`: it lifts against monomorphisms.
* `Supplements.IsSegalFamily.isConservative_lastEdge`: it detects invertible morphisms.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- The last edge of a triangle after `f`. -/
def lastEdge (f : Φ _⦋1⦌ _⦋0⦌) (c : Φ _⦋0⦌ _⦋0⦌) :
    (trianglesAfter Φ f c : SSet.{u}) ⟶ (arrowsBetween Φ ((Φ.δ 0).app _ f) c : SSet.{u}) :=
  fibreMapOver (Φ.δ 0 ▷ Φ _⦋0⦌) (Φ.δ 0) (by
    rw [comp_lift, lift_whiskerRight]
    refine congrArg₂ lift ((Φ.map_comp _ _).symm.trans (Eq.trans
      (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_) (Φ.map_comp _ _)))
      ((Φ.map_comp _ _).symm.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_))
    · ext i : 3
      fin_cases i
      rfl
    · ext i : 3
      fin_cases i
      rfl) (f, c)

/-- The last edge of triangles after `f` is a trivial fibration. -/
theorem IsSegalFamily.rlp_lastEdge (hΦ : IsSegalFamily Φ) (f : Φ _⦋1⦌ _⦋0⦌) (c : Φ _⦋0⦌ _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (lastEdge f c) := by
  intro K L i hi
  have : Mono i := hi
  refine ⟨fun {u w} sq => ?_⟩
  have hw : (w ≫ (arrowsBetween Φ _ c).ι) ≫ segalFamilyEnds Φ = SSet.const _ :=
    congrArg (w ≫ ·) (fibre_ι_comp (segalFamilyEnds Φ) _)
  have hu : (u ≫ (trianglesAfter Φ f c).ι) ≫ Φ.δ 2 = SSet.const f :=
    congrArg (fun t => u ≫ t ≫ fst _ _) (fibre_ι_comp
      (lift (Φ.δ 2) (Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) _)
  obtain ⟨l, hl, hl₂, hl₀⟩ := hΦ.exists_extension i (u ≫ (trianglesAfter Φ f c).ι) (SSet.const f)
    (w ≫ (arrowsBetween Φ _ c).ι) (by
      rw [← SimplexCategory.δ_one_eq_const]
      exact (SSet.const_comp _ _).trans ((congrArg (· ≫ fst _ _) hw).trans
        (SSet.const_comp _ _)).symm) (by
      rw [firstEdge_zero]
      exact hu) (congrArg (· ≫ (arrowsBetween Φ _ c).ι) sq.w)
  rw [firstEdge_zero] at hl₂
  have hl₁ : l ≫ Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op = SSet.const c := by
    rw [(by decide : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 =
      SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)), op_comp, Φ.map_comp]
    exact (congrArg (· ≫ Φ.δ 0) hl₀).trans (congrArg (· ≫ snd _ _) hw)
  exact ⟨⟨SSet.Subcomplex.lift l (range_le_fibre _ _ _ ((comp_lift _ _ _).trans
    (congrArg₂ lift hl₂ hl₁))), (cancel_mono (trianglesAfter Φ f c).ι).1 hl,
      (cancel_mono (arrowsBetween Φ _ c).ι).1 hl₀⟩⟩

/-- The last edge of triangles after `f` detects invertible morphisms. -/
theorem IsSegalFamily.isConservative_lastEdge (hΦ : IsSegalFamily Φ) (f : Φ _⦋1⦌ _⦋0⦌)
    (c : Φ _⦋0⦌ _⦋0⦌) : IsConservative (lastEdge f c) := fun _ _ e he => by
  obtain ⟨-, -, hi, -⟩ := hΦ.isIsofibration_ends
  have h := hΦ.rlp_lastEdge f c
  have := quasicategory_fibre (segalFamilyEnds Φ)
    (((Φ.δ 0).app _ f, c) : (Φ _⦋0⦌ ⊗ Φ _⦋0⦌ : SSet.{u}) _⦋0⦌)
  have := quasicategory_of_rlp h
  exact (isEquivalence_of_trivialFibration (lastEdge f c) fun _ =>
    h _ inferInstance).isInvertibleEdge_of_map e he

end Supplements

end
