import Canon.Lemmas.MainEquivalence.Reducible.Pairings
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Functors with dual values

The values of a monoidal functor `V` and those of a monoidal functor `V'` on the opposite category
are dual if they have exact pairings that are natural and multiplicative, for example if `V'` takes
a representation to the sheaf of its dual.

## Main definitions

* `SatakeTheory.MainEquivalence.DualPairing`: dual values.
* `SatakeTheory.MainEquivalence.DualPairing.comp`: their images under a braided functor.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒱 𝒮 𝒯 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒮] [MonoidalCategory 𝒮]
  [BraidedCategory 𝒮] [Category* 𝒯] [MonoidalCategory 𝒯] [BraidedCategory 𝒯]

/-- **Dual values**: exact pairings of the values of two monoidal functors, one of them on the
opposite category, which are natural and multiplicative. -/
structure DualPairing (V : 𝒱 ⥤ 𝒮) [V.Monoidal] (V' : 𝒱ᵒᵖ ⥤ 𝒮) [V'.Monoidal] where
  /-- The values are dual. -/
  exact (U : 𝒱) : ExactPairing (V'.obj (op U)) (V.obj U)
  map_evaluation {U W : 𝒱} (f : U ⟶ W) : V.map f ▷ _ ≫ (exact W).evaluation' =
    V.obj U ◁ V'.map f.op ≫ (exact U).evaluation'
  μ_evaluation (U W : 𝒱) : (μ V U W ⊗ₘ μ V' (op U) (op W)) ≫ (exact (U ⊗ W)).evaluation' =
    mulPairing (exact U).evaluation' (exact W).evaluation'

/-- The images of dual values under a braided functor are dual. -/
def DualPairing.comp {V : 𝒱 ⥤ 𝒮} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal] (h : DualPairing V V')
    (F : 𝒮 ⥤ 𝒯) [F.Braided] : DualPairing (V ⋙ F) (V' ⋙ F) where
  exact U := let _ := h.exact U; Functor.Monoidal.mapExactPairing F (V'.obj (op U)) (V.obj U)
  map_evaluation {U W} f := by
    let _ := h.exact U
    let _ := h.exact W
    change F.map (V.map f) ▷ _ ≫ mapPairing F (ε_ (V'.obj (op W)) (V.obj W)) =
      F.obj (V.obj U) ◁ F.map (V'.map f.op) ≫ mapPairing F (ε_ (V'.obj (op U)) (V.obj U))
    rw [mapPairing, mapPairing, μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp_assoc,
      ← F.map_comp_assoc]
    exact congrArg (fun f => _ ≫ F.map f ≫ _) (h.map_evaluation f)
  μ_evaluation U W := by
    let _ := h.exact U
    let _ := h.exact W
    let _ := h.exact (U ⊗ W)
    change (μ (V ⋙ F) U W ⊗ₘ μ (V' ⋙ F) (op U) (op W)) ≫
      mapPairing F (ε_ (V'.obj (op (U ⊗ W))) (V.obj (U ⊗ W))) =
        mulPairing (mapPairing F (ε_ (V'.obj (op U)) (V.obj U)))
          (mapPairing F (ε_ (V'.obj (op W)) (V.obj W)))
    rw [← μ_mapPairing_mulPairing, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
      ← tensorHom_comp_tensorHom, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [mapPairing, mapPairing, μ_natural_assoc, ← F.map_comp_assoc]
    exact congrArg (fun f => _ ≫ F.map f ≫ _) (h.μ_evaluation U W)

end SatakeTheory.MainEquivalence

end
