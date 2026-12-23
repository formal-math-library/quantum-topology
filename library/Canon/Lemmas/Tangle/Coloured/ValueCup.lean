import Canon.Lemmas.Tangle.Coloured.Value
import Canon.Lemmas.CategoryTheory.MatMonoidal.Valuation

/-!
# The values of the coloured cups and caps

The value of the class of a cup, with its two ends coloured by an object `X` of a ribbon
category, is the coevaluation of the pairing of the sign of the cup, and the value of the class
of a cap is the evaluation: the duality of `X` for the sign `true`, and the pairing twisted by
the ribbon structure and the braiding for the sign `false`
(`TangleB.FramedHom.cval_cup`, `TangleB.FramedHom.cval_cap` and their explicit forms).
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat

namespace TangleB

namespace FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The value of the cup of sign `s` with the colour `X` is the value of the cup under the
valuation of the presented ribbon category at `X`. -/
theorem cval_cup (hθ : TensorCat.IsRibbon θ) (s : Bool) (X : C) :
    (FramedHom.cup s).cval hθ [] [(X, s), (X, !s)] = (valuation θ X).gen (.cup s) := by
  have hc : (FramedHom.cup s).NoCircles := ⟨1, FramedTangleB.cup s, isClassOf_mk _ _⟩
  have hw : FT.wordHom (v := ofList []) (w := ofList [s, !s]) (FramedHom.cup s) =
      RibbonCat.cup s :=
    FT.classFunctor_map_injective ((real_wordHom _).trans (FramedHom.stacking.real_cup s).symm)
  have hm := evalMat_genHom (⟨PUnit, fun _ => X⟩ : Mat_ C) hθ (.cup s)
  cases s
  · refine (cval_eq_entry hθ hc (⟨⟨PUnit, fun _ => X⟩, ⟨PUnit.unit⟩, PUnit.unit,
      (PUnit.unit, PUnit.unit, PUnit.unit), rfl, rfl,
      (admits_genClass_iff (.cup false)).2 ⟨PUnit.unit, rfl, rfl⟩⟩ :
        ColourSystem (FramedHom.cup false) [] [(X, false), (X, true)])).trans ?_
    refine eq_of_heq ((ColourSystem.entry_heq hθ _).trans (heq_of_eq ?_))
    rw [hw]
    exact (congrFun (congrFun hm PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit)).trans
      (Mat_.gen_cup_false_apply_self θ ⟨PUnit, fun _ => X⟩ PUnit.unit)
  · refine (cval_eq_entry hθ hc (⟨⟨PUnit, fun _ => X⟩, ⟨PUnit.unit⟩, PUnit.unit,
      (PUnit.unit, PUnit.unit, PUnit.unit), rfl, rfl,
      (admits_genClass_iff (.cup true)).2 ⟨PUnit.unit, rfl, rfl⟩⟩ :
        ColourSystem (FramedHom.cup true) [] [(X, true), (X, false)])).trans ?_
    refine eq_of_heq ((ColourSystem.entry_heq hθ _).trans (heq_of_eq ?_))
    rw [hw]
    exact (congrFun (congrFun hm PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit)).trans
      (Mat_.gen_cup_true_apply_self θ ⟨PUnit, fun _ => X⟩ PUnit.unit)

/-- The value of the cap of sign `s` with the colour `X` is the value of the cap under the
valuation of the presented ribbon category at `X`. -/
theorem cval_cap (hθ : TensorCat.IsRibbon θ) (s : Bool) (X : C) :
    (FramedHom.cap s).cval hθ [(X, !s), (X, s)] [] = (valuation θ X).gen (.cap s) := by
  have hc : (FramedHom.cap s).NoCircles := ⟨1, FramedTangleB.cap s, isClassOf_mk _ _⟩
  have hw : FT.wordHom (v := ofList [!s, s]) (w := ofList []) (FramedHom.cap s) =
      RibbonCat.cap s :=
    FT.classFunctor_map_injective ((real_wordHom _).trans (FramedHom.stacking.real_cap s).symm)
  have hm := evalMat_genHom (⟨PUnit, fun _ => X⟩ : Mat_ C) hθ (.cap s)
  cases s
  · refine (cval_eq_entry hθ hc (⟨⟨PUnit, fun _ => X⟩, ⟨PUnit.unit⟩,
      (PUnit.unit, PUnit.unit, PUnit.unit), PUnit.unit, rfl, rfl,
      (admits_genClass_iff (.cap false)).2 ⟨PUnit.unit, rfl, rfl⟩⟩ :
        ColourSystem (FramedHom.cap false) [(X, true), (X, false)] [])).trans ?_
    refine eq_of_heq ((ColourSystem.entry_heq hθ _).trans (heq_of_eq ?_))
    rw [hw]
    exact (congrFun (congrFun hm (PUnit.unit, PUnit.unit, PUnit.unit)) PUnit.unit).trans
      (Mat_.gen_cap_false_apply_self θ ⟨PUnit, fun _ => X⟩ PUnit.unit)
  · refine (cval_eq_entry hθ hc (⟨⟨PUnit, fun _ => X⟩, ⟨PUnit.unit⟩,
      (PUnit.unit, PUnit.unit, PUnit.unit), PUnit.unit, rfl, rfl,
      (admits_genClass_iff (.cap true)).2 ⟨PUnit.unit, rfl, rfl⟩⟩ :
        ColourSystem (FramedHom.cap true) [(X, false), (X, true)] [])).trans ?_
    refine eq_of_heq ((ColourSystem.entry_heq hθ _).trans (heq_of_eq ?_))
    rw [hw]
    exact (congrFun (congrFun hm (PUnit.unit, PUnit.unit, PUnit.unit)) PUnit.unit).trans
      (Mat_.gen_cap_true_apply_self θ ⟨PUnit, fun _ => X⟩ PUnit.unit)

/-! ### Explicit forms -/

/-! ### Members of the classes -/

end FramedHom

end TangleB
