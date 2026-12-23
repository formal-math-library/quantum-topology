import Canon.Lemmas.StandardForms.AnySize.Counits

/-!
# Adjunctions on larger families of objects

An adjunction in the full sub-(∞,2)-category on a family of objects is one on every family that
contains them.

## Main results

* `StandardForms.AnySize.exists_adjunctionCell_reindex`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

noncomputable section

namespace StandardForms.AnySize

variable {Y : NUpleSimplicialSpace.{w} 2}

/-- An adjunction in the full sub-(∞,2)-category on a family of objects is one on every family that
contains them, with the same triangles, the same unit and the same counit in the levels. -/
theorem exists_adjunctionCell_reindex {ι κ : Type w} (σ : ι → κ) {a : ι → Y.Obj} {b : κ → Y.Obj}
    (h : ∀ i, a i = b (σ i)) {ω : (((onObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌}
    {η ε : HoArrow ((onObjects Y a) _⦋1⦌)}
    (hadj : IsTwoDualizableObject.IsAdjunctionCellOf (onObjects Y a) ω η ε) :
    ∃ (ω' : (((onObjects Y b) _⦋4⦌) _⦋0⦌) _⦋0⦌) (η' ε' : HoArrow ((onObjects Y b) _⦋1⦌)),
      IsTwoDualizableObject.IsAdjunctionCellOf (onObjects Y b) ω' η' ε' ∧
        (∀ i j k, (((onObjects.forget Y b).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
            (triangleOf (onObjects Y b) ω' i j k) =
          (((onObjects.forget Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
            (triangleOf (onObjects Y a) ω i j k)) ∧
        η'.map ((onObjects.forget Y b).app (op ⦋1⦌)) =
          η.map ((onObjects.forget Y a).app (op ⦋1⦌)) ∧
        ε'.map ((onObjects.forget Y b).app (op ⦋1⦌)) =
          ε.map ((onObjects.forget Y a).app (op ⦋1⦌)) := by
  let g : onObjects Y a ⟶ onObjects Y b := onObjects.map (𝟙 Y) σ h
  have hg : g ≫ onObjects.forget Y b = onObjects.forget Y a :=
    (onObjects.map_forget (𝟙 Y) σ h).trans (Category.comp_id _)
  have hmap (ζ : HoArrow ((onObjects Y a) _⦋1⦌)) :
      (ζ.map (g.app (op ⦋1⦌))).map ((onObjects.forget Y b).app (op ⦋1⦌)) =
        ζ.map ((onObjects.forget Y a).app (op ⦋1⦌)) :=
    (HoArrow.map_map _ _ _).trans (congrArg (fun t => ζ.map (t.app (op ⦋1⦌))) hg)
  exact ⟨_, _, _, UnitCounitCellOf.map g hadj, fun i j k =>
    (congrArg _ (triangleOf_map g ω i j k)).trans
      (congrArg (fun t => ((t.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (triangleOf (onObjects Y a) ω i j k)) hg), hmap η, hmap ε⟩

end StandardForms.AnySize
