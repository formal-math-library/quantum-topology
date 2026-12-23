import Canon.HigherFusion.GappedBoundary.CircleValue.FillingHom

/-!
# The strict loops of a symmetric monoidal higher category

The arrows of a symmetric monoidal higher category `R` whose two ends are cells of the unit form
again a functor out of Segal's category: for bordisms these are the closed manifolds of dimension
one with the bordisms between them. Strict functors restrict to them.

## Main definitions

* `RefinedNotions.OnceExtended.strictLoops R`: the arrows with the unit at both ends.
* `RefinedNotions.OnceExtended.strictLoopsMap f`: the restriction of a strict functor to them.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open AdditionalLemmas

noncomputable section

namespace RefinedNotions.OnceExtended

variable {n : ℕ} {A R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}

/-- A change of labels keeps the unit at the ends of an arrow. -/
theorem hasUnitEnd_map {m m' : SegalGamma} (γ : m ⟶ m') {k l}
    {T : (((R.obj m).curry _⦋1⦌).obj k).obj l} {i : Fin 2} (h : HasUnitEnd R m T i) :
    HasUnitEnd R m' ((((curryMap (R.map γ)).app (op ⦋1⦌)).app k).app l T) i := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ?_⟩
  have h₁ : curryMap (R.map (SegalGamma.unitHom m)) ≫ curryMap (R.map γ) =
      curryMap (R.map (SegalGamma.unitHom m')) := by
    rw [← curryMap_comp, ← R.map_comp, SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ γ)]
  have h₂ := congrArg (fun t => (t.app k).app l T)
    (curryMap_naturality (R.map γ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
  refine (congrArg (fun t => ((t.app (op ⦋0⦌)).app k).app l x) h₁).symm.trans
    ((congrArg ((((curryMap (R.map γ)).app (op ⦋0⦌)).app k).app l) hx).trans ?_)
  exact h₂

variable (R) in
/-- The arrows of `R` with the unit at both ends, over all finite sets. -/
def strictLoops : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj m := loopCells R m
  map {m m'} γ :=
    { app k := SSet.Subcomplex.lift
        (SSet.Subcomplex.ι _ ≫ ((curryMap (R.map γ)).app (op ⦋1⦌)).app k) (by
          rintro l _ ⟨T, rfl⟩ i
          exact hasUnitEnd_map γ (T.2 i))
      naturality k k' φ := by
        ext l T
        exact Subtype.ext (congrArg (fun t => t.app l T.1)
          (((curryMap (R.map γ)).app (op ⦋1⦌)).naturality φ)) }
  map_id m := by
    ext k l T
    refine Subtype.ext ?_
    exact congrArg (fun t => ((t.app (op ⦋1⦌)).app k).app l T.1)
      ((congrArg curryMap (R.map_id m)).trans (curryMap_id _))
  map_comp γ γ' := by
    ext k l T
    refine Subtype.ext ?_
    exact congrArg (fun t => ((t.app (op ⦋1⦌)).app k).app l T.1)
      ((congrArg curryMap (R.map_comp γ γ')).trans (curryMap_comp _ _))

/-- The restriction of a strict functor to the arrows with the unit at both ends. -/
def strictLoopsMap (f : A ⟶ R) : strictLoops A ⟶ strictLoops R where
  app m := loopCellsMap (m := m) f
  naturality m m' γ := by
    ext k l T
    refine Subtype.ext ?_
    exact congrArg (fun t => ((t.app (op ⦋1⦌)).app k).app l T.1)
      ((curryMap_comp _ _).symm.trans ((congrArg curryMap (f.naturality γ)).trans
        (curryMap_comp _ _)))

end RefinedNotions.OnceExtended

end
