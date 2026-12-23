import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse

/-!
# Parts with duals

The part with duals of a symmetric monoidal (∞,n)-category is again one and has duals.
Symmetric monoidal functors keep these parts.

## Main definitions and results

* `Supplements.dualPartMap`: the functor on the parts with duals.
* `Supplements.isSymmetricMonoidalComplete_dualPartGamma`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie CobordismLurie.DualizablePart

noncomputable section

variable {n : ℕ} {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Functors keep dual values. -/
theorem CobordismLurie.DualizablePart.IsDualValue.postcomp (F : C ⟶ C')
    {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {c : ((Functor.uncurry.obj C).obj d) _⦋0⦌}
    (h : IsDualValue C d c) : IsDualValue C' d (((Functor.uncurry.map F).app d).app _ c) := by
  obtain ⟨P, f, hP, hd, p, hp⟩ := h
  refine ⟨P, f ≫ F, hP, hd, p, ?_⟩
  have e := congrArg (SSet.mapπ₀ ((Functor.uncurry.map F).app d)) hp
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact e

namespace Supplements

/-- A functor keeps the parts with duals. -/
theorem exists_dualPartMap (F : C ⟶ C') :
    ∃ π : dualPartGamma C ⟶ dualPartGamma C', π ≫ dualPartIncl C' = dualPartIncl C ≫ F := by
  obtain ⟨g, hg⟩ := (dualPart C').exists_lift (Functor.uncurry.map (dualPartIncl C ≫ F))
    fun d l x v => by
      have h : IsDualValue C d (((Functor.uncurry.obj C).obj d).map v x.1) := x.2 v
      exact Eq.mp (congrArg (IsDualValue C' d) (NatTrans.naturality_apply
        ((Functor.uncurry.map F).app d) v x.1)) (h.postcomp F)
  refine ⟨(Functor.currying.unitIso.app _).hom ≫ Functor.curry.map g, ?_⟩
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => ?_))
  exact congrArg (fun t => t.app (m, K)) hg

/-- The functor on the parts with duals. -/
def dualPartMap (F : C ⟶ C') : dualPartGamma C ⟶ dualPartGamma C' :=
  (exists_dualPartMap F).choose

/-- It is the restriction of the functor. -/
theorem dualPartMap_comp_dualPartIncl (F : C ⟶ C') :
    dualPartMap F ≫ dualPartIncl C' = dualPartIncl C ≫ F :=
  (exists_dualPartMap F).choose_spec

/-- **The part with duals is a symmetric monoidal (∞,n)-category with duals.** -/
theorem isSymmetricMonoidalComplete_dualPartGamma (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (dualPartGamma C) ∧ HasDuals (dualPartGamma C) := by
  have hK : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  refine ⟨isSymmetricMonoidalComplete_of_cover (kanComplex_dualPartGamma C hK) fun W f hW => ?_,
    hasDuals_of_cover fun W f hW => ?_⟩
  all_goals obtain ⟨U, h, g, hU, e⟩ := exists_cover_dualPart hn hC W f hW
  exacts [⟨U, h, g, hU.1, e⟩, ⟨U, h, g, hU.2, e⟩]

end Supplements
