import Canon.Lemmas.StatementNotions.Supercohomology.CellValues
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Invariant
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleWittCover
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Enlargement
import Canon.Lemmas.StatementNotions.Supercohomology.ShiftedClasses
import Canon.Lemmas.StatementNotions.Supercohomology.ThickShift
import Canon.Lemmas.StatementNotions.Supercohomology.TowerCells

/-!
# Supercohomology and the Witt space

The superspace `Σ⁴SH` of supercohomology cocycles is equivalent to the connective cover of the Witt
space, which is the component of `sVect`.

The simplices of the connective cover are contexts `T` of super vector spaces whose vertices are
joined by invertible objects.  An Ising category enlarges them to contexts `L T`, in which these
objects can be chosen to be even.  Multiplications and associators of the even objects have a
supercohomology cocycle as their value, once a cochain of degree one is chosen as well.  Objects of
another degree change the cochain whose coboundary is the Majorana layer.

## Main results

* `StatementNotions.areEquivalent_supercohomologySpace_wittCover`: the comparison.
-/

open CategoryTheory Simplicial HigherCat HigherFusion HigherFusion.SimplicialCells

noncomputable section

namespace StatementNotions

open ComplementaryLemmas.SuperFusion (smallSuper)

namespace EnlargedPassages

variable {L : SimplicialEnlargement invertibleContexts} (P : EnlargedPassages L (-Complex.I))
  {n : SimplexCategoryᵒᵖ}

variable (L) in
/-- The cocycles of the even cells of the first contexts of towers, with inverse phases. -/
def bottomValue : (bottomCells L).Invariant guWen where
  app c := invGuWen.hom.app _ (evenValue.app c)
  push _ c := congrArg _ (evenValue.push _ c)
  pull φ _ c := congrArg _ (evenValue.pull φ c)

theorem isWeakEquivalence_bottomValue : IsWeakEquivalence (bottomValue L).map := by
  have h : IsWeakEquivalence (spaceMap ((evenCells superLines.line).comapTotal
      (forgetInvolutionMap L.bottom))) :=
    isWeakEquivalence_comapTotal _ _ (fun n => ⟨fun f => ⟨f, rfl⟩⟩) (fun n => ⟨fun h => h⟩)
      fun n X => ⟨L.iterate X, rfl⟩
  exact (h.comp isWeakEquivalence_evenValue).comp (isWeakEquivalence_of_isIso invGuWen.hom)

/-- The values of the thick cells of towers. -/
def value : Value ((thickAction (-Complex.I)).pullback P.toPseudofunctor) where
  app {n} T (c : ThickCell (P.enlarge (T.base.obj 0))) := c.value
  push {n} S T f (c : ThickCell (P.enlarge (S.base.obj 0))) := c.value_push ((P.functor n).map f)
  pull {m n} φ T (c : ThickCell (P.enlarge (T.base.obj 0))) := by
    refine (ThickCell.value_push (P.restrictIso φ T).inv _).trans ?_
    refine (congrArg (TrivialisedCocycle.translate 0) (c.value_restrict φ)).trans ?_
    exact TrivialisedCocycle.ext (Supersimplex.translate_zero _) rfl
  act {n} T z (c : ThickCell (P.enlarge (T.base.obj 0))) := c.value_act z

theorem toGuWen_value (T : L.Tower n) (c : ThickCell (P.enlarge (T.obj 0))) :
    toGuWen.app n c.value = (bottomValue L).app (P.evenPart.app (X := T) c) :=
  c.toGuWen_value.trans (congrArg (invGuWen.hom.app n) (evenValue.push (T.iso 0).hom ⟨c.even⟩)).symm

theorem isWeakEquivalence_classOf : IsWeakEquivalence (spaceMap P.classOf.total) :=
  (extendFromBoundary_classOf.pullback P.toPseudofunctor).isWeakEquivalence

theorem isWeakEquivalence_value : IsWeakEquivalence P.value.invariant.map := by
  refine isWeakEquivalence_toGuWen.of_comp_right ?_
  have h := isWeakEquivalence_thickening L.shiftUnit (ε := P.evenPart) (σ := P.evenSection)
    (fun {n} T c => P.evenPart_evenSection T c) P.classOf.unsigned
    (Map.isWeakEquivalence_unsigned P.isWeakEquivalence_classOf)
    fun {n} T c => P.classOf_enlargement T c
  have e : P.value.invariant.map ≫ toGuWen =
      spaceMap (P.evenPart.total ≫ (bottomCells L).comapTotal L.shift) ≫ (bottomValue L).map := by
    ext n x
    exact P.toGuWen_value _ _
  rw [e]
  exact h.comp isWeakEquivalence_bottomValue

include P in
theorem areEquivalent_wittCover :
    Superspace.AreEquivalent (Superspace.lift.obj supercohomologySpace) wittCover :=
  .trans _ _ _ (areEquivalent_of_value (a := (thickAction _).pullback P.toPseudofunctor)
    (π := P.classOf) (classesAction_isTorsor.pullback P.toPseudofunctor)
    (fun {_ T} z (c : ThickCell (P.enlarge (T.base.obj 0))) => classOf_act z c)
      P.isWeakEquivalence_classOf P.isWeakEquivalence_value)
    (.trans _ _ _ (.rel _ _ ⟨_, L.isEquivariantWeakEquivalence_bottom⟩)
      areEquivalent_invertibleContexts)

end EnlargedPassages

/-- **Supercohomology is the connective cover of the Witt space**: a zigzag of weak equivalences of
superspaces joins the superspace `Σ⁴SH` of cocycles with the component of `sVect` in the Witt space
`Witt(sVect)`, which consists of the simplices whose vertices all lie in it. -/
theorem areEquivalent_supercohomologySpace_wittCover :
    (Superspace.lift.obj supercohomologySpace).AreEquivalent
      ((witt ℂ).component (WittContext.component (Delooping.context (smallSuper ℂ)))) := by
  obtain ⟨I⟩ := nonempty_isingCategory
  exact I.passages.areEquivalent_wittCover

end StatementNotions
