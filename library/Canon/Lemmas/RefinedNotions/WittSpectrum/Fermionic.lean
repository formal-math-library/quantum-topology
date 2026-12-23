import Canon.Lemmas.RefinedNotions.WittSpectrum.Basic
import Canon.Lemmas.RefinedNotions.WittSpectrum.WittFixedPoint

/-!
# Reduced classes with coefficients in the spectrum of fermionic topological orders

The space of the spectrum `sW` in degree four is the 4-groupoid `Witt(sVec)` of braided fusion
categories over `sVec` up to Witt equivalence.  Each of its components has a homotopy fixed point.
So the lowest homotopy group of `sW` comes from the equivariant cohomology of the point, and the
reduced twisted equivariant classes of `BG` without anomaly are those of supercohomology.

## Main definitions

* `RefinedNotions.FermionicWittSpectrum`: the spectrum `sW`.

## Main results

* `RefinedNotions.FermionicWittSpectrum.forgetAction_surjective`: its lowest group comes from the
  point.
* `RefinedNotions.FermionicWittSpectrum.comparison_bijective`: its reduced classes are the classes of
  supercohomology modulo the point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion StatementNotions FiniteSupergroup

namespace RefinedNotions

/-- The spectrum `sW` of fermionic topological orders: an extension of supercohomology by a group in
degree `-4` whose space in degree four is the 4-groupoid `Witt(sVec)` over `ℂ`, on which `Bℤ/2` acts
by the parity of `sVec`.

See more: johnson-freyd-classification-topological-orders p.26 -/
structure FermionicWittSpectrum extends SupercohomologyExtension where
  /-- The map from the 4-groupoid `Witt(sVec)` to the space in degree four. -/
  model : witt ℂ ⟶ liftSpace space
  /-- It is an equivalence. -/
  isWeakEquivalence_model : IsEquivariantWeakEquivalence model

namespace FermionicWittSpectrum

variable (E : FermionicWittSpectrum) (S : FiniteSupergroup.{0})

/-- **The lowest homotopy group of `sW` comes from the equivariant cohomology of the point.** -/
theorem forgetAction_surjective : Function.Surjective E.forgetAction := by
  let o := freeOrbitUnits (parityInvolution fermionParity) rfl
  intro y
  obtain ⟨b, hb⟩ := SSet.π₀.mk_surjective
    (E.classes.hom.app (op (classifyingSuperspace fermionParity)) y)
  obtain ⟨c, hc⟩ := E.isWeakEquivalence_model.bijective_mapπ₀.2
    (SSet.π₀.mk (X := (liftSpace E.space).X) (ULift.up (o.evaluation.app _ b)))
  obtain ⟨f, hf⟩ := exists_fixedPoint_eq E.model c
  obtain ⟨g, hg⟩ := exists_lower_fixedPoint f (classifyingSuperspace point)
  have hgb := mk_eq_of_mk_up_eq ((congrArg SSet.π₀.mk
    (hg (ComposableArrows.mk₀ (SingleObj.star Unit)))).symm.trans (hf.trans hc))
  obtain ⟨a, ha⟩ := (E.classes.app (op (classifyingSuperspace point))).toEquiv.surjective
    (SSet.π₀.mk g)
  refine ⟨a, (E.classes.app _).toEquiv.injective ?_⟩
  have hinj : Function.Injective (SSet.mapπ₀ (o.evaluation (Y := E.space))) := fun p q hpq => by
    obtain ⟨p, rfl⟩ := o.mapπ₀_orbitMap_surjective p
    obtain ⟨q, rfl⟩ := o.mapπ₀_orbitMap_surjective q
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, o.orbitMap_evaluation,
      SSet.mapπ₀_id_apply, SSet.mapπ₀_id_apply] at hpq
    rw [hpq]
  refine hinj ?_
  have h1 := (NatTrans.naturality_apply E.classes.hom
    (classifyingMap fermionParity.toPoint).op a).trans
      (congrArg ((mapClasses E.space).map (classifyingMap fermionParity.toPoint).op) ha)
  refine (congrArg (SSet.mapπ₀ o.evaluation) h1).trans
    (Eq.trans ?_ (congrArg (SSet.mapπ₀ o.evaluation) hb))
  refine Eq.trans (congrArg (fun p => SSet.π₀.mk (g.1.app _ (𝟙 _) p)) ?_) hgb
  exact Prod.ext (funext fun _ => (eq_oneApp _).trans (eq_oneApp _).symm)
    (ComposableArrows.ext₀ (Subsingleton.elim (α := Unit) _ _))

/-- **Without an anomaly, the reduced twisted equivariant classes of `BG` with coefficients in `sW`
are the classes of supercohomology modulo the point.** -/
theorem comparison_bijective : Function.Bijective (E.comparison S) :=
  SupercohomologyExtension.comparison_bijective E.forgetAction_surjective

end FermionicWittSpectrum

end RefinedNotions
