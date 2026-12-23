import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Labelling

/-!
# Labellings of diagrams over finite pointed sets

Let a natural family of maps go from a diagram over finite pointed sets with labelled cells to a
diagram of another universe.  It is a labelling when the images of the cells exhaust the space over
one point, their ends are Kan fibrations and given pairs of objects go to one component each.
Labellings pass to injectively fibrant replacements and to completions of the underlying fold Segal
spaces.

## Main definitions and results

* `PrTensor.Labelling.IsLabelling`: labellings.
* `PrTensor.Labelling.IsLabelling.comp_ofHom`: they pass to fibrant replacements.
* `PrTensor.Labelling.IsLabelling.completed`: they pass to completions.
-/

universe u a b

noncomputable section

open CategoryTheory Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal)
open HigherCat.Bridge (ofGammaSpace)
open ComparisonTheorems.TCPresentation (CellLabels Cells onObject ofHom compTrans levelTrans)
open BraidedDualizability.BrTensModel
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace PrTensor.Labelling

variable {n : ℕ} {V : GammaSpace.{a} n} {T : GammaSpace.{b} n}

section Globular

/-- A natural family of maps takes globular simplices to globular ones. -/
theorem app_mem_globularSubcomplex (U : UTrans V T) {p : SegalGamma × (MultiSimplex n)ᵒᵖ}
    {d : SimplexCategoryᵒᵖ} {x : (V.obj p).obj d}
    (hx : x ∈ (globularSubcomplex (V.level p.1.card) p.2).obj d) :
    (U.app p).app d x ∈ (globularSubcomplex (T.level p.1.card) p.2).obj d := by
  intro i j g hj
  have nat : ∀ {k k' : MultiSimplex n} (u : k' ⟶ k) (z : (V.obj (p.1, op k)).obj d),
      (T.map (X := (p.1, op k)) (Y := (p.1, op k')) (𝟙 p.1, u.op)).app d
        ((U.app (p.1, op k)).app d z) = (U.app (p.1, op k')).app d
          ((V.map (X := (p.1, op k)) (Y := (p.1, op k')) (𝟙 p.1, u.op)).app d z) :=
    fun {k k'} u z ↦ (U.natural (j := (p.1, op k)) (j' := (p.1, op k')) (𝟙 p.1, u.op) d z).symm
  refine (congrArg _ (nat g x)).trans ((nat _ _).trans (Eq.trans ?_ (nat g x).symm))
  exact congrArg ((U.app (p.1, op j)).app d) (hx i j g hj)

/-- A natural family of maps restricted to the globular parts. -/
def globularTrans (U : UTrans V T) : UTrans (globularGamma V) (globularGamma T) where
  app p :=
    { app d x := ⟨(U.app p).app d x.1, app_mem_globularSubcomplex U x.2⟩
      naturality g x := Subtype.ext ((U.app p).naturality g x.1) }
  natural f d x := Subtype.ext (U.natural f d x.1)

end Globular

/-- A natural family of maps from a diagram with labelled cells `c` is a labelling when the images
of the cells exhaust the target, their ends are Kan fibrations and the two objects of every pair in
`J` go to one component. -/
structure IsLabelling {I : CellLabels.{u} n} (c : Cells I (V.level 1))
    (J : Set ((V.level 1).Object × (V.level 1).Object)) (U : UTrans V T) : Prop where
  /-- The ends of the cells are Kan fibrations. -/
  hasFibrantEnds : (c.map (levelTrans U 1)).HasFibrantEnds
  /-- The cells exhaust the space. -/
  isExhaustive : (c.map (levelTrans U 1)).IsExhaustive
  /-- The objects of a given pair go to one component. -/
  π₀_mk_eq (p : (V.level 1).Object × (V.level 1).Object) (hp : p ∈ J) :
    SSet.π₀.mk (onObject (levelTrans U 1) p.1) = SSet.π₀.mk (onObject (levelTrans U 1) p.2)

namespace IsLabelling

variable {I : CellLabels.{u} n} {c : Cells I (V.level 1)}
  {J : Set ((V.level 1).Object × (V.level 1).Object)} {U : UTrans V T} (hU : IsLabelling c J U)
  {X : GammaSpace.{b} n}

include hU

omit hU in
/-- The images of the cells along a family followed by a map of diagrams. -/
theorem map_levelTrans_compTrans (c : Cells I (V.level 1)) (U : UTrans V T) (η : T ⟶ X) :
    c.map (levelTrans (compTrans U (ofHom η)) 1) =
      (c.map (levelTrans U 1)).map (ofHom ((Functor.curry.map η).app (SegalGamma.mk 1))) :=
  Cells.map_comp (levelTrans U 1) (ofHom ((Functor.curry.map η).app (SegalGamma.mk 1))) c

/-- A labelling passes to an injectively fibrant diagram weakly equivalent to the given one. -/
theorem comp_ofHom (hT : ∀ p, SSet.KanComplex (T.obj p)) (hX : IsInjectivelyFibrant X) {η : T ⟶ X}
    (hη : IsLevelwiseWeakEquivalence η) : IsLabelling c J (compTrans U (ofHom η)) where
  hasFibrantEnds := Cells.hasFibrantEnds (hX.gammaLevel _) _
  isExhaustive := by
    rw [map_levelTrans_compTrans]
    exact hU.isExhaustive.map_of_isLevelwiseWeakEquivalence
      (φ := (Functor.curry.map η).app (SegalGamma.mk 1)) (fun k ↦ hT (SegalGamma.mk 1, k))
      (hX.gammaLevel _) (fun k ↦ hη (SegalGamma.mk 1, k)) hU.hasFibrantEnds
  π₀_mk_eq p hp := π₀_mk_map ((Functor.curry.map η).app (SegalGamma.mk 1)) (hU.π₀_mk_eq p hp)

/-- A labelling passes to a completion of the fold Segal spaces underlying an injectively fibrant
diagram, with cells of the globular part over the given ones. -/
theorem completed {Z : GammaSpace.{b} n} (hT : IsInjectivelyFibrant T) (hZ : IsInjectivelyFibrant Z)
    (i : ofGammaSpace T ⋙ underlyingSegal n ⟶ ofGammaSpace Z)
    (hi : ∀ m, HigherCat.IsCompletion (i.app m)) {c' : Cells I ((globularGamma V).level 1)}
    (hc : c'.map (ofHom ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1))) = c) :
    IsLabelling c' {p | (p.1.map ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1)),
      p.2.map ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1))) ∈ J}
        (compTrans (globularTrans U) (ofHom (fromGlobular i))) where
  hasFibrantEnds := Cells.hasFibrantEnds (hZ.gammaLevel _) _
  isExhaustive := by
    subst hc
    rw [map_levelTrans_compTrans]
    refine Cells.IsExhaustive.of_isStrictLabelMap (hT.gammaLevel _)
      (isStrictLabelMap_fromGlobular i hT hZ hi) ?_
    have e := (Cells.map_comp (ofHom ((Functor.curry.map (globularInclusion V)).app
      (SegalGamma.mk 1))) (levelTrans U 1) c').symm.trans (Cells.map_comp
        (levelTrans (globularTrans U) 1)
          (ofHom ((Functor.curry.map (globularInclusion T)).app (SegalGamma.mk 1))) c')
    exact e ▸ hU.isExhaustive
  π₀_mk_eq p hp := π₀_mk_map ((Functor.curry.map (fromGlobular i)).app (SegalGamma.mk 1))
    (π₀_mk_eq_of_globularInclusion (hU.π₀_mk_eq _ hp))

end IsLabelling

end PrTensor.Labelling
