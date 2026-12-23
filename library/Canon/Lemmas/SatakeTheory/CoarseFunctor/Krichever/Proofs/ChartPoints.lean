import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.SchemeRestriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SystemAtPoint

/-!
# Families of local systems at a point of a chart

A family of local systems on `X` with parameters `S` restricts to the product of `S` with a chart
of `X`.  At a point of the chart it has the value at the point of `X`.

## Main results

* `SatakeTheory.CoarseFunctor.toPoint_comp_eq_snd`, `SatakeTheory.CoarseFunctor.toPoint_comp_eq_system`:
  the values at a point of a chart.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [CommRing k] {S S' V W : Prestack k} {y : point k ⟶ V} {q : V ⟶ W}
  {z : point k ⟶ W} (hy : y ≫ q = z)

include hy in
theorem toPoint_comp_eq_snd : toPoint S ≫ z = atPoint S y ≫ prod.snd S V ≫ q :=
  (congrArg (toPoint S ≫ ·) hy.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ q) (prod.lift_snd _ _).symm).trans (Category.assoc _ _ _)))

/-- A map of products keeps the points with a given second entry. -/
theorem atPoint_prodMap (f : S ⟶ S') (y : point k ⟶ V) (q : V ⟶ W) :
    atPoint S y ≫ prod.map f q = f ≫ atPoint S' (y ≫ q) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.map_fst, atPoint, atPoint, prod.lift_fst,
      ← Category.assoc, prod.lift_fst, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, prod.map_snd, atPoint, atPoint, prod.lift_snd,
      ← Category.assoc, prod.lift_snd, ← Category.assoc, comp_toPoint, Category.assoc]

end

variable {k : Type u} [Field k]

/-- The value of a family of local systems at a point of a chart. -/
theorem toPoint_comp_eq_system {X : Over (Spec (CommRingCat.of k))} {B S V : Prestack k}
    {f : S ⟶ localSystems X B} {y : point k ⟶ V} {q : V ⟶ (schemePrestack X).deRham}
    {z : point k ⟶ (schemePrestack X).deRham} (hy : y ≫ q = z) {g : point k ⟶ B}
    (hf : toPoint S ≫ g = f ≫ atPoint _ z ≫ universalMap X B) :
    toPoint S ≫ g = atPoint S y ≫ prod.map f q ≫ universalMap X B :=
  hf.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ universalMap X B)
    ((congrArg (f ≫ atPoint _ ·) hy.symm).trans (atPoint_prodMap f y q).symm)).trans
      (Category.assoc _ _ _)))

end SatakeTheory.CoarseFunctor

end
