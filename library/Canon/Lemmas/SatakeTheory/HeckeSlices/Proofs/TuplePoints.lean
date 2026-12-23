import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeSmoothness
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceValue

/-!
# Bundles with a root and a point of the curve

A bundle with a root and a point of the curve gives a map from the points of its algebra.  Maps
between such bundles are maps of bundles with a root that keep the point of the curve.

## Main definitions and results

* `SatakeTheory.HeckeSlices.tupleFunctor`: the points of a bundle with a root and a point of the
  curve.
* `SatakeTheory.HeckeSlices.tupleHom`: maps that keep the point of the curve.
* `SatakeTheory.HeckeSlices.exists_eq_tuplePoint`: all points of the product are of this form.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement.PuncturedDiscData SatakeTheory.CoarseFunctor
  SatakeTheory.Transforms
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}

/-- The points of a bundle with a root and a point of the curve. -/
def tupleFunctor (e : (squareRootGerbe L).obj)
    (x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X) :
    (schemePoints (testScheme (bundleAt e).algebra)).toBasedCategory ⥤ᵇ
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).toBasedCategory :=
  (pointFunctor _ (𝟙 (pointSpec (tuplePoint e x))) :)

/-- Points of the product are bundles with a root and a point of the curve. -/
theorem exists_eq_tuplePoint
    (t : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj) :
    ∃ (e : (squareRootGerbe L).obj) (x : _), t = tuplePoint e x := by
  have h : (squareRootGerbe L).p.obj t.fst = t.snd.1 := (FiberProductPoint.base_eq t).symm
  obtain ⟨e, ⟨A, y⟩, i, hi⟩ := t
  change (squareRootGerbe L).p.obj e = A at h
  subst h
  have hi' : i = Iso.refl _ := by
    refine Iso.ext ?_
    exact iso_hom_eq (B := squareRootGerbe L) (Y := pointsStack X (Labels.{u} 0)) ⟨e, ⟨_, y⟩, i, hi⟩
  subst hi'
  have hy : y = fun _ => y ⟨0⟩ := funext fun j => congrArg y
    (Subsingleton.elim (α := ULift (Fin 1)) _ _)
  refine ⟨e, y ⟨0⟩, ?_⟩
  rw [hy]
  rfl

variable {e e' : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X}
  {x' : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e')) ⟶ X}

/-- The points of the curve of a map of tuples. -/
theorem tupleHom_position (f : tuplePoint e x ⟶ tuplePoint e' x') :
    algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map f.fst)).hom ≫ x = x' := by
  have h : (FiberProductPoint.Hom.snd f).1 =
      BunPoint.Hom.map ((squareRootGerbeProj L).map (FiberProductPoint.Hom.fst f)) :=
    ((Category.id_comp _).symm.trans (FiberProductPoint.Hom.w f).symm).trans (Category.comp_id _)
  exact (congrArg (fun φ => (algSpec (.of k)).map (Quiver.Hom.op φ) ≫ x) h.symm).trans
    (congrFun (FiberProductPoint.Hom.snd f).2 ⟨0⟩)

/-- Maps of bundles with a root that keep the point of the curve. -/
def tupleHom (f : e ⟶ e')
    (hf : algHomEquivSpec (BunPoint.Hom.map ((squareRootGerbeProj L).map f)).hom ≫ x = x') :
    tuplePoint e x ⟶ tuplePoint e' x' where
  fst := f
  snd := ⟨BunPoint.Hom.map ((squareRootGerbeProj L).map f), funext fun _ => hf⟩
  w := (Category.comp_id _).trans (Category.id_comp _).symm

/-- They are determined by the map of bundles. -/
theorem tupleHom_ext {f g : tuplePoint e x ⟶ tuplePoint e' x'} (h : f.fst = g.fst) : f = g := by
  have key (f : tuplePoint e x ⟶ tuplePoint e' x') : (FiberProductPoint.Hom.snd f).1 =
      BunPoint.Hom.map ((squareRootGerbeProj L).map (FiberProductPoint.Hom.fst f)) :=
    ((Category.id_comp _).symm.trans (FiberProductPoint.Hom.w f).symm).trans (Category.comp_id _)
  refine FiberProductPoint.Hom.ext h (CategoryOfElements.ext _ _ _ ((key f).trans (Eq.trans ?_
    (key g).symm)))
  exact congrArg (fun f => BunPoint.Hom.map ((squareRootGerbeProj L).map f)) h

end SatakeTheory.HeckeSlices

end
