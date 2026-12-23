/-
The skein classes of multicurves of a marked surface.
-/
import Canon.Lemmas.MixedLemmas.Skein.ProductClass
import Canon.Skein.DiagramSkein.Statements.DrawnClass

/-!
# The skein classes of multicurves

A multicurve of a marked surface with finitely many marked points has at most one skein class, and
the product of the skein classes of two disjoint multicurves, the ends of the first one before those
of the second, is the skein class of their union.

## Main results

* `MixedLemmas.Skein.IsSkeinClassOf.unique`: a multicurve has at most one skein class.
* `Supplements.isSkeinClassOf_mul`: the product of two skein classes.
-/

open scoped Manifold ContDiff
open _root_.Skein MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {C C' : Set F}
  {R : Type*} [CommRing R] {A : Rˣ} {x y : MarkedSkeinModule o B R A}

/-- A multicurve has at most one skein class. -/
theorem MixedLemmas.Skein.IsSkeinClassOf.unique (hB : B.Finite) (hx : IsSkeinClassOf x C)
    (hy : IsSkeinClassOf y C) : x = y := by
  obtain ⟨D, L, rfl, hD, hL, rfl⟩ := hx
  obtain ⟨D', L', hc, hD', hL', rfl⟩ := hy
  exact congrArg (fun q : MarkedLinkClass (𝓡∂ 2) B => Submodule.Quotient.mk (Finsupp.single q 1))
    (hL.mk_eq_mk hB hL' hD.1 hD'.1 hc.symm)

/-- **The product of two skein classes.**  Let `C` and `C'` be disjoint multicurves of a marked
surface such that in every interval of the boundary without marked points the ends of `C` come
before those of `C'`.  Then the product of their skein classes is the skein class of their union. -/
theorem Supplements.isSkeinClassOf_mul [SecondCountableTopology F] (hB : B.Finite)
    (hx : IsSkeinClassOf x C) (hy : IsSkeinClassOf y C') (hd : Disjoint C C')
    (h : EndsBefore o B C C') : IsSkeinClassOf (x * y) (C ∪ C') := by
  obtain ⟨D, L, rfl, hD, hL, rfl⟩ := hx
  obtain ⟨D', L', rfl, hD', hL', rfl⟩ := hy
  obtain ⟨U, hU, e⟩ := exists_isFlatlyDrawnBy_union hB hL hL' hD.1 hD'.1 hd h
  obtain ⟨E, hE, hm⟩ := exists_isMulticurve_union hD hD' hd
  have hUE : IsDrawnBy o U E := IsFlatlyDrawnBy.isDrawnBy (hE ▸ hU)
  exact ⟨E, U, hE, hm, hUE, (mk_mul_mk_of_isDrawnBy hB hL hL' hD.1 hD'.1 hd h hUE hm.1 hE R A).symm⟩
