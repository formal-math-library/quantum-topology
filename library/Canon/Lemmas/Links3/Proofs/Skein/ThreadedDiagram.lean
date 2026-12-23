/-
Threaded diagrams given by parametrised curves and threaded diagrams given by smooth links.
-/
import Canon.Lemmas.Algebra.ListProdOfFn
import Canon.Lemmas.Links.Proofs.Skein.BoundaryAlgebra
import Canon.Lemmas.Links2.Proofs.Surface.PrimitiveDiagram
import Canon.Lemmas.Skein.ThreadedDiagram
import Canon.Other.Proofs.Lemmas.Skein.ThreadedSkein

/-!
# Products of polynomials along the curves of a diagram

`Canon.ThreadedDiagram.polynomialProduct` multiplies, over the components of a primitive diagram
with integers, the values of given polynomials at the classes of the components.  For the
Chebyshev polynomials it is the skein `Skein.ThreadedDiagram.skein` of the diagram.  The surface may
have a boundary; the curves of the official diagrams lie in its interior.

## Main definitions and results

* `Published3.Links.ThreadedDiagram.SameCurves`: two diagrams with integers, one of each kind,
  have the same curves and integers.
* `Published3.Links.ThreadedDiagram.exists_sameCurves_iff`,
  `Published3.Links.ThreadedDiagram.exists_sameCurves_symm`: which diagrams of the one kind have a
  partner of the other kind.
* `Published3.Links.ThreadedDiagram.polynomialProduct_eq_skein`: the two skeins agree.
-/

open Set Function Published Published2.Links.Surface
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.ThreadedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {D : Canon.ThreadedDiagram (𝓡∂ 2) F} {w : Skein.ThreadedDiagram F}

variable (D w) in
/-- The diagrams `D` and `w`, with an integer at each component, have the same curves, as subsets
of the surface, with the same integers, up to the numbering of the components. -/
def SameCurves : Prop :=
  ∃ σ : Fin D.diagram.numComponents ≃ Fin w.n, ∀ i,
    range (w.curves (σ i)) = (D.diagram.component i).range ∧ w.colour (σ i) = D.degree i

/-- A diagram with the curves of an official one lies in the interior of the surface. -/
theorem SameCurves.support_subset (h : SameCurves D w) :
    D.diagram.support ⊆ (𝓡∂ 2).interior F := by
  obtain ⟨σ, hσ⟩ := h
  exact iUnion_subset fun i => (hσ i).1 ▸ range_subset_iff.2 (w.isInteriorPoint (σ i))

/-- **Diagrams given by parametrised curves are diagrams given by smooth links**, exactly if they
lie in the interior of the surface. -/
theorem exists_sameCurves_iff :
    (∃ w : Skein.ThreadedDiagram F, SameCurves D w) ↔
      D.diagram.support ⊆ (𝓡∂ 2).interior F := by
  refine ⟨fun ⟨w, h⟩ => h.support_subset, fun hD => ?_⟩
  have hs : ∀ i, Surface.IsSmoothSimpleClosedCurve (D.diagram.component i).range := fun i =>
    isSmoothSimpleClosedCurve_iff.2
      ⟨_, rfl, (subset_iUnion (fun i => (D.diagram.component i).range) i).trans hD⟩
  obtain ⟨w, hn, hw⟩ := Skein.ThreadedDiagram.exists_of_family
    (c := fun i => (D.diagram.component i).range)
    (fun i => ⟨hs i, fun h => D.diagram.not_boundsDisc i ((boundsSmoothDisk_iff (hs i)).1 h)⟩)
    D.diagram.disjoint (fun i j h => by
      rcases eq_or_ne i j with rfl | hij
      · exact Surface.not_coboundSmoothAnnulus_self _ h
      · exact D.isPrimitive hij h.coboundAnnulus) D.degree
  exact ⟨w, finCongr hn.symm, hw⟩

/-- **Diagrams given by smooth links are diagrams given by parametrised curves.** -/
theorem exists_sameCurves_symm (w : Skein.ThreadedDiagram F) :
    ∃ D : Canon.ThreadedDiagram (𝓡∂ 2) F, SameCurves D w := by
  have hs := w.isSmoothSimpleClosedCurve_range
  choose γ hγ _ using fun i => isSmoothSimpleClosedCurve_iff.1 (hs i)
  refine ⟨⟨⟨w.n, γ, fun i j hij => ?_, fun i h => ?_⟩, fun i j _ h => ?_, w.colour⟩,
    Equiv.refl _, fun i => ⟨(hγ i).symm, rfl⟩⟩
  · simpa only [hγ] using w.disjoint_range hij
  · exact w.not_boundsSmoothDisk_range i ((boundsSmoothDisk_iff (hs i)).2 (hγ i ▸ h))
  · refine w.not_coboundSmoothAnnulus_range i j ((coboundSmoothAnnulus_iff (hs i) (hs j)
      fun h => w.not_boundsSmoothDisk_range i h).2 ?_)
    rw [← hγ, ← hγ]
    exact h

variable [SecondCountableTopology F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
  (A : Rˣ)

/-- The comparison of the skein algebras takes the product of the values of polynomials at the
classes of the components to the same product, formed along the smooth link. -/
theorem skeinAlgebraEquiv_polynomialProduct (p : ℕ → Polynomial R) (h : SameCurves D w) :
    Links.BoundarySkein.skeinAlgebraEquiv o R A (by simp) (D.polynomialProduct o.toOther R A p) =
      (List.ofFn fun i => Polynomial.aeval (Skein.curveClass o R A (range (w.curves i)))
        (p (w.colour i))).prod := by
  have hD := h.support_subset
  obtain ⟨σ, hσ⟩ := h
  rw [Canon.ThreadedDiagram.polynomialProduct, map_list_prod, List.map_ofFn]
  refine List.prod_ofFn_eq_of_equiv σ _ _ (fun i => ?_) fun i j hij =>
    Skein.ThreadedDiagram.commute_aeval_curveClass o R A w hij _ _
  rw [(hσ i).1, (hσ i).2]
  refine Eq.trans ?_ (Polynomial.aeval_algHom_apply
    (Links.BoundarySkein.skeinAlgebraEquiv o R A _).toAlgHom _ _)
  refine congrArg (fun x => Polynomial.aeval x (p (D.degree i))) ?_
  exact (Links.BoundarySkein.skeinAlgebraEquiv_skein o R A _ (D.diagram.component i) fun t =>
    hD (mem_iUnion.2 ⟨i, t, rfl⟩)).symm

/-- **Products of Chebyshev polynomials are the skeins of threaded diagrams.**  On an oriented
surface let `D` and `w` be diagrams with the same curves and integers.  If `p k` is the Chebyshev
polynomial for every integer `k` of the diagrams, the comparison of the skein algebras takes the
product of `D` for the polynomials `p` to the skein of `w`. -/
theorem polynomialProduct_eq_skein {p : ℕ → Polynomial R} (h : SameCurves D w)
    (hp : ∀ i, p (D.degree i) = Polynomial.Chebyshev.C R (D.degree i)) :
    Links.BoundarySkein.skeinAlgebraEquiv o R A (by simp) (D.polynomialProduct o.toOther R A p) =
      w.skein o R A := by
  rw [skeinAlgebraEquiv_polynomialProduct o R A p h, Skein.ThreadedDiagram.skein]
  obtain ⟨σ, hσ⟩ := h
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  have hi := (hσ (σ.symm i)).2
  rw [Equiv.apply_symm_apply] at hi
  rw [hi, hp]

end Published3.Links.ThreadedDiagram
