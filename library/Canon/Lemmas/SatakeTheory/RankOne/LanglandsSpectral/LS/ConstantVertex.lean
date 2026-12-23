import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.DiscreteClasses
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SimplicialAlgebra.ConstantAlgebras

/-!
# Constant simplicial algebras as animated algebras

The constant simplicial algebra of an algebra `K` is a discrete animated algebra, so classes of
maps to it are determined by their maps on `π₀`.

## Main results

* `LanglandsSpectral.exists_iso_discreteVertex`;
* `LanglandsSpectral.edgeClass_eq_of_piZero`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
open SSet (edgeClass)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- The animated algebra of a constant simplicial algebra. -/
abbrev constantVertex (K : CommAlgCat.{u} k) : (animatedAlgebras k) _⦋0⦌ :=
  (animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ ((Functor.const SimplexCategoryᵒᵖ).obj K))

/-- A constant simplicial algebra is discrete. -/
theorem exists_iso_discreteVertex (P : (animatedAlgebras k) _⦋0⦌) (hP : P = constantVertex K) :
    ∃ j : Edge P (discreteVertex K), InfinityCat.IsInvertibleEdge j := by
  subst hP
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he⟩ := ((areNaturallyEquivalent_ofAlgebraFunctor_const k).symm).exists_edge
    (nerveEquiv.symm K)
  have h : (nerveMap (Functor.const SimplexCategoryᵒᵖ :
        CommAlgCat.{u} k ⥤ SimplicialObject (CommAlgCat.{u} k)) ≫
      animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm K) =
        constantVertex K :=
    congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  exact ⟨e.ofEq h rfl, InfinityCat.isInvertibleEdge_of_edge_eq (f := e) rfl he⟩

/-- **Classes to a constant simplicial algebra** are determined by `π₀`. -/
theorem edgeClass_eq_of_piZero {a P : (animatedAlgebras k) _⦋0⦌} (hP : P = constantVertex K)
    (e e' : Edge a P)
    (h : edgeMap (animatedAlgebras.piZero k) e = edgeMap (animatedAlgebras.piZero k) e') :
    edgeClass e = edgeClass e' := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨j, hj⟩ := exists_iso_discreteVertex P hP
  have hiso : IsIso (edgeClass j) := (isInvertibleEdge_iff_isIso_class j).1 hj
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct e j
  obtain ⟨c', ⟨s'⟩⟩ := InfinityCat.exists_compStruct e' j
  refine (cancel_mono (edgeClass j)).1 (((TwoCells.nonempty_compStruct_iff e j c).1 ⟨s⟩).trans
    (Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff e' j c').1 ⟨s'⟩).symm))
  refine edgeClass_eq_of_edgeMap_piZero_eq c c' ?_
  rw [← edgeMap_comp _ s, ← edgeMap_comp _ s', h]

end SatakeTheory.RankOne.LanglandsSpectral

end
