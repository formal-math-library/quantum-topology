import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StructureSheaves
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourClasses

/-!
# Classes of structure sheaves over a tuple

The structure sheaf on the points over a tuple is the structure sheaf at each colour.  Objects over
a tuple with the same classes at the colours are isomorphic over it.

## Main results

* `SatakeTheory.IsStructureSheaf.colourClass_eq`: the class of a structure sheaf at a colour.
* `SatakeTheory.exists_iso_of_colourClass`: objects with the same classes.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
  {Y : FactorisationOperad.{u + 1}}
  {x y : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}

/-- **The class of the structure sheaf** at a colour is that of the structure sheaf on the points
over the colour. -/
theorem IsStructureSheaf.colourClass_eq (hx : IsStructureSheaf (ω := ω) (a := a) x.1)
    (i : Fin Y.index.card) : colourClass hV x i = sheafClass (structureSheaf _) := by
  obtain ⟨s, hs⟩ := exists_toFamily_eq (p := moduleFamilyProj k)
    ((vertex_mem_fibre_iff _ _ _).1 x.2 : (sheafFamily.proj ω a).app _ x.1 = nerveEquiv.symm Y)
  obtain rfl : (toFibre _ _ _ (ComposableArrows.mk₀ Y)).app _ s = x := Subtype.ext hs
  refine (colourClass_toFibre hV s i).trans (sheafClass_eq_iff.2 ?_)
  exact IsUnitVertex.nonempty_iso (isSymmetricMonoidal_qcoh _) (hx.isUnitVertex hV i)
    (isUnitVertex_structureSheaf _)

/-- **Objects with the same classes** are isomorphic over the tuple. -/
theorem exists_iso_of_colourClass (h : ∀ i, colourClass hV x i = colourClass hV y i) :
    ∃ e : hoObj x.1 ≅ hoObj y.1, (indexFunctor (sheafFamily.proj ω a)).IsHomLift (𝟙 Y) e.hom := by
  obtain ⟨i⟩ := nonempty_iso_of_colourClass hV h
  exact ⟨(fibreHo (sheafFamily.proj ω a) Y).mapIso i,
    isHomLift_fibreHo_map (p := sheafFamily.proj ω a) i.hom⟩

end SatakeTheory

end
