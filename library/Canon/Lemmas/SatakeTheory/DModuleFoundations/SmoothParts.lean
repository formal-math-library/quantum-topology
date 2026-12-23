import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.SmoothCoordinates

/-!
# The smooth locus and its parts

The smooth locus of a scheme locally of finite presentation over a field is the union of its parts
of the different dimensions.
-/

universe u

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory TopologicalSpace

/-- The points where a scheme over a field is smooth are those of its parts of the different
dimensions. -/
theorem smoothLocus_eq_iSup_dimensionLocus {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFinitePresentation X.hom] :
    X.hom.smoothLocus = ⨆ n, dimensionLocus X n := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun n => sSup_le fun U hU x hx => ?_)
  · let W := X.hom.smoothLocus
    have h := (Scheme.Hom.preimage_smoothLocus_eq W.ι X.hom).symm.trans W.ι_preimage_self
    have : Smooth (W.ι ≫ X.hom) := Scheme.Hom.smoothLocus_eq_top_iff.1 h
    have : Smooth (Over.mk (W.ι ≫ X.hom)).hom := this
    obtain ⟨n, V, hV, hxV, hVn⟩ := exists_standardSmooth_nhd (X := Over.mk (W.ι ≫ X.hom)) ⟨x, hx⟩
    obtain ⟨U, hU, hxU⟩ := Opens.mem_sSup.1 (le_dimensionLocus hV hVn hxV)
    change W.toScheme.Opens at U
    have : SmoothOfRelativeDimension n (U.ι ≫ W.ι ≫ X.hom) := hU
    refine Opens.mem_iSup.2 ⟨n, Opens.mem_sSup.2 ⟨(U.ι ≫ W.ι).opensRange, ?_, ⟨⟨x, hx⟩, hxU⟩, rfl⟩⟩
    have e : (U.ι ≫ W.ι).opensRange.ι ≫ X.hom =
        (U.ι ≫ W.ι).isoOpensRange.inv ≫ U.ι ≫ W.ι ≫ X.hom := by
      rw [← Category.assoc U.ι, Scheme.Hom.isoOpensRange_inv_comp_assoc]
    change SmoothOfRelativeDimension n ((U.ι ≫ W.ι).opensRange.ι ≫ X.hom)
    rw [e]
    simpa using smoothOfRelativeDimension_comp (n := 0) (m := n) (U.ι ≫ W.ι).isoOpensRange.inv
      (U.ι ≫ W.ι ≫ X.hom)
  · have : SmoothOfRelativeDimension n (U.ι ≫ X.hom) := hU
    have : Smooth (U.ι ≫ X.hom) := SmoothOfRelativeDimension.smooth n _
    have h := (Scheme.Hom.preimage_smoothLocus_eq U.ι X.hom).trans (Scheme.Hom.smoothLocus_eq_top _)
    exact h.ge (show (⟨x, hx⟩ : U) ∈ ⊤ from trivial)

/-- The parts of the different dimensions cover the smooth locus. For a smooth scheme this is
`ClassicalLanglands.iSup_dimensionLocus`. -/
theorem DimensionTests.iSup_dimensionLocus {k : Type u} [Field k]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFinitePresentation X.hom] :
    ⨆ n, dimensionLocus X n = X.hom.smoothLocus :=
  (smoothLocus_eq_iSup_dimensionLocus X).symm

end ClassicalLanglands
