import Canon.Lemmas.LanglandsTheory.UnitLocus.Extension
import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceTypes
import Canon.Lemmas.SatakeTheory.PointWindow.LiftedPoints

/-!
# The variety of lattices of a weight

The lattices of the loops in the closure of the orbit of a cocharacter form an integral projective
variety, on which the lattices locally come from loops.

## Main definitions and results

* `SatakeTheory.HeckeSlices.schubertScheme`: the variety.
* `SatakeTheory.HeckeSlices.schubertι`: its inclusion in the ambient scheme of the lattices.
* `SatakeTheory.HeckeSlices.isIntegral_schubertScheme`: it is integral.
* `SatakeTheory.HeckeSlices.exists_hasLoop`: the loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra
open LanglandsStatement.PuncturedDiscData SatakeTheory.OneLabel SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) (N : ℕ) (l : Λ →+ ℤ)

/-- The ideal of the closure of an orbit. -/
abbrev schubertIdeal : (ρ.latticeAmbient N k).left.IdealSheafData :=
  .vanishingIdeal ⟨ρ.schubertVariety T N l, isClosed_closure⟩

/-- **The variety of the lattices** in the closure of an orbit. -/
abbrev schubertScheme : Over (Spec (CommRingCat.of k)) :=
  Over.mk ((schubertIdeal T ρ N l).subschemeι ≫ (ρ.latticeAmbient N k).hom)

/-- Its inclusion in the ambient scheme of the lattices. -/
abbrev schubertι : schubertScheme T ρ N l ⟶ ρ.latticeAmbient N k :=
  Over.homMk (schubertIdeal T ρ N l).subschemeι

instance : IsProper (schubertScheme T ρ N l).hom :=
  have := ρ.isProper_latticeAmbient N k
  inferInstanceAs (IsProper (_ ≫ _))

instance : IsClosedImmersion (schubertι T ρ N l).left :=
  inferInstanceAs (IsClosedImmersion (schubertIdeal T ρ N l).subschemeι)

/-- Its points. -/
theorem range_schubertι : Set.range (schubertι T ρ N l).left = ρ.schubertVariety T N l :=
  (schubertIdeal T ρ N l).range_subschemeι.trans
    (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

variable {ρ N l} [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- The closure of an orbit is irreducible. -/
theorem isIrreducible_schubertVariety (hb : ρ.IsBounded N (T.loopPoint l)) :
    IsIrreducible (ρ.schubertVariety T N l) := by
  obtain ⟨m, ⟨hm, hlm⟩, -⟩ := T.existsUnique_mem_arcOrbit hH (T.grassmannianPoint l)
  have h : ρ.schubertPoints T N l = ρ.schubertPoints T N m := by
    simp only [MatrixRealisation.schubertPoints, LanglandsSatake.arcOrbit_eq_of_mem T hlm]
  rw [MatrixRealisation.schubertVariety, h, ← MatrixRealisation.schubertVariety,
    ← ρ.closure_schubertCell hH T hm]
  exact (ρ.isIrreducible_schubertCell hH T hm
    ((ρ.schubertPoints_nonempty_iff T).1 (h ▸ (ρ.schubertPoints_nonempty_iff T).2 hb))).closure

/-- **The variety is integral.** -/
theorem isIntegral_schubertScheme (hb : ρ.IsBounded N (T.loopPoint l)) :
    IsIntegral (schubertScheme T ρ N l).left := by
  have : IrreducibleSpace (schubertScheme T ρ N l).left := by
    have := Subtype.irreducibleSpace ((range_schubertι T ρ N l).symm ▸
      isIrreducible_schubertVariety T hH hb)
    exact (schubertIdeal T ρ N l).subschemeι.isEmbedding.toHomeomorph.irreducibleSpace_iff.2 this
  have : IsReduced (schubertScheme T ρ N l).left := Scheme.isReduced_subscheme_vanishingIdeal _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- **The lattices come from loops**, locally. -/
theorem exists_hasLoop [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    (γ : (schubertScheme T ρ N l).left) : ∃ U, γ ∈ U ∧ HasLoop (schubertι T ρ N l) U := by
  have : IsReduced (schubertScheme T ρ N l).left := Scheme.isReduced_subscheme_vanishingIdeal _
  obtain ⟨W, hW, hγ, -⟩ := exists_isAffineOpen_mem_and_subset (x := γ) (U := ⊤) trivial
  have : IsAffine (openPart W).left := hW
  obtain ⟨A, ⟨e⟩⟩ := LanglandsTheory.UnitLocus.exists_iso_testScheme (openPart W)
  let j : testScheme A ⟶ schubertScheme T ρ N l := e.inv ≫ openPartι W
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (e.inv.left ≫ W.ι))
  have : _root_.IsReduced A := (affine_isReduced_iff (.of A)).1
    (isReduced_of_isOpenImmersion (X := (testScheme A).left) j.left)
  obtain ⟨f, hf, g, hg, h⟩ := exists_loop_of_point hH T (ρ := ρ) (N := N) (R := A)
    (a := (j ≫ schubertι T ρ N l).left) (Over.w _) (by
      refine (Set.range_comp_subset_range j.left (schubertι T ρ N l).left).trans ?_
      rw [range_schubertι]
      exact closure_mono (Set.image_mono fun g hg => ⟨hg.1, trivial⟩)) (e.hom.left ⟨γ, hγ⟩)
  let q : testScheme (CommAlgCat.of k (Localization.Away f)) ⟶ testScheme A :=
    testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f)))
  have : IsOpenImmersion q.left := inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (algebraMap A (Localization.Away f)))))
  have : IsOpenImmersion (q ≫ j).left := inferInstanceAs (IsOpenImmersion (q.left ≫ j.left))
  refine ⟨(q ≫ j).left.opensRange, ?_, _, Over.isoMk (q ≫ j).left.isoOpensRange ?_, g,
    ⟨g, hg, rfl⟩, ?_⟩
  · obtain ⟨z, hz⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).ge hf
    exact ⟨z, (congrArg j.left hz).trans (congrArg (fun φ : openPart W ⟶ openPart W =>
      W.ι (φ.left ⟨γ, hγ⟩)) e.hom_inv_id)⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (q ≫ j).left.isoOpensRange_hom_ι)).trans (Over.w (q ≫ j))
  · refine Over.OverMorphism.ext ((classWindow_left _ hg rfl).trans (h.trans ?_))
    exact (congrArg (· ≫ (schubertι T ρ N l).left) (q ≫ j).left.isoOpensRange_hom_ι).symm

end SatakeTheory.HeckeSlices

end
