import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairSliceFacts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductFactorFibre

/-!
# The squares of the multiplication of a family with the slices of windows

At a point of the parameters the multiplication of a family, read in the graphs of level zero,
gives a map `windowMultAt` of the pair of windows; the multiplication commutes with it through
the retractions and through the slices, and carries the functions of the parameters to those of
the source. Where the root is the origin this map is the composition of graphs and its parts are
those of the multiplication.

## Main definitions

* `LanglandsSatake.windowMultAt`: the multiplication at a point, in the graphs of level zero.

## Main results

* `LanglandsSatake.familyMult_inverseLattice`: the square with the retractions.
* `LanglandsSatake.preimage_codimensionLocus_familyMult_graphComp`: the parts at the origin.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {R : Type u} [CommRing R] [Algebra k R] (b c : ℕ) (s : R) (φ : R →ₐ[k] k)

/-- The multiplication at a point, read in the graphs of level zero. -/
abbrev windowMultAt : graphAmbient ρ b c ⨯ graphAmbient ρ 0 b ⟶ graphAmbient ρ 0 c :=
  pairSlice ρ b c φ ≫ familyMult ρ b c s ≫ prod.fst ≫ inverseLattice ρ c

/-- **The square with the retractions**: the multiplication in the graphs of level zero is the
retraction followed by its value at the point. -/
theorem familyMult_inverseLattice :
    familyMult ρ b c s ≫ prod.fst ≫ inverseLattice ρ c =
      prod.map (sliceRetraction (familyShiftIso ρ b c s) φ) (𝟙 _) ≫ windowMultAt ρ b c s φ := by
  have h := congrArg (· ≫ inverseLattice ρ c) (familyMult_sliceRetraction ρ b c s φ)
  simpa only [windowMultAt, pairSlice, Category.assoc] using h.symm

/-- **Where the root is the origin** the value is the composition of graphs. -/
theorem windowMultAt_eq_graphComp (h0 : φ s = 0) :
    windowMultAt ρ b c s φ = graphComp ρ 0 b c := by
  have := isIso_graphLattice_zero ρ c
  have h := congrArg (· ≫ inverseLattice ρ c) (rationalSlice_familyMult ρ b c s φ h0)
  simp only [Category.assoc] at h
  rw [windowMultAt, pairSlice, h, inverseLattice, IsIso.hom_inv_id, Category.comp_id]

/-- **The functions of the parameters along the multiplication** are those of the source. -/
theorem familyMult_appTop_parameterFunction (r : R) :
    (familyMult ρ b c s).left.appTop (parameterFunction (ρ.latticeAmbient c k) r) =
      pairParameter ρ b c r := by
  rw [pairParameter, parameterFunction, parameterFunction, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← Over.comp_left,
    familyMult_snd]

variable [Smooth ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b).hom]
  [Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).hom] [Smooth (ρ.latticeAmbient c k).hom]
  [Smooth (graphAmbient ρ 0 c).hom] [Smooth (ρ.latticeAmbient c k ⨯ baseOver k R).hom]

/-- **The parts of the composition of graphs are those of the multiplication of the family.** -/
theorem preimage_codimensionLocus_familyMult_graphComp
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) (h0 : φ s = 0) (δ n : ℕ) :
    (pairSlice ρ b c φ).left ⁻¹ᵁ codimensionLocus (familyMult ρ b c s) δ n =
      codimensionLocus (graphComp ρ 0 b c) δ n :=
  (preimage_codimensionLocus_familyMult ρ b c s φ hd h0 δ n).trans
    (codimensionLocus_graphComp_lattice ρ b c δ n)

end SatakePackage.LanglandsSatake

end
