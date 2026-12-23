import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.CellModules
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopSpaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LiftIntermediate

/-!
# Simple objects on the spaces of graphs of loops

For a self-dual realisation the graphs of loops lie in one component of the graph ambient, an
irreducible variety. The lift of a simple module of the Satake category restricts there to the
intermediate extension of the graphs over one orbit, so the members of a simple object lift to cell
modules in all wide windows.

## Main results

* `SatakeTheory.IsSelfDual.irreducibleSpace_loopSpace`, `SatakeTheory.smoothSeparated_loopSpace`: the
  component.
* `SatakeTheory.IsSelfDual.isCellModule_loopLift`: the lift of a simple module.
* `SatakeTheory.IsSelfDual.exists_isCellModule_loopLift`: the lifts of a simple object.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b : ℕ}

/-- The component of the graphs of loops is irreducible. -/
theorem IsSelfDual.irreducibleSpace_loopSpace (hρ : IsSelfDual ρ) (hab : a ≤ b) :
    IrreducibleSpace (loopSpace ρ a b).toOver.left :=
  isIrreducible_iff_irreducibleSpace.1 (hρ.loopPart_spec hab).2.1

variable (ρ a b) in
/-- The component of the graphs of loops is smooth, separated and of finite type. -/
theorem smoothSeparated_loopSpace : smoothSeparated k (loopSpace ρ a b).toOver :=
  (restrictOpen (graphVariety ρ a b) (loopPart ρ a b)).property

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.BorelTorus k H X} (hρ : IsSelfDual ρ)

include hG hρ

/-- **The lift of a simple module is a cell module** on the component of the graphs of loops. -/
theorem IsSelfDual.isCellModule_loopLift (hab : a ≤ b)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P a b A) (hS : IsSimpleDModule A) :
    IsCellModule (loopSpace ρ a b).toOver
      ((modulePullback (loopι ρ a b).map).obj ((graphLift ρ a b).obj A)) := by
  obtain ⟨m, hm, hI⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P (𝟙 A) hA.1 hS
  obtain ⟨h, hi⟩ := isIntermediateExtensionOfStructure_graphLift_schubertCell hG hab hA hm hI
  let Z := (graphLocus ρ a b : Set (graphAmbient ρ a b).left) ∩
    (graphLattice ρ a b).left ⁻¹' ρ.schubertCell P b m
  let f := (loopι ρ a b).map
  have hc : IsLocallyClosed (f.left ⁻¹' Z) :=
    ((graphLocus ρ a b).isClosed.isLocallyClosed.inter ((ρ.isLocallyClosed_schubertCell P
      m).preimage (graphLattice ρ a b).left.continuous)).preimage f.left.continuous
  obtain ⟨x, hx⟩ := hi.1
  have hi' : IsIrreducible (f.left ⁻¹' Z) :=
    ⟨⟨⟨x, (hρ.loopPart_spec hab).2.2 hx.1⟩, hx⟩, hi.2.preimage f.left.isOpenEmbedding⟩
  have := (smoothSeparated_loopSpace ρ a b).1
  obtain ⟨_, -, _⟩ := (graphVariety ρ a b).property
  have := LocallyOfFiniteType.isLocallyNoetherian (graphAmbient ρ a b).hom
  have : CompactSpace (graphAmbient ρ a b).left :=
    QuasiCompact.compactSpace_of_compactSpace (graphAmbient ρ a b).hom
  have : IsNoetherian (graphAmbient ρ a b).left := { }
  have : Smooth f.left := (loopι ρ a b).smooth
  have hr := h.transferPullback f
  exact ⟨hr.isSimpleDModule hc hi', _, hc, hi', hr⟩

/-- **The members of a simple object lift to cell modules** in all wide windows. -/
theorem IsSelfDual.exists_isCellModule_loopLift (A : ρ.SatakeCategory P) [Simple A] :
    ∃ n, ∀ a b, a + n ≤ b → IsCellModule (loopSpace ρ a b).toOver
      ((modulePullback (loopι ρ a b).map).obj
        ((graphLift ρ a b).obj (StableSystem.obj A.obj b))) := by
  obtain ⟨l, hl, n, hn⟩ := ρ.exists_isIntersectionCohomologySystem_of_simple hG P A
  exact ⟨max n (satakeLevel ρ P A), fun a b hab => hρ.isCellModule_loopLift hG (by omega)
    (windowModules_member (by omega) (by omega))
    (MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hl (hn b (by omega)))⟩

end SatakeTheory

end
