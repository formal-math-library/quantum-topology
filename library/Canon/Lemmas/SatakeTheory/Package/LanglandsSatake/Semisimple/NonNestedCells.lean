import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.NonNestedExtension
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellIntersectionCohomology

/-!
# Extensions between intersection cohomology modules of cells that are not nested

At a level an extension of `IC_m` by `IC_l` splits if neither cell lies in the closure of the
other. So the extensions whose splitting has to be shown for semisimplicity are those of nested
cells.

## Main results

* `LanglandsSatake.exists_retraction_of_cells_not_nested`: the splitting.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands LanglandsStatement
  SatakePackage.LanglandsStatement TopologicalSpace

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- **Extensions between non-nested cells split.** -/
theorem exists_retraction_of_cells_not_nested {N : ℕ} {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m)
    (hlm : ¬ ρ.schubertCell P N l ⊆ closure (ρ.schubertCell P N m))
    (hml : ¬ ρ.schubertCell P N m ⊆ closure (ρ.schubertCell P N l))
    {A M B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {i : A ⟶ M} {q : M ⟶ B} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hA : ρ.IsIntersectionCohomology P N l A) (hB : ρ.IsIntersectionCohomology P N m B) :
    ∃ r : M ⟶ A, i ≫ r = 𝟙 A := by
  have := ρ.isProper_latticeAmbient N k
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  obtain ⟨hqA, hsA⟩ :=
    MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hl hA
  obtain ⟨hqB, hsB⟩ :=
    MatrixRealisation.IsIntersectionCohomology.isSimpleDModule hG P ρ hm hB
  refine exists_retraction_of_not_nested (A := (⟨A, hqA⟩ : DModule _))
    (B := (⟨B, hqB⟩ : DModule _))
    (U := ⟨(closure (ρ.schubertCell P N l))ᶜ, isClosed_closure.isOpen_compl⟩)
    (W := ⟨(closure (ρ.schubertCell P N m))ᶜ, isClosed_closure.isOpen_compl⟩) ?_
    ((SheafOfModules.isZero_over_iff A).2 hA.2.isZeroOn) (fun h => hml ?_) (fun h => hlm ?_)
    ((SheafOfModules.isZero_over_iff B).2 hB.2.isZeroOn) hM hS
  · intro V hV
    have : IsNoetherian (ρ.latticeAmbient N k).left :=
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom }
    exact NoetherianSpace.isCompact _
  · exact hB.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P m)
      (ρ.isIrreducible_schubertCell hG P hm hB.1) isClosed_closure
      ((SheafOfModules.isZero_over_iff B).1 h)
  · exact hA.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P l)
      (ρ.isIrreducible_schubertCell hG P hl hA.1) isClosed_closure
      ((SheafOfModules.isZero_over_iff A).1 h)

end SatakePackage.LanglandsSatake
