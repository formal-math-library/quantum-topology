import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.StatementNotions.WebsterWilliamson.Adic.DualComplex
import Canon.StatementNotions.WebsterWilliamson.Adic.VerdierDual

/-!
# The cohomology sheaves of the dual of a complex of `ℓ`-adic systems

## Main results

* `WebsterWilliamson.Adic.isIso_derivedBifunctorUnit_homSystem_app`: the complex `RHom(K, L)` for
  injective systems.
* `WebsterWilliamson.Adic.nonempty_derivedHomSystem_homology_iso`: the sheaves `Ext^j(K, L)` are the
  cohomology sheaves of the complex `RHom(K, L)`, naturally in `K` and `L`.
* `WebsterWilliamson.Adic.nonempty_chartDual_homology_iso`: those of the Verdier dual on a chart.
-/

open CategoryTheory DerivedCategory Functor

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- For a complex `L` of injective `ℓ`-adic systems, the complex `RHom(K, L)` is the complex
`Hom(K, L)` of the maps. -/
theorem isIso_derivedBifunctorUnit_homSystem_app {P} (hP : ∀ n, Injective (P.2.obj.X n)) :
    IsIso ((derivedBifunctorUnit (homSystem S F E)).app P) :=
  isIso_rightDerived_of_embedding (X := extModule S F E)
    (fun _ ↦ ObjectProperty.liftCompιIso _ _ _)
    (sheafHomology (chartAdjunction S F E) (homSystemModuleIso S F E) (extSystemIso S F E))
    (isIso_sheafHomology (chartAdjunction S F E) (homSystemModuleIso S F E) (extSystemIso S F E))
      _ hP

/-- The sheaves `Ext^j(K, L)` of complexes of `ℓ`-adic systems are the cohomology sheaves of the
complex `RHom(K, L)`, naturally in `K` and `L`. -/
theorem nonempty_derivedHomSystem_homology_iso (j : ℤ) :
    Nonempty (derivedHomSystem S F E ⋙ DerivedCategory.homologyFunctor _ j ⋙ (IsModule ℓ).ι ≅
      uncurry.obj (extSystem S F E j)) :=
  nonempty_homology_extSystem_iso S F E (derivedBifunctorUnit (homSystem S F E)) j

/-- The sheaves `Ext^j(K, Λ)` are the cohomology sheaves of the dual complex. -/
theorem nonempty_dualComplex_homology_iso (j : ℤ) :
    Nonempty (dualComplex S F E ⋙ DerivedCategory.homologyFunctor _ j ⋙ (IsModule ℓ).ι ≅
      (extSystem S F E j).flip.obj ((Plus.singleFunctor _ 0).obj (constantSheaf S F E))) := by
  obtain ⟨e⟩ := nonempty_derivedHomSystem_homology_iso (S := S) (F := F) (E := E) j
  exact ⟨((flipFunctor _ _ _).mapIso (curry.mapIso e ≪≫ (currying.unitIso.app _).symm)).app _⟩

section

variable {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)}
  (hx : IsSmooth x) (j : ℤ)

/-- The cohomology sheaves of the Verdier dual on a chart. -/
theorem nonempty_chartDual_homology_iso :
    Nonempty (chartDual F E hx ⋙ DerivedCategory.homologyFunctor _ j ⋙ (IsModule ℓ).ι ≅
      verdierDual F E hx j) :=
  let ⟨e⟩ := nonempty_dualComplex_homology_iso (S := affineStack k B) (F := F) (E := E) j
  ⟨isoWhiskerLeft (chartImage F E hx).rightDerivedFunctorPlus.op e⟩

theorem hasPointwiseWeights_chartDual_iff {K : (Plus (ModuleSystem S F E))ᵒᵖ} {U : Set ℤ} :
    HasPointwiseWeights
        ((DerivedCategory.homologyFunctor _ j).obj ((chartDual F E hx).obj K)).obj U ↔
      HasPointwiseWeights ((verdierDual F E hx j).obj K) U :=
  let ⟨e⟩ := nonempty_chartDual_homology_iso (F := F) (E := E) hx j
  ⟨fun h ↦ h.of_iso (e.app K).symm, fun h ↦ h.of_iso (e.app K)⟩

end

end WebsterWilliamson.Adic
