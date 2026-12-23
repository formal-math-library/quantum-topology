/-
Hypercohomology of the shifted constant sheaf.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Comparison

/-!
# The shifted constant sheaf

The hypercohomology in degree `m` of the constant sheaf placed in degree `-d` is the singular
cohomology in degree `m + d`.

## Main results

* `FarTopology.CochainSheaf.nonempty_hypercohomology_single_equiv`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial Set

noncomputable section

namespace FarTopology.CochainSheaf

variable (k : Type u) [CommRing k] (X : TopCat.{u})

/-- The constant sheaf in one degree, as a bounded below complex. -/
def unitSinglePlus (a : ℤ) : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  ⟨(CochainComplex.singleFunctor _ a).obj (unitSheaf k X), a, inferInstance⟩

/-- The complex of cochain sheaves shifted to start in degree `-d`. -/
def cochainShiftPlus (d : ℤ) : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X) :=
  ⟨(cochainComplex k X)⟦d⟧, -d, (CochainComplex.isStrictlyGE_iff _ _).2
    fun i hi => isZero_cochainComplex_X k X (show i + d < 0 by omega)⟩

variable {k X} [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V)
include hX

/-- The hypercohomology of the constant sheaf placed in degree `-d` is singular cohomology
shifted by `d`. -/
theorem nonempty_hypercohomology_single_equiv
    (hc : ∀ (x : X) (U : Opens X), x ∈ U → ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧ ContractibleSpace W)
    (d : ℤ) (n : ℕ) {m : ℤ} (hm : d + m = n) :
    Nonempty ((ClassicalLanglands.hypercohomology k X m).obj (unitSinglePlus k X (-d)) ≃ₗ[k]
      singularCohomologyB k X k n) := by
  let s := ((CochainComplex.singleFunctors (TopCat.Sheaf (ModuleCat.{u} k) X)).shiftIso
    d (-d) 0 (add_neg_cancel d)).app (unitSheaf k X)
  let f : unitSinglePlus k X (-d) ⟶ cochainShiftPlus k X d :=
    ObjectProperty.homMk (s.inv ≫ (augmentation k X)⟦d⟧' )
  have := quasiIso_augmentation (k := k) hX hc
  have hf : QuasiIso f.hom := inferInstanceAs (QuasiIso (s.inv ≫ (augmentation k X)⟦d⟧' ))
  have := ClassicalLanglands.isIso_hypercohomology_map_of_quasiIso (k := k) m f hf
  obtain ⟨e₁⟩ := ClassicalLanglands.nonempty_hypercohomologyIso_of_isFlasque
    (cochainShiftPlus k X d) (fun i => isFlasque_cochainComplex_X hX (i + d)) m
  let G := ClassicalLanglands.globalSections k X
  let e₂ := (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) m).mapIso
    (((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso d).app (cochainComplex k X))
  let e₃ := ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
    d m (n : ℤ) hm).app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cochainComplex k X))
  obtain ⟨e₄⟩ := nonempty_homology_globalSections_equiv (k := k) hX n
  exact ⟨((asIso ((ClassicalLanglands.hypercohomology k X m).map f)) ≪≫ e₁ ≪≫ e₂ ≪≫
    e₃).toLinearEquiv.trans e₄⟩

end FarTopology.CochainSheaf
