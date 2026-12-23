import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.ClosedFunctions
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Finiteness of de Rham cohomology of smooth proper schemes

For a scheme `X` smooth of relative dimension `d` and proper over a field of characteristic zero
the groups `Ext^m(O_X, O_X)` of sheaves of D-modules are finite-dimensional and vanish for
`m > 2d`. On an injective resolution of `O_X` they are computed by the closed global forms of
degree zero, and the short exact sequences of closed forms reduce their cohomology, downwards in
the degree of the forms, to the cohomology of the coherent sheaves `Ω^j_X`.

## Main results

* `ClassicalLanglands.subsingleton_ext_structureModule_of_lt`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open CategoryTheory.Abelian

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]
  (I : InjectiveResolution (structureModule X))

include d in
/-- There are no closed forms of degree above the dimension. -/
theorem isZero_closedFormsComplex_X {j : ℕ} (hj : d < j) (m : ℕ) :
    IsZero ((closedFormsComplex I j).X m) := by
  have : Subsingleton ((formsComplex I j).X m) := ⟨fun η η' =>
    (relativeForm_eq_zero_of_lt (d := d) hj (ofGlobalForms η)).trans
      (relativeForm_eq_zero_of_lt (d := d) hj (ofGlobalForms η')).symm⟩
  have : Subsingleton ((closedFormsComplex I j).X m) :=
    ((ModuleCat.mono_iff_injective ((closedFormsι I j).f m)).1 inferInstance).subsingleton
  exact ModuleCat.isZero_of_subsingleton _

variable [IsProper X.hom]

include d in
/-- The complexes of closed forms have finite homology, none in degree `m` for `2 * d < m + j`. -/
theorem finite_and_isZero_homology_closedFormsComplex : ∀ (e j : ℕ), d < j + e → ∀ m : ℕ,
    Module.Finite (CommRingCat.of k) ((closedFormsComplex I j).homology m) ∧
      (2 * d < m + j → IsZero ((closedFormsComplex I j).homology m)) := by
  intro e
  induction e with
  | zero =>
    intro j hj m
    have h : IsZero ((closedFormsComplex I j).homology m) :=
      ((closedFormsComplex I j).exactAt_iff_isZero_homology m).1
        (ShortComplex.exact_of_isZero_X₂ _ (isZero_closedFormsComplex_X d I (by omega) m))
    have := ModuleCat.subsingleton_of_isZero h
    exact ⟨inferInstance, fun _ => h⟩
  | succ e ih =>
    intro j hj m
    rcases lt_or_ge d j with hdj | hdj
    · exact ih j (by omega) m
    have hS := closedFormsSequence_shortExact I j
    have hK := finite_homology_formsComplex I j m
    cases m with
    | zero =>
      have hmono := HomologicalComplex.mono_homologyMap_of_mono_of_not_rel (closedFormsι I j) 0
        (fun i => by simp)
      exact ⟨Module.Finite.of_injective
        (HomologicalComplex.homologyMap (closedFormsι I j) 0).hom
        ((ModuleCat.mono_iff_injective _).1 hmono), fun h => absurd h (by omega)⟩
    | succ m =>
      have hex := hS.homology_exact₁ m (m + 1) (by simp)
      obtain ⟨hC, hC₀⟩ := ih (j + 1) (by omega) m
      refine ⟨?_, fun h => hex.isZero_X₂ ?_ ?_⟩
      · have hr := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 hex
        have : Module.Finite (CommRingCat.of k)
            (LinearMap.ker (HomologicalComplex.homologyMap (closedFormsι I j) (m + 1)).hom) :=
          Module.Finite.equiv (LinearEquiv.ofEq
            (LinearMap.range (hS.δ m (m + 1) (by simp)).hom) _ hr)
        have : Module.Finite (CommRingCat.of k) _ :=
          Module.Finite.equiv (LinearMap.quotKerEquivRange
            (HomologicalComplex.homologyMap (closedFormsι I j) (m + 1)).hom).symm
        exact Module.Finite.of_submodule_quotient
          (LinearMap.ker (HomologicalComplex.homologyMap (closedFormsι I j) (m + 1)).hom)
      · exact (hC₀ (by omega)).eq_of_src _ _
      · exact (isZero_homology_formsComplex I j d (by omega)).eq_of_tgt _ _

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **It vanishes above twice the dimension.** -/
theorem subsingleton_ext_structureModule_of_lt {m : ℕ} (hm : 2 * d < m) :
    Subsingleton (Ext (structureModule X) (structureModule X) m) := by
  have := SheafOfModules.isGrothendieckAbelian.{u} (differentialOperatorSheaf X)
  let I : InjectiveResolution (structureModule X) := InjectiveResolution.of _
  exact I.subsingleton_ext_of_isZero_homology k _ m
    (((finite_and_isZero_homology_closedFormsComplex d I (d + 1) 0 (by omega) m).2
      (by omega)).of_iso
      (HomologicalComplex.homologyMapIso (asIso (homComplexToClosedForms I)) m))

end SatakeTheory.RankOne.ClassicalLanglands

end
