/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Canon.FurtherTheory.StolzTeichner.ProjectiveSpace
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ProjectiveSpace
import Canon.Lemmas.FoundationalLemmas.FixedPoints.EuclideanRetract
import Canon.Lemmas.FurtherNotions.FunctionRing.CompactOpen
import Canon.Models.FurtherNotions.FunctionSpectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Cohomology rings of equivalent ring spectra

An equivalence `A → B` of commutative ring spectra induces isomorphisms `A⁰(K) → B⁰(K)` of the
cohomology rings of compact Euclidean neighbourhood retracts, such as the complex projective spaces.

## Main results

* `FurtherNotions.bijective_cohomologyRing_map`
* `FurtherNotions.bijective_cohomologyRing_map_projectiveSpace`
-/

open CategoryTheory Opposite Topology FurtherTheory Set

noncomputable section

namespace FurtherNotions

/-- The spectrum underlying the function ring spectrum `A^K` of a compact Hausdorff space `K` is the
spectrum of maps from `K` to the one underlying `A`. -/
def underlyingFunctionIso (A : CommutativeRingSpectrum) (K : CompHaus.{0}) :
    underlyingSpectrum.obj ((commutativeFunctionRing.obj A).obj (op K.toTop)) ≅
      functionSpectrum (underlyingSpectrum.obj A) K where
  hom :=
    { app n := ⟨_, (FunctionRing.homeomorphContinuousMap K (A.obj.X n)).continuous⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  inv :=
    { app n := ⟨_, (FunctionRing.homeomorphContinuousMap K (A.obj.X n)).symm.continuous⟩
      app_base _ := rfl
      app_structMap _ _ _ := rfl }
  hom_inv_id := SequentialSpectrum.hom_ext fun _ _ => rfl
  inv_hom_id := SequentialSpectrum.hom_ext fun _ _ => rfl

/-- **Equivalent ring spectra have isomorphic cohomology rings** of compact Euclidean neighbourhood
retracts. -/
theorem bijective_cohomologyRing_map {A B : CommutativeRingSpectrum} {φ : A ⟶ B}
    (hφ : SequentialSpectrum.weakEquivalences (underlyingSpectrum.map φ)) {K : CompHaus.{0}}
    (hK : IsEuclideanNeighborhoodRetract K) :
    Function.Bijective ((cohomologyRing.map φ).app (op K)) :=
  (SequentialSpectrum.weakEquivalences.arrow_mk_iso_iff (Arrow.isoMk (underlyingFunctionIso A K)
    (underlyingFunctionIso B K) (SequentialSpectrum.hom_ext fun _ _ => rfl))).2
      (weakEquivalences_functionMap hφ hK) 0

/-- Every point of a complex projective space has an affine chart. -/
theorem exists_affineChart {m : ℕ} (x : ProjectiveSpace m) :
    ∃ φ : OpenPartialHomeomorph (ProjectiveSpace m) (Fin m → ℂ), x ∈ φ.source := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x.rep_nonzero
  have hq := ProjectiveSpace.isOpenQuotientMap m
  have hc : ∀ k, Continuous fun v : {v : Fin (m + 1) → ℂ // v ≠ 0} => v.1 k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have hrep : ∀ v : {v : Fin (m + 1) → ℂ // v ≠ 0}, ∃ a : ℂ, a ≠ 0 ∧
      (Projectivization.mk' ℂ v).rep = a • v.1 := fun v => by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.1 v.2
    exact ⟨a, a.ne_zero, ha.symm⟩
  have hU : IsOpen {p : ProjectiveSpace m | p.rep i ≠ 0} := by
    refine hq.isQuotientMap.isOpen_preimage.1 ?_
    convert isOpen_ne_fun (hc i) (continuous_const (y := (0 : ℂ))) using 1
    ext v
    obtain ⟨a, ha, h⟩ := hrep v
    show (Projectivization.mk' ℂ v).rep i ≠ 0 ↔ v.1 i ≠ 0
    rw [h, Pi.smul_apply, smul_ne_zero_iff, and_iff_right ha]
  refine ⟨{
    toPartialEquiv := LagrangianFloer.ProjectiveSpace.affineChart i
    open_source := hU
    open_target := isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, hi⟩
  · refine continuousOn_pi.2 fun k => (hq.isQuotientMap.continuousOn_isOpen_iff hU).2 ?_
    have h1 : ∀ v ∈ Projectivization.mk' ℂ ⁻¹' {p : ProjectiveSpace m | p.rep i ≠ 0},
        v.1 i ≠ 0 := fun v hv h => by
      obtain ⟨a, ha, h2⟩ := hrep v
      exact hv (by rw [h2, Pi.smul_apply, h, smul_zero])
    refine ((hc (i.succAbove k)).continuousOn.div (hc i).continuousOn h1).congr fun v hv => ?_
    obtain ⟨a, ha, h2⟩ := hrep v
    show (Projectivization.mk' ℂ v).rep _ / (Projectivization.mk' ℂ v).rep _ = _
    rw [h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ha]
    rfl
  · exact (hq.continuous.comp (Continuous.subtype_mk
      (continuous_const.finInsertNth i continuous_id) fun u =>
        LagrangianFloer.ProjectiveSpace.insertNth_ne_zero i u)).continuousOn

/-- Complex projective spaces are Euclidean neighbourhood retracts. -/
theorem isEuclideanNeighborhoodRetract_projectiveSpace (m : ℕ) :
    IsEuclideanNeighborhoodRetract (ProjectiveSpace m) := by
  let e : (Fin m → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_real_of_complex])
  refine FoundationalLemmas.FixedPoints.isEuclideanNeighborhoodRetract_of_exists_chart _ (2 * m)
    fun x => ?_
  obtain ⟨φ, hφ⟩ := exists_affineChart x
  exact ⟨φ.trans e.toHomeomorph.toOpenPartialHomeomorph, by simpa using hφ⟩

/-- **Equivalent ring spectra have isomorphic cohomology rings** of complex projective spaces. -/
theorem bijective_cohomologyRing_map_projectiveSpace {A B : CommutativeRingSpectrum}
    {φ : A ⟶ B} (hφ : SequentialSpectrum.weakEquivalences (underlyingSpectrum.map φ)) (m : ℕ) :
    Function.Bijective ((cohomologyRing.map φ).app (op (.of (ProjectiveSpace m)))) :=
  bijective_cohomologyRing_map hφ (isEuclideanNeighborhoodRetract_projectiveSpace m)

end FurtherNotions
