import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Forms
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-!
# Isometries in the coordinates of the upper half-space

An isometry of hyperbolic space is, in coordinates, a smooth map of the upper half-space to itself,
and the map of a product is the composite.

## Main results

* `Canon.EquivariantForm.chartMap_toEuclidean`
* `Canon.EquivariantForm.contDiffOn_chartMap`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups ContDiff ComplexConjugate

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- The coordinates of a point have positive height. -/
theorem toEuclidean_mem_upperHalf (p : UpperHalfSpace3) : p.toEuclidean ∈ upperHalf := p.height_pos

/-- Every member of the upper half-space is the coordinate vector of a point. -/
theorem exists_toEuclidean_eq {v : Space} (hv : v ∈ upperHalf) :
    ∃ p : UpperHalfSpace3, p.toEuclidean = v :=
  (range_toEuclidean.symm ▸ hv : v ∈ range toEuclidean)

/-- An isometry in coordinates at the coordinates of a point. -/
theorem chartMap_toEuclidean (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p : UpperHalfSpace3) :
    chartMap γ p.toEuclidean = (γ p).toEuclidean := by
  rw [chartMap, euclideanChart_symm_toEuclidean]

/-- An isometry keeps the upper half-space. -/
theorem mapsTo_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    MapsTo (chartMap γ) upperHalf upperHalf := fun _ _ => toEuclidean_mem_upperHalf _

/-- The identity in coordinates. -/
theorem chartMap_one {v : Space} (hv : v ∈ upperHalf) : chartMap 1 v = v := by
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
  exact chartMap_toEuclidean 1 p

/-- A product in coordinates is the composite. -/
theorem chartMap_mul (γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) :
    chartMap (γ * δ) v = chartMap γ (chartMap δ v) := by
  show _ = chartMap γ (δ (euclideanChart.symm v)).toEuclidean
  rw [chartMap_toEuclidean]
  rfl

/-- An isometry and its inverse in coordinates. -/
theorem chartMap_inv_apply (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) : chartMap γ⁻¹ (chartMap γ v) = v := by
  rw [← chartMap_mul, inv_mul_cancel, chartMap_one hv]

/-- The horizontal coordinate. -/
private def baseOf (v : Space) : ℂ := v 0 + v 1 * Complex.I

private theorem baseOf_toEuclidean (p : UpperHalfSpace3) : baseOf p.toEuclidean = p.base :=
  Complex.re_add_im p.base

private theorem contDiff_coe_apply (i : Fin 3) : ContDiff ℝ ∞ fun v : Space => ((v i : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- An isometry is smooth in coordinates. -/
theorem contDiffOn_chartMap (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ContDiffOn ℝ ∞ (chartMap γ) upperHalf := by
  obtain ⟨A, ε, hA⟩ := exists_matrix_smul γ
  have key : ∀ (B : SL(2, ℂ)) (z : Space → ℂ), ContDiff ℝ ∞ z →
      ∀ f : Space → Space, (∀ v ∈ upperHalf, ∃ p : UpperHalfSpace3, p.base = z v ∧
        p.height = v 2 ∧ f v = (B • p).toEuclidean) → ContDiffOn ℝ ∞ f upperHalf := by
    intro B z hz f hf
    set t : Space → ℂ := fun v => (v 2 : ℂ)
    have ht : ContDiff ℝ ∞ t := contDiff_coe_apply 2
    set N : Space → ℝ := fun v =>
      Complex.normSq (B 1 0 * z v + B 1 1) + Complex.normSq (B 1 0) * v 2 ^ 2
    have hw : ContDiff ℝ ∞ fun v => B 1 0 * z v + B 1 1 :=
      (contDiff_const.mul hz).add contDiff_const
    have hN : ContDiff ℝ ∞ N := by
      refine ContDiff.add ?_ (contDiff_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2))
      simp only [Complex.normSq_apply]
      exact ((Complex.reCLM.contDiff.comp hw).mul (Complex.reCLM.contDiff.comp hw)).add
        ((Complex.imCLM.contDiff.comp hw).mul (Complex.imCLM.contDiff.comp hw))
    have hN0 : ∀ v ∈ upperHalf, N v ≠ 0 := fun v hv => by
      obtain ⟨p, h1, h2, -⟩ := hf v hv
      have := (p.heightFactor_pos B).ne'
      rwa [heightFactor, h1, h2] at this
    set b : Space → ℂ := fun v => ((B 0 0 * z v + B 0 1) * conj (B 1 0 * z v + B 1 1) +
      B 0 0 * conj (B 1 0) * t v ^ 2) * (((N v)⁻¹ : ℝ) : ℂ)
    have hb : ContDiffOn ℝ ∞ b upperHalf :=
      ((((contDiff_const.mul hz).add contDiff_const).mul
        (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hw)).add
          (contDiff_const.mul (ht.pow 2))).contDiffOn.mul
            (Complex.ofRealCLM.contDiff.comp_contDiffOn (hN.contDiffOn.inv hN0))
    refine (contDiffOn_piLp 2).2 fun i => ?_
    have hval : ∀ v ∈ upperHalf, f v = !₂[(b v).re, (b v).im, v 2 / N v] := fun v hv => by
      obtain ⟨p, h1, h2, h3⟩ := hf v hv
      rw [h3, smul_def]
      simp [poincareExtension, heightFactor, UpperHalfSpace3.toEuclidean, b, N, t, h1, h2,
        div_eq_mul_inv]
    refine ContDiffOn.congr ?_ fun v hv => congrArg (· i) (hval v hv)
    fin_cases i
    · exact Complex.reCLM.contDiff.comp_contDiffOn hb
    · exact Complex.imCLM.contDiff.comp_contDiffOn hb
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.div hN.contDiffOn hN0
  have hz : ContDiff ℝ ∞ baseOf :=
    (contDiff_coe_apply 0).add ((contDiff_coe_apply 1).mul contDiff_const)
  cases ε with
  | false =>
    refine key A baseOf hz _ fun v hv => ?_
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    exact ⟨p, (baseOf_toEuclidean p).symm, rfl, by rw [chartMap_toEuclidean, hA]; rfl⟩
  | true =>
    refine key A (fun v => conj (baseOf v))
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hz) _ fun v hv => ?_
    obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
    exact ⟨conjugation p, by rw [baseOf_toEuclidean]; rfl, rfl,
      by rw [chartMap_toEuclidean, hA]; rfl⟩

end Canon.EquivariantForm

end
