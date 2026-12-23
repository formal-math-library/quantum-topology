import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.Surgery.Compactness.RicciJet

/-!
# Christoffel symbols, the Ricci tensor and Ricci flows in coordinates

The computations of Ricci flow work with the components of the Christoffel symbols, with fixed
expressions in the derivatives of a metric, and with flows of metrics in coordinates.

## Main results

* `christoffel_eq_sum_gamma`: the official Christoffel symbols have the components `Coord.gamma`.
* `gammaOfJet_agreement`: the symbols of a one-jet are the official ones.
* `ricOfJet_agreement`: the Ricci tensor of a two-jet is the official one.
* `isRicciFlowOn_iff`: a family of metrics is a Ricci flow on an interval exactly when it is a flow
  in coordinates in every chart of the atlas.
-/

open scoped Manifold ContDiff
open Bundle Set
open Riemannian Riemannian.Coord
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 5

namespace Published3.Links.CoordinateFlow

variable {n : ℕ}

/-- **Christoffel symbols.** The official vector `Γ(u, v)` has the components
`∑ Γ^k_ij u^i v^j`, for every family `g` of bilinear forms. -/
theorem christoffel_eq_sum_gamma (g : Space n → Form n) (y u v : Space n) :
    christoffel g y u v = ∑ k, (∑ i, ∑ j, u i * v j * gamma g k i j y) • vec k := by
  have h : christoffelCLM g y u v =
      ∑ i, ∑ j, (u i * v j) • christoffelCLM g y (vec i) (vec j) := by
    conv_lhs => rw [← sum_smul_vec u, ← sum_smul_vec v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [sum_smul_vec (WithLp.toLp 2 fun k => ∑ i, ∑ j, u i * v j * gamma g k i j y),
    ← christoffelCLM_apply, h]
  ext l
  simp [gamma]

/-- The coordinates of a covector given by a bilinear form. -/
theorem vecMul_formMatrix (A : Form n) (c : Space n) (l : Fin n) :
    Matrix.vecMul c (formMatrix A) l = A c (vec l) := by
  rw [bilin_eq_sum A c (vec l)]
  rfl

/-- A bilinear form is invertible exactly when its matrix is. -/
theorem isInvertible_iff_det_ne_zero (A : Form n) :
    A.IsInvertible ↔ (formMatrix A).det ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hA : A (WithLp.toLp 2 v) = 0 := by
      ext w
      conv_lhs => rw [← sum_smul_vec w]
      rw [map_sum]
      exact Finset.sum_eq_zero fun l _ => by
        rw [map_smul, ← vecMul_formMatrix, hv0, Pi.zero_apply, smul_zero]
    have := h.injective (hA.trans (map_zero A).symm)
    exact hv (congrArg WithLp.ofLp this)
  · intro h
    have hinj : Function.Injective (A : Space n →ₗ[ℝ] Space n →L[ℝ] ℝ) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      by_contra hne
      refine h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨u, fun h0 => hne (WithLp.ofLp_injective 2 h0),
        funext fun l => ?_⟩)
      rw [vecMul_formMatrix]
      exact congrArg (fun L : Space n →L[ℝ] ℝ => L (vec l)) hu
    have hfin : Module.finrank ℝ (Space n) = Module.finrank ℝ (Space n →L[ℝ] ℝ) := by
      have e : (Space n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Space n →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
      rw [← e.finrank_eq]
      exact Subspace.dual_finrank_eq.symm
    let e := LinearEquiv.ofBijective (A : Space n →ₗ[ℝ] Space n →L[ℝ] ℝ)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩
    exact ⟨e.toContinuousLinearEquiv, by ext u v; rfl⟩

/-- **Christoffel symbols of a one-jet.** They are the official ones, also where the bilinear form
is degenerate. -/
theorem gammaOfJet_agreement (g : Space n → Form n) (y : Space n) (i j k : Fin n) :
    gammaOfJet (g y, fderiv ℝ g y) k i j = christoffel g y (vec i) (vec j) k := by
  have h0 : gammaOfJet (g y, fderiv ℝ g y) k i j = ∑ l, (formMatrix (g y))⁻¹ l k *
      ((fderiv ℝ g y (vec i) (vec j) (vec l) + fderiv ℝ g y (vec j) (vec i) (vec l) -
        fderiv ℝ g y (vec l) (vec i) (vec j)) / 2) := rfl
  have h1 : gammaOfJet (g y, fderiv ℝ g y) k i j = Matrix.vecMul
      (fun l => christoffelLower g y (vec i) (vec j) (vec l)) (formMatrix (g y))⁻¹ k := by
    simp only [h0, Matrix.vecMul, dotProduct, christoffelLower_eq]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [h1]
  by_cases h : (g y).IsInvertible
  · have hdet := isUnit_iff_ne_zero.2 ((isInvertible_iff_det_ne_zero _).1 h)
    have h2 : (fun l => christoffelLower g y (vec i) (vec j) (vec l)) =
        Matrix.vecMul (WithLp.ofLp (christoffel g y (vec i) (vec j))) (formMatrix (g y)) :=
      funext fun l => by
        rw [vecMul_formMatrix, christoffel, h.self_apply_inverse]
    rw [h2, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
  · have hdet : (formMatrix (g y)).det = 0 := by
      by_contra hne
      exact h ((isInvertible_iff_det_ne_zero _).2 hne)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet]), christoffel,
      ContinuousLinearMap.inverse_of_not_isInvertible h]
    simp

/-- **The Ricci tensor of a two-jet.** It is the official one, for every metric in coordinates. -/
theorem ricOfJet_agreement {g : Space n → Form n} {U : Set (Space n)} (hg : IsMetricOn g U)
    {y : Space n} (hy : y ∈ U) (v w : Space n) :
    ricOfJet ((g y, fderiv ℝ g y), fderiv ℝ (fderiv ℝ g) y) v w = ricci g y v w := by
  rw [ricOfJet_eq hg hy, tensorMap_apply, ricci_eq_sum_ric hg hy]
  rfl

/-- The equation of a flow in coordinates, on two vectors. -/
theorem hasDerivWithinAt_apply {G : ℝ → Space n → Form n} {I : Set ℝ} {U : Set (Space n)}
    (hG : IsFlowOn G I U) {t : ℝ} (ht : t ∈ I) {y : Space n} (hy : y ∈ U) (v w : Space n) :
    HasDerivWithinAt (fun s => G s y v w) (-2 * ricci (G t) y v w) I t := by
  refine (((hG.hasDerivWithinAt_ricOfJet ht hy).clm_apply
    (hasDerivWithinAt_const t I v)).clm_apply (hasDerivWithinAt_const t I w)).congr_deriv ?_
  rw [map_zero, map_zero, add_zero, add_zero, ← ricOfJet_agreement (hG.isMetricOn t) hy]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Ricci flows in coordinates.** A family of metrics on a manifold is a Ricci flow on `I` exactly
when `I` is an interval with more than one point and the family is a flow in coordinates in every
chart of the atlas. -/
theorem isRicciFlowOn_iff
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ} :
    IsRicciFlowOn g I ↔ I.OrdConnected ∧ I.Nontrivial ∧
      ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
        IsFlowOn (fun t => chartMetric (g t).inner e) I e.target := by
  refine ⟨fun h => ⟨h.ordConnected, h.nontrivial, fun e he => h.isFlowOn_chart he⟩, ?_⟩
  rintro ⟨hI, hI', h⟩
  refine .of_hasDerivWithinAt hI hI' (fun e he => (h e he).contDiffOn) fun t ht x v w => ?_
  have hc := h _ (chart_mem_atlas _ x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  have hm : ∀ s, (g s).inner x v w = chartMetric (g s).inner (chartAt (EuclideanSpace ℝ (Fin n)) x)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) v w := fun s =>
    (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x →L[ℝ] ℝ => L v w)
      (LocalModels.chartMetric_chartAt (g s).inner x)).symm
  exact (hasDerivWithinAt_apply hc ht hy v w).congr (fun s _ => hm s) (hm t)

end Published3.Links.CoordinateFlow
