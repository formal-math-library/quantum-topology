/-
The index densities in gauged charts of the spinor bundles.
-/
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.DensityCombination
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedExistence
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedFrame

/-!
# The densities in gauged charts of spinor bundles

A gauged chart of the spinor bundle whose change of frame commutes with the chirality has a
positive frame.  In it and in the chart it gives for the spinors twisted by their dual, eight
times the first index density plus the second is the density of the square of the first Chern
class.

## Main results

* `GaugedCharts.isSpinFrame_chart`: the frame is positive.
* `GaugedCharts.eight_mul_frameDensity_add`: the combination of the densities.
-/

open Matrix Module Set CliffordFour Riemannian.Weitzenbock
open scoped Manifold ContDiff Topology Kronecker Bundle

noncomputable section

set_option synthInstance.maxHeartbeats 80000

namespace Manifold.SpincStructureFour

open Manifold.SpincFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {A : DeterminantConnection S}
  {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

/-- An orthonormal frame whose Clifford matrices are a spin frame is positive. -/
theorem OrthonormalChart.exists_positive_basis (C : OrthonormalChart S)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ C.domain)
    (hP : IsSpinFrame fun a => C.cliffMatrix a z) :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (C.point z)), (∀ a, B a = C.tangent a z) ∧
      (B.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
        o.toFun (C.point z) := by
  set e : Fin 4 → TangentSpace (𝓡 4) (C.point z) := fun a => C.tangent a z
  set e' := Function.update e 0 (-e 0)
  have he : ∀ k l, g.inner (C.point z) (e k) (e l) = if k = l then 1 else 0 :=
    OrthonormalChart.inner_tangent hz
  have he' : ∀ k l, g.inner (C.point z) (e' k) (e' l) = if k = l then 1 else 0 := fun k l => by
    by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
      simp [e', hk, hl, he, map_neg, Ne.symm]
  refine ⟨Existence.orthoBasis he, fun a => Existence.orthoBasis_apply he a, ?_⟩
  rcases Existence.isPositiveBasis_or (o := o) (Existence.orthoBasis he)
    (Existence.orthoBasis he') (by simp [Existence.orthoBasis_apply, e'])
    (fun k hk => by simp [Existence.orthoBasis_apply, e', hk]) with hp | hp
  · exact hp
  · exfalso
    have h := S.clifford_orientation C.index (C.point z) (OrthonormalChart.point_mem_baseSet hz)
      (Existence.orthoBasis he') (by simpa [Existence.orthoBasis_apply] using he') hp
    have h1 : (C.cliffMatrix 0 z)ᴴ * C.cliffMatrix 1 z * (C.cliffMatrix 2 z)ᴴ *
        C.cliffMatrix 3 z = 1 := by
      simpa [Existence.orthoBasis_apply, OrthonormalChart.cliffMatrix, e, e', map_neg,
        Matrix.neg_mul] using h
    have h0 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) (h1.symm.trans hP.orientation)
    norm_num at h0

namespace GaugedCharts

variable (Gc : GaugedCharts A.spinorBundle (spinGamma c))

/-- The Clifford matrices of a gauged chart of the spinor bundle are a spin frame when the change
of frame commutes with the chirality. -/
theorem isSpinFrame_chart (hc : IsSpinFrame c) {x : M} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (Gc.chart x).domain) (hε : Commute grading (Gc.gauge x z)ᴴ) :
    IsSpinFrame fun a => (Gc.chart x).cliffMatrix a z := by
  set G := Gc.gauge x z
  set P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun a => (Gc.chart x).cliffMatrix a z
  have hu : G * Gᴴ = 1 := mul_eq_one_comm.1 (Gc.gauge_unitary x z hz)
  have hP : ∀ a, spinGamma P a = G * spinGamma c a * Gᴴ := fun a => by
    have h : Gᴴ * spinGamma P a * G = spinGamma c a := Gc.cliff_eq x z hz a
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_assoc, hu,
      Matrix.mul_one]
  have hmul : ∀ X Y : Matrix Spinor Spinor ℂ, G * X * Gᴴ * (G * Y * Gᴴ) = G * (X * Y) * Gᴴ :=
    fun X Y => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Gᴴ G, Gc.gauge_unitary x z hz, Matrix.one_mul]
  have hv : volume (spinGamma P) = -grading := by
    have e : volume (spinGamma P) = G * volume (spinGamma c) * Gᴴ := by
      simp only [volume, hP, hmul]
    rw [e, hc.volume_eq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hε.eq,
      ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hun : IsUnitaryClifford P := OrthonormalChart.isUnitaryClifford hz
  refine ⟨hun.conjTranspose_mul_self, fun hab => hun.conjTranspose_mul_swap hab.symm, ?_⟩
  have h := congrArg Matrix.toBlocks₁₁ hv
  simpa [volume, spinGamma, grading, fromBlocks_multiply, fromBlocks_neg, Matrix.mul_assoc] using h

/-- **The combination of the densities in gauged charts.** -/
theorem eight_mul_frameDensity_add (hc : IsSpinFrame c) {x : M} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (Gc.chart x).domain) (hε : Commute grading (Gc.gauge x z)ᴴ) :
    8 * frameDensity (matrixOp grading) (fun a => matrixOp (spinGamma c a)) (Gc.frame x) z
      + frameDensity (twistGrading Spinor) (twistOp Spinor c)
          ((Gc.twist A.spinorBundle.dual).frame x) z
      = A.chernDensity ((Gc.chart x).point z) := by
  obtain ⟨B, hB, hBo⟩ := (Gc.chart x).exists_positive_basis hz (Gc.isSpinFrame_chart hc hz hε)
  rw [← OrthonormalChart.eight_mul_frameDensity_add (Gc.chart x) A hz hB hBo,
    show (fun a => matrixOp (spinGamma c a)) = fun a => (Gc.frame x).cliff a z from
      funext fun a => (Gc.cliff_frame x hz a).symm,
    show twistOp Spinor c = fun a => ((Gc.twist A.spinorBundle.dual).frame x).cliff a z from
      funext fun a => ((Gc.twist A.spinorBundle.dual).cliff_frame x hz a).symm]
  have hcomm : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ε G : Matrix κ κ ℂ},
      εᴴ = ε → Commute ε Gᴴ → Commute (matrixOp ε) (matrixOp G) := fun {κ _ _ ε G} hε' h => by
    have h' := congrArg Matrix.conjTranspose h.eq
    simp only [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, hε'] at h'
    exact (show Commute ε G from h'.symm).map matrixOp
  have hg : (grading : Matrix Spinor Spinor ℂ)ᴴ = grading := A.isGrading_spinorBundle.conjTranspose_eq
  have h1 := frameDensity_rotate_one (Gc.isRotation x)
    ((Gc.chart x).isDiracFrame_bundleFrame A.spinorBundle) hz (hcomm hg hε)
  have h2 := frameDensity_rotate_one ((Gc.twist A.spinorBundle.dual).isRotation x)
    ((Gc.chart x).isDiracFrame_bundleFrame A.twistedSpinorBundle) hz
    (hcomm A.isGrading_twistedSpinorBundle.conjTranspose_eq (Gc.commute_twist _ hε))
  exact congrArg₂ (fun p q => 8 * p + q) h1 h2

end GaugedCharts

end Manifold.SpincStructureFour
