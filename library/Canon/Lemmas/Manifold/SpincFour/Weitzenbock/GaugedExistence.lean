/-
Gauged charts of the spinor bundle and of twisted Dirac bundles.
-/
import Canon.Lemmas.Manifold.DiracBundle.Twist
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.ConstantGauge
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedCharts

/-!
# Existence of gauged charts

The spinor bundle of a connection has gauged charts for the Clifford matrices of any fixed
Clifford frame, with changes of frame commuting with the grading, and gauged charts of a Dirac
bundle give those of its twists.
-/

open Bundle Matrix Module Set CliffordFour
open scoped Manifold ContDiff Matrix Kronecker

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxSynthPendingDepth 3

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- **The spinor bundle has gauged charts** for every Clifford frame, with gauges commuting with
the grading. -/
theorem exists_gaugedCharts_spinorBundle (A : DeterminantConnection S)
    {c : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hc : IsCliffordFrameFour c) :
    ∃ Gc : GaugedCharts A.spinorBundle (spinGamma c),
      ∀ x, ∀ z ∈ (Gc.chart x).domain, Commute grading (Gc.gauge x z)ᴴ := by
  choose C U V _ hp hz hU hV hUV using fun x : M =>
    OrthonormalChart.exists_constantGauge S (p := x) (S.mem_baseSet_at x)
      (mem_chart_source (EuclideanSpace ℝ (Fin 4)) x) hc
  refine ⟨{ chart := C
            center_eq := hp
            mem_domain := hz
            gauge := fun x z => fromBlocks (U x z) 0 0 (V x z)
            contDiffOn_gauge := fun x => ?_
            gauge_unitary := fun x z hz => ?_
            cliff_eq := fun x z hz a => ?_ }, fun x z _ => ?_⟩
  · refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun q => ?_
    rcases r with r | r <;> rcases q with q | q <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply]
    · exact contDiffOn_pi.1 (contDiffOn_pi.1 (hU x) r) q
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_pi.1 (contDiffOn_pi.1 (hV x) r) q
  · obtain ⟨h1, h2, -⟩ := hUV x z hz
    simp [fromBlocks_conjTranspose, fromBlocks_multiply, h1, h2, fromBlocks_one]
  · obtain ⟨-, -, h3⟩ := hUV x z hz
    have h4 : (U x z)ᴴ * ((C x).cliffMatrix a z)ᴴ * V x z = (c a)ᴴ := by
      rw [← h3 a]
      simp [Matrix.mul_assoc]
    show _ * cliffordBlock ((C x).cliffMatrix a z) * _ = _
    rw [fromBlocks_conjTranspose]
    simp [cliffordBlock, spinGamma, fromBlocks_multiply, h4, h3 a]
  · simp [grading, fromBlocks_conjTranspose, commute_iff_eq, fromBlocks_multiply]

variable {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
  {B : DiracBundle g S.frameCover κ} {c : Fin 4 → Matrix κ κ ℂ}

namespace GaugedCharts

/-- **Gauged charts of a Dirac bundle give those of its twists.** -/
def twist (Gc : GaugedCharts B c) (L : UnitaryConnection 4 S.frameCover ν) :
    GaugedCharts (B.twist L) (fun a => c a ⊗ₖ (1 : Matrix ν ν ℂ)) where
  chart := Gc.chart
  center_eq := Gc.center_eq
  mem_domain := Gc.mem_domain
  gauge x z := Gc.gauge x z ⊗ₖ 1
  contDiffOn_gauge x := by
    refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun q => ?_
    exact (contDiffOn_pi.1 (contDiffOn_pi.1 (Gc.contDiffOn_gauge x) r.1) q.1).mul contDiffOn_const
  gauge_unitary x z hz := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Gc.gauge_unitary x z hz,
      Matrix.one_mul, one_kronecker_one]
  cliff_eq x z hz a := by
    show _ * (B.clifford _ _ _ ⊗ₖ (1 : Matrix ν ν ℂ)) * _ = _
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Gc.cliff_eq x z hz a, Matrix.one_mul, Matrix.one_mul]

/-- Gauges commuting with a matrix twist to gauges commuting with its twist. -/
theorem commute_twist (Gc : GaugedCharts B c) (L : UnitaryConnection 4 S.frameCover ν)
    {ε : Matrix κ κ ℂ} {x : M} {z : EuclideanSpace ℝ (Fin 4)} (h : Commute ε (Gc.gauge x z)ᴴ) :
    Commute (ε ⊗ₖ (1 : Matrix ν ν ℂ)) ((Gc.twist L).gauge x z)ᴴ := by
  show _ * (Gc.gauge x z ⊗ₖ (1 : Matrix ν ν ℂ))ᴴ = _ * _
  rw [show (Gc.twist L).gauge x z = Gc.gauge x z ⊗ₖ 1 from rfl, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, h.eq]

end GaugedCharts

end Manifold.SpincStructureFour
