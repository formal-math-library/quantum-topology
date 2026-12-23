/-
The data of a Dirac bundle in a gauged chart, with constant Clifford multiplication.
-/
import Canon.Lemmas.Manifold.SpincFour.DiracBundleChart
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.GaugedCharts
import Canon.Lemmas.Riemannian.Weitzenbock.Transform

/-!
# Dirac frame data in gauged charts

In a gauged chart of a Dirac bundle the data for the Weitzenböck formula, turned by the change of
frame, keep their fields and coefficients, have smooth connection and constant Clifford
multiplication, and read the Dirac operator of the bundle in the turned coordinates of sections.

## Main definitions

* `Manifold.SpincStructureFour.GaugedCharts.frame`, `GaugedCharts.reading`.

## Main results

* `GaugedCharts.isDiracFrame_frame`, `GaugedCharts.cliff_frame`,
  `GaugedCharts.dirac_frame_reading`.
-/

open Bundle Matrix Module Set Filter Riemannian.Weitzenbock
open scoped Manifold ContDiff Matrix Topology

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxSynthPendingDepth 3

namespace Manifold

namespace SpincFour

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The operator of a matrix of orthonormal columns keeps real inner products. -/
theorem inner_matrixOp_of_unitary {G : Matrix κ κ ℂ} (hG : Gᴴ * G = 1)
    (u v : EuclideanSpace ℂ κ) : inner ℝ (matrixOp G u) (matrixOp G v) = inner ℝ u v := by
  have h : inner ℂ (matrixOp G u) (matrixOp G v) = inner ℂ u v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_matrixOp_apply]
    rw [dotProduct_comm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hG, one_mulVec,
      dotProduct_comm]
  have hre : ∀ x y : EuclideanSpace ℂ κ, inner ℝ x y = (inner ℂ x y).re := fun x y => by
    simp [PiLp.inner_apply, RCLike.inner_apply, Complex.inner, Complex.re_sum]
  rw [hre, hre, h]

/-- The operators of matrices with smooth entries depend smoothly on the point. -/
theorem contDiffOn_matrixOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {G : E → Matrix κ κ ℂ} (hG : ContDiffOn ℝ ∞ (fun z r q => G z r q) s) :
    ContDiffOn ℝ ∞ (fun z => matrixOp (G z)) s :=
  (entriesOp.contDiff.comp_contDiffOn hG).congr fun _ _ => rfl

end SpincFour

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} {κ : Type} [Fintype κ] [DecidableEq κ]
  {B : DiracBundle g S.frameCover κ} {c : Fin 4 → Matrix κ κ ℂ}

namespace GaugedCharts

variable (Gc : GaugedCharts B c) (x : M)

/-- The data of the bundle in the gauged chart. -/
def frame : DiracFrame (Fin 4) (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℂ κ) :=
  ((Gc.chart x).bundleFrame B).rotate (fun a b _ => if a = b then 1 else 0)
    (fun z => SpincFour.matrixOp (Gc.gauge x z)) fun z => SpincFour.matrixOp (Gc.gauge x z)ᴴ

/-- The coordinates of a section in the gauged chart. -/
def reading (ψ : M → κ → ℂ) (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℂ κ :=
  SpincFour.matrixOp (Gc.gauge x z)ᴴ
    (WithLp.toLp 2 (B.coordIn (Gc.chart x).index ψ ((Gc.chart x).point z)))

/-- The domain of the data is that of the chart. -/
theorem frame_domain : (Gc.frame x).domain = (Gc.chart x).domain := rfl

/-- The fields are those of the chart. -/
theorem frame_vec (a : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) :
    (Gc.frame x).vec a z = (Gc.chart x).frame a z := by
  simp [frame, DiracFrame.rotate, OrthonormalChart.bundleFrame, ite_smul]

/-- The coefficients are those of the chart. -/
theorem frame_coeff (a b d : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) :
    (Gc.frame x).coeff a b d z = (Gc.chart x).coeff a b d z := by
  simp [frame, DiracFrame.rotate, DiracFrame.dv, OrthonormalChart.bundleFrame]

/-- The change of frame has smooth adjoint. -/
theorem contDiffOn_gauge_adjoint :
    ContDiffOn ℝ ∞ (fun z r q => (Gc.gauge x z)ᴴ r q) (Gc.chart x).domain := by
  refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun q => ?_
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn
    (contDiffOn_pi.1 (contDiffOn_pi.1 (Gc.contDiffOn_gauge x) q) r)

/-- The change of frame is a rotation of the data of the chart. -/
theorem isRotation : IsRotation ((Gc.chart x).bundleFrame B)
    (fun a b _ => if a = b then 1 else 0) (fun z => SpincFour.matrixOp (Gc.gauge x z))
    fun z => SpincFour.matrixOp (Gc.gauge x z)ᴴ where
  contDiffOn_rot _ _ := contDiffOn_const
  orth y _ a b := by simp
  contDiffOn_frame := (SpincFour.contDiffOn_matrixOp (Gc.contDiffOn_gauge x)).of_le
    (WithTop.coe_le_coe.2 le_top)
  contDiffOn_inv := (SpincFour.contDiffOn_matrixOp (Gc.contDiffOn_gauge_adjoint x)).of_le
    (WithTop.coe_le_coe.2 le_top)
  inv_mul y hy := by rw [← map_mul, Gc.gauge_unitary x y hy, map_one]
  mul_inv y hy := by rw [← map_mul, mul_eq_one_comm.1 (Gc.gauge_unitary x y hy), map_one]
  inner_map y hy := SpincFour.inner_matrixOp_of_unitary (Gc.gauge_unitary x y hy)

/-- **The data in a gauged chart satisfy the hypotheses of the Weitzenböck formula.** -/
theorem isDiracFrame_frame : IsDiracFrame (Gc.frame x) :=
  (Gc.isRotation x).isDiracFrame ((Gc.chart x).isDiracFrame_bundleFrame B)

/-- The fields are smooth. -/
theorem contDiffOn_frame_vec (a : Fin 4) :
    ContDiffOn ℝ ∞ ((Gc.frame x).vec a) (Gc.frame x).domain :=
  ((Gc.chart x).contDiffOn_frame a).congr fun z _ => Gc.frame_vec x a z

/-- The coefficients are smooth. -/
theorem contDiffOn_frame_coeff (a b d : Fin 4) :
    ContDiffOn ℝ ∞ ((Gc.frame x).coeff a b d) (Gc.frame x).domain :=
  (OrthonormalChart.contDiffOn_coeff a b d).congr fun z _ => Gc.frame_coeff x a b d z

/-- The connection on spinors is smooth. -/
theorem contDiffOn_frame_conn (a : Fin 4) :
    ContDiffOn ℝ ∞ ((Gc.frame x).conn a) (Gc.frame x).domain := by
  have hG := SpincFour.contDiffOn_matrixOp (Gc.contDiffOn_gauge x)
  have hconn : ContDiffOn ℝ ∞ (((Gc.chart x).bundleFrame B).conn a) (Gc.chart x).domain :=
    OrthonormalChart.contDiffOn_matrixOp_field a B.contMDiffAt_form
  refine ((SpincFour.contDiffOn_matrixOp (Gc.contDiffOn_gauge_adjoint x)).mul
    ((hconn.mul hG).add ((hG.fderiv_of_isOpen (Gc.chart x).isOpen (by simp)).clm_apply
      ((Gc.chart x).contDiffOn_frame a)))).congr fun z _ => ?_
  simp [frame, DiracFrame.rotate, DiracFrame.dv, OrthonormalChart.bundleFrame, ite_smul,
    Finset.sum_add_distrib]

/-- **Clifford multiplication by the frame is constant.** -/
theorem cliff_frame {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ (Gc.chart x).domain) (a : Fin 4) :
    (Gc.frame x).cliff a z = SpincFour.matrixOp (c a) := by
  simp only [frame, DiracFrame.rotate, OrthonormalChart.bundleFrame, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← map_mul, ← map_mul, Gc.cliff_eq x z hz a]

/-- The coordinates in the gauged chart of a section are smooth. -/
theorem contDiffOn_reading {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections) :
    ContDiffOn ℝ ∞ (Gc.reading x ψ) (Gc.chart x).domain := by
  refine (SpincFour.contDiffOn_matrixOp (Gc.contDiffOn_gauge_adjoint x)).clm_apply fun z hz => ?_
  have hh := (hψ (Gc.chart x).index).contMDiffAt
    ((S.isOpen_baseSet _).mem_nhds (OrthonormalChart.point_mem_baseSet hz))
  exact (((PiLp.continuousLinearEquiv 2 ℂ (fun _ : κ => ℂ)).symm :
      (κ → ℂ) →L[ℂ] EuclideanSpace ℂ κ).restrictScalars ℝ).contDiff.contDiffAt.comp z
    (OrthonormalChart.contDiffAt_comp_point hz hh) |>.contDiffWithinAt

/-- The turned coordinates, turned back, are the coordinates of the chart. -/
theorem matrixOp_gauge_reading (ψ : M → κ → ℂ) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (Gc.chart x).domain) :
    SpincFour.matrixOp (Gc.gauge x z) (Gc.reading x ψ z) =
      WithLp.toLp 2 (B.coordIn (Gc.chart x).index ψ ((Gc.chart x).point z)) :=
  congrArg (fun L : EuclideanSpace ℂ κ →L[ℝ] EuclideanSpace ℂ κ => L _)
    ((Gc.isRotation x).mul_inv z hz)

/-- **The Dirac operator of the bundle in a gauged chart is that of the data.** -/
theorem dirac_frame_reading {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ (Gc.chart x).domain) :
    (Gc.frame x).dirac (Gc.reading x ψ) z = Gc.reading x (B.dirac ψ) z := by
  have hd : DifferentiableAt ℝ (Gc.reading x ψ) z :=
    ((Gc.contDiffOn_reading x hψ).contDiffAt ((Gc.chart x).isOpen.mem_nhds hz)).differentiableAt
      (by simp)
  rw [frame, (Gc.isRotation x).dirac_rotate ((Gc.chart x).isDiracFrame_bundleFrame B) hz hd,
    DiracFrame.dirac_congr _ (φ := fun w =>
      WithLp.toLp 2 (B.coordIn (Gc.chart x).index ψ ((Gc.chart x).point w)))
      (eventually_of_mem ((Gc.chart x).isOpen.mem_nhds hz) fun w hw =>
        Gc.matrixOp_gauge_reading x ψ hw),
    ← OrthonormalChart.diracAt_point B hψ hz,
    ← B.coordIn_dirac (OrthonormalChart.point_mem_baseSet hz) hψ]
  rfl

/-- The turned coordinates keep real inner products of the values. -/
theorem inner_reading (ψ φ : M → κ → ℂ) {z : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ (Gc.chart x).domain) :
    inner ℝ (Gc.reading x ψ z) (Gc.reading x φ z) =
      inner ℝ (WithLp.toLp 2 (ψ ((Gc.chart x).point z)) : EuclideanSpace ℂ κ)
        (WithLp.toLp 2 (φ ((Gc.chart x).point z))) := by
  rw [← SpincFour.inner_matrixOp_of_unitary (Gc.gauge_unitary x z hz),
    Gc.matrixOp_gauge_reading x ψ hz, Gc.matrixOp_gauge_reading x φ hz]
  exact SpincFour.inner_matrixOp_of_unitary (Unitary.star_mul_self_of_mem
    (B.coord_mem_unitaryGroup _ _ _ ⟨OrthonormalChart.point_mem_baseSet hz,
      S.mem_baseSet_at _⟩)) _ _

/-- A matrix commuting with the changes of frame acts on the turned coordinates as on the
values. -/
theorem matrixOp_reading {ε : Matrix κ κ ℂ}
    (hcoord : ∀ i j, ∀ y ∈ S.baseSet i ∩ S.baseSet j, Commute ε (B.coord i j y))
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ (Gc.chart x).domain)
    (hG : Commute ε (Gc.gauge x z)ᴴ) (ψ : M → κ → ℂ) :
    SpincFour.matrixOp ε (Gc.reading x ψ z) = Gc.reading x (fun y => ε *ᵥ ψ y) z := by
  refine WithLp.ofLp_injective 2 ?_
  simp only [reading, SpincFour.ofLp_matrixOp_apply, UnitaryConnection.coordIn, mulVec_mulVec]
  rw [← Matrix.mul_assoc, hG.eq, Matrix.mul_assoc, (hcoord _ _ _
    ⟨OrthonormalChart.point_mem_baseSet hz, S.mem_baseSet_at _⟩).eq]

end GaugedCharts

end SpincStructureFour

end Manifold
