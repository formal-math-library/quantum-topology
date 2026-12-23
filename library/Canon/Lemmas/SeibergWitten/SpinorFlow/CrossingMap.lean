/-
Coordinates near a zero of a section on a surface.
-/
import Canon.Lemmas.EmbeddedContact.Ends.SmallCircles
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.SignedZeros.Parts
import Canon.Lemmas.Manifold.SignedZeros.Polydisc
import Canon.Lemmas.Manifold.SignedZeros.Restrict
import Canon.Lemmas.SeibergWitten.SpinorFlow.CompactImage
import Canon.Lemmas.SeibergWitten.SpinorFlow.CylinderVolume
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorLines

/-!
# Coordinates at a crossing

Let `b` be a section of a line bundle over the product of a line and a three-manifold with a regular
zero on a surface. Near this zero there are coordinates in which the surface is a plane and `b`
nearly vanishes on the discs across it.

## Main definitions

* `SeibergWitten.SpinorFlow.crossingPoint`: these coordinates.

## Main results

* `SeibergWitten.SpinorFlow.exists_crossing_map`: the directions of the discs.
* `SeibergWitten.SpinorFlow.intersectionSign_crossingPoint`: the orientation of the coordinates.
* `SeibergWitten.SpinorFlow.eventually_fibre_crossingPoint`: the other surfaces are not near.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Module Set Topology
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP (quaternionBasis)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

/-- A complement of a surface in the kernel of a linear map that is injective on the surface. -/
theorem exists_kernel_complement {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (hE : finrank ℝ E = 4) {A : ℂ →L[ℝ] E} {B : E →L[ℝ] H}
    (hA : Function.Injective (B.comp A)) (hB : finrank ℝ B.range ≤ 2) :
    ∃ ν : ℂ →L[ℝ] E, (∀ h, B (ν h) = 0) ∧
      Function.Injective fun z : ℂ × ℂ => A z.2 + ν z.1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have h1 : 2 ≤ finrank ℝ B.ker := by
    have h := B.toLinearMap.finrank_range_add_finrank_ker
    have h2 : finrank ℝ (B.toLinearMap.range) ≤ 2 := hB
    have h3 : finrank ℝ B.ker = finrank ℝ (B.toLinearMap.ker) := rfl
    omega
  obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_finrank h1
  have hx' := LinearIndependent.pair_iff.1
    (show LinearIndependent ℝ ![x 0, x 1] by convert hx; ext i; fin_cases i <;> rfl)
  refine ⟨reCLM.smulRight (x 0 : E) + imCLM.smulRight (x 1 : E), fun h => ?_, fun z w h => ?_⟩
  · have h2 : B (x 0) = 0 := (x 0).2
    have h3 : B (x 1) = 0 := (x 1).2
    simp [h2, h3]
  · have h2 : B.comp A z.2 = B.comp A w.2 := by
      have h2 : B (x 0) = 0 := (x 0).2
      have h3 : B (x 1) = 0 := (x 1).2
      simpa [h2, h3] using congrArg B h
    have h3 := hA h2
    have h4 := hx' (z.1.re - w.1.re) (z.1.im - w.1.im) (Subtype.ext ?_)
    · exact Prod.ext (Complex.ext (sub_eq_zero.1 h4.1) (sub_eq_zero.1 h4.2)) h3
    · simp only [h3, add_right_inj] at h
      have h5 : z.1.re • (x 0 : E) + z.1.im • (x 1 : E) =
        w.1.re • (x 0 : E) + w.1.im • (x 1 : E) := h
      rw [← sub_eq_zero] at h5
      refine Eq.trans ?_ h5
      simp only [Submodule.coe_add, Submodule.coe_smul]
      module

/-- A function on a surface read in a chart. -/
theorem hasFDerivAt_comp_chartAt_symm {D V : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : D → V} {z : D}
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) G z) :
    HasFDerivAt (fun w => G ((chartAt ℂ z).symm (chartAt ℂ z z + w)))
      (show ℂ →L[ℝ] V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) G z) 0 := by
  have h1 : HasFDerivAt (G ∘ (chartAt ℂ z).symm)
      (show ℂ →L[ℝ] V from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) G z) (chartAt ℂ z z) := by
    have h := hG.hasMFDerivAt.2
    rw [writtenInExtChartAt, modelWithCornersSelf_coe, range_id] at h
    exact hasFDerivWithinAt_univ.1 h
  have h2 : HasFDerivAt (fun w : ℂ => chartAt ℂ z z + w) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id 0).const_add _
  exact HasFDerivAt.comp (0 : ℂ) (g := G ∘ (chartAt ℂ z).symm) (by rwa [add_zero]) h2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (e : OrientedFrame o)

section Surface

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {g : D → ℝ × Y} {z : D}

/-- The point `w` of the chart at `z`. -/
def chartPoint (z : D) (w : ℂ) : D := (chartAt ℂ z).symm (chartAt ℂ z z + w)

theorem chartPoint_zero (z : D) : chartPoint z 0 = z := by simp [chartPoint]

theorem continuousAt_chartPoint (z : D) : ContinuousAt (chartPoint z) 0 := by
  refine ContinuousAt.comp (g := (chartAt ℂ z).symm) ?_ (by fun_prop)
  rw [add_zero]
  exact (chartAt ℂ z).continuousAt_symm (mem_chart_target ℂ z)

/-- The surface `g` in the charts at `z` and `g z`. -/
def chartSurface (g : D → ℝ × Y) (z : D) (w : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  cylinderChart e (g z) (g (chartPoint z w))

/-- The derivative of a surface in charts. -/
theorem hasFDerivAt_chartSurface (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) :
    HasFDerivAt (chartSurface e g z) ((chartDeriv e (g z)).comp
      (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)) 0 := by
  have h1 := (contMDiffAt_cylinderChart e ((isOrientedAtlas_cylinderChart e).mem_source
    (g z))).mdifferentiableAt (by simp)
  have h2 := hasFDerivAt_comp_chartAt_symm (h1.comp z hg)
  rw [mfderiv_comp z h1 hg] at h2
  exact h2

/-- A smooth surface is smooth in charts. -/
theorem eventually_contDiffAt_chartSurface [IsManifold 𝓘(ℂ) ω D]
    (hg : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g y) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (chartSurface e g z) w := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  have h1 : ∀ᶠ y in 𝓝 z, g y ∈ (cylinderChart e (g z)).source :=
    hg.self_of_nhds.continuousAt.eventually ((cylinderChart e (g z)).open_source.mem_nhds
      ((isOrientedAtlas_cylinderChart e).mem_source (g z)))
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), chartAt ℂ z z + w ∈ (chartAt ℂ z).target :=
    (continuous_const.add continuous_id).continuousAt.eventually
      ((chartAt ℂ z).open_target.mem_nhds (by simp))
  have h3 := (continuousAt_chartPoint z).tendsto
  rw [chartPoint_zero] at h3
  filter_upwards [h2, h3.eventually (hg.and h1)] with w hw hw'
  have h4 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartPoint z) w :=
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ z).open_target.mem_nhds hw)).comp w
      (contDiff_const.add contDiff_id).contDiffAt.contMDiffAt
  exact ((contMDiffAt_cylinderChart e hw'.2).comp (g := cylinderChart e (g z)) w
    (hw'.1.comp w h4)).contDiffAt

variable {v n : Y → Fin 3 → ℝ} {b : ℝ × Y → ℍ[ℝ]}

/-- The derivative of a section along a surface. -/
theorem mfderiv_section_eq
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b) (h : ℂ) :
    (show ℂ →L[ℝ] ℍ[ℝ] from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z) h =
      fderiv ℝ (b ∘ (cylinderChart e (g z)).symm) (cylinderChart e (g z) (g z))
        (chartDeriv e (g z) ((show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) h)) := by
  have h0 := (isOrientedAtlas_cylinderChart e).mem_source (g z)
  have hb1 := (hb (g z)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp z hb1 hg
  refine (DFunLike.congr_fun h1 h).trans ?_
  exact mfderiv_eq_fderiv_comp_symm h0
    ((contMDiffAt_cylinderChart e h0).mdifferentiableAt (by simp))
    ((contMDiffAt_cylinderChart_symm e h0).mdifferentiableAt (by simp)) hb1 _

/-- At a zero the derivative of a section of a line bundle is in the line. -/
theorem lineMap_fderiv_eq_zero {p : ℝ × Y} (hv : Continuous v) (hn : Continuous n)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) (hb0 : b p = 0)
    (h : ℝ × EuclideanSpace ℝ (Fin 3)) : lineMap (v p.2, n p.2)
      (fderiv ℝ (b ∘ (cylinderChart e p).symm) (cylinderChart e p p) h) = 0 := by
  let κ := cylinderChart e p
  have h0 : p ∈ κ.source := (isOrientedAtlas_cylinderChart e).mem_source p
  have h1 : DifferentiableAt ℝ (b ∘ κ.symm) (κ p) := (ContMDiffAt.comp (κ p) (hb _)
    (contMDiffAt_cylinderChart_symm e h0)).contDiffAt.differentiableAt (by simp)
  have h3 : ContinuousAt (fun x => lineMap (v (κ.symm x).2, n (κ.symm x).2)) (κ p) :=
    (continuous_lineMap.comp ((hv.comp continuous_snd).prodMk
      (hn.comp continuous_snd))).continuousAt.comp (κ.continuousAt_symm (κ.map_source h0))
  have h4 := hasFDerivAt_clm_apply_of_eq_zero h3 h1.hasFDerivAt
    (by rw [Function.comp_apply, κ.left_inv h0, hb0])
  have h5 : (fun x => lineMap (v (κ.symm x).2, n (κ.symm x).2) ((b ∘ κ.symm) x)) = fun _ => 0 := by
    funext x
    rw [lineMap_apply, Function.comp_apply, hbv, neg_add_cancel]
  rw [h5, κ.left_inv h0] at h4
  exact DFunLike.congr_fun (h4.unique (hasFDerivAt_const _ _)) h

/-- Near a regular zero of `b` on the surface there are discs on which `b` is nearly zero. -/
theorem exists_crossing_map (hv : Continuous v) (hn : Continuous n) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) (hb0 : b (g z) = 0)
    (hD : Function.Injective
      (show ℂ →L[ℝ] ℍ[ℝ] from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z)) :
    ∃ ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
      (∀ h, fderiv ℝ (b ∘ (cylinderChart e (g z)).symm) (cylinderChart e (g z) (g z)) (ν h) = 0) ∧
      Function.Injective fun h : ℂ × ℂ =>
        chartDeriv e (g z) ((show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) h.2) + ν h.1 := by
  refine exists_kernel_complement (A := (chartDeriv e (g z)).comp
    (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)) (by simp) ?_ ?_
  · refine fun h h' hh => hD ?_
    rw [mfderiv_section_eq e hg hb, mfderiv_section_eq e hg hb]
    exact hh
  · refine (Submodule.finrank_mono ?_).trans (finrank_ker_lineMap_le (hv1 (g z).2) (hn1 (g z).2))
    rintro _ ⟨h, rfl⟩
    exact lineMap_fderiv_eq_zero e hv hn hb hbv hb0 h

/-- The surface `g` near `z` and discs across it in the directions of `ν`. -/
def crossingMap (g : D → ℝ × Y) (z : D) (ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) (w : ℂ × ℂ) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  chartSurface e g z w.2 + ν w.1

/-- The derivative of this map. -/
def crossingDeriv (g : D → ℝ × Y) (z : D) (ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  ((chartDeriv e (g z)).comp (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) +
      ν.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

variable (ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3))

theorem crossingMap_zero : crossingMap e g z ν 0 = cylinderChart e (g z) (g z) := by
  simp [crossingMap, chartSurface, chartPoint_zero]

theorem hasFDerivAt_crossingMap (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) :
    HasFDerivAt (crossingMap e g z ν) (crossingDeriv e g z ν) 0 :=
  (HasFDerivAt.comp (f := Prod.snd) (0 : ℂ × ℂ) (hasFDerivAt_chartSurface e hg)
    hasFDerivAt_snd).add (ν.hasFDerivAt.comp (0 : ℂ × ℂ) hasFDerivAt_fst)

theorem eventually_contDiffAt_crossingMap [IsManifold 𝓘(ℂ) ω D]
    (hg : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g y) :
    ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), ContDiffAt ℝ ∞ (crossingMap e g z ν) w := by
  filter_upwards [continuousAt_snd.eventually (eventually_contDiffAt_chartSurface e hg)] with w hw
  exact (hw.comp w contDiffAt_snd).add (ν.contDiff.contDiffAt.comp w contDiffAt_fst)

theorem exists_injOn_crossingMap [IsManifold 𝓘(ℂ) ω D]
    (hg : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g y)
    (hν : Function.Injective (crossingDeriv e g z ν)) :
    ∃ U ∈ 𝓝 (0 : ℂ × ℂ), InjOn (crossingMap e g z ν) U := by
  refine exists_mem_nhds_injOn_of_injective_mfderiv
    ((eventually_contDiffAt_crossingMap e ν hg).self_of_nhds.of_le (m := 1)
      (by simp)).contMDiffAt ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_crossingMap e ν
    (hg.self_of_nhds.mdifferentiableAt (by simp))).fderiv]
  exact hν

/-- The points of the product of the line and the three-manifold near the surface. -/
def crossingPoint (g : D → ℝ × Y) (z : D) (ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) (w : ℂ × ℂ) :
    ℝ × Y :=
  (cylinderChart e (g z)).symm (crossingMap e g z ν w)

theorem crossingPoint_zero : crossingPoint e g z ν 0 = g z := by
  rw [crossingPoint, crossingMap_zero]
  exact (cylinderChart e (g z)).left_inv ((isOrientedAtlas_cylinderChart e).mem_source (g z))

theorem eventually_crossingMap_mem (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) :
    ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), crossingMap e g z ν w ∈ (cylinderChart e (g z)).target := by
  refine (hasFDerivAt_crossingMap e ν hg).continuousAt.eventually
    ((cylinderChart e (g z)).open_target.mem_nhds ?_)
  rw [crossingMap_zero]
  exact (cylinderChart e (g z)).map_source ((isOrientedAtlas_cylinderChart e).mem_source (g z))

theorem tendsto_crossingPoint (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z) :
    Tendsto (crossingPoint e g z ν) (𝓝 0) (𝓝 (g z)) := by
  have h := (hasFDerivAt_crossingMap e ν hg).continuousAt.tendsto
  rw [crossingMap_zero] at h
  exact ((cylinderChart e (g z)).tendsto_symm
    ((isOrientedAtlas_cylinderChart e).mem_source (g z))).comp h

theorem eventually_continuousAt_crossingPoint [IsManifold 𝓘(ℂ) ω D]
    (hg : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g y) :
    ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), ContinuousAt (crossingPoint e g z ν) w := by
  filter_upwards [eventually_contDiffAt_crossingMap e ν hg, eventually_crossingMap_mem e ν
    (hg.self_of_nhds.mdifferentiableAt (by simp))] with w hw hw'
  exact ((cylinderChart e (g z)).continuousAt_symm hw').comp hw.continuousAt

/-- The derivative of a section that nearly vanishes on the discs. -/
theorem hasFDerivAt_section_crossingPoint
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hν : ∀ h, fderiv ℝ (b ∘ (cylinderChart e (g z)).symm) (cylinderChart e (g z) (g z))
      (ν h) = 0) :
    HasFDerivAt (fun w => b (crossingPoint e g z ν w))
      ((show ℂ →L[ℝ] ℍ[ℝ] from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z).comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
  let κ := cylinderChart e (g z)
  have h0 : g z ∈ κ.source := (isOrientedAtlas_cylinderChart e).mem_source (g z)
  have h1 : HasFDerivAt (b ∘ κ.symm) (fderiv ℝ (b ∘ κ.symm) (κ (g z))) (crossingMap e g z ν 0) := by
    rw [crossingMap_zero]
    exact ((ContMDiffAt.comp (κ (g z)) (hb _) (contMDiffAt_cylinderChart_symm e
      h0)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  refine (h1.comp (0 : ℂ × ℂ) (hasFDerivAt_crossingMap e ν hg)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  refine Eq.trans ?_ (mfderiv_section_eq e hg hb w.2).symm
  refine (map_add _ _ _).trans (Eq.trans (congrArg _ (hν w.1)) (add_zero _))

/-- A section with a regular zero on the surface has no other zeros near the surface. -/
theorem eventually_eq_zero_of_section_crossingPoint
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b) (hb0 : b (g z) = 0)
    (hν : ∀ h, fderiv ℝ (b ∘ (cylinderChart e (g z)).symm) (cylinderChart e (g z) (g z))
      (ν h) = 0)
    (hD : Function.Injective
      (show ℂ →L[ℝ] ℍ[ℝ] from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z)) :
    ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), ‖w.1‖ ≤ ‖w.2‖ → b (crossingPoint e g z ν w) = 0 → w = 0 := by
  let D : ℂ →L[ℝ] ℍ[ℝ] := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z
  obtain ⟨K, hK, hKD⟩ := (D : ℂ →ₗ[ℝ] ℍ[ℝ]).injective_iff_antilipschitz.1 hD
  have h1 := (hasFDerivAt_section_crossingPoint e ν hg hb hν).isLittleO.def
    (c := (2 * (K : ℝ))⁻¹) (by positivity)
  filter_upwards [h1] with w hw h2 h3
  rw [h3, crossingPoint_zero, hb0, sub_zero, sub_zero, zero_sub, norm_neg, Prod.norm_def,
    max_eq_right h2] at hw
  have h4 := hKD.le_mul_dist w.2 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h4
  have h5 : ‖w.2‖ ≤ K * ((2 * (K : ℝ))⁻¹ * ‖w.2‖) := h4.trans (by gcongr; exact hw)
  have h6 : K * ((2 * (K : ℝ))⁻¹ * ‖w.2‖) = ‖w.2‖ / 2 := by
    have : (K : ℝ) ≠ 0 := by positivity
    field_simp
  have h7 : ‖w.2‖ = 0 := by linarith [norm_nonneg w.2]
  exact Prod.ext (norm_eq_zero.1 (le_antisymm (h7 ▸ h2) (norm_nonneg _))) (norm_eq_zero.1 h7)

/-- The winding of a section on small circles of the surface about a regular zero. -/
theorem eventually_hasWinding_section [IsManifold 𝓘(ℂ) ω D] (hn : Continuous n)
    (hg : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g y)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b) (hb0 : b (g z) = 0)
    (hν : ∀ h, fderiv ℝ (b ∘ (cylinderChart e (g z)).symm) (cylinderChart e (g z) (g z))
      (ν h) = 0) {φ : ℍ[ℝ]} (hδ : ((spinorForm φ (n (g z).2)).comp
        (show ℂ →L[ℝ] ℍ[ℝ] from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z)).det ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Ends.HasWinding (fun t =>
      spinorInner (n (crossingPoint e g z ν (0, r * exp (2 * Real.pi * t * I))).2)
        (b (crossingPoint e g z ν (0, r * exp (2 * Real.pi * t * I)))) φ) 1
          (SignType.sign ((spinorForm φ (n (g z).2)).comp (show ℂ →L[ℝ] ℍ[ℝ] from
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z)).det : ℤ) := by
  let q : ℂ → ℝ × Y := fun w => crossingPoint e g z ν (0, w)
  let G : ℂ → ℂ := fun w => spinorInner (n (q w).2) (b (q w)) φ
  have hgd := hg.self_of_nhds.mdifferentiableAt (by simp)
  have h0 : b (q 0) = 0 := by rw [← hb0]; exact congrArg b (crossingPoint_zero e ν)
  have hc : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt q w := by
    have h1 : Tendsto (fun w : ℂ => ((0 : ℂ), w)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h1.eventually (eventually_continuousAt_crossingPoint e ν hg)] with w hw
    exact hw.comp (f := fun w : ℂ => ((0 : ℂ), w)) (by fun_prop)
  have hi : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt (fun w => spinorForm φ (n (q w).2)) w :=
    hc.mono fun w hw =>
      ((continuous_spinorForm φ).comp (hn.comp continuous_snd)).continuousAt.comp hw
  have h1 : HasFDerivAt G ((spinorForm φ (n (g z).2)).comp (show ℂ →L[ℝ] ℍ[ℝ] from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z)) 0 := by
    have h4 := (hasFDerivAt_section_crossingPoint e ν hgd hb hν).comp (f := fun w : ℂ => (0, w)) 0
      (hasFDerivAt_prodMk_right 0 0)
    have h5 := hasFDerivAt_clm_apply_of_eq_zero hi.self_of_nhds h4 h0
    refine (h5.congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun w => (spinorForm_apply φ _ _).symm)
    have h6 : q 0 = g z := crossingPoint_zero e ν
    rw [h6]
    rfl
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt G w := by
    filter_upwards [hi, hc] with w hw hw'
    refine (hw.clm_apply (hb.continuous.continuousAt.comp hw')).congr
      (.of_forall fun w => spinorForm_apply φ _ _)
  have h3 : G 0 = 0 := by
    simp only [G, h0, ← spinorForm_apply, map_zero]
  simpa using Ends.eventually_hasWinding_of_hasOrder
    (hasOrder_sign_det h1 h3 hδ (h2.filter_mono nhdsWithin_le_nhds))

/-- The sign of the intersection of a disc with the surface. -/
theorem intersectionSign_crossingPoint {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z)
    {L : (ℂ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hL : (quaternionBasis.map realAndVector).det (L ∘ pairBasis) < 0) {f : ℂ → ℝ × Y} {r : ℝ}
    (hr : 0 < r) (hf : f =ᶠ[𝓝 0] fun w => crossingPoint e g z ν (r • w, 0)) :
    intersectionSign α f g 0 z = -(SignType.sign ((crossingDeriv e g z ν).comp
      (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det : ℤ) := by
  let T := crossingDeriv e g z ν
  let κ := cylinderChart e (g z)
  have hκ : g z ∈ κ.source := (isOrientedAtlas_cylinderChart e).mem_source (g z)
  have h0 : f 0 = g z := by
    rw [hf.self_of_nhds]
    simp only [smul_zero]
    exact crossingPoint_zero e ν
  have hs : Tendsto (fun w : ℂ => (r • w, (0 : ℂ))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hm : HasFDerivAt (fun w : ℂ => crossingMap e g z ν (r • w, 0)) (r • ν) 0 := by
    refine ((ν.hasFDerivAt.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_smul r)).const_add
      (chartSurface e g z 0)).congr_fderiv ?_
    ext <;> simp
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f 0 := by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ hf
    refine MDifferentiableAt.comp (g := κ.symm) 0 ?_ hm.differentiableAt.mdifferentiableAt
    simp only [smul_zero]
    rw [show crossingMap e g z ν (0, 0) = κ (g z) from crossingMap_zero e ν]
    exact (contMDiffAt_cylinderChart_symm e hκ).mdifferentiableAt (by simp)
  have h1 (h : ℂ) : chartDeriv e (g z) (pairDeriv f 0 h) = r • ν h := by
    have h1 := hasFDerivAt_chartSurface e hfd
    have h2 : chartSurface e f 0 =ᶠ[𝓝 0] fun w => crossingMap e g z ν (r • w, 0) := by
      filter_upwards [hf, hs.eventually (eventually_crossingMap_mem e ν hg)] with w hw hw'
      rw [chartSurface, h0, show chartPoint (0 : ℂ) w = w by simp [chartPoint, chartAt_self_eq], hw]
      exact κ.right_inv hw'
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique hm
    rw [h0] at h3
    rw [pairDeriv_eq_mfderiv hfd]
    exact DFunLike.congr_fun h3 h
  have h2 (h : ℂ) : chartDeriv e (g z) (pairDeriv g z h) = T (0, h) := by
    rw [pairDeriv_eq_mfderiv hg]
    exact ((congrArg _ (map_zero ν)).trans (add_zero _)).symm
  have h3 : chartDeriv e (g z) ∘ ![pairDeriv f 0 1, pairDeriv f 0 I, pairDeriv g z 1,
      pairDeriv g z I] = fun i => ![r, r, 1, 1] i • (T ∘ pairBasis) i := by
    have h4 (h : ℂ) : T (h, 0) = ν h := by simp [T, crossingDeriv]
    rw [pairBasis_eq]
    funext i
    fin_cases i <;> simp [h1, h2, h4]
  have h4 : (quaternionBasis.map realAndVector).det (T ∘ pairBasis) = (T.comp
      (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det *
        (quaternionBasis.map realAndVector).det (L ∘ pairBasis) := by
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (Basis.det_comp _ (T.comp
      (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).toLinearMap _)
    simp
  rw [EmbeddedContact.intersectionSign, h0, sign_volume_eq e hα, h3, AlternatingMap.map_smul_univ,
    h4]
  have h5 : ∏ i : Fin 4, ![r, r, 1, 1] i = r * r := by simp [Fin.prod_univ_four]
  rw [h5, smul_eq_mul, sign_mul, sign_pos (mul_pos hr hr), one_mul, sign_mul, sign_neg hL,
    mul_neg_one, SignType.coe_neg]

end Surface

variable [T2Space Y] {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v n : Y → Fin 3 → ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {K : Type*} [Finite K] {u : K → Parametrisation Y}
  {b : ℝ × Y → ℍ[ℝ]} {N : Type*} {l : Filter N} {a : N → ℝ × Y → ℍ[ℝ]}

/-- Near a simple point of the surfaces the discs meet them only in their centres. -/
theorem eventually_fibre_crossingPoint (hα : IsContactForm o α)
    (hu : ∀ k, IsFramedSurface α ψ (u k)) {k : K} {z₀ : (u k).Domain} (hz₀ : z₀ ∈ (u k).interior)
    (hf : (fibre u ((u k).map z₀)).Subsingleton) {ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hν : Function.Injective (crossingDeriv e (u k).map z₀ ν)) :
    ∀ᶠ w in 𝓝 (0 : ℂ × ℂ), ∀ r ∈ fibre u (crossingPoint e (u k).map z₀ ν w),
      w.1 = 0 ∧ r = ⟨k, chartPoint z₀ w.2⟩ := by
  obtain ⟨hm, hcomp, ht2, hus, -⟩ := hu k
  have hint := (u k).isOpen_interior
  have hgs : ∀ᶠ y in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (u k).map y :=
    (hint.eventually_mem hz₀).mono fun y hy => hus.contMDiffAt (hint.mem_nhds hy)
  have hgd := hgs.self_of_nhds.mdifferentiableAt (by simp)
  obtain ⟨U, hU, hUi⟩ := exists_injOn_crossingMap e ν hgs hν
  let S : Set (u k).Domain :=
    {y | y ∈ (chartAt ℂ z₀).source ∧ ((0 : ℂ), chartAt ℂ z₀ y - chartAt ℂ z₀ z₀) ∈ U}
  have hS : S ∈ 𝓝 z₀ := by
    have h1 : ContinuousAt (fun y => ((0 : ℂ), chartAt ℂ z₀ y - chartAt ℂ z₀ z₀)) z₀ :=
      continuousAt_const.prodMk (((chartAt ℂ z₀).continuousAt (mem_chart_source ℂ z₀)).sub
        continuousAt_const)
    exact inter_mem ((chartAt ℂ z₀).open_source.mem_nhds (mem_chart_source ℂ z₀))
      (h1.preimage_mem_nhds (by rwa [sub_self]))
  have hN : Sigma.mk k '' S ∈ 𝓝ˢ (fibre u ((u k).map z₀)) := by
    refine mem_nhdsSet_iff_forall.2 fun r hr => ?_
    rw [hf hr (show ⟨k, z₀⟩ ∈ fibre u ((u k).map z₀) from ⟨hz₀, rfl⟩)]
    exact isOpenMap_sigmaMk.image_mem_nhds hS
  filter_upwards [(tendsto_crossingPoint e ν hgd).eventually (eventually_fibre_subset hα hu hN), hU,
    eventually_crossingMap_mem e ν hgd] with w hw hwU hwt r hr
  obtain ⟨y, ⟨hy, hyU⟩, rfl⟩ := hw hr
  have h1 : chartPoint z₀ (chartAt ℂ z₀ y - chartAt ℂ z₀ z₀) = y := by
    rw [chartPoint, add_sub_cancel, (chartAt ℂ z₀).left_inv hy]
  have h2 : crossingMap e (u k).map z₀ ν (0, chartAt ℂ z₀ y - chartAt ℂ z₀ z₀) =
      crossingMap e (u k).map z₀ ν w := by
    rw [crossingMap, map_zero, add_zero, chartSurface, h1, hr.2]
    exact (cylinderChart e ((u k).map z₀)).right_inv hwt
  have h3 := hUi hyU hwU h2
  rw [← h3, h1]
  exact ⟨rfl, rfl⟩

end SeibergWitten.SpinorFlow
