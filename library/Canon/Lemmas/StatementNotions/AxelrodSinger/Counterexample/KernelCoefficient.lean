/-
The pairing of a propagator kernel with a form as a continuous function times the volume.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.IntegralReduction
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SectionPairing
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.Uniqueness
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.VolumeIntegral
import Canon.Lemmas.Manifold.Diagonalisation.SelfDual.Volume

/-!
# The coefficient of the pairing of a kernel with a form

At one first point the pairing of a propagator kernel with a smooth form with values in the
adjoint bundle is a function of the second point times the volume, continuous away from the first
point.

## Main definition

* `StatementNotions.AxelrodSinger.pairingCoefficient`.

## Main result

* `StatementNotions.AxelrodSinger.continuousAt_pairingCoefficient`.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Module Set Filter Manifold Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) {B : LinearMap.BilinForm ℝ E} {k : ℕ}
  (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ))
  (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p : P.E) (ξ : E)
  (v : Fin k → EuclideanSpace ℝ (Fin 3)) (q : M → P.E)

/-- The value of the pairing of the kernel `L` with the form `ψ` on positive orthonormal frames at
the second point, for the choice `q` of points of the bundle. -/
def pairingCoefficient (y : M) : ℝ :=
  kernelPairing L ψ p (q y) ξ v fun i => positiveFrameMap g o y y (EuclideanSpace.single i 1)

variable {g o L ψ p ξ v q}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- It is the coefficient of the pairing against the volume. -/
theorem isVolumeCoefficient_pairingCoefficient :
    IsVolumeCoefficient g o (fun y u => kernelPairing L ψ p (q (y 0)) ξ v fun i => u (0, i))
      (pairingCoefficient g o L ψ p ξ v q) :=
  isVolumeCoefficient_kernelPairing fun _ _ hx =>
    kernelPairing_positiveFrameMap_change hx (mem_extChartAt_source _) _ _ _ _

/-- **The coefficient is continuous away from the first point.** -/
theorem continuousAt_pairingCoefficient [T2Space M] [CompactSpace M]
    (hL : IsPropagatorKernel Θ g o B L) (hψ : IsAdjointForm Θ ψ) (hq : ∀ y, P.proj (q y) = y)
    {y : M} (hy : P.proj p ≠ y) : ContinuousAt (pairingCoefficient g o L ψ p ξ v q) y := by
  set x := P.proj p with hx
  obtain ⟨U, s, -, hxU, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ (mem_univ _)
  obtain ⟨W, t, hWV, hyW, ht, htq⟩ := exists_isParallelSection Θ (q y)
    ((chartAt E₃ y).open_source.inter (isOpen_compl_singleton (x := x)))
    ⟨by rw [hq]; exact mem_chart_source E₃ y, by rw [hq]; exact Ne.symm hy⟩
  rw [hq] at hyW
  set φ := extChartAt (𝓡 3) y
  have hWy : ∀ z ∈ W, z ∈ φ.source := fun z hz => by
    rw [extChartAt_source]
    exact (hWV hz).1
  let Λ : M → (E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := fun z =>
    Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) (x, y)
      (kernelSectionForm L s t) (extChartAt (𝓡 3) x x, φ z)
  let a : M → E₃ [⋀^Fin (k + 1)]→L[ℝ] E := fun z =>
    Manifold.formInChartB (𝓡 3) y (sectionForm ψ t) (φ z)
  have hval : ∀ z ∈ W, pairingCoefficient g o L ψ p ξ v q z =
      (positiveFrameInChart g o y (φ z)).det * pointPairing (Λ z) (a z) ξ v := fun z hz => by
    have htz : P.proj (t z) = z := (ht.2.2 z hz).1
    obtain ⟨b, hb⟩ := P.exists_smul_eq ((hq z).trans htz.symm)
    have h1 : ∀ w, kernelPairing L ψ p (q z) ξ v w = kernelPairing L ψ p (t z) ξ v w := fun w => by
      have h := kernelPairing_smul_smul (I := I) hψ.1 1 b p (q z) (hL.2.1 1 b p (q z)) ξ v w
      rw [hb, op_one, one_smul] at h
      rw [h]
      exact congrArg (fun ζ : E => kernelPairing L ψ p (q z) ζ v w) (adjointMap_one_apply I ξ).symm
    let T : E₃ →L[ℝ] E₃ := tangentCoordChange (𝓡 3) y z z
    let C : E₃ →L[ℝ] E₃ := positiveFrameInChart g o y (φ z)
    have h2 : kernelPairing L ψ p (t z) ξ v (fun i => T (EuclideanSpace.single i 1)) =
        pointPairing (Λ z) (a z) ξ v := by
      refine kernelPairing_eq_pointPairing T (fun b c => ?_) (fun w => ?_) ξ v
      · have hxz : (x, z) ∈ (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y)).source := by
          rw [extChartAt_prod]
          exact ⟨mem_extChartAt_source x, hWy z hz⟩
        have hxz' : (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y)).symm
            (extChartAt (𝓡 3) x x, φ z) = (x, z) := by
          rw [extChartAt_prod]
          exact Prod.ext (extChartAt_to_inv x) (φ.left_inv (hWy z hz))
        have e := tangentCoordChange_prod (I := 𝓡 3) (J := 𝓡 3) (p := (x, y)) (q := (x, z))
          (z := (x, z)) ⟨mem_extChartAt_source x, mem_extChartAt_source x⟩
          ⟨hWy z hz, mem_extChartAt_source z⟩
        have htcc : ∀ w : E₃ × E₃,
            tangentCoordChange ((𝓡 3).prod (𝓡 3)) (x, y) (x, z) (x, z) w = (w.1, T w.2) := fun w =>
          (congrArg (fun A : E₃ × E₃ →L[ℝ] E₃ × E₃ => A w) e).trans
            (congrArg (fun a : E₃ => (a, T w.2))
              (tangentCoordChange_self (I := 𝓡 3) (v := w.1) (mem_extChartAt_source x)))
        show _ = kernelSectionForm L s t ((extChartAt ((𝓡 3).prod (𝓡 3)) (x, y)).symm
            (extChartAt (𝓡 3) x x, φ z)) (fun i => _)
        rw [hxz']
        show _ = L (s x) (t z) (fun i => _)
        rw [hsp]
        refine congrArg (fun w => L p (t z) w) (funext fun i => ?_)
        fin_cases i <;> exact (htcc _).symm
      · show ψ (t z) (fun j => T (w j)) = ψ (t (φ.symm (φ z))) (fun j => _)
        rw [φ.left_inv (hWy z hz)]
        rfl
    have h3 := kernelPairing_map_frame L ψ p (t z) ξ v
      (fun i => EuclideanSpace.single i (1 : ℝ)) (T.toLinearMap ∘ₗ C.toLinearMap)
    have h4 := kernelPairing_map_frame L ψ p (t z) ξ v
      (fun i => EuclideanSpace.single i (1 : ℝ)) T.toLinearMap
    have h5 : (fun i => positiveFrameMap g o y z (EuclideanSpace.single i 1) : Fin 3 → E₃) =
        fun i => (T.toLinearMap ∘ₗ C.toLinearMap) (EuclideanSpace.single i 1) := by
      rw [positiveFrameMap_eq (hWy z hz)]
      rfl
    rw [← h2]
    refine (h1 _).trans ((kernelPairing_positiveFrameMap_change (mem_extChartAt_source z)
      (hWy z hz) _ _ _ _).trans ((congrArg _ h5).trans (h3.trans ?_)))
    rw [LinearMap.det_comp]
    refine Eq.trans ?_ (congrArg (C.det * ·) h4.symm)
    show LinearMap.det T.toLinearMap * LinearMap.det C.toLinearMap * _ =
      LinearMap.det C.toLinearMap * (LinearMap.det T.toLinearMap * _)
    ring
  have hφ : ContinuousAt φ y := continuousAt_extChartAt y
  have hΛ : ContinuousAt Λ y := by
    have hO : IsOpen ((extChartAt ((𝓡 3).prod (𝓡 3)) (x, y)).target ∩
        (extChartAt ((𝓡 3).prod (𝓡 3)) (x, y)).symm ⁻¹' {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2}) :=
      (continuousOn_extChartAt_symm (x, y)).isOpen_inter_preimage (isOpen_extChartAt_target (x, y))
        ((hs.1.preimage continuous_fst).inter ((ht.1.preimage continuous_snd).inter
          (isOpen_ne_fun continuous_fst continuous_snd)))
    refine ContinuousAt.comp (f := fun z => (extChartAt (𝓡 3) x x, φ z))
      ((hL.2.2.1 U W s t hs ht (x, y)).continuousOn.continuousAt (hO.mem_nhds ⟨?_, ?_⟩))
      (continuousAt_const.prodMk hφ)
    · rw [extChartAt_prod]
      exact ⟨mem_extChartAt_target x, mem_extChartAt_target y⟩
    · rw [extChartAt_prod]
      show (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) ∈ U ∧ φ.symm (φ y) ∈ W ∧
        (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) ≠ φ.symm (φ y)
      rw [extChartAt_to_inv, extChartAt_to_inv]
      exact ⟨hxU, hyW, hy⟩
  have ha : ContinuousAt a y := by
    have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' W) :=
      (continuousOn_extChartAt_symm y).isOpen_inter_preimage (isOpen_extChartAt_target y) ht.1
    refine ((hψ.2 W t ht y).continuousOn.continuousAt
      (hO.mem_nhds ⟨mem_extChartAt_target y, ?_⟩)).comp hφ
    rw [mem_preimage, extChartAt_to_inv]
    exact hyW
  have hdet : ContinuousAt (fun z => (positiveFrameInChart g o y (φ z)).det) y :=
    ((contDiffOn_det_positiveFrameInChart y).1.continuousOn.continuousAt
      ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))).comp hφ
  have hpair : ContinuousAt (fun z => pointPairing (Λ z) (a z) ξ v) y := by
    refine continuousAt_const.mul (tendsto_finsetSum _ fun σ _ => continuousAt_const.mul ?_)
    exact (((ContinuousAlternatingMap.apply ℝ _ _ _).continuous.continuousAt.comp hΛ).clm_apply
      continuousAt_const).clm_apply
        ((ContinuousAlternatingMap.apply ℝ _ _ _).continuous.continuousAt.comp ha)
  exact (hdet.mul hpair).congr (eventually_of_mem (ht.1.mem_nhds hyW) fun z hz => (hval z hz).symm)

end StatementNotions.AxelrodSinger

end
