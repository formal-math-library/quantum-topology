/-
The Dirac operator of a connection in cut-off frames.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.Fields
import Canon.Lemmas.Manifold.SpincFour.SmoothConnection
import Canon.Manifold.SpincFour.Dirac

/-!
# The Dirac operator in cut-off frames

In a chart and a frame the Dirac operator of a connection is `∑ γᵐ ∂ₘ + b` with `b` a smooth field
of endomorphisms, and on a cut-off spinor the derivative of the cut-off appears.

## Main results

* `Manifold.sum_bilinear_chartPush`: contraction with the metric in a chart.
* `Manifold.SpincStructureFour.SpinorAtlas.exists_dirac_chart`: the operator in a chart.
-/

open Bundle Matrix Module Set Function Filter SeibergWitten
open scoped Manifold ContDiff Matrix Topology RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The contraction of a bilinear map with the metric, in a chart and in an orthonormal basis. -/
theorem sum_bilinear_chartPush (hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ φ.target) {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : TangentSpace (𝓡 n) (φ.symm y) →ₗ[ℝ] TangentSpace (𝓡 n) (φ.symm y) →ₗ[ℝ] X)
    (b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) (φ.symm y)))
    (hb : ∀ k l, g.inner (φ.symm y) (b k) (b l) = if k = l then 1 else 0) :
    ∑ m, f (chartPush φ y (chartCoframe g φ m y)) (chartPush φ y (EuclideanSpace.single m 1)) =
      ∑ k, f (b k) (b k) := by
  choose a ha using fun k => exists_chartPush_eq hφ hy (b k)
  have hexp : ∀ m, chartPush φ y (chartCoframe g φ m y) = ∑ k, a k m • b k := fun m => by
    set v := chartPush φ y (chartCoframe g φ m y) with hv
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← inner_chartPush_chartCoframe hφ hy m (a k), ← hv, ha k]
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, hb,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hexp, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => arg 2; rw [← ha k, ← sum_apply_smul_single (a k)]
  simp only [map_sum, map_smul]

namespace SpincStructureFour.SpinorAtlas

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (𝔄 : S.SpinorAtlas)

/-- The set of coordinates of the domain of a frame. -/
abbrev image (k : Fin 𝔄.count) : Set (EuclideanSpace ℝ (Fin 4)) :=
  (𝔄.chart k).target ∩ (𝔄.chart k).symm ⁻¹' S.baseSet (𝔄.index k)

/-- The set of coordinates of the domain is open. -/
theorem isOpen_image (k : Fin 𝔄.count) : IsOpen (𝔄.image k) :=
  (𝔄.chart k).continuousOn_symm.isOpen_inter_preimage (𝔄.chart k).open_target (S.isOpen_baseSet _)

/-- The inverse chart maps into the domain of the frame. -/
theorem symm_mem_domain {k : Fin 𝔄.count} {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ 𝔄.image k) :
    (𝔄.chart k).symm y ∈ 𝔄.domain k :=
  ⟨(𝔄.chart k).map_target hy.1, hy.2⟩

/-- Fields with constant components are the images of vectors of coordinates. -/
theorem chartExtend_eq_chartPush (k : Fin 𝔄.count) (u : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ (𝔄.chart k).target) :
    SpincStructureFour.chartExtend (𝔄.center k) u ((𝔄.chart k).symm y) =
      chartPush (𝔄.chart k) y u :=
  (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L u)
    (chartPush_chartAt (𝔄.center k) hy)).symm

/-- **The Dirac operator in a chart and a frame.** -/
theorem exists_dirac_chart {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) (k : Fin 𝔄.count) :
    ∃ b : EuclideanSpace ℝ (Fin 4) → Spinor →L[ℝ] Spinor, ContDiffOn ℝ ∞ b (𝔄.image k) ∧
      ∀ (ψ : S.plusSections), ∀ y ∈ 𝔄.image k,
        𝔄.minusReading k (D ψ).1 ((𝔄.chart k).symm y) =
          (∑ m, chartClifford g (𝔄.chart k) (S.clifford (𝔄.index k)) m y
            (fderiv ℝ (fun z => 𝔄.plusReading k ψ.1 ((𝔄.chart k).symm z)) y
              (EuclideanSpace.single m 1))) +
            b y (𝔄.plusReading k ψ.1 ((𝔄.chart k).symm y)) := by
  set φ := 𝔄.chart k
  have hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin 4)) M := chart_mem_atlas _ _
  set i := 𝔄.index k
  set om := fun (m : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) (r s : Fin 2) =>
    A.spinPlus i (φ.symm y) (chartPush φ y (EuclideanSpace.single m 1)) r s with hom
  refine ⟨fun y => ∑ m, chartClifford g φ (S.clifford i) m y ∘L matrixRealCLM (om m y),
    ContDiffOn.sum fun m _ => (𝔄.contDiffOn_chartClifford k m).clm_comp
      (matrixRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun s => ?_)),
    fun ψ y hy => ?_⟩
  · have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => A.spinPlus i x
        (SpincStructureFour.chartExtend (𝔄.center k) (EuclideanSpace.single m 1) x) r s)
        (𝔄.domain k) := fun x hx =>
      (A.contMDiffAt_spinPlus hx.2
        ((SpincStructureFour.contMDiffOn_chartExtend (𝔄.center k) _).contMDiffAt
          (φ.open_source.mem_nhds hx.1)) r s).contMDiffWithinAt
    have hsymm : ContMDiffOn (𝓡 4) (𝓡 4) ∞ φ.symm φ.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)
    refine (contMDiffOn_iff_contDiffOn.1 (hs.comp (hsymm.mono inter_subset_left)
      fun z hz => 𝔄.symm_mem_domain hz)).congr fun z hz => ?_
    simp only [hom, Function.comp_apply]
    exact (congrArg (fun v => A.spinPlus i (φ.symm z) v r s)
      (𝔄.chartExtend_eq_chartPush k _ hz.1)).symm
  · have hx : φ.symm y ∈ S.baseSet i := hy.2
    obtain ⟨b, hb, -⟩ := exists_orthonormal_oriented_basis_four g o finrank_euclideanSpace_fin
      (φ.symm y)
    have hψ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) (φ.symm y) :=
      ((ψ.2 i).contMDiffAt ((S.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)
    set u : Fin 2 → ℂ := S.plusCoord i ψ.1 (φ.symm y)
    let f : TangentSpace (𝓡 4) (φ.symm y) →ₗ[ℝ] TangentSpace (𝓡 4) (φ.symm y) →ₗ[ℝ] Spinor :=
      LinearMap.mk₂ ℝ
        (fun v w => WithLp.toLp 2 (S.clifford i (φ.symm y) v *ᵥ (A.spinPlus i (φ.symm y) w *ᵥ u)))
        (fun v v' w => by simp [Matrix.add_mul, add_mulVec])
        (fun c v w => by simp [smul_mulVec])
        (fun v w w' => by simp [add_mulVec, mulVec_add])
        (fun c v w => by simp [smul_mulVec, mulVec_smul])
    have hzero := sum_bilinear_chartPush hφ hy.1 f b hb
    have hfirst := sum_chartClifford_dirDeriv (g := g) hφ hy.1 (S.clifford i) hψ b hb
    have hDψ := hD ψ i (φ.symm y) hx _ _ (A.isSpinConnectionAt_spin hx) b hb
    change WithLp.toLp 2 (S.minusCoord i (D ψ).1 (φ.symm y)) = _
    rw [hDψ]
    set d : Fin 4 → Fin 2 → ℂ := fun j =>
      (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) (φ.symm y) (b j))
    have hsplit : WithLp.toLp 2
        (∑ j, S.clifford i (φ.symm y) (b j) *ᵥ (d j + A.spinPlus i (φ.symm y) (b j) *ᵥ u)) =
      WithLp.toLp 2 (∑ j, S.clifford i (φ.symm y) (b j) *ᵥ d j) +
        WithLp.toLp 2 (∑ j, S.clifford i (φ.symm y) (b j) *ᵥ
          (A.spinPlus i (φ.symm y) (b j) *ᵥ u)) := by
      rw [← WithLp.toLp_add, ← Finset.sum_add_distrib]
      simp only [mulVec_add]
    refine hsplit.trans (congrArg₂ (· + ·) hfirst.symm ?_)
    calc WithLp.toLp 2 (∑ j, S.clifford i (φ.symm y) (b j) *ᵥ (A.spinPlus i (φ.symm y) (b j) *ᵥ u))
        = ∑ j, f (b j) (b j) := by rw [WithLp.toLp_sum]; rfl
      _ = ∑ m, f (chartPush φ y (chartCoframe g φ m y))
            (chartPush φ y (EuclideanSpace.single m 1)) := hzero.symm
      _ = _ := by
        rw [_root_.sum_apply]
        rfl

end SpincStructureFour.SpinorAtlas

end Manifold
