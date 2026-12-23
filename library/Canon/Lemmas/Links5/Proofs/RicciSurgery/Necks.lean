/-
Necks and standard caps of the two definitions of surgery on a Riemannian three-manifold.
-/
import Canon.Lemmas.Links5.Proofs.RicciSurgery.Closeness
import Canon.Lemmas.Manifold.EllipticPatch.Volume
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Cylinder
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Lemmas.Riemannian.LocalModels
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapManifold
import Canon.Published5.RicciSurgery.StandardCap

/-!
# Two definitions of necks and of caps

A neck is given by a chart onto a shell of space in which the metric is close to that of the round
cylinder. For `Published5.RicciSurgery.IsNeck` closeness is measured by covariant derivatives, for
`Riemannian.Surgery.IsNeck` by derivatives in coordinates. A neck of the first kind is one of the
second kind of any given quality if its own quality is good enough. The same holds for the caps that
are glued in by a surgery.

## Main results

* `Links5.scalarCurvature_eq_scal`: the two definitions of the scalar curvature agree.
* `Links5.isStandardCap_capMetric`: the standard cap used in the proofs is a standard cap.
* `Links5.exists_isNeck_symm`, `Links5.exists_isSurgeryCap_symm`: necks and caps.
-/

open Set Metric Riemannian Riemannian.Coord
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open Published5.RicciSurgery (RiemannianMetric scalarCurvature IsCloseOn neckRadius)
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {M : Type*} [TopologicalSpace M]

/-- The two definitions of the scalar curvature agree. -/
theorem scalarCurvature_eq_scal {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (g : RiemannianMetric n M) (x : M) :
    scalarCurvature g x = Global.scal g x := by
  have h : gram (Global.chartG g x) (Global.chartPt x) =
      Matrix.of fun i j => g.inner x (vec i) (vec j) :=
    Matrix.ext fun i j => congrArg (fun L : Space n →L[ℝ] Space n →L[ℝ] ℝ => L (vec i) (vec j))
      (LocalModels.chartMetric_chartAt g.inner x)
  simp only [Global.scal, Coord.scal, ginv, h]
  rfl

variable [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]

/-- A multiple of a metric is smooth in the coordinates of a smooth chart. -/
theorem contDiffOn_smul_chartMetric (g : RiemannianMetric 3 M)
    {e : OpenPartialHomeomorph M (Space 3)} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (Q : ℝ) :
    ContDiffOn ℝ ∞ (fun y => Q • chartMetric g.inner e y) e.target :=
  (isMetricOn_chartMetric_of_smooth g (contMDiffOn_of_mem_maximalAtlas he)
    (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn.const_smul Q

/-- The standard cap of the proofs is a standard cap. -/
theorem isStandardCap_capMetric :
    Published5.RicciSurgery.IsStandardCap (StandardCap.capMetric 3) where
  inner_map A y u v := StandardCap.capCoord_rotate A y u v
  sectionalCurvature_nonneg y u v := StandardCap.sectionalCurvature_capCoord_nonneg y u v
  eq_cylinder y hy := by
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    exact (StandardCap.capCoord_of_one_le hy u v).trans (Surgery.cylinder_apply y u v).symm

/-- Metrics that are close with their covariant derivatives are close in coordinates, with bounded
weights. -/
theorem exists_pow_mul_norm_iteratedFDeriv_le {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ}
    {U K : Set (Space 3)} (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U) {δ W : ℝ}
    (hδ : 0 < δ) (hW : 1 ≤ W) : ∃ δ' > 0, ∀ (ε : ℝ)
      (h : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ) (V : Set (Space 3)), ε ≤ δ' → IsOpen V →
      V ⊆ U → ContDiffOn ℝ ∞ h V → IsCloseOn ε g h V → ∀ y ∈ V ∩ K, ∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ →
      ∀ w, 0 ≤ w → w ≤ W → w ^ (2 + j) * ‖iteratedFDeriv ℝ j (fun z => h z - g z) y‖ ≤ δ := by
  have hW0 : 0 < W ^ (2 + ⌊δ⁻¹⌋₊) := pow_pos (by linarith) _
  obtain ⟨δ', hδ', h⟩ := exists_norm_iteratedFDeriv_sub_le hg hK hKU ⌊δ⁻¹⌋₊ (div_pos hδ hW0)
  refine ⟨δ', hδ', fun ε k V hεδ hV hVU hk hc y hy j hj w hw0 hw => ?_⟩
  have hj' : j ≤ ⌊δ⁻¹⌋₊ := Nat.le_floor hj
  refine (mul_le_mul ((pow_le_pow_left₀ hw0 hw _).trans (pow_le_pow_right₀ hW (by omega)))
    (h ε k V hεδ hV hVU hk hc y hy j hj') (norm_nonneg _) hW0.le).trans_eq ?_
  exact mul_div_cancel₀ _ hW0.ne'

/-- The shell of a neck of good quality is wide. -/
theorem exp_le_neckRadius {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hεδ : ε ≤ δ / √2) :
    Real.exp δ⁻¹ ≤ neckRadius ε := Real.exp_le_exp.2 <| by
  rwa [le_div_iff₀ (by positivity), le_inv_comm₀ (by positivity) hε, mul_inv, inv_inv,
    ← div_eq_mul_inv]

/-- **Necks.** A neck whose coordinates are close to the cylinder with their covariant derivatives
is a neck of the given quality in the sense of the proofs. -/
theorem exists_isNeck_symm {δ : ℝ} (hδ : 0 < δ) : ∃ δ' > 0, ∀ {M : Type*} [TopologicalSpace M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] (ε : ℝ) (g : RiemannianMetric 3 M) (x : M)
      (e : OpenPartialHomeomorph M (Space 3)), ε ≤ δ' → Published5.RicciSurgery.IsNeck ε g x e →
      Surgery.shell 3 δ⁻¹ ⊆ e.target ∧ Surgery.IsNeck g δ (scalarCurvature g x) e.symm := by
  let K : Set (Space 3) := closedBall 0 (Real.exp δ⁻¹) \ ball 0 (Real.exp (-δ⁻¹))
  have hK : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hK0 : K ⊆ {0}ᶜ := fun y hy h => hy.2 (by simp [mem_singleton_iff.1 h, Real.exp_pos])
  have hsK : Surgery.shell 3 δ⁻¹ ⊆ K := fun y hy =>
    ⟨mem_closedBall_zero_iff.2 hy.2.le, fun h => (mem_ball_zero_iff.1 h).not_gt hy.1⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pow_mul_norm_iteratedFDeriv_le Neck.isMetricOn_cylinder hK hK0 hδ
    (Real.one_le_exp (inv_pos.2 hδ).le)
  refine ⟨min δ₁ (δ / √2), by positivity, fun ε g x e hεδ he => ?_⟩
  have hρ := exp_le_neckRadius hδ he.isCloseOn.1 (hεδ.trans (min_le_right _ _))
  have hsub : Surgery.shell 3 δ⁻¹ ⊆ e.target := fun y hy => by
    rw [he.target_eq]
    refine ⟨mem_ball_zero_iff.2 (hy.2.trans_le hρ), fun h => ?_⟩
    refine (mem_closedBall_zero_iff.1 h).not_gt (lt_of_le_of_lt ?_ hy.1)
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hρ
  have he0 : e.target ⊆ {0}ᶜ := by
    rw [he.target_eq]
    refine fun y hy h => hy.2 (mem_closedBall_zero_iff.2 ?_)
    rw [mem_singleton_iff.1 h, norm_zero]
    exact (inv_pos.2 (Real.exp_pos _)).le
  refine ⟨hsub, hδ, he.scalarCurvature_pos,
    (contMDiffOn_symm_of_mem_maximalAtlas he.mem_maximalAtlas).mono hsub, e.symm.injOn.mono hsub,
    fun j hj y hy => ?_⟩
  exact h₁ ε _ e.target (hεδ.trans (min_le_left _ _)) e.open_target he0
    (contDiffOn_smul_chartMetric g he.mem_maximalAtlas _) he.isCloseOn y ⟨hsub hy, hsK hy⟩ j hj _
    (norm_nonneg _) hy.2.le

/-- **Caps.** A ball that is close to the standard cap with its covariant derivatives is a cap of
the given quality in the sense of the proofs. -/
theorem exists_isSurgeryCap_symm {δ : ℝ} (hδ : 0 < δ) : ∃ δ' > 0, ∀ {M : Type*}
      [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] (ε Q : ℝ)
      (g : RiemannianMetric 3 M) (c : OpenPartialHomeomorph M (Space 3)), ε ≤ δ' →
      c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M → ball 0 (Real.exp δ⁻¹) ⊆ c.target →
      IsCloseOn ε (StandardCap.capMetric 3).inner (fun y => Q • chartMetric g.inner c y) c.target →
      Surgery.IsSurgeryCap g δ Q c.symm := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pow_mul_norm_iteratedFDeriv_le StandardCap.isMetricOn_capCoord
    (isCompact_closedBall 0 (Real.exp δ⁻¹)) (subset_univ _) hδ
    (le_add_of_nonneg_right (Real.exp_pos δ⁻¹).le)
  refine ⟨δ₁, hδ₁, fun ε Q g c hεδ hc hsub hclose => ⟨?_, c.symm.injOn.mono hsub,
    fun j hj y hy => ?_⟩⟩
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).mono hsub
  · exact h₁ ε _ c.target hεδ c.open_target (subset_univ _) (contDiffOn_smul_chartMetric g hc _)
      hclose y ⟨hsub hy, ball_subset_closedBall hy⟩ j hj _ (by positivity)
      (add_le_add le_rfl (mem_ball_zero_iff.1 hy).le)

end Links5
