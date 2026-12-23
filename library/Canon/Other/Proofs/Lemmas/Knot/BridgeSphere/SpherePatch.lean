import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafShape
import Canon.Other.Proofs.Lemmas.Manifold.Morse

/-!
# Patches and parts above a level on the unit sphere

In an immersed patch of the unit sphere the critical points of a function on space are those of
the function on the parameters, and where one is non-degenerate so is the other. A part of the
sphere above a level is open in the sphere, and if its closure avoids the level it holds a
critical point, the greatest one.

## Main statements

* `Canon.BridgeSphere.patch_critical`;
* `Canon.BridgeSphere.exists_sphereCritical_connectedComponentIn`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- In an immersed patch of the unit sphere a function is critical where it is critical in the
parameters; non-degenerate critical points of the parameters give non-degenerate ones in each
chart. -/
theorem patch_critical {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {j : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hj : ContDiffAt ℝ 2 j x) (hn : ∀ᶠ y in 𝓝 x, ‖j y‖ = 1) (hinj : Injective (fderiv ℝ j x))
    {F : ℝ × ℝ → ℝ} (hF : g ∘ j =ᶠ[𝓝 x] F) :
    (fderiv ℝ F x = 0 ↔ j x ∈ sphereCritical g) ∧
      ((∀ u, (∀ w, fderiv ℝ (fderiv ℝ F) x u w = 0) → u = 0) → fderiv ℝ F x = 0 →
        ∀ s y, sphereChart s y = j x →
          ∀ u, (∀ w, fderiv ℝ (fderiv ℝ (g ∘ sphereChart s)) y u w = 0) → u = 0) := by
  have key : ∀ s, 1 + (if s then -1 else 1) * j x 2 ≠ 0 →
      ContDiffAt ℝ 2 (fun y => sphereChartInv s (j y)) x ∧
      Bijective (fderiv ℝ (fun y => sphereChartInv s (j y)) x) ∧
      F =ᶠ[𝓝 x] (g ∘ sphereChart s) ∘ fun y => sphereChartInv s (j y) := by
    intro s hs
    set T : ℝ × ℝ → ℝ × ℝ := fun y => sphereChartInv s (j y)
    have hp : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y => j y i) x := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hj
    have hd : ContDiffAt ℝ 2 (fun y => (1 + (if s then -1 else 1) * j y 2)⁻¹) x :=
      (contDiffAt_const.add (contDiffAt_const.mul (hp 2))).inv hs
    have hT : ContDiffAt ℝ 2 T x := (hd.mul (hp 0)).prodMk (hd.mul (hp 1))
    have hev : sphereChart s ∘ T =ᶠ[𝓝 x] j := by
      have hc : ContinuousAt (fun y => 1 + (if s then -1 else 1) * j y 2) x :=
        continuousAt_const.add (continuousAt_const.mul (hp 2).continuousAt)
      filter_upwards [hn, hc.eventually_ne hs] with y h1 h2
      exact sphereChart_sphereChartInv s h1 h2
    refine ⟨hT, ?_, ?_⟩
    · have hd' := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp x ((contDiff_sphereChart s).differentiable (by simp) _)
        (hT.differentiableAt (by simp))] at hd'
      have hi : Injective (fderiv ℝ T x) := fun u v e => hinj (by
        rw [← hd', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e])
      exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ T x).toLinearMap)).1 hi⟩
    · filter_upwards [hF, hev] with y h1 h2
      rw [← h1, comp_apply, comp_apply, comp_apply]
      exact congrArg g h2.symm
  have hG : ∀ s, ContDiff ℝ ∞ (g ∘ sphereChart s) := fun s => hg.comp (contDiff_sphereChart s)
  have hfd : ∀ s, 1 + (if s then -1 else 1) * j x 2 ≠ 0 →
      (fderiv ℝ F x = 0 ↔ fderiv ℝ (g ∘ sphereChart s) (sphereChartInv s (j x)) = 0) := by
    intro s hs
    obtain ⟨hT, hbij, hFT⟩ := key s hs
    rw [hFT.fderiv_eq, fderiv_comp x ((hG s).differentiable (by simp) _)
      (hT.differentiableAt (by simp))]
    refine ⟨fun h => ContinuousLinearMap.ext fun w => ?_, fun h => by simp [h]⟩
    obtain ⟨u, rfl⟩ := hbij.surjective w
    simpa using DFunLike.congr_fun h u
  refine ⟨?_, fun hnd h0 s y hy u hu => ?_⟩
  · obtain ⟨s, hs⟩ := exists_sphereChart_den_pos (j x)
    rw [hfd s hs.ne', fderiv_comp_sphereChart_eq_zero_iff_mem (hg.differentiable (by simp)),
      sphereChart_sphereChartInv s hn.self_of_nhds hs.ne']
  · have hs : 1 + (if s then -1 else 1) * j x 2 ≠ 0 := by
      rw [← hy, sphereChart_den]; positivity
    have hy' : sphereChartInv s (j x) = y := by rw [← hy, sphereChartInv_sphereChart]
    obtain ⟨hT, hbij, hFT⟩ := key s hs
    have h0' := (hfd s hs).1 h0
    obtain ⟨u', rfl⟩ := hbij.surjective u
    rw [hnd u' fun w => ?_, map_zero]
    have := fderiv_fderiv_comp_apply ((hG s).of_le (by norm_cast)).contDiffAt hT h0' u' w
    rw [← hFT.fderiv.fderiv_eq, hy', hu] at this
    exact this

/-- A component of the part of the sphere above a level is open in the sphere. -/
lemma eventually_mem_connectedComponentIn {g : E → ℝ} (hg : Continuous g) {L : ℝ} {m x : E}
    (hx : x ∈ connectedComponentIn {z | ‖z‖ = 1 ∧ L < g z} m) :
    ∀ᶠ z in 𝓝 x, ‖z‖ = 1 → z ∈ connectedComponentIn {z | ‖z‖ = 1 ∧ L < g z} m := by
  obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hx
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hg.continuousAt.eventually (lt_mem_nhds h2))
  set k : ℝ := max 0 (1 - ε ^ 2 / 2)
  have hk : k < 1 := max_lt one_pos (by nlinarith [pow_pos hε 2])
  set O : Set E := {z | ‖z‖ = 1 ∧ k < ⟪x, z⟫}
  have hO : O ⊆ {z | ‖z‖ = 1 ∧ L < g z} := fun z ⟨hz, hp⟩ => by
    refine ⟨hz, hball z ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - x‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_sq_real, hz, h1, real_inner_comm]
      linarith [le_max_right (0 : ℝ) (1 - ε ^ 2 / 2)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have hxO : x ∈ O := ⟨h1, by simp [h1, hk]⟩
  filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually
    (lt_mem_nhds (show k < ⟪x, x⟫ by simp [h1, hk]))] with z hz hn
  rw [connectedComponentIn_eq hx]
  exact (isPreconnected_sphereCap x (le_max_left _ _)).subset_connectedComponentIn hxO hO ⟨hn, hz⟩

/-- A part of the sphere above a level holds a critical point. -/
theorem exists_sphereCritical_connectedComponentIn {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {L : ℝ}
    {q : E} (hq : ‖q‖ = 1) (hqL : L < g q) :
    ∃ z ∈ sphereCritical g, z ∈ connectedComponentIn {z | ‖z‖ = 1 ∧ L < g z} q := by
  set C := connectedComponentIn {z | ‖z‖ = 1 ∧ L < g z} q
  have hqC : q ∈ C := mem_connectedComponentIn ⟨hq, hqL⟩
  have hcl : closure C ⊆ Metric.sphere 0 1 :=
    closure_minimal (fun z hz => by simpa using (connectedComponentIn_subset _ _ hz).1)
      Metric.isClosed_sphere
  obtain ⟨z, hz, hzm⟩ :=
    ((isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure hcl).exists_isMaxOn
      ⟨q, subset_closure hqC⟩ hg.continuous.continuousOn
  have hn : ‖z‖ = 1 := by simpa using hcl hz
  have hzL : L < g z := hqL.trans_le (hzm (subset_closure hqC))
  have hzC : z ∈ C :=
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hz subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _ hqC)
      (insert_subset (show z ∈ {z | ‖z‖ = 1 ∧ L < g z} from ⟨hn, hzL⟩)
        (connectedComponentIn_subset _ _)) (mem_insert _ _)
  refine ⟨z, ?_, hzC⟩
  obtain ⟨s, hs⟩ := exists_sphereChart_den_pos z
  set y := sphereChartInv s z
  have hy : sphereChart s y = z := sphereChart_sphereChartInv s hn hs.ne'
  rw [← hy]
  refine (fderiv_comp_sphereChart_eq_zero_iff_mem (hg.differentiable (by simp)) s y).1
    (IsLocalMax.fderiv_eq_zero ?_)
  filter_upwards [(contDiff_sphereChart s).continuous.continuousAt.eventually
    (hy.symm ▸ eventually_mem_connectedComponentIn hg.continuous hzC)] with w hw
  simp only [comp_apply, hy]
  exact hzm (subset_closure (hw (norm_sphereChart s w)))

end Canon.BridgeSphere

end
