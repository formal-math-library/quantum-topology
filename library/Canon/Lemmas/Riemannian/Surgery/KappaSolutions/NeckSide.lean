/-
The side of a far neck that bounds a cap.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.AsymptoticCone.Lines
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CylinderIsometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.Necks.Inversion
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Hinge
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Cap

/-!
# The side of a far neck

In an open manifold of positive sectional curvature a neck far from the point `o`, also at its own
scale, bounds a compact ball on the side of `o`.  Otherwise the segments from a point of the middle
sphere to `o` and to a point far out would leave on the same side, so their points at an equal
short distance would be near each other, whereas the hinge is nearly straight.

* `NecksCaps.IsBallWith.frontier_subset_rim`: a ball in a manifold has its frontier in its rim.
* `Riemannian.KappaSolutions.HasPositiveSectionalCurvature.sectionalCurvature_pos`: positivity in
  every chart.
* `Riemannian.KappaSolutions.exists_isBallWith_mem_interior`: the cap containing `o`.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 4

noncomputable section

/-- A connected set with a point outside a closed set that avoids its frontier lies outside it. -/
theorem IsPreconnected.disjoint_of_disjoint_frontier {X : Type*} [TopologicalSpace X] {S K : Set X}
    (hS : IsPreconnected S) (hK : IsClosed K) (hf : Disjoint S (frontier K)) {y : X} (hy : y ∈ S)
    (hyK : y ∉ K) : Disjoint S K := by
  have hsub : S ⊆ Kᶜ := by
    refine hS.subset_left_of_subset_union hK.isOpen_compl isOpen_interior
      (disjoint_compl_left.mono_right interior_subset) (fun z hz => ?_) ⟨y, hy, hyK⟩
    by_cases hzK : z ∈ K
    · exact Or.inr (by_contra fun h => disjoint_left.1 hf hz ⟨subset_closure hzK, h⟩)
    · exact Or.inl hzK
  exact disjoint_left.2 fun z hz => hsub hz

namespace NecksCaps

/-- A ball in a manifold of the same dimension has its frontier in its rim. -/
theorem IsBallWith.frontier_subset_rim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace F X]
    {K A : Set X} (h : IsBallWith F K A) : frontier K ⊆ A := by
  obtain ⟨b, hb, rfl, rfl⟩ := h
  have : ProperSpace F := FiniteDimensional.proper_real F
  intro y hy
  obtain ⟨v, rfl⟩ := (isCompact_range hb.continuous).isClosed.frontier_subset hy
  rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv | hv
  · refine absurd ?_ hy.2
    exact interior_maximal (image_subset_range _ _)
      (Brouwer.isOpen_image_ball_of_continuous_of_injective rfl continuous_id
        Function.injective_id (fun q => ⟨chartAt F q, mem_chart_source _ q⟩) hb.continuous
        hb.injective) ⟨v, hv, rfl⟩
  · exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, rfl⟩

end NecksCaps

namespace Riemannian.KappaSolutions

open Surgery (shell IsNeck)
open Coord (Space)
open _root_.LocalModels (IsSeg)

/-- The sectional curvatures of a metric of positive curvature are positive in every chart of the
atlas. -/
theorem HasPositiveSectionalCurvature.sectionalCurvature_pos {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (h : HasPositiveSectionalCurvature g) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) (u v : EuclideanSpace ℝ (Fin n)) (huv : LinearIndependent ℝ ![u, v]) :
    0 < sectionalCurvature (chartMetric g.inner e) y u v := by
  set x := e.symm y
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hl : c.symm (Global.chartPt x) ∈ e.source := by
    rw [Global.chartPt, c.left_inv (mem_chart_source _ x)]
    exact e.map_target hy
  have hp := pullsBackNear_chartMetric g hc he (Global.chartPt_mem x) hl
  have hm := Global.isMetricOn_chartG g x
  have h0 : (e ∘ c.symm) (Global.chartPt x) = y := by
    simp only [Function.comp_apply, Global.chartPt, c.left_inv (mem_chart_source _ x), x,
      e.right_inv hy, c]
  obtain ⟨u', rfl⟩ := surjective_fderiv_of_pullsBack hm (Global.chartPt_mem x) hp u
  obtain ⟨v', rfl⟩ := surjective_fderiv_of_pullsBack hm (Global.chartPt_mem x) hp v
  conv_rhs => rw [← h0]
  rw [sectionalCurvature_pullback hm (isMetricOn_chartMetric g he) (Global.chartPt_mem x)
    (h0 ▸ hy) ((contDiffAt_transition hc he (Global.chartPt_mem x) hl).of_le
      (WithTop.coe_le_coe.2 le_top)) hp]
  refine h x u' v' (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b ?_)
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

variable {M : Type*} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  [ProperSpace M] [NoncompactSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

/-- **The side of a far neck.** A good neck far from `o`, also at its own scale, in an open
manifold of positive curvature bounds, seen from one of its two ends, a compact ball that contains
the inner half of the neck and has `o` in its interior. -/
theorem exists_isBallWith_mem_interior
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    (hK : HasPositiveSectionalCurvature g) (o : M) :
    ∃ R₀, 0 < R₀ ∧ ∀ {ε Q : ℝ} {φ : Space 3 → M}, IsNeck g ε Q φ → ε ≤ 1 / 400 →
      ∀ {a : Space 3}, ‖a‖ = 1 → R₀ ≤ dist o (φ a) → ε⁻¹ ≤ √Q * dist o (φ a) →
      ∃ (K : Set M) (ψ : Space 3 → M), (ψ = φ ∨ ψ = φ ∘ Neck.unitInversion) ∧ IsCompact K ∧
        NecksCaps.IsBallWith (Space 3) K (ψ '' sphere (0 : Space 3) 1) ∧
        ψ '' (shell 3 ε⁻¹ ∩ {y | ‖y‖ ≤ 1}) ⊆ K ∧
        Disjoint (ψ '' (shell 3 ε⁻¹ ∩ {y | 1 < ‖y‖})) K ∧ o ∈ interior K := by
  have hKat : ∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, ∀ u v : Space 3,
      LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature (chartMetric g.inner e) y u v :=
    fun e he y hy u v huv => hK.sectionalCurvature_pos he hy u v huv
  have hX : LocalModels.IsNonnegCurved M := isNonnegCurved_of_sectionalCurvature_nonneg g hd
    fun e he y hy u v huv => (hKat e he y hy u v huv).le
  obtain ⟨R₀, hR₀, hfar⟩ := hX.exists_forall_straight_point o one_pos
  refine ⟨R₀, hR₀, fun {ε Q φ} h hε a ha hRa hεL => ?_⟩
  have hεi : 400 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) h.quality_pos]
    linarith
  have hε1 : ε ≤ 1 := by linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ one_pos)
  obtain ⟨K, hKc, hball, hsides⟩ := h.exists_isBallWith_middle (by linarith) g hd hKat
  set S := φ '' sphere (0 : Space 3) 1
  have hxS : φ a ∈ S := ⟨a, mem_sphere_zero_iff_norm.2 ha, rfl⟩
  have hS : ∀ w ∈ S, √Q * dist (φ a) w ≤ 8 := by
    rintro _ ⟨w, hw, rfl⟩
    have := h.dist_le_of_norm_eq hd hε1 ha0 (b := w) (by rw [mem_sphere_zero_iff_norm.1 hw, ha])
      (by rw [ha, Real.log_one, abs_zero]; linarith)
    rwa [le_div_iff₀' (Real.sqrt_pos.2 h.scale_pos)] at this
  have ho : o ∈ interior K := by
    by_contra ho
    have hsq : 0 < √Q := Real.sqrt_pos.2 h.scale_pos
    have hL : ε⁻¹ ≤ √Q * dist (φ a) o := by rwa [dist_comm]
    have hfr : frontier K ⊆ S := hball.frontier_subset_rim
    have hoK : o ∉ K := fun hoK => by
      linarith [hS o (hfr ⟨subset_closure hoK, ho⟩)]
    -- a point far out
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall o).1 hKc.isBounded
    have hL0 : 0 < dist o (φ a) := hR₀.trans_le hRa
    obtain ⟨z, hzd, hzx, hstr⟩ :=
      hfar (φ a) hRa (max 2 (R / dist o (φ a) + 1)) (le_max_left _ _)
    have hzK : z ∉ K := fun hz => by
      have h1 := mem_closedBall.1 (hR hz)
      rw [dist_comm, hzd] at h1
      have h2 := mul_le_mul_of_nonneg_right (le_max_right 2 (R / dist o (φ a) + 1)) hL0.le
      rw [add_mul, div_mul_cancel₀ _ hL0.ne'] at h2
      linarith
    have hzL : ε⁻¹ ≤ √Q * dist (φ a) z := by
      refine hεL.trans (mul_le_mul_of_nonneg_left (le_trans ?_ hzx) hsq.le)
      exact le_mul_of_one_le_left hL0.le
        (by linarith [le_max_left (2 : ℝ) (R / dist o (φ a) + 1)])
    -- a segment out of the ball is out of it at height `ε⁻¹ / 4`, on the outer side
    have hmain : ∀ (w : M) (γ : ℝ → M), IsSeg γ (φ a) w → w ∉ K → ε⁻¹ ≤ √Q * dist (φ a) w →
        ∃ t ∈ Icc (0 : ℝ) 1, t * (√Q * dist (φ a) w) = ε⁻¹ / 4 ∧ γ t ∉ K ∧
          ∃ b ∈ shell 3 ε⁻¹, φ b = γ t ∧ |Real.log ‖b‖| ≤ ε⁻¹ / 4 ∧
            ε⁻¹ / 4 ≤ 2 * |Real.log ‖b‖| + 8 := by
      intro w γ hγ hwK hw
      have hA : 0 < √Q * dist (φ a) w := by linarith
      have ht : ε⁻¹ / 4 / (√Q * dist (φ a) w) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hA).2 (by linarith)⟩
      set t := ε⁻¹ / 4 / (√Q * dist (φ a) w)
      have htA : t * (√Q * dist (φ a) w) = ε⁻¹ / 4 := div_mul_cancel₀ _ hA.ne'
      have hout : Disjoint (γ '' Icc t 1) K := by
        refine IsPreconnected.disjoint_of_disjoint_frontier (isPreconnected_Icc.image γ
          (hγ.continuousOn.mono (Icc_subset_Icc_left ht.1))) hKc.isClosed ?_
          ⟨1, right_mem_Icc.2 ht.2, hγ.2.1⟩ hwK
        refine disjoint_left.2 ?_
        rintro _ ⟨s, hs, rfl⟩ hsK
        have h1 := hS _ (hfr hsK)
        rw [hγ.dist_left ⟨ht.1.trans hs.1, hs.2⟩, mul_left_comm] at h1
        linarith [mul_le_mul_of_nonneg_right hs.1 hA.le]
      have hdt : √Q * dist (φ a) (γ t) = ε⁻¹ / 4 := by
        rw [hγ.dist_left ht, mul_left_comm, htA]
      obtain ⟨b, hb, hbe, hbl⟩ := h.exists_eq_of_dist_lt hd hε1 ha0 (z := γ t)
        (by rw [ha, Real.log_one, abs_zero, zero_add, hdt]; linarith)
      rw [ha, Real.log_one, sub_zero, hdt] at hbl
      refine ⟨t, ht, htA, disjoint_left.1 hout ⟨t, left_mem_Icc.2 ht.2, rfl⟩, b, hb, hbe, hbl, ?_⟩
      have h1 := h.dist_le_abs_log_add hd hε1 ha0 (Surgery.ne_zero_of_mem_shell hb)
        (by rw [ha, Real.log_one, abs_zero]; linarith) (by linarith)
      rwa [hbe, ha, Real.log_one, sub_zero, le_div_iff₀' hsq, hdt] at h1
    obtain ⟨γ, hγ⟩ := hX.exists_seg (φ a) o
    obtain ⟨η, hη⟩ := hX.exists_seg (φ a) z
    obtain ⟨t, ht, htA, hγK, b, hb, hbe, hbl, hbl'⟩ := hmain o γ hγ hoK hL
    obtain ⟨u, hu, huA, hηK, c, hc, hce, hcl, hcl'⟩ := hmain z η hη hzK hzL
    -- the same side, so the points are near
    have hb0 : 0 < ‖b‖ := norm_pos_iff.2 (Surgery.ne_zero_of_mem_shell hb)
    have hc0 : 0 < ‖c‖ := norm_pos_iff.2 (Surgery.ne_zero_of_mem_shell hc)
    have hnear : |Real.log ‖c‖ - Real.log ‖b‖| ≤ ε⁻¹ / 8 + 4 := by
      rcases hsides with ⟨hin, -⟩ | ⟨hin, -⟩
      · have h1 : ∀ w ∈ shell 3 ε⁻¹, φ w ∉ K → 0 < Real.log ‖w‖ := fun w hw hwK =>
          Real.log_pos (not_le.1 fun hle => hwK (hin ⟨w, ⟨hw, hle⟩, rfl⟩))
        rw [abs_of_pos (h1 b hb (hbe ▸ hγK))] at hbl hbl'
        rw [abs_of_pos (h1 c hc (hce ▸ hηK))] at hcl hcl'
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h1 : ∀ w ∈ shell 3 ε⁻¹, φ w ∉ K → Real.log ‖w‖ < 0 := fun w hw hwK =>
          Real.log_neg (norm_pos_iff.2 (Surgery.ne_zero_of_mem_shell hw))
            (not_le.1 fun hle => hwK (hin ⟨w, ⟨hw, hle⟩, rfl⟩))
        rw [abs_of_neg (h1 b hb (hbe ▸ hγK))] at hbl hbl'
        rw [abs_of_neg (h1 c hc (hce ▸ hηK))] at hcl hcl'
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hup : √Q * dist (γ t) (η u) ≤ ε⁻¹ / 4 + 16 := by
      have h1 := h.dist_le_abs_log_add hd hε1 (norm_pos_iff.1 hb0) (norm_pos_iff.1 hc0)
        (by linarith) (by linarith)
      rw [hbe, hce, le_div_iff₀' hsq] at h1
      linarith
    -- the hinge is nearly straight
    have hlow := hX.le_sq_dist_of_straight hγ hη ht hu zero_le_one hstr
    have h2 : (1 - 1 / 4) * (ε⁻¹ / 2) ^ 2 ≤ (√Q * dist (γ t) (η u)) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hlow (sq_nonneg √Q)
      rw [show ε⁻¹ / 2 = √Q * (t * dist (φ a) o + u * dist (φ a) z) by
        rw [mul_add, mul_left_comm, htA, mul_left_comm, huA]; ring, mul_pow, mul_pow]
      linarith
    nlinarith [pow_le_pow_left₀ (mul_nonneg hsq.le dist_nonneg) hup 2,
      mul_le_mul_of_nonneg_left hεi (show (0 : ℝ) ≤ ε⁻¹ by linarith)]
  rcases hsides with ⟨hin, hout⟩ | ⟨hin, hout⟩
  · exact ⟨K, φ, Or.inl rfl, hKc, hball, hin, hout, ho⟩
  · have hmaps : ∀ {y : Space 3}, y ∈ shell 3 ε⁻¹ → Neck.unitInversion y ∈ shell 3 ε⁻¹ :=
      fun {y} hy => by rw [Neck.unitInversion_eq]; exact Surgery.inversion_mem_shell hy
    refine ⟨K, φ ∘ Neck.unitInversion, Or.inr rfl, hKc, ?_, ?_, hout.mono_left ?_, ho⟩
    · rwa [image_comp, show Neck.unitInversion '' sphere (0 : Space 3) 1 = sphere 0 1 from ?_]
      have hmem : MapsTo Neck.unitInversion (sphere (0 : Space 3) 1) (sphere 0 1) := fun y hy => by
        rw [mem_sphere_zero_iff_norm, Neck.norm_unitInversion, mem_sphere_zero_iff_norm.1 hy,
          inv_one]
      exact subset_antisymm hmem.image_subset fun y hy =>
        ⟨_, hmem hy, Neck.unitInversion_unitInversion y⟩
    · rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
      refine hin ⟨_, ⟨hmaps hy, ?_⟩, rfl⟩
      show 1 ≤ ‖Neck.unitInversion y‖
      rw [Neck.norm_unitInversion]
      exact (one_le_inv₀ (norm_pos_iff.2 (Surgery.ne_zero_of_mem_shell hy))).2 hy1
    · rintro _ ⟨y, ⟨hy, hy1⟩, rfl⟩
      refine ⟨_, ⟨hmaps hy, ?_⟩, rfl⟩
      show ‖Neck.unitInversion y‖ < 1
      rw [Neck.norm_unitInversion]
      exact inv_lt_one_of_one_lt₀ hy1

end Riemannian.KappaSolutions
