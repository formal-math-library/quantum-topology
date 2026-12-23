/-
The clocks of the planes outside a plug are free.
-/
import Canon.Lemmas.Analysis.PlaneCutoff
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.ConformalChart

/-!
# Free clocks of a plane

The linearised equation along a plane outside a plug is the equation of Cauchy and Riemann, and the
constants are in its kernel. We cut them off far away. So the products with two clocks can be
prescribed, for normal fields that are nearly in the kernel.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_freeClocks_plane`
-/

open Complex MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **Constants, cut off far away**, nearly solve the equation of Cauchy and Riemann. Their products
with two functions can be prescribed. -/
private theorem exists_plane_dual {f : Fin 2 → ℂ → ℂ} (hf : ∀ i, IsPlaneTest univ (f i))
    (hf0 : LinearIndependent ℝ fun i => ∫ z, f i z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Fin 2 → ℂ → ℂ, (∀ j, IsPlaneTest univ (g j)) ∧
      (∀ j, ∫ z, ‖planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (fun _ => 0) (g j) z‖ ^ 2
        ≤ δ ^ 2) ∧ ∀ i j, ∫ z, ⟪f i z, g j z⟫ = if i = j then 1 else 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank hf0 (by simp)
  have hb (i : Fin 2) : b i = ∫ z, f i z := by simp [b]
  let c (j : Fin 2) : ℂ := (InnerProductSpace.toDual ℝ ℂ).symm (b.coord j).toContinuousLinearMap
  have hc (i j : Fin 2) : ⟪∫ z, f i z, c j⟫ = if i = j then 1 else 0 := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, ← hb]
    simp [Finsupp.single_apply]
  obtain ⟨B, hB⟩ := (Bornology.isBounded_iUnion.2 fun i =>
    (hf i).hasCompactSupport.isBounded).exists_norm_le
  obtain ⟨χ, hχ, hχc, hχ01, hχ1, hχε⟩ := PlaneCutoff.exists_integral_le B
    (ε := δ ^ 2 / (4 * ∑ j, ‖c j‖ ^ 2 + 1)) (by positivity)
  refine ⟨fun j z => χ z • c j, fun j => ⟨hχ.smul contDiff_const, hχc.smul_right, subset_univ _⟩,
    fun j => ?_, fun i j => ?_⟩
  · have h1 (z : ℂ) : ‖planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (fun _ => 0)
        (fun z => χ z • c j) z‖ ^ 2 ≤ 4 * ‖c j‖ ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
      have h2 (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ χ z v • c j‖ ≤ ‖fderiv ℝ χ z‖ * ‖c j‖ := by
        rw [norm_smul]
        gcongr
        exact (fderiv ℝ χ z).unit_le_opNorm v hv.le
      rw [planeOperator, fderiv_smul_const (hχ.differentiable (by simp) z)]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply,
        neg_apply, zero_apply, add_zero, ← sub_eq_add_neg]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
        ((norm_smul _ _).trans_le ?_) (h2 I norm_I))) 2).trans_eq (b := (‖fderiv ℝ χ z‖ * ‖c j‖ +
          ‖fderiv ℝ χ z‖ * ‖c j‖) ^ 2) (by ring)
      rw [norm_I, one_mul]
      exact h2 1 norm_one
    have h2 : Integrable fun z => 4 * ‖c j‖ ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 :=
      (integrable_norm_sq (hχ.continuous_fderiv (by simp)) (hχc.fderiv ℝ)).const_mul _
    refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) h2 (.of_forall h1)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hχε (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr
    linarith [Finset.single_le_sum (fun j _ => sq_nonneg ‖c j‖) (Finset.mem_univ j)]
  · rw [← hc, real_inner_comm, ← integral_inner
      ((hf i).contDiff.continuous.integrable_of_hasCompactSupport (hf i).hasCompactSupport)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport (f i)
    · simp only [hχ1 z (hB z (mem_iUnion.2 ⟨i, hz⟩)), one_smul, real_inner_comm]
    · simp only [image_eq_zero_of_notMem_tsupport hz, inner_zero_left, inner_zero_right]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {σ₀ : ℂ} (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2))

include hσ₀

/-- **Two clocks of a plane** outside the plug are bounded and free: there are normal fields that
are dual to them and nearly in the kernel of the linearised equation. -/
theorem PlugField.exists_freeClocks_plane (hT : 6 < T) {f : Fin 2 → ℂ → ℂ}
    (hf : ∀ i, IsPlaneTest univ (f i)) (hf0 : LinearIndependent ℝ fun i => ∫ z, f i z) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ δ > 0, ∃ K C : ℝ, 0 ≤ K ∧ ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {Ω Z' : Set (ℝ × M)}
      {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      IsCurveSetting he u v Ω σ P B d foot R → IsClosed Z' → Z' ⊆ interior Ω →
      (∀ p ∈ F.plane σ₀, |p.1| ≤ C → p ∈ Z' ∧ σ p.1 p.2 = 0 ∧
        ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
      ∀ q : Fin 2 → ℝ → M → ℍ[ℝ], (∀ i, IsTestField univ (q i) ∧
        (∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y)) ∧
        (∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z') ∧
        ∀ (η : ℝ → M → ℍ[ℝ]) (h : ℂ → ℂ), IsTestField univ η → (∀ z ∈ tsupport (f i),
          let p := F.backMap (2 + I * σ₀, z)
          η p.1 p.2 = derivMap e σ p ((h z).re + (h z).im • imQ (F.field p.2))) →
            curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) = ∫ z, ⟪f i z, h z⟫) →
        ∃ η w : Fin 2 → ℝ → M → ℍ[ℝ], (∀ i, IsTestField univ (η i) ∧
          (∀ t y, imQ (v t y) * η i t y = η i t y * imQ (direction he u y)) ∧
          ∀ t y, σ t y = 0 → η i t y ≠ 0 → (t, y) ∈ Z') ∧
        (∀ i, IsTestField univ (w i) ∧ ∀ t y, σ t y = 0 →
          w i t y = curveOperator he u P B σ (normalField he u v σ d foot (η i)) t y) ∧
        (∀ i, curveIntegral e σ foot (fun t y => ‖q i t y‖ ^ 2) ≤ N ^ 2 ∧
          curveIntegral e σ foot (fun t y => ‖η i t y‖ ^ 2) ≤ K ^ 2 ∧
          curveIntegral e σ foot (fun t y => ‖w i t y‖ ^ 2) ≤ δ ^ 2) ∧
        ∀ i j, curveIntegral e σ foot (fun t y => ⟪q i t y, η j t y⟫) = if i = j then 1 else 0 := by
  obtain ⟨B₀, hB₀⟩ := (Bornology.isBounded_iUnion.2 fun i =>
    (hf i).hasCompactSupport.isBounded).subset_ball 0
  obtain ⟨K₀, hK₀, h₀⟩ := F.exists_isSurfaceChart_plane hσ₀ hT B₀
  have hK₀0 : 0 < K₀ := one_pos.trans_le hK₀
  refine ⟨√(K₀ ^ 6 * ∑ i, ∫ z, ‖f i z‖ ^ 2), Real.sqrt_nonneg _, fun δ hδ => ?_⟩
  obtain ⟨g, hg, hgδ, hfg⟩ := exists_plane_dual hf hf0 hδ
  obtain ⟨B₁, hB₁⟩ := (Bornology.isBounded_iUnion.2 fun i =>
    (hg i).hasCompactSupport.isBounded).subset_ball 0
  obtain ⟨K, hK, h⟩ := F.exists_isSurfaceChart_plane hσ₀ hT (max B₀ B₁)
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨K₁, -, h₁⟩ := F.exists_isSurfaceChart_plane hσ₀ hT (max B₀ B₁ + 1)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (max B₀ B₁)).exists_bound_of_continuousOn
    (continuous_fst.comp_continuousOn ((h₁ (he := F.isFrame) (v := fun _ => F.field)
      fun _ _ => .of_forall fun _ => ⟨rfl, fun _ => rfl⟩).contMDiffOn.continuousOn.mono
        (closedBall_subset_ball (lt_add_one _))))
  refine ⟨√(K ^ 6 * ∑ i, ∫ z, ‖g i z‖ ^ 2), C, Real.sqrt_nonneg _,
    fun {e he u v Ω Z' σ P B d foot R} hS hZ' hΩ hZσ q hq => ?_⟩
  have hZσ (w : ℂ) (hw : w ∈ ball 0 (max B₀ B₁)) : let p := F.backMap (2 + I * σ₀, w)
      p ∈ Z' ∧ σ p.1 p.2 = 0 ∧
        ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2 :=
    hZσ _ (F.plane_eq_range hT hσ₀ ▸ ⟨w, rfl⟩) (hC w (ball_subset_closedBall hw))
  have hf2 (i : Fin 2) : 0 ≤ ∫ z, ‖f i z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hg2 (i : Fin 2) : 0 ≤ ∫ z, ‖g i z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hback (z : ℂ) : (F.backMap (2 + I * σ₀, z)).2 = F.back (z, σ₀.im) := by
    rw [F.backMap_eq]
  obtain ⟨G, hG⟩ : ∃ G, G = fun w => F.backMap (2 + I * σ₀, w) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], E = fun w =>
    reCLM.smulRight 1 + imCLM.smulRight (imQ (F.field (F.back (w, σ₀.im)))) := ⟨_, rfl⟩
  have hEb (z b : ℂ) : E z b = b.re + b.im • imQ (F.field (G z).2) := by
    simp [hE, hG, hback, Algebra.smul_def]
  have hF := h (he := he) fun w hw => (hZσ w hw).2.2
  have hF₀ := h₀ (he := he) fun w hw => (hZσ w (ball_subset_ball (le_max_left _ _) hw)).2.2
  rw [← hG, ← hE] at hF hF₀
  have hZσ (z : ℂ) (hz : z ∈ ball 0 (max B₀ B₁)) : G z ∈ Z' ∧ σ (G z).1 (G z).2 = 0 ∧
      ∀ᶠ x in 𝓝 (G z), v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2 := by
    rw [hG]
    exact hZσ z hz
  have h0 (z : ℂ) (hz : z ∈ ball 0 (max B₀ B₁)) := And.intro (hΩ (hZσ z hz).1) (hZσ z hz).2.1
  obtain ⟨k', a, hk, ha, hac, hab⟩ := hF.exists_isCurveChart_of_conformal hS hK h0
    (fun z _ b => rfl) (τ := -1) (by simp) (fun z _ b => by simp) fun z hz b => by
      rw [(hZσ z hz).2.2.self_of_nhds.1, hEb]
  have hX : ball (0 : ℂ) B₀ ⊆ ball 0 (max B₀ B₁) := ball_subset_ball (le_max_left _ _)
  obtain ⟨k₀', a₀, -, ha₀, -⟩ := hF₀.exists_isCurveChart_of_conformal hS hK₀
    (fun z hz => h0 z (hX hz)) (fun z _ b => rfl) (τ := -1) (by simp) (fun z _ b => by simp)
    fun z hz b => by rw [(hZσ z (hX hz)).2.2.self_of_nhds.1, hEb]
  have hZΩ := hΩ.trans interior_subset
  have hfU (i : Fin 2) : IsPlaneTest (ball 0 B₀) (f i) :=
    ⟨(hf i).contDiff, (hf i).hasCompactSupport, (subset_iUnion _ i).trans hB₀⟩
  have hgU (i : Fin 2) : IsPlaneTest (ball 0 (max B₀ B₁)) (g i) :=
    ⟨(hg i).contDiff, (hg i).hasCompactSupport,
      ((subset_iUnion _ i).trans hB₁).trans (ball_subset_ball (le_max_right _ _))⟩
  have hpr (i : Fin 2) {η : ℝ → M → ℍ[ℝ]} (hη : IsTestField univ η) {h : ℂ → ℂ}
      (hηh : ∀ z ∈ tsupport (f i), η (G z).1 (G z).2 = (derivMap e σ (G z)).comp (E z) (h z)) :
      curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) = ∫ z, ⟪f i z, h z⟫ := by
    refine (hq i).2.2.2 η h hη fun z hz => ?_
    subst hG
    exact (hηh z hz).trans (by rw [ContinuousLinearMap.comp_apply, hEb])
  choose η w h1 h2 h3 h4 h5 h6 h7 using fun i => hk.exists_field (g i) (hgU i)
  refine ⟨η, w, fun i => ⟨h1 i, h3 i, fun t y h0 hy => ?_⟩, fun i => ⟨h2 i, h4 i⟩,
    fun i => ⟨?_, ?_, ?_⟩, fun i j => ?_⟩
  · obtain ⟨z, hz, hzt⟩ := not_imp_comm.1 (fun h => (h6 i t y h0 h).1) hy
    exact hzt ▸ (hZσ z ((hgU i).tsupport_subset hz)).1
  · obtain ⟨h, h8, h9⟩ := ha₀.exists_integral_inner_le (by positivity) (hq i).1 (hq i).2.1 hZ' hZΩ
      (hq i).2.2.1 (hfU i)
    rw [← hpr i (hq i).1 h8] at h9
    simp only [real_inner_self_eq_norm_sq] at h9
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf2 i))]
    have h10 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hf2 i)
      (Finset.mem_univ i)) (show 0 ≤ K₀ ^ 6 by positivity)
    linarith
  · refine (hk.curveIntegral_le (η i) (h1 i).1.continuous _ (hgU i).hasCompactSupport
      (hgU i).tsupport_subset (fun t y h0 hn => by_contra fun h => hn (h6 i t y h0 h).1) _
        (.inl fun z hz => (h5 i z hz).1)).1.trans ?_
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg2 i))]
    refine mul_le_mul_of_nonneg_left ((setIntegral_le_integral (integrable_norm_sq
      (hg i).contDiff.continuous (hg i).hasCompactSupport) (.of_forall fun z => sq_nonneg _)).trans
        (Finset.single_le_sum (fun i _ => hg2 i) (Finset.mem_univ i))) (by positivity)
  · obtain ⟨h8, h9⟩ := (hg i).continuous_planeOperator (A := fun _ => I • .id ℝ ℂ)
      (B := fun _ => -.id ℝ ℂ) (C := fun _ => 0) isOpen_univ continuousOn_const continuousOn_const
      continuousOn_const
    have h10 := integrable_norm_sq h8 h9
    rw [ha.curveIntegral_eq (fun t y => ‖w i t y‖ ^ 2) ((h2 i).1.continuous.norm.pow 2) _
      (hgU i).hasCompactSupport (hgU i).tsupport_subset fun t y h0 hn => by_contra fun h =>
        hn (by simp [h6 i t y h0 h])]
    have h11 (z : ℂ) (hz : z ∈ tsupport (g i)) : 0 ≤ a z ∧ ‖w i (G z).1 (G z).2‖ ^ 2 * a z ≤
        ‖planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) (fun _ => 0) (g i) z‖ ^ 2 := by
      have hz := (hgU i).tsupport_subset hz
      obtain ⟨h, hh⟩ : ∃ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G z (1 : ℂ) =
        tangentVector e (G z) h := ⟨_, hF.mfderiv_eq hz 1⟩
      obtain ⟨h12, h13⟩ := hab z hz h hh
      rw [(h5 i z hz).2, (h13 _).1]
      exact ⟨h12 ▸ sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (h13 _).2.1 2⟩
    exact (integral_mono_of_nonneg (ae_restrict_of_forall_mem (isClosed_tsupport _).measurableSet
      fun z hz => mul_nonneg (sq_nonneg _) (h11 z hz).1) h10.integrableOn
        (ae_restrict_of_forall_mem (isClosed_tsupport _).measurableSet fun z hz =>
          (h11 z hz).2)).trans ((setIntegral_le_integral h10 (.of_forall fun z =>
            sq_nonneg _)).trans (hgδ i))
  · rw [hpr i (h1 j) fun z hz => (h5 j z (hX ((hfU i).tsupport_subset hz))).1]
    exact hfg i j

end SeibergWitten.HeegaardPlug
