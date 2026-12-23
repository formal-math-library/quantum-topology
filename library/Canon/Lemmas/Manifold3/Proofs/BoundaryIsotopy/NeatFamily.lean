/-
Diffeomorphisms that carry a moving submanifold of a manifold with boundary along.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceIsotopy.Isotopy
import Canon.Lemmas.Links5.Proofs.SurfaceIsotopy.LocalMotion
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.ChartPath
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moving submanifolds are carried along

A compact manifold with boundary moves smoothly in another one and stays embedded, with exactly its
boundary on the boundary and transverse there.  Then a diffeomorphism carries it along.

## Main definitions

* `Manifold.IsNeatFamily`: the moving submanifold.

## Main results

* `Manifold.IsNeatFamily.exists_diffeomorph`: the diffeomorphism.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold

/-- A function that vanishes where the linear functional `ℓ` does and grows across this hyperplane
has the sign of `ℓ`. -/
theorem eventually_nonneg_iff_of_fderiv_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (ℓ : E →L[ℝ] ℝ) {e x₀ : E} (he : ℓ e = 1) (hx₀ : ℓ x₀ = 0)
    (hf : ContDiffAt ℝ 1 f x₀) (hpos : 0 < fderiv ℝ f x₀ e)
    (h0 : ∀ᶠ x in 𝓝 x₀, ℓ x = 0 → f x = 0) : ∀ᶠ x in 𝓝 x₀, 0 ≤ f x ↔ 0 ≤ ℓ x := by
  have h1 : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have h2 : ∀ᶠ x in 𝓝 x₀, 0 < fderiv ℝ f x e :=
    ((hf.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h0.and (h1.and h2))
  -- the projection to the hyperplane
  have hP : Tendsto (fun x => x - ℓ x • e) (𝓝 x₀) (𝓝 x₀) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp [hx₀])
  filter_upwards [Metric.ball_mem_nhds x₀ hr, hP.eventually (Metric.ball_mem_nhds x₀ hr)]
    with x hx hPx
  obtain ⟨z, hz, h⟩ := domain_mvt (f := f) (f' := fderiv ℝ f)
    (fun y hy => (hball y hy).2.1.hasFDerivAt.hasFDerivWithinAt) (convex_ball x₀ r) hPx hx
  have hz' := (hball z ((convex_ball x₀ r).segment_subset hPx hx hz)).2.2
  rw [(hball _ hPx).1 (by simp [he]), sub_zero, sub_sub_cancel, map_smul, smul_eq_mul] at h
  rw [h]
  exact ⟨fun h => nonneg_of_mul_nonneg_left h hz', fun h => mul_nonneg h hz'.le⟩

variable {k n : ℕ} [NeZero k] [NeZero n]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace k) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

variable (k n) in
/-- The manifold with boundary `S` moves smoothly in `M`; the first argument of `F` is the time.  At
all times it is embedded, has exactly its boundary points on the boundary of `M`, and is transverse
to the boundary there. -/
structure IsNeatFamily (F : ℝ → S → M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡∂ k)) (𝓡∂ n) ∞ fun p : ℝ × S => F p.1 p.2
  injective t : Injective (F t)
  injective_mfderiv t x : Injective (mfderiv (𝓡∂ k) (𝓡∂ n) (F t) x)
  isBoundaryPoint_iff t x : (𝓡∂ n).IsBoundaryPoint (F t x) ↔ (𝓡∂ k).IsBoundaryPoint x
  transverse t x : (𝓡∂ k).IsBoundaryPoint x →
    ∃ v, @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡∂ k) (𝓡∂ n) (F t) x v) 0 ≠ 0

namespace IsNeatFamily

variable [IsManifold (𝓡∂ k) ∞ S] [IsManifold (𝓡∂ n) ∞ M] {F : ℝ → S → M}

/-- The moving submanifold in charts, extended across the boundary. -/
theorem exists_patch (h : IsNeatFamily k n F) (s₀ : ℝ) (z₀ : S) :
    ∃ (C : ℝ × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
      (O : Set (ℝ × EuclideanSpace ℝ (Fin k))), IsOpen O ∧ (s₀, extChartAt (𝓡∂ k) z₀ z₀) ∈ O ∧
      ContDiffOn ℝ ∞ C O ∧ (∀ q ∈ O, 0 ≤ q.2 0 → q.2 ∈ (extChartAt (𝓡∂ k) z₀).target ∧
        F q.1 ((extChartAt (𝓡∂ k) z₀).symm q.2) ∈ (extChartAt (𝓡∂ n) (F s₀ z₀)).source ∧
        C q = extChartAt (𝓡∂ n) (F s₀ z₀) (F q.1 ((extChartAt (𝓡∂ k) z₀).symm q.2))) ∧
      ∀ v : EuclideanSpace ℝ (Fin k), fderiv ℝ C (s₀, extChartAt (𝓡∂ k) z₀ z₀) (0, v) =
        mfderiv (𝓡∂ k) (𝓡∂ n) (F s₀) z₀ v := by
  set φ := extChartAt (𝓡∂ n) (F s₀ z₀) with hφ
  set ψ := extChartAt (𝓡∂ k) z₀ with hψ
  have hrange : range (𝓡∂ k) = {y : EuclideanSpace ℝ (Fin k) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace k
  let ℓ : ℝ × EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have hψs : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k)) (𝓡∂ n) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin k) => F q.1 (ψ.symm q.2)) (univ ×ˢ ψ.target) :=
    h.contMDiff.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm z₀).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  -- the part of the half-space on which the charts can be used
  have hU : {q : ℝ × EuclideanSpace ℝ (Fin k) | 0 ≤ q.2 0 → q.2 ∈ ψ.target ∧
      F q.1 (ψ.symm q.2) ∈ φ.source} ∈ 𝓝 (s₀, ψ z₀) := by
    have h1 := (continuous_snd.tendsto (s₀, ψ z₀)).eventually
      (mem_nhdsWithin_iff_eventually.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ k) z₀))
    have h2 := mem_nhdsWithin_iff_eventually.1
      ((hψs (s₀, ψ z₀) ⟨mem_univ _, mem_extChartAt_target z₀⟩).continuousWithinAt
        |>.preimage_mem_nhdsWithin (t := φ.source) (by
          rw [extChartAt_to_inv]
          exact extChartAt_source_mem_nhds (I := 𝓡∂ n) (F s₀ z₀)))
    filter_upwards [h1, h2] with q h1 h2 hq
    have h3 := h1 (hrange.superset hq)
    exact ⟨h3, h2 ⟨mem_univ _, h3⟩⟩
  obtain ⟨U, hUs, hUo, hqU⟩ := mem_nhds_iff.1 hU
  have hC₀ : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin k) => φ (F q.1 (ψ.symm q.2)))
      (U ∩ {q | 0 ≤ ℓ q}) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp
      (hψs.mono fun q hq => ⟨mem_univ _, (hUs hq.1 hq.2).1⟩) fun q hq => by
        simpa [hφ] using (hUs hq.1 hq.2).2)
  obtain ⟨C, O, hO, hqO, hC, hCF⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ
    (e := (0, EuclideanSpace.single 0 1)) (by simp [ℓ]) hC₀ (hUo.mem_nhds hqU)
  refine ⟨C, O ∩ U, hO.inter hUo, ⟨hqO, hqU⟩, hC.mono inter_subset_left, fun q hq h0 =>
    ⟨(hUs hq.2 h0).1, (hUs hq.2 h0).2, hCF q hq.1 h0⟩, fun v => ?_⟩
  have h1 : HasFDerivAt (fun y => C (s₀, y)) ((fderiv ℝ C (s₀, ψ z₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ _)) (ψ z₀) :=
    HasFDerivAt.comp (g := C) (ψ z₀) ((hC.contDiffAt (hO.mem_nhds hqO)).differentiableAt
      (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right s₀ (ψ z₀))
  have h2 : MDifferentiableAt (𝓡∂ k) (𝓡∂ n) (F s₀) z₀ :=
    (h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  refine DFunLike.congr_fun (((𝓡∂ k).uniqueDiffOn _ (mem_range_self _)).eq h1.hasFDerivWithinAt
    (h2.hasMFDerivAt.2.congr_of_eventuallyEq ?_ ?_)) v
  · have h3 : Tendsto (fun y => (s₀, y)) (𝓝 (ψ z₀)) (𝓝 (s₀, ψ z₀)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h3.eventually (hO.mem_nhds hqO)),
      self_mem_nhdsWithin] with y hy hy0
    exact hCF (s₀, y) hy (hrange.subset hy0)
  · exact hCF (s₀, ψ z₀) hqO (hrange.subset (mem_range_self _))

/-- On the boundary a linear map tells the tangent vectors of the submanifold apart and gives the
distance from the boundary; and near a boundary point the submanifold in charts, extended across the
boundary, stays on its side of the boundary. -/
theorem exists_coordinates (h : IsNeatFamily k n F) {s₀ : ℝ} {z₀ : S}
    (hz₀ : (𝓡∂ k).IsBoundaryPoint z₀)
    {C : ℝ × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {O : Set (ℝ × EuclideanSpace ℝ (Fin k))} (hO : IsOpen O)
    (hqO : (s₀, extChartAt (𝓡∂ k) z₀ z₀) ∈ O) (hC : ContDiffOn ℝ ∞ C O)
    (hCF : ∀ q ∈ O, 0 ≤ q.2 0 → q.2 ∈ (extChartAt (𝓡∂ k) z₀).target ∧
      F q.1 ((extChartAt (𝓡∂ k) z₀).symm q.2) ∈ (extChartAt (𝓡∂ n) (F s₀ z₀)).source ∧
      C q = extChartAt (𝓡∂ n) (F s₀ z₀) (F q.1 ((extChartAt (𝓡∂ k) z₀).symm q.2)))
    {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ v, fderiv ℝ C (s₀, extChartAt (𝓡∂ k) z₀ z₀) (0, v) = A v) (hAi : Injective A)
    (hAt : ∃ v, A v 0 ≠ 0) :
    (∃ ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k),
      (∀ v, ℓ (A v) = 0 → v = 0) ∧ ∀ y, ℓ y = 0 → y 0 = 0) ∧
      ∀ᶠ q in 𝓝 (s₀, extChartAt (𝓡∂ k) z₀ z₀), 0 ≤ C q 0 ↔ 0 ≤ q.2 0 := by
  set φ := extChartAt (𝓡∂ n) (F s₀ z₀) with hφ
  set ψ := extChartAt (𝓡∂ k) z₀ with hψ
  have hψ0 : ψ z₀ 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source z₀)).1 hz₀
  set e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single 0 1 with he₀
  have he₀0 : e₀ 0 = 1 := by simp [he₀]
  -- the distance from the boundary is zero on the boundary and not negative
  have hC0 : ∀ q ∈ O, q.2 0 = 0 → C q 0 = 0 := fun q hq h0 => by
    obtain ⟨h1, h2, h3⟩ := hCF q hq h0.ge
    rw [h3]
    refine (isBoundaryPoint_iff_extChartAt_apply_zero h2).1 ((h.isBoundaryPoint_iff _ _).2 ?_)
    refine (isBoundaryPoint_iff_extChartAt_apply_zero (x₀ := z₀) (ψ.map_target h1)).2 ?_
    rwa [← hψ, ψ.right_inv h1]
  have hCn : ∀ q ∈ O, 0 ≤ q.2 0 → 0 ≤ C q 0 := fun q hq h0 => by
    rw [(hCF q hq h0).2.2]
    exact zero_le_extChartAt_apply_zero _ _
  -- so it grows in the inward directions
  have hCd : HasFDerivAt C (fderiv ℝ C (s₀, ψ z₀)) (s₀, ψ z₀) :=
    ((hC.contDiffAt (hO.mem_nhds hqO)).differentiableAt (by simp)).hasFDerivAt
  have hAn : ∀ v : EuclideanSpace ℝ (Fin k), 0 ≤ v 0 → 0 ≤ A v 0 := fun v hv => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.comp (ψ z₀)
      (HasFDerivAt.comp (g := C) (ψ z₀) hCd (hasFDerivAt_prodMk_right s₀ (ψ z₀)))
    have h2 : IsLocalMinOn (fun y => C (s₀, y) 0) {y : EuclideanSpace ℝ (Fin k) | 0 ≤ y 0}
        (ψ z₀) := by
      have h3 : Tendsto (fun y => (s₀, y)) (𝓝 (ψ z₀)) (𝓝 (s₀, ψ z₀)) :=
        Continuous.tendsto (by fun_prop) _
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h3.eventually (hO.mem_nhds hqO)),
        self_mem_nhdsWithin] with y hy hy0
      exact (hC0 _ hqO hψ0).trans_le (hCn _ hy hy0)
    refine (h2.hasFDerivWithinAt_nonneg h1.hasFDerivWithinAt (y := v)
      (mem_posTangentConeAt_of_segment_subset ?_)).trans_eq
        (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w 0) (hA v))
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have : 0 ≤ t * v 0 := mul_nonneg ht.1 hv
    simpa [hψ0] using this
  have hA0 : ∀ v : EuclideanSpace ℝ (Fin k), v 0 = 0 → A v 0 = 0 := fun v hv => by
    refine le_antisymm ?_ (hAn v hv.ge)
    have h1 := hAn (-v) (by simp [hv])
    rwa [map_neg, PiLp.neg_apply, neg_nonneg] at h1
  have hAe : ∀ v : EuclideanSpace ℝ (Fin k), A v 0 = v 0 * A e₀ 0 := fun v => by
    have h1 := hA0 (v - v 0 • e₀) (by simp [he₀0])
    rwa [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_zero] at h1
  have hpos : 0 < A e₀ 0 := by
    refine (hAn e₀ (by simp [he₀0])).lt_of_ne' fun h0 => ?_
    obtain ⟨v, hv⟩ := hAt
    exact hv (by rw [hAe, h0, mul_zero])
  refine ⟨?_, eventually_nonneg_iff_of_fderiv_pos (f := fun q => C q 0)
    ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ _)) (e := (0, e₀)) (by simp [he₀0])
    hψ0 ?_ ?_ ?_⟩
  · obtain ⟨B, hB⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hAi)
    let B' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) := B.toContinuousLinearMap
    have hBA : ∀ v, B' (A v) = v := fun v => LinearMap.congr_fun hB v
    let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      B' + (EuclideanSpace.proj 0 - (EuclideanSpace.proj 0).comp B').smulRight e₀
    have hℓ : ∀ y, ℓ y = B' y + (y 0 - B' y 0) • e₀ := fun y => rfl
    have hℓ0 : ∀ y, ℓ y = 0 → y 0 = 0 := fun y hy => by
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin k) => w 0) ((hℓ y).symm.trans hy)
      simpa [he₀0] using h1
    refine ⟨ℓ, fun v hv => ?_, hℓ0⟩
    have h1 := hℓ0 _ hv
    have h2 : v 0 = 0 := by
      rw [hAe] at h1
      exact (mul_eq_zero.1 h1).resolve_right hpos.ne'
    rw [hℓ, hBA, h1, h2, sub_zero, zero_smul, add_zero] at hv
    exact hv
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.contDiffAt.comp _
      ((hC.contDiffAt (hO.mem_nhds hqO)).of_le (by simp))
  · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.comp (s₀, ψ z₀) hCd
    refine hpos.trans_eq (Eq.symm ?_)
    exact (DFunLike.congr_fun h1.fderiv (0, e₀)).trans
      (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w 0) (hA e₀))
  · filter_upwards [hO.mem_nhds hqO] with q hq h0
    exact hC0 q hq h0

/-- Near a point of the moving submanifold a smooth family of maps moves its points as they go. -/
theorem exists_motion_of_mem (h : IsNeatFamily k n F) (s₀ : ℝ) (z₀ : S) :
    ∃ g : ℝ → ℝ → M → M, ∃ V ∈ 𝓝 (s₀, z₀), ∀ᶠ q : ℝ × M in 𝓝 (s₀, F s₀ z₀),
      (ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) (𝓡∂ n) ∞
        (fun p : (ℝ × ℝ) × M => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧ g q.1 0 q.2 = q.2) ∧
      ∀ z, (q.1, z) ∈ V → F q.1 z = q.2 → ∀ᶠ v in 𝓝 0, F (q.1 + v) z = g q.1 v q.2 := by
  obtain ⟨C, O, hO, hqO, hC, hCF, hCd⟩ := h.exists_patch s₀ z₀
  set φ := extChartAt (𝓡∂ n) (F s₀ z₀) with hφ
  set ψ := extChartAt (𝓡∂ k) z₀ with hψ
  have hψn : ∀ z, 0 ≤ ψ z 0 := fun z => zero_le_extChartAt_apply_zero z₀ z
  have hx : C (s₀, ψ z₀) = φ (F s₀ z₀) := by
    rw [(hCF _ hqO (hψn z₀)).2.2, extChartAt_to_inv]
  obtain ⟨ℓ, O', hO', hqO', hO'O, hℓ, hR⟩ :
      ∃ (ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (O' : Set (ℝ × EuclideanSpace ℝ (Fin k))), IsOpen O' ∧ (s₀, ψ z₀) ∈ O' ∧ O' ⊆ O ∧
        (∀ v, ℓ (fderiv ℝ C (s₀, ψ z₀) (0, v)) = 0 → v = 0) ∧
        (range (𝓡∂ n) ∈ 𝓝 (C (s₀, ψ z₀)) ∨ (∀ y, ℓ y = 0 → y 0 = 0) ∧
          ∀ q ∈ O', ∀ q' ∈ O', q.2 = q'.2 → 0 ≤ C q 0 → 0 ≤ C q' 0) := by
    let A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡∂ k) (𝓡∂ n) (F s₀) z₀
    have hAi : Injective A := h.injective_mfderiv s₀ z₀
    by_cases hz : (𝓡∂ k).IsBoundaryPoint z₀
    · obtain ⟨⟨ℓ, hℓ, hℓ0⟩, hs⟩ := h.exists_coordinates hz hO hqO hC hCF (A := A) hCd hAi
        (h.transverse s₀ z₀ hz)
      obtain ⟨O', hO's, hO', hqO'⟩ := mem_nhds_iff.1 (inter_mem (hO.mem_nhds hqO) hs)
      refine ⟨ℓ, O', hO', hqO', fun q hq => (hO's hq).1, fun v hv => hℓ v ?_, Or.inr ⟨hℓ0,
        fun q hq q' hq' e h0 => (hO's hq').2.2 (e ▸ (hO's hq).2.1 h0)⟩⟩
      rwa [hCd] at hv
    · obtain ⟨B, hB⟩ := A.toLinearMap.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 hAi)
      refine ⟨B.toContinuousLinearMap, O, hO, hqO, subset_rfl, fun v hv => ?_, Or.inl ?_⟩
      · rw [hCd] at hv
        exact (LinearMap.congr_fun hB v).symm.trans hv
      · rw [hx]
        refine range_mem_nhds_isInteriorPoint
          (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).2 ?_)
        rwa [h.isBoundaryPoint_iff]
  obtain ⟨g, τ, V, hV, hg⟩ :=
    Links5.exists_localMotion_patch hO' (hC.mono hO'O) hqO' hx ℓ hℓ hR
  refine ⟨g, {p | p.2 ∈ ψ.source ∧ (p.1, ψ p.2) ∈ V ∩ O}, ?_, ?_⟩
  · have h1 : ContinuousAt (fun p : ℝ × S => (p.1, ψ p.2)) (s₀, z₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := ψ) (continuousAt_extChartAt z₀)
        continuousAt_snd)
    exact ((continuous_snd.tendsto (s₀, z₀)).eventually_mem
      (extChartAt_source_mem_nhds (I := 𝓡∂ k) z₀)).and
        (h1.eventually_mem (inter_mem hV (hO.mem_nhds hqO)))
  · filter_upwards [hg] with q hq
    refine ⟨⟨hq.1, hq.2.1⟩, fun z hz hFz => ?_⟩
    have h1 : ∀ t, (t, ψ z) ∈ O → F t z ∈ φ.source ∧ C (t, ψ z) = φ (F t z) := fun t ht => by
      have h2 := (hCF _ ht (hψn z)).2
      rwa [ψ.left_inv hz.1] at h2
    have h3 : Tendsto (fun v => (q.1 + v, ψ z)) (𝓝 0) (𝓝 (q.1, ψ z)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [(hq.2.2.2 (ψ z) hz.2.1 ((h1 _ hz.2.2).2.trans (congrArg φ hFz))).2,
      h3.eventually (hO.mem_nhds hz.2.2)] with v hv hvO
    rw [← hv, (h1 _ hvO).2, φ.left_inv (h1 _ hvO).1]

/-- Near each time and each point a smooth family of maps moves the points of the submanifold. -/
theorem exists_motion [CompactSpace S] [T2Space M] (h : IsNeatFamily k n F) (s₀ : ℝ) (x₀ : M) :
    ∃ g : ℝ → ℝ → M → M, ∀ᶠ q : ℝ × M in 𝓝 (s₀, x₀),
      (ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ n)) (𝓡∂ n) ∞
        (fun p : (ℝ × ℝ) × M => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧ g q.1 0 q.2 = q.2) ∧
      ∀ z, F q.1 z = q.2 → ∀ᶠ v in 𝓝 0, F (q.1 + v) z = g q.1 v q.2 := by
  -- near the time and the point the submanifold passes only near its parameter there
  have key : ∀ V : Set (ℝ × S), (∀ z, F s₀ z = x₀ → V ∈ 𝓝 (s₀, z)) →
      ∀ᶠ q : ℝ × M in 𝓝 (s₀, x₀), ∀ z, F q.1 z = q.2 → (q.1, z) ∈ V := fun V hV => by
    refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun (q : ℝ × M) z =>
      F q.1 z = q.2 → (q.1, z) ∈ V) fun z _ => ?_).mono fun q hq z => hq z (mem_univ z)
    by_cases hz : F s₀ z = x₀
    · have h1 : Tendsto (fun w : (ℝ × M) × S => (w.1.1, w.2)) (𝓝 ((s₀, x₀), z)) (𝓝 (s₀, z)) :=
        Continuous.tendsto (f := fun w : (ℝ × M) × S => (w.1.1, w.2)) (by fun_prop) _
      exact (h1.eventually_mem (hV z hz)).mono fun w hw _ => hw
    · have h1 : Continuous fun w : (ℝ × M) × S => F w.1.1 w.2 :=
        h.contMDiff.continuous.comp (f := fun w : (ℝ × M) × S => (w.1.1, w.2)) (by fun_prop)
      have h2 : IsOpen {w : (ℝ × M) × S | F w.1.1 w.2 ≠ w.1.2} := isOpen_ne_fun h1 (by fun_prop)
      filter_upwards [h2.mem_nhds (x := ((s₀, x₀), z)) hz] with w hw h0
      exact (hw h0).elim
  by_cases hx : ∃ z, F s₀ z = x₀
  · obtain ⟨z₀, rfl⟩ := hx
    obtain ⟨g, V, hV, hg⟩ := h.exists_motion_of_mem s₀ z₀
    refine ⟨g, ?_⟩
    filter_upwards [hg, key V fun z hz => h.injective s₀ hz ▸ hV] with q hq hqV
    exact ⟨hq.1, fun z hz => hq.2 z (hqV z hz) hz⟩
  · refine ⟨fun _ _ x => x, ?_⟩
    filter_upwards [key ∅ fun z hz => (hx ⟨z, hz⟩).elim] with q hq
    exact ⟨⟨contMDiffAt_snd, rfl⟩, fun z hz => (hq z hz).elim⟩

/-- **A moving submanifold is carried along** by a diffeomorphism of the manifold, from its position
at time `0` to that at time `1`. -/
theorem exists_diffeomorph [CompactSpace S] [T2Space M] [CompactSpace M] (h : IsNeatFamily k n F) :
    ∃ Φ : M ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ M, ∀ z, Φ (F 0 z) = F 1 z := by
  -- the submanifold goes to and fro, periodically
  set β : ℝ → ℝ := fun s => (1 - Real.cos s) / (1 - Real.cos 1) with hβ
  have hβs : ContDiff ℝ ∞ β := (contDiff_const.sub Real.contDiff_cos).div_const _
  have hβ0 : β 0 = 0 := by simp [hβ]
  have hβ1 : β 1 = 1 := div_self (by linarith [Real.cos_one_le])
  have hβt : ∀ s, Tendsto (fun v => β (s + v) - β s) (𝓝 0) (𝓝 0) := fun s =>
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨Φ, h1, -, hΦ⟩ := Links5.exists_isotopy_of_moving (c := fun z s => F (β s) z)
    (fun z s => by simp [hβ]) fun s₀ x₀ => by
      obtain ⟨g, hg⟩ := h.exists_motion (β s₀) x₀
      have hβx : Tendsto (fun q : ℝ × M => (β q.1, q.2)) (𝓝 (s₀, x₀)) (𝓝 (β s₀, x₀)) :=
        Continuous.tendsto (f := fun q : ℝ × M => (β q.1, q.2)) (by fun_prop) _
      refine ⟨fun s v x => g (β s) (β (s + v) - β s) x, ?_⟩
      filter_upwards [hβx.eventually hg] with q hq
      refine ⟨?_, by simpa using hq.1.2, fun z hz => ?_⟩
      · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => β (p.1 + p.2) - β p.1 := by fun_prop
        have hp : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => p :=
          contMDiff_fst.prodMk_space contMDiff_snd
        exact ContMDiffAt.comp_of_eq (g := fun p : (ℝ × ℝ) × M => g p.1.1 p.1.2 p.2) hq.1.1
          ((((hβs.contMDiff.comp contMDiff_fst).prodMk (h2.contMDiff.comp hp)).comp
            contMDiff_fst).prodMk contMDiff_snd).contMDiffAt (by simp)
      · simpa using (hβt q.1).eventually (hq.2 z hz)
  have h1' : ∀ x, (Φ.symm x).1 = x.1 := fun x => by rw [← h1, Φ.apply_symm_apply]
  have hpair : ContMDiff (𝓡∂ n) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞ fun x : M => ((1 : ℝ), x) :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨{ toFun := fun x => (Φ (1, x)).2
            invFun := fun x => (Φ.symm (1, x)).2
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp hpair)
            contMDiff_invFun := contMDiff_snd.comp (Φ.symm.contMDiff.comp hpair) }, fun z => ?_⟩
  · change (Φ.symm (1, (Φ (1, x)).2)).2 = x
    rw [show ((1 : ℝ), (Φ (1, x)).2) = Φ (1, x) from Prod.ext (h1 (1, x)).symm rfl,
      Φ.symm_apply_apply]
  · change (Φ (1, (Φ.symm (1, x)).2)).2 = x
    rw [show ((1 : ℝ), (Φ.symm (1, x)).2) = Φ.symm (1, x) from Prod.ext (h1' (1, x)).symm rfl,
      Φ.apply_symm_apply]
  · have h2 := hΦ z 1
    simp only [hβ0, hβ1] at h2
    exact congrArg Prod.snd h2

end IsNeatFamily

end Manifold
