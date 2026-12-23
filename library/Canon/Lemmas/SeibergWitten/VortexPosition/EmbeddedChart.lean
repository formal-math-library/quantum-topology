/-
Coordinates along holomorphic curves in a manifold that is embedded in a Euclidean space.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartLimit

/-!
# Distances in coordinates along holomorphic curves

We embed a three-manifold in a Euclidean space. This gives distances of points of the product of the
line with the manifold. We compare them with distances in coordinates along holomorphic curves.

## Main results

* `SeibergWitten.VortexPosition.exists_fderiv_comp_box_eq`: the derivative of the embedding.
* `SeibergWitten.VortexPosition.exists_eventually_norm_snd_le`: **points near the curves** are near
  the axis in the coordinates.
-/

open Filter Function Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff InnerProductSpace Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- Continuous families of injective linear maps on compact spaces are uniformly injective. -/
private theorem exists_norm_le_of_injective {X E F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : X → E →L[ℝ] F} (hA : Continuous A) (hi : ∀ x, Injective (A x)) :
    ∃ M, 0 ≤ M ∧ ∀ x u, ‖u‖ ≤ M * ‖A x u‖ := by
  have h1 : IsCompact (univ ×ˢ sphere (0 : E) 1 : Set (X × E)) :=
    isCompact_univ.prod (isCompact_sphere 0 1)
  have h2 {x : X} {u : E} (hu : u ∈ sphere (0 : E) 1) : 0 < ‖A x u‖ :=
    norm_pos_iff.2 fun h3 => by
      simp [(injective_iff_map_eq_zero _).1 (hi x) u h3] at hu
  obtain ⟨M, hM⟩ := h1.exists_bound_of_continuousOn (f := fun p => ‖A p.1 p.2‖⁻¹)
    (((hA.comp continuous_fst).clm_apply continuous_snd).norm.continuousOn.inv₀ fun p hp =>
      (h2 hp.2).ne')
  refine ⟨|M|, abs_nonneg M, fun x u => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu0 := norm_pos_iff.2 hu
  have h3 : ‖u‖⁻¹ • u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu0.ne']
  have h4 := (hM (x, ‖u‖⁻¹ • u) ⟨trivial, h3⟩).trans (le_abs_self M)
  rw [Real.norm_of_nonneg (by positivity), inv_le_iff_one_le_mul₀ (h2 h3), map_smul, norm_smul,
    norm_inv, norm_norm] at h4
  calc ‖u‖ = ‖u‖ * 1 := (mul_one _).symm
    _ ≤ ‖u‖ * (|M| * (‖u‖⁻¹ * ‖A x u‖)) := by gcongr
    _ = |M| * ‖A x u‖ := by field_simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {N : ℕ}
  {ι : Y → EuclideanSpace ℝ (Fin N)}

/-- The derivative of the embedding `ι` of `Y` in the direction of a quaternion. -/
private def embeddingDeriv (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (ι : Y → EuclideanSpace ℝ (Fin N)) (y : Y) : ℍ[ℝ] →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) :=
  ∑ i, (innerSL ℝ (pathUnit i)).smulRight (pathDeriv e i (fun t y => (t, ι y)) 0 y)

section Embedding

variable (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)

include hι

omit [IsManifold (𝓡 3) ∞ Y] in
private theorem pathDeriv_eq (t : ℝ) (y : Y) (i : Option (Fin 3)) :
    pathDeriv e i (fun t y => (t, ι y)) t y = i.elim (1, 0) fun k => (0, frameDeriv e k ι y) := by
  rcases i with _ | k
  · exact ((hasDerivAt_id t).prodMk (hasDerivAt_const t (ι y))).deriv
  · have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (fun y => (t, ι y)) y :=
      mdifferentiableAt_const.prodMk_space (hι.mdifferentiableAt (by simp))
    refine Prod.ext ?_ ?_
    · refine (frameDeriv_clm_apply e k (.fst ℝ ℝ (EuclideanSpace ℝ (Fin N))) h1).symm.trans ?_
      simp [frameDeriv]
      rfl
    · exact (frameDeriv_clm_apply e k (.snd ℝ ℝ (EuclideanSpace ℝ (Fin N))) h1).symm

include he in
private theorem continuous_embeddingDeriv : Continuous (embeddingDeriv e ι) := by
  have h1 : IsSmoothFunctionFamily fun (t : ℝ) y => (t, ι y) :=
    ContMDiff.prodMk_space (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)) (hι.comp contMDiff_snd)
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] _ (innerSL ℝ (pathUnit i))).continuous.comp
      ((h1.pathDeriv he i).continuous.comp (continuous_const.prodMk continuous_id))

include he in
private theorem injective_embeddingDeriv {y : Y}
    (hi : Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι y)) :
    Injective (embeddingDeriv e ι y) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [embeddingDeriv, _root_.sum_apply, Fintype.sum_option] at hx
  simp only [pathDeriv_eq hι, ContinuousLinearMap.smulRight_apply, Option.elim,
    innerSL_apply_apply] at hx
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    smul_zero, zero_add, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_one] at h1 h2
  have h3 : ∑ k, ⟪pathUnit (some k), x⟫_ℝ • e k y = 0 := by
    refine (injective_iff_map_eq_zero _).1 hi _ ?_
    rw [map_sum]
    simp only [map_smul]
    exact h2
  have h4 := Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ y)) _ h3
  have h5 := h4 0
  have h6 := h4 1
  have h7 := h4 2
  simp [pathUnit, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 h5 h6 h7
  exact Quaternion.ext _ _ h1 h5 h6 h7

private theorem fderiv_comp_box_eq {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p) :
    fderiv ℝ (fun q => ((Φ q).1, ι (Φ q).2)) p =
      embeddingDeriv e ι (Φ p).2 ∘L boxQuaternion he Φ p := by
  have h1 : IsSmoothFunctionFamily fun (t : ℝ) y => (t, ι y) :=
    ContMDiff.prodMk_space (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)) (hι.comp contMDiff_snd)
  refine (hasFDerivAt_comp_box he h1 hΦ).fderiv.trans (ContinuousLinearMap.ext fun x => ?_)
  simp only [embeddingDeriv, pathDeriv_eq hι, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ← inner_boxQuaternion, real_inner_comm]

end Embedding

variable [CompactSpace Y] (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι ∧ Injective ι ∧
  ∀ y, Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ι y))

include hι

/-- **The derivative of the embedding** in coordinates. -/
theorem exists_fderiv_comp_box_eq :
    ∃ (A : Y → ℍ[ℝ] →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)) (M : ℝ), 0 ≤ M ∧
      (∀ y x, ‖x‖ ≤ M * ‖A y x‖) ∧ ∀ (Φ : ℂ × ℂ → ℝ × Y) p,
        MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p →
          fderiv ℝ (fun q => ((Φ q).1, ι (Φ q).2)) p = A (Φ p).2 ∘L boxQuaternion he Φ p := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_injective (continuous_embeddingDeriv (he := he) hι.1)
    fun y => injective_embeddingDeriv (he := he) hι.1 (hι.2.2 y)
  exact ⟨_, M, hM0, hM, fun Φ p hΦ => fderiv_comp_box_eq hι.1 hΦ⟩

variable [T2Space Y] {v : ℕ → ℝ → Y → Fin 3 → ℝ} {v' : ℝ → Y → Fin 3 → ℝ} {K : ℝ}
  {Z : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)} {Ψ : ℕ → ℂ × ℂ → ℝ × Y}
  {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Ψ' : ℂ × ℂ → ℝ × Y} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {δ : ℕ → ℝ}

/-- **Points near the curves** are near the axis in coordinates. -/
theorem exists_eventually_norm_snd_le (h' : MovingPath.IsAxisChart he v' K Z' Ψ' J')
    (h : ∀ᶠ n in atTop, MovingPath.IsAxisChart he (v n) K (Z n) (Ψ n) (J n))
    (hlim : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p)))
    (hδ : Tendsto δ atTop (𝓝 0)) : ∃ C, ∀ s < 2, ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : ℂ × ℂ) s,
      ∀ q ∈ Z n, dist ((Ψ n p).1, ι (Ψ n p).2) (q.1, ι q.2) ≤ δ n → ‖p.2‖ ≤ C * δ n := by
  let f (p : ℝ × Y) : ℝ × EuclideanSpace ℝ (Fin N) := (p.1, ι p.2)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ f :=
    ContMDiff.prodMk_space (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)) (hι.1.comp contMDiff_snd)
  have hfi : Topology.IsInducing f :=
    .prodMap .id (hι.1.continuous.isClosedEmbedding hι.2.1).isInducing
  obtain ⟨A, M, hM0, hM, hA⟩ := exists_fderiv_comp_box_eq (he := he) hι
  have hK : 0 ≤ K := (norm_nonneg _).trans
    (h'.isAlongAxis.norm_iteratedFDeriv_le 0 (mem_ball_self two_pos))
  refine ⟨2 * (K * M), fun s hs => ?_⟩
  have key : ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝ˢ (closedBall 0 s), ∀ q ∈ Z x.1,
      dist (f (Ψ x.1 x.2)) (f q) ≤ δ x.1 → ‖x.2.2‖ ≤ 2 * (K * M) * δ x.1 := by
    refine (isCompact_closedBall (0 : ℂ × ℂ) s).mem_prod_nhdsSet_of_forall fun p hp => ?_
    have hp' := closedBall_subset_ball hs hp
    obtain ⟨h1, h2⟩ := tendsto_invFunOn_axisChart h' h hlim hp'
    set ε := 1 / (2 * (K * M + 1))
    have hε : 0 < ε := by positivity
    have hεM : K * M * ε ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have h3 : Tendsto (fun w : (ℕ × (ℂ × ℂ)) × (ℝ × Y) => (w.1.1, w.2))
        ((atTop ×ˢ 𝓝 p) ×ˢ 𝓝 (Ψ' p)) (atTop ×ˢ 𝓝 (Ψ' p)) :=
      (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
    have h4 : Tendsto (fun w : (ℕ × (ℂ × ℂ)) × (ℝ × Y) =>
        (w.1.1, w.1.2, invFunOn (Ψ w.1.1) (ball 0 2) w.2)) ((atTop ×ˢ 𝓝 p) ×ˢ 𝓝 (Ψ' p))
          (atTop ×ˢ 𝓝 (p, p)) :=
      (tendsto_fst.comp tendsto_fst).prodMk
        ((tendsto_snd.comp tendsto_fst).prodMk_nhds (h2.comp h3))
    obtain ⟨P, hP, Q, hQ, h5⟩ := eventually_prod_iff.1 ((h3.eventually h1).and (h4.eventually
      (eventually_norm_axisChart_sub_le h' h hlim hf hp' hε)))
    rw [hfi.nhds_eq_comap] at hQ
    obtain ⟨ε₁, hε₁, h6⟩ := (Metric.nhds_basis_ball.comap f).mem_iff.1 hQ
    have h7 : Tendsto (fun x : ℕ × (ℂ × ℂ) => dist (f (Ψ x.1 x.2)) (f (Ψ' p)) + δ x.1)
        (atTop ×ˢ 𝓝 p) (𝓝 0) := by
      have h8 := (((hf.continuous.tendsto _).comp (tendsto_axisChart h hlim hp')).dist
        (tendsto_const_nhds (x := f (Ψ' p)))).add (hδ.comp tendsto_fst)
      rwa [dist_self, zero_add] at h8
    filter_upwards [hP, h7.eventually_lt_const hε₁, tendsto_fst.eventually h]
      with x a1 a2 a3 q hq hqx
    have a4 : Q q := h6 (by
      rw [mem_preimage, mem_ball]
      linarith [dist_triangle_left (f q) (f (Ψ' p)) (f (Ψ x.1 x.2))])
    obtain ⟨a5, a6⟩ := h5 a1 a4
    set y := invFunOn (Ψ x.1) (ball 0 2) q
    have a7 : Ψ x.1 y = q := invFunOn_eq a5
    have a8 : y.2 = 0 := (a3.mem_iff y (invFunOn_mem a5)).1 (by rwa [a7])
    dsimp only at a6
    rw [a7, hA Ψ' p ((h'.isBox.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds hp')).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply] at a6
    rw [dist_eq_norm] at hqx
    have a9 := norm_le_norm_add_norm_sub (f (Ψ x.1 x.2) - f q)
      (A (Ψ' p).2 (boxQuaternion he Ψ' p (x.2 - y)))
    have a10 : ‖x.2 - y‖ ≤ K * M * (δ x.1 + ε * ‖x.2 - y‖) := by
      refine (h'.norm_le p hp' _).trans ?_
      rw [mul_assoc]
      gcongr
      refine (hM (Ψ' p).2 _).trans ?_
      gcongr
      linarith
    have a11 : ‖x.2.2‖ ≤ ‖x.2 - y‖ := by simpa [a8] using norm_snd_le (x.2 - y)
    have a12 := mul_le_mul_of_nonneg_right hεM (norm_nonneg (x.2 - y))
    linarith
  exact eventually_prod_principal_iff.1 (key.filter_mono (prod_mono le_rfl principal_le_nhdsSet))

end SeibergWitten.VortexPosition
