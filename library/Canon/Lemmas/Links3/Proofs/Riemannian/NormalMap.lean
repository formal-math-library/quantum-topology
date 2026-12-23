import Canon.Lemmas.Links3.Riemannian.ExponentialMap
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.ExponentialMap

/-!
# Normal maps and the exponential map

* `isNormalMapOn_iff`: a normal map at `p` is the exponential map at `p` in an orthonormal frame.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Published3.Links.NormalMap

open Published3.Riemannian
open _root_.Riemannian.Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}

/-- The exponential map runs through a geodesic in both directions. -/
theorem exponentialMap_smul_eq {γ : ℝ → M} {J : Set ℝ} (hJ : J.OrdConnected) (h0 : 0 ∈ J)
    (hγ : ∀ t ∈ J, IsGeodesicAt h γ t) {p : M} (hp : γ 0 = p) {v : TangentSpace (𝓡 n) p}
    (hv : mfderiv 𝓘(ℝ) (𝓡 n) γ 0 (1 : ℝ) = v) {s : ℝ} (hs : s ∈ J) :
    exponentialMap h p (s • v) = γ s := by
  have h1 : ∀ r : ℝ, r = 0 → (mfderiv 𝓘(ℝ) (𝓡 n) γ r (1 : ℝ) : Space n) = v := by
    rintro _ rfl
    exact hv
  have h2 : IsGeodesicFrom h p (s • v) fun t => γ (s * t) := by
    refine ⟨(congrArg γ (mul_zero s)).trans hp, (mfderiv_comp_mul (t := 0) ?_).trans
      (congrArg (s • ·) (h1 _ (mul_zero s))), fun t ht => (hγ _ ?_).comp_mul⟩
    · exact (hγ _ (by simpa using h0)).mdifferentiableAt
    · refine hJ.uIcc_subset h0 hs ?_
      rw [mem_uIcc]
      rcases le_total 0 s with h | h
      · exact .inl ⟨mul_nonneg h ht.1, mul_le_of_le_one_right h ht.2⟩
      · exact .inr ⟨by nlinarith [ht.1, ht.2], mul_nonpos_of_nonpos_of_nonneg h ht.1⟩
  rw [exponentialMap_eq h2, mul_one]

/-- **Normal maps.** A smooth map `ψ` of the ball of radius `r` about zero is a normal map at `p`
exactly when it is there the exponential map at `p`, after an isometry of the Euclidean space onto
the tangent space. -/
theorem isNormalMapOn_iff {p : M} {r : ℝ} (hr : 0 < r) {ψ : Space n → M}
    (hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ (Metric.ball 0 r)) :
    _root_.Riemannian.IsNormalMapOn h p r ψ ↔ ∃ L : Space n →L[ℝ] TangentSpace (𝓡 n) p,
      (∀ v w, h.inner p (L v) (L w) = ⟪v, w⟫) ∧
        ∀ v ∈ Metric.ball 0 r, L v ∈ exponentialDomain h p ∧ exponentialMap h p (L v) = ψ v := by
  have h0 : (0 : Space n) ∈ Metric.ball (0 : Space n) r := Metric.mem_ball_self hr
  have hray (v : Space n) : HasMFDerivAt 𝓘(ℝ) (𝓡 n) (fun s : ℝ => s • v) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v) :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const v).hasMFDerivAt
  have hD (v : Space n) : (mfderiv 𝓘(ℝ) (𝓡 n) (fun s : ℝ => ψ (s • v)) 0 (1 : ℝ) : Space n) =
      (mfderiv (𝓡 n) (𝓡 n) ψ 0 v : Space n) := by
    have h1 : HasMFDerivAt (𝓡 n) (𝓡 n) ψ ((0 : ℝ) • v)
        (mfderiv (𝓡 n) (𝓡 n) ψ 0 : Space n →L[ℝ] Space n) := by
      rw [zero_smul]
      exact ((hψ.contMDiffAt (Metric.isOpen_ball.mem_nhds h0)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h2 := (h1.comp (0 : ℝ) (hray v)).mfderiv
    refine (congrArg (fun L : ℝ →L[ℝ] Space n => L 1) h2).trans ?_
    exact congrArg (mfderiv (𝓡 n) (𝓡 n) ψ 0 : Space n →L[ℝ] Space n) (one_smul ℝ v)
  constructor
  · intro H
    obtain rfl := H.map_zero
    refine ⟨mfderiv (𝓡 n) (𝓡 n) ψ 0, H.isometry_zero, fun v hv => ?_⟩
    have h1 : IsGeodesicFrom h (ψ 0) (mfderiv (𝓡 n) (𝓡 n) ψ 0 v) fun t : ℝ => ψ (t • v) := by
      refine ⟨congrArg ψ (zero_smul ℝ v), hD v, fun t ht =>
        isGeodesicAt_iff.1 (H.geodesic v t ?_)⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1] at *
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
    exact ⟨⟨_, h1⟩, (exponentialMap_eq h1).trans (congrArg ψ (one_smul ℝ v))⟩
  · rintro ⟨L, hL, H⟩
    have hp : ψ 0 = p := by
      obtain ⟨⟨γ, hγ⟩, h1⟩ := H 0 h0
      exact (h1.symm.trans (congrArg (exponentialMap h p) ((map_zero L).trans
        (zero_smul ℝ (L 0)).symm))).trans
          ((exponentialMap_smul hγ (left_mem_Icc.2 zero_le_one)).trans hγ.1)
    have key (v : Space n) (t : ℝ) (ht : t • v ∈ Metric.ball (0 : Space n) r) :
        ∃ (b : ℝ) (γ : ℝ → M), b ≠ 0 ∧ IsGeodesicFrom h p (L (b • v)) γ ∧
          IsGeodesicAt h γ (b⁻¹ * t) ∧ (fun s : ℝ => ψ (s • v)) =ᶠ[𝓝 t] fun s => γ (b⁻¹ * s) := by
      have hball : IsOpen {s : ℝ | s • v ∈ Metric.ball (0 : Space n) r} :=
        Metric.isOpen_ball.preimage (by fun_prop)
      obtain ⟨b, hb0, hb, hbt⟩ : ∃ b : ℝ, b ≠ 0 ∧ b • v ∈ Metric.ball (0 : Space n) r ∧
          b⁻¹ * t ∈ Icc (0 : ℝ) 1 := by
        rcases eq_or_ne t 0 with rfl | ht0
        · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hball 0 ht
          exact ⟨ε / 2, by positivity, hb (by simp [abs_of_pos hε, hε]), by simp⟩
        · exact ⟨t, ht0, ht, by simp [inv_mul_cancel₀ ht0]⟩
      obtain ⟨⟨γ, hγ⟩, -⟩ := H _ hb
      have hO : IsOpen {s | IsGeodesicAt h γ s} :=
        isOpen_iff_mem_nhds.2 fun s hs => IsGeodesicAt.eventually hs
      have hJ : Icc (0 : ℝ) 1 ⊆ connectedComponentIn {s | IsGeodesicAt h γ s} 0 :=
        isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.2 zero_le_one) hγ.2.2
      have hS := connectedComponentIn_subset {s | IsGeodesicAt h γ s} 0
      refine ⟨b, γ, hb0, hγ, hγ.2.2 _ hbt, ?_⟩
      filter_upwards [hball.mem_nhds ht, (continuous_const_mul b⁻¹).continuousAt.preimage_mem_nhds
        (hO.connectedComponentIn.mem_nhds (hJ hbt))] with s hs hs'
      refine (H _ hs).2.symm.trans ((congrArg (exponentialMap h p) ?_).trans
        (exponentialMap_smul_eq isPreconnected_connectedComponentIn.ordConnected
          (hJ (left_mem_Icc.2 zero_le_one)) (fun t ht => hS ht) hγ.1 hγ.2.1 hs'))
      rw [← map_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ hb0, one_mul]
    have hLD (v : Space n) : (mfderiv (𝓡 n) (𝓡 n) ψ 0 v : Space n) = L v := by
      obtain ⟨b, γ, hb0, hγ, hg, he⟩ := key v 0 (by rwa [zero_smul])
      have h1 : ∀ r : ℝ, r = 0 → (mfderiv 𝓘(ℝ) (𝓡 n) γ r (1 : ℝ) : Space n) = L (b • v) := by
        rintro _ rfl
        exact hγ.2.1
      refine (hD v).symm.trans ((congrArg (fun L : ℝ →L[ℝ] Space n => L 1) he.mfderiv_eq).trans
        ((mfderiv_comp_mul hg.mdifferentiableAt).trans
          ((congrArg (b⁻¹ • ·) (h1 _ (mul_zero _))).trans ?_)))
      exact (congrArg (b⁻¹ • ·) (map_smul L b v)).trans (inv_smul_smul₀ hb0 _)
    refine ⟨hψ, hp, fun v w => ?_, fun v t ht => ?_⟩
    · subst hp
      exact (congrArg₂ (fun a b : Space n => h.inner (ψ 0) a b) (hLD v) (hLD w)).trans (hL v w)
    · obtain ⟨b, γ, -, -, hg, he⟩ := key v t ht
      exact (isGeodesicAt_iff.2 hg.comp_mul).congr he

end Published3.Links.NormalMap
