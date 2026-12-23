/-
A connection on a four-manifold with corners, continued over the tube.
-/
import Canon.Lemmas.Manifold.CornerNumber.FlatCoframe

/-!
# Continuing a connection over the tube

Let a cobordism from the three-sphere to `M` have a tube, and let a framing of the complement of `∞`
in `M` and the translations of `ℝ³` be filled by one frame of the ball to framings of `M` and of the
sphere.

There are connections that make the trivialisation of the tangent bundle parallel near the boundary
of the region left by a thinner tube.  Each of them can be changed in the tube so that the filled
framings are parallel near the boundary of the cobordism; its Pontryagin form is then zero in the
tube.

## Main definitions

* `Manifold.TubedCobordism.IsFilling`: framings filled by one frame of the ball.

## Main results

* `Manifold.TubedCobordism.IsFilling.exists_isParallel`: such connections exist.
* `Manifold.TubedCobordism.IsFilling.exists_connection_filled`: they are continued over the tube.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Orientation (𝓡 3) M}
  {e : EuclideanSpace ℝ (Fin 3) → M} {r a : ℝ}
  {σ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {τ τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

namespace TubedCobordism

variable (W : TubedCobordism o e r)

/-- The framings `σ` of the sphere and `τ'` of `M` fill the translations of `ℝ³` and the framing `τ`
by the frame `h` of the ball of radius `a`. -/
structure IsFilling (a : ℝ)
    (τ τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (σ : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (h : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) :
    Prop where
  smooth_sphere : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i q => σ q (EuclideanSpace.single i 1)) univ
  smooth_manifold : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i q => τ' q (EuclideanSpace.single i 1)) univ
  smooth_ball : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i q => h q (EuclideanSpace.single i 1)) univ
  sphere_infinity : ∀ w ∈ Metric.ball 0 r, ∀ v,
    σ (W.infinity w) v = mfderiv (𝓡 3) (𝓡 3) W.infinity w (h w v)
  manifold_infinity : ∀ w ∈ Metric.ball 0 r, ∀ v, τ' (e w) v = mfderiv (𝓡 3) (𝓡 3) e w (h w v)
  sphere_space : ∀ x, ‖x‖ < 1 / a → ∀ v, σ (W.space x) v = mfderiv (𝓡 3) (𝓡 3) W.space x v
  manifold_eq : ∀ q ∉ e '' closedBall 0 a, τ' q = τ q
  ball_eq : ∀ w, a < ‖w‖ → ∀ v, h w v = fderiv ℝ (EuclideanGeometry.inversion 0 1)
    (EuclideanGeometry.inversion 0 1 w) v

variable {W}

/-- **Coframes adapted to the trivialisation.**  There are coframes near the boundary of the
cobordism and along the tube in which a connection is flat, on the region left by the tube, if it
makes the trivialisation parallel near the boundary of the region; and conversely. -/
theorem IsFilling.exists_coframes (hf : W.IsFilling a τ τ' σ h) (he : IsEndParametrisation o e)
    (hr : r ≤ 1) (ha : 0 < a) (har : a < r) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (U V C : Set W.cobordism.carrier)
      (Φ Ψ : W.cobordism.carrier → BoundingModel →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ IsOpen V ∧ IsClosed C ∧ IsCoframeOn boundingCorners Φ U ∧
      IsCoframeOn boundingCorners Ψ V ∧ (∀ x ∈ U, x ∈ V → Φ x = Ψ x) ∧ (W.region a)ᶜ ⊆ C ∧
      C ⊆ U ∪ V ∧ ∀ cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.cobordism.carrier => TangentSpace boundingCorners x),
        (W.IsParallelWithin ε₀ a τ cov → (∀ x ∈ U, x ∈ W.region a → IsFlatAt cov Φ x) ∧
          ∀ x ∈ V, x ∈ W.region a → IsFlatAt cov Ψ x) ∧
        ((∀ x ∈ U, x ∈ C → IsFlatAt cov Φ x) → IsParallelNearBoundary W.cobordism
          (sumFraming (fun p => (LinearEquiv.neg ℝ).trans (σ p)) τ') cov ∧
          ((∀ x ∈ V, x ∈ C → IsFlatAt cov Ψ x) → W.IsParallel a τ cov)) := by
  have hcont : ContinuousOn e (ball 0 r) := fun w hw =>
    (he.1 ⟨w, ball_subset_ball hr hw⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hr0 : 0 < r := ha.trans har
  obtain ⟨b, hab, hbr, hb⟩ : ∃ b, a < b ∧ b < r ∧ 1 / a - ε₀ < 1 / b := by
    have h1 : ∀ᶠ b in 𝓝[>] a, 1 / a - ε₀ < 1 / b :=
      ((continuousAt_const.div continuousAt_id ha.ne').mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (by simpa using hε₀))
    obtain ⟨b, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT har)).exists
    exact ⟨b, h3.1, h3.2, h2⟩
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨ε₁, hε₁, hends, Φ, Ψ, hΦ, hΨ, hΦc, hΨc, hag⟩ :=
    W.exists_coframes he hr hbr hf.smooth_sphere hf.smooth_manifold hf.smooth_ball
      hf.sphere_infinity hf.manifold_infinity
  obtain ⟨ε, hε, hεε₀, hεε₁, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ 1 :=
    ⟨min (min ε₀ ε₁) 1, lt_min (lt_min hε₀ hε₁) one_pos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hends' : ∀ t ∈ Ico 0 ε, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      W.tube (t, w) = W.cobordism.collar (halfLineMk t, Sum.inl (W.infinity w)) ∧
        W.tube (1 - t, w) = W.cobordism.collar (halfLineMk t, Sum.inr (e w)) :=
    fun t ht => hends t ⟨ht.1, ht.2.trans_le hεε₁⟩
  have := W.cobordism.compactSpace_boundary
  have hsubb : Ioo (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) b ⊆ Ioo 0 1 ×ˢ ball 0 r :=
    prod_mono_right (ball_subset_ball hbr.le)
  have hUU : W.cobordism.collar '' {p | p.1.1 0 < ε} ⊆ W.cobordism.collar '' {p | p.1.1 0 < ε₁} :=
    image_mono fun p (hp : p.1.1 0 < ε) => hp.trans_le hεε₁
  have hV : IsOpen (W.tube '' (Ioo 0 1 ×ˢ ball 0 b)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← W.isLocalDiffeomorphOn_tube.isLocalHomeomorphOn.map_nhds_eq (hsubb hp)]
    exact image_mem_map ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp)
  have hecl : IsClosed (e '' closedBall 0 a) := ((isCompact_closedBall 0 a).image_of_continuousOn
    (hcont.mono (closedBall_subset_ball har))).isClosed
  have hnorm (x : EuclideanSpace ℝ (Fin 3)) : ‖EuclideanGeometry.inversion 0 1 x‖ = 1 / ‖x‖ := by
    simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 3)) x 1
  have hΦi (p) : (Φ (W.cobordism.collar p)).IsInvertible := (hΦ _ ⟨p, rfl⟩).2.2
  have hΨi (p) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) r) :
      (Ψ (W.tube p)).IsInvertible := (hΨ _ ⟨p, hp, rfl⟩).2.2
  refine ⟨W.cobordism.collar '' {p | p.1.1 0 < ε}, W.tube '' (Ioo 0 1 ×ˢ ball 0 b),
    (W.region c)ᶜ ∪ W.cobordism.collar '' {p | p.1.1 0 ≤ ε / 2}, Φ, Ψ,
    isOpen_collarNhd W.cobordism ε, hV,
    (W.isOpen_region hcont hr (hcb.trans hbr)).isClosed_compl.union (isClosed_image_halfLineCoord_le
      W.cobordism.isLocalDiffeomorph_collar.contMDiff.continuous _),
    fun x hx => hΦ x (image_subset_range _ _ hx), fun x hx => hΨ x (image_mono hsubb hx),
    fun x hx hx' => hag x (hUU hx) hx', ?_, ?_, fun cov => ⟨fun hp => ⟨?_, ?_⟩, fun hU => ⟨?_,
      fun hV => ?_⟩⟩⟩
  · exact fun x hx => Or.inl fun hx' => hx fun h =>
      hx' (image_mono (prod_mono_right (closedBall_subset_closedBall hac.le)) h)
  · rintro x (hx | ⟨p, hp, rfl⟩)
    · obtain ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := not_not.1 hx
      obtain ⟨h0, h1⟩ := hends' 0 ⟨le_rfl, hε⟩ w (closedBall_subset_ball (hcb.trans hbr) hw)
      have hz : (halfLineMk 0).1 0 < ε := ((halfLineCoord_mk 0).trans (max_self 0)).trans_lt hε
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · exact Or.inl ⟨(halfLineMk 0, Sum.inl (W.infinity w)), hz, h0.symm⟩
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [sub_zero] at h1
        exact Or.inl ⟨(halfLineMk 0, Sum.inr (e w)), hz, h1.symm⟩
      · exact Or.inr ⟨(t, w), ⟨⟨ht0, ht1⟩, closedBall_subset_ball hcb hw⟩, rfl⟩
    · exact Or.inl ⟨p, lt_of_le_of_lt hp (half_lt_self hε), rfl⟩
  · rintro _ ⟨⟨t, q | q⟩, ht, rfl⟩ hxR
    · obtain ⟨x, hx, rfl⟩ := W.exists_space_eq ha (har.trans_le hr) (q := q) fun w hw hq =>
        (W.collar_notMem_region hε1 har hends' ht hw).1 (hq ▸ hxR)
      exact (W.isFlatAt_iff_over_space hf.sphere_space hΦi hΦc hx).2
        (isParallelAlong_iff.1 hp.2.1 (t, x) ⟨lt_of_lt_of_le ht hεε₀, hx⟩)
    · have hq : q ∉ e '' closedBall 0 a := by
        rintro ⟨w, hw, rfl⟩
        exact (W.collar_notMem_region hε1 har hends' ht (mem_closedBall_zero_iff.1 hw)).2 hxR
      exact (W.isFlatAt_iff_over_end hecl hf.manifold_eq hΦi hΦc hq).2
        (isParallelAlong_iff.1 hp.1 (t, q) ⟨lt_of_lt_of_le ht hεε₀, hq⟩)
  · rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ hxR
    have hwa : a < ‖w‖ := lt_of_not_ge fun hwa =>
      hxR ⟨(t, w), ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.2 hwa⟩, rfl⟩
    have hwb : ‖w‖ < b := mem_ball_zero_iff.1 hw
    have h0 : 0 < ‖w‖ := ha.trans hwa
    have hxa : ‖EuclideanGeometry.inversion 0 1 w‖ < 1 / a := by
      rw [hnorm]
      exact one_div_lt_one_div_of_lt ha hwa
    have hxb : 1 / b < ‖EuclideanGeometry.inversion 0 1 w‖ := by
      rw [hnorm]
      exact one_div_lt_one_div_of_lt h0 hwb
    have := (W.isFlatAt_iff_along_tube ha hr0 hf.ball_eq hΨi hΨc ht
      ((one_div_lt_one_div_of_lt (h0.trans hwb) hbr).trans hxb) hxa).2
      (isParallelAlong_iff.1 hp.2.2 (t, EuclideanGeometry.inversion 0 1 w)
        ⟨ht, hb.trans hxb, hxa⟩)
    rwa [EuclideanGeometry.inversion_inversion _ one_ne_zero] at this
  · exact isParallelNearBoundary_of_endsCoframe W.cobordism hΦc (half_pos hε)
      fun p hp => hU _ ⟨p, hp.trans (half_lt_self hε), rfl⟩ (Or.inr ⟨p, hp.le, rfl⟩)
  · have hc : 0 < 1 / a - 1 / c := sub_pos.2 (one_div_lt_one_div_of_lt ha hac)
    have hflat (p) (hp : p.1.1 0 < min (ε / 2) (1 / a - 1 / c)) :
        IsFlatAt cov Φ (W.cobordism.collar p) :=
      hU _ ⟨p, (lt_of_lt_of_le hp (min_le_left _ _)).trans (half_lt_self hε), rfl⟩
        (Or.inr ⟨p, (lt_of_lt_of_le hp (min_le_left _ _)).le, rfl⟩)
    refine ⟨min (ε / 2) (1 / a - 1 / c), lt_min (half_pos hε) hc, isParallelAlong_iff.2 ?_,
      isParallelAlong_iff.2 ?_, isParallelAlong_iff.2 ?_⟩
    · rintro ⟨t, q⟩ ⟨ht, hq⟩
      exact (W.isFlatAt_iff_over_end hecl hf.manifold_eq hΦi hΦc hq).1 (hflat (t, Sum.inr q) ht)
    · rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact (W.isFlatAt_iff_over_space hf.sphere_space hΦi hΦc hx).1
        (hflat (t, Sum.inl (W.space x)) ht)
    · rintro ⟨t, x⟩ ⟨ht, hx, hxa⟩
      have hxc : 1 / c < ‖x‖ := by linarith [min_le_right (ε / 2) (1 / a - 1 / c)]
      have h0 : 0 < ‖x‖ := (one_div_pos.2 (ha.trans hac)).trans hxc
      have hw : ‖EuclideanGeometry.inversion 0 1 x‖ < c := by
        rw [hnorm]
        exact (one_div_lt h0 (ha.trans hac)).2 hxc
      refine (W.isFlatAt_iff_along_tube ha hr0 hf.ball_eq hΨi hΨc ht
        ((one_div_lt_one_div_of_lt (ha.trans hac) (hcb.trans hbr)).trans hxc) hxa).1 (hV _
          ⟨(t, EuclideanGeometry.inversion 0 1 x), ⟨ht, mem_ball_zero_iff.2 (hw.trans hcb)⟩, rfl⟩
          (Or.inl (not_not_intro ⟨(t, EuclideanGeometry.inversion 0 1 x),
            ⟨Ioo_subset_Icc_self ht, mem_closedBall_zero_iff.2 hw.le⟩, rfl⟩)))

/-- **There is a connection that makes the trivialisation parallel** near the boundary of the region
left by the tube. -/
theorem IsFilling.exists_isParallel (hf : W.IsFilling a τ τ' σ h) (he : IsEndParametrisation o e)
    (hr : r ≤ 1) (ha : 0 < a) (har : a < r) :
    ∃ cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.cobordism.carrier => TangentSpace boundingCorners x),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ W.IsParallel a τ cov := by
  obtain ⟨U, V, C, Φ, Ψ, hU, hV, hC, hΦ, hΨ, hag, -, hCU, h⟩ :=
    hf.exists_coframes he hr ha har one_pos
  obtain ⟨n, D, O, -, hCO, -, -, hDΦ, hDΨ⟩ := exists_tangentData_flat hU hV hΦ hΨ hag hC hCU
  exact ⟨D.connection, D.contMDiffCovariantDerivative_connection,
    ((h _).2 fun x hx hxC => hDΦ x (hCO hxC) hx).2 fun x hx hxC => hDΨ x (hCO hxC) hx⟩

open scoped Classical in
/-- **A connection continued over the tube.** -/
theorem IsFilling.exists_connection_filled (hf : W.IsFilling a τ τ' σ h)
    (he : IsEndParametrisation o e) (hr : r ≤ 1) (ha : 0 < a) (har : a < r)
    {cov : CovariantDerivative boundingCorners BoundingModel
      (fun x : W.cobordism.carrier => TangentSpace boundingCorners x)}
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (hpar : W.IsParallel a τ cov) :
    ∃ cov' : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.cobordism.carrier => TangentSpace boundingCorners x),
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ∧
      IsParallelNearBoundary W.cobordism
        (sumFraming (fun p => (LinearEquiv.neg ℝ).trans (σ p)) τ') cov' ∧
      pontryaginForm cov' = (W.region a).piecewise (pontryaginForm cov) 0 := by
  obtain ⟨ε, hε, hp⟩ := hpar
  obtain ⟨U, V, C, Φ, Ψ, hU, hV, hC, hΦ, hΨ, hag, hRC, hCU, h⟩ :=
    hf.exists_coframes he hr ha har hε
  have hcont : ContinuousOn e (ball 0 r) := fun w hw =>
    (he.1 ⟨w, ball_subset_ball hr hw⟩).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨cov', hcov', hform, hflat⟩ := exists_connection_flat hU hV hΦ hΨ hag
    (W.isOpen_region hcont hr har) hC hRC hCU hcov ((h cov).1 hp).1 ((h cov).1 hp).2
  exact ⟨cov', hcov', ((h cov').2 hflat).1, hform⟩

end TubedCobordism

end Manifold

end
