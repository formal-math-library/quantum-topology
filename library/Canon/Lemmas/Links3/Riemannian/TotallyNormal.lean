/-
The local exponential maps of the proofs give totally normal neighbourhoods.
-/
import Canon.Lemmas.Links3.Riemannian.FlatExponential
import Canon.Lemmas.Links3.Riemannian.Geodesic
import Canon.Published3.Riemannian.TotallyNormal

/-!
# Totally normal neighbourhoods

* `Published3.Riemannian.exists_isTotallyNormal_of_isExpNear`: the exponential map of
  `Riemannian.IsExpNear` near a point is that of a totally normal neighbourhood of the point.
* `Published3.Riemannian.exists_isTotallyNormal`: every point has a totally normal neighbourhood.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Published3.Riemannian

open _root_.Riemannian (IsMetricOn IsExpNear)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

/-- Near a point a metric is bounded from below by a multiple of the norm. -/
theorem exists_mul_norm_sq_le (hg : IsMetricOn g U) {p₀ : E} (hp₀ : p₀ ∈ U) :
    ∃ a > 0, ∀ᶠ q in 𝓝 p₀, ∀ v, a * ‖v‖ ^ 2 ≤ g q v v := by
  have hc : ∀ v, ContinuousAt (fun w : E × E => g w.1 w.2 w.2) (p₀, v) := fun v => by
    have h1 : ContinuousAt (fun w : E × E => g w.1) (p₀, v) :=
      ContinuousAt.comp (f := Prod.fst) (hg.contDiffAt hp₀).continuousAt continuousAt_fst
    exact (h1.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  obtain ⟨a, ha, hS⟩ : ∃ a > 0, ∀ v ∈ sphere (0 : E) 1, a < g p₀ v v := by
    rcases (sphere (0 : E) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨v, hv, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h
        (f := fun v => g p₀ v v) (by fun_prop)
      have hv0 : 0 < g p₀ v v := hg.pos p₀ hp₀ v (by rintro rfl; simp at hv)
      exact ⟨g p₀ v v / 2, half_pos hv0, fun w hw => (half_lt_self hv0).trans_le (hm hw)⟩
  refine ⟨a, ha, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p₀, ∀ v ∈ sphere (0 : E) 1, a < g q v v :=
    (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v hv =>
      (hc v).eventually (lt_mem_nhds (hS v hv))
  filter_upwards [h1] with q hq v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h2 := hq (‖v‖⁻¹ • v) (by simp [norm_smul, hv])
  simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← sq] at h2
  have h3 := norm_pos_iff.2 hv
  rw [inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h2
  exact h2.le

/-- The map `(p, v) ↦ (p, exp_p v)` of a local exponential map, as a partial homeomorphism. -/
noncomputable def expHomeomorph {p₀ : E} {r : ℝ} {Ex Lg : E × E → E}
    (h : IsExpNear g U p₀ r Ex Lg) : OpenPartialHomeomorph (E × E) (E × E) where
  toFun z := (z.1, Ex z)
  invFun w := (w.1, Lg w)
  source := ball p₀ r ×ˢ ball 0 r
  target := (fun z : E × E => (z.1, Ex z)) '' (ball p₀ r ×ˢ ball 0 r)
  map_source' z hz := mem_image_of_mem _ hz
  map_target' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.log_exp z hz]
    exact hz
  left_inv' z hz := by rw [h.log_exp z hz]
  right_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.log_exp z hz]
  open_source := isOpen_ball.prod isOpen_ball
  open_target := h.isOpen_image
  continuousOn_toFun := continuousOn_fst.prodMk h.contDiffOn.continuousOn
  continuousOn_invFun := continuousOn_fst.prodMk h.contDiffOn_log.continuousOn

/-- **A local exponential map is that of a totally normal neighbourhood.** -/
theorem exists_isTotallyNormal_of_isExpNear (hg : IsMetricOn g U) {p₀ : E} {r : ℝ}
    {Ex Lg : E × E → E} (h : IsExpNear g U p₀ r Ex Lg) :
    ∃ (W : Set E) (δ : ℝ) (Φ : OpenPartialHomeomorph (E × E) (E × E)), W ∈ 𝓝 p₀ ∧
      IsTotallyNormal g U W δ Φ ∧ ∀ z ∈ Φ.source, Φ z = (z.1, Ex z) := by
  have hp₀ : p₀ ∈ U := h.ball_subset (mem_ball_self h.pos)
  obtain ⟨a, ha, hlow⟩ := exists_mul_norm_sq_le hg hp₀
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.mem_nhds_iff.1 (hlow.and (ball_mem_nhds p₀ h.pos))
  set δ := √a * r
  have hδ : 0 < δ := mul_pos (Real.sqrt_pos.2 ha) h.pos
  -- the vectors of length less than `δ` lie in the domain
  have hsmall : ∀ q ∈ ball p₀ r₁, ∀ v, √(g q v v) < δ → v ∈ ball (0 : E) r := fun q hq v hv => by
    have h1 := (Real.sqrt_le_sqrt ((hr₁' hq).1 v)).trans_lt hv
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg v)] at h1
    exact mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left h1 (Real.sqrt_nonneg a))
  have hopen : ∀ ε ≤ r₁, IsOpen {z : E × E | z.1 ∈ ball p₀ ε ∧ √(g z.1 z.2 z.2) < δ} :=
    fun ε hε => by
      have hU : MapsTo Prod.fst (ball p₀ ε ×ˢ (univ : Set E)) U := fun z hz =>
        h.ball_subset (hr₁' (ball_subset_ball hε hz.1)).2
      have hc : ContinuousOn (fun z : E × E => √(g z.1 z.2 z.2)) (ball p₀ ε ×ˢ univ) :=
        (((hg.contDiffOn.continuousOn.comp continuousOn_fst hU).clm_apply
          continuousOn_snd).clm_apply continuousOn_snd).sqrt
      convert! hc.isOpen_inter_preimage (isOpen_ball.prod isOpen_univ) (isOpen_Iio (a := δ)) using 1
      ext z
      simp
  let F := expHomeomorph h
  set S := {z : E × E | z.1 ∈ ball p₀ r₁ ∧ √(g z.1 z.2 z.2) < δ}
  have hSF : S ⊆ F.source := fun z hz => ⟨(hr₁' hz.1).2, hsmall z.1 hz.1 z.2 hz.2⟩
  have hFS : F '' S ∈ 𝓝 (p₀, p₀) := by
    refine (F.isOpen_image_of_subset_source (hopen r₁ le_rfl) hSF).mem_nhds
      ⟨(p₀, 0), ⟨mem_ball_self hr₁, by simpa using hδ⟩, ?_⟩
    exact Prod.ext rfl (h.map_zero p₀ (mem_ball_self h.pos))
  obtain ⟨ε, hε, hεS⟩ := _root_.Riemannian.exists_ball_prod_subset hFS
  set W := ball p₀ (min ε r₁)
  set T := {z : E × E | z.1 ∈ W ∧ √(g z.1 z.2 z.2) < δ}
  have hTS : T ⊆ S := fun z hz => ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
  have hT : IsOpen T := hopen _ (min_le_right _ _)
  have hsrc : (F.restrOpen T hT).source = T := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.2 (hTS.trans hSF)
  refine ⟨W, δ, F.restrOpen T hT, ball_mem_nhds _ (lt_min hε hr₁), ⟨?_, hsrc, ?_, ?_⟩,
    fun z _ => rfl⟩
  · refine (mem_contDiffGroupoid_iff _).2 ⟨?_, ?_⟩
    · rw [hsrc]
      exact (contDiffOn_fst.prodMk h.contDiffOn).mono (hTS.trans hSF)
    · exact (contDiffOn_fst.prodMk h.contDiffOn_log).mono fun w hw => hw.1
  · rintro ⟨p, q⟩ ⟨hp, hq⟩
    obtain ⟨z, hz, hzw⟩ := hεS (show (p, q) ∈ _ from
      ⟨ball_subset_ball (min_le_left _ _) hp, ball_subset_ball (min_le_left _ _) hq⟩)
    have hz1 : z.1 = p := congrArg Prod.fst hzw
    have hzT : z ∈ (F.restrOpen T hT).source := by
      rw [hsrc]
      exact ⟨hz1 ▸ hp, hz.2⟩
    exact hzw ▸ (F.restrOpen T hT).map_source hzT
  · intro z hz
    rw [hsrc] at hz
    have hz1 := (hr₁' (hTS hz).1).2
    have hz2 := hsmall z.1 (hTS hz).1 z.2 hz.2
    have hgeo := isGeodesicOn_iff.1 (h.geodesic z.1 hz1 z.2)
    refine ⟨_, _, fun t ht => ?_, hgeo.1, hgeo.2, ?_, h.deriv_zero z.1 hz1 z.2, ?_⟩
    · rw [mem_ofPred_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hz2)
    · simpa using h.map_zero z.1 hz1
    · simp [F, expHomeomorph]

/-- **Every point has a totally normal neighbourhood.** -/
theorem exists_isTotallyNormal (hg : IsMetricOn g U) {p : E} (hp : p ∈ U) :
    ∃ (W : Set E) (δ : ℝ) (Φ : OpenPartialHomeomorph (E × E) (E × E)), W ∈ 𝓝 p ∧
      IsTotallyNormal g U W δ Φ := by
  obtain ⟨r, Ex, Lg, h⟩ := _root_.Riemannian.exists_isExpNear hg hp
  obtain ⟨W, δ, Φ, hW, hΦ, -⟩ := exists_isTotallyNormal_of_isExpNear hg h
  exact ⟨W, δ, Φ, hW, hΦ⟩

end Published3.Riemannian
