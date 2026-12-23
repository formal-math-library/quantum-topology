/-
The moving ends of a link of a marked surface, near one time.
-/
import Canon.Lemmas.MixedLemmas.Skein.EndFrame

/-!
# Moving ends

The ends of a moving link of a marked surface move over the boundary of the surface and stay over
their marked points.  Near one time, the part of such an end close to its marked point is a
horizontal arc which is described in the end chart of this point on one fixed sub-arc.

## Main definitions

* `MixedLemmas.Skein.IsMovingEnd`: the moving ends of links of a marked surface.

## Main results

* `MixedLemmas.Skein.IsMovingEnd.exists_isEnd`: moving ends near one time.
-/

open scoped Manifold ContDiff Topology
open Set Filter _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {r : ℕ}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- A **moving end** of a link of the marked surface `(F, B)`: a smooth family of immersed arcs
`t ↦ γ (u, t)`, `-1 ≤ t ≤ 1`, of the thickened surface, which for `0 ≤ u ≤ 1` run along its boundary
at constant height and contain exactly one point over the marked points. -/
structure IsMovingEnd (B : Set F) (γ : ℝ × ℝ → F × ℝ) : Prop where
  /-- The family is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ γ (univ ×ˢ Icc (-1) 1)
  /-- The arcs run along the boundary. -/
  mem_boundary : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (γ (u, t)).1 ∈ (𝓡∂ 2).boundary F
  /-- The arcs are horizontal. -/
  snd_eq : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (γ (u, t)).2 = (γ (u, 0)).2
  /-- The arcs are immersed. -/
  ne_zero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => γ (u, t)) (Icc (-1) 1) t ≠ 0
  /-- Each arc has exactly one point over the marked points. -/
  existsUnique : ∀ u ∈ Icc (0 : ℝ) 1, ∃! t, t ∈ Icc (-1 : ℝ) 1 ∧ (γ (u, t)).1 ∈ B

/-- A smooth function of the surface which is the coordinate along the boundary near a marked
point. -/
theorem IsEndCharts.exists_coord [T2Space F] (hκ : IsEndCharts o B κ) (i : Fin r) :
    ∃ f : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ᶠ x in 𝓝 ((κ i).symm (halfPoint 0 0)), x ∈ (κ i).source ∧ f x = (κ i x).1 1 := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) _).mem_iff.1
    ((κ i).open_source.mem_nhds (hκ.symm_mem i (halfPoint 0 0)))
  refine ⟨fun x => χ x * (κ i x).1 1, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ tsupport χ
    · exact χ.contMDiff.contMDiffAt.mul
        ((hκ.contMDiffOn_snd i).contMDiffAt ((κ i).open_source.mem_nhds (hχ hx)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
      simp [hz]
  · filter_upwards [χ.eventuallyEq_one, (κ i).open_source.mem_nhds (hκ.symm_mem i (halfPoint 0 0))]
      with x hx hs
    exact ⟨hs, by rw [hx, Pi.one_apply, one_mul]⟩

namespace IsMovingEnd

variable {γ : ℝ × ℝ → F × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The point of a moving end over the marked points moves continuously. -/
theorem eventually_mem [T2Space F] (h : IsMovingEnd B γ) (hB : B.Finite) {u₀ p : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (-1 : ℝ) 1) (hpB : (γ (u₀, p)).1 ∈ B) {V : Set ℝ}
    (hV : V ∈ 𝓝 p) :
    ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (-1 : ℝ) 1, (γ (u, t)).1 ∈ B → t ∈ V := by
  obtain ⟨O, hOV, hO, hpO⟩ := mem_nhds_iff.1 hV
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩ (fun q => (γ q).1) ⁻¹' B ∩
    Prod.snd ⁻¹' Oᶜ with hK
  have hcont : ContinuousOn (fun q => (γ q).1) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (continuous_fst.comp_continuousOn h.contMDiffOn.continuousOn).mono
      (prod_mono (subset_univ _) subset_rfl)
  have hKc : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_
      (inter_subset_left.trans inter_subset_left)
    exact (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hB.isClosed).inter
      (hO.isClosed_compl.preimage continuous_snd)
  have hu : u₀ ∉ Prod.fst '' K := by
    rintro ⟨⟨u, t⟩, ⟨⟨⟨-, ht⟩, htB⟩, htO⟩, rfl⟩
    obtain ⟨t₀, -, ht₀⟩ := h.existsUnique _ hu₀
    exact htO ((ht₀ t ⟨ht, htB⟩).trans (ht₀ p ⟨hp, hpB⟩).symm ▸ hpO)
  filter_upwards [(hKc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hu] with u huK hu1 t ht
    htB
  by_contra htV
  exact huK ⟨(u, t), ⟨⟨⟨hu1, ht⟩, htB⟩, fun hO => htV (hOV hO)⟩, rfl⟩

/-- **A moving end near one time.**  If at the time `u₀` the coordinate along the boundary increases
at the marked point of a moving end, then near this time the end is an end over the same marked
point, on one sub-arc. -/
theorem exists_isEnd [T2Space F] (h : IsMovingEnd B γ) (hκ : IsEndCharts o B κ) {u₀ p : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (-1 : ℝ) 1) {i : Fin r}
    (hpi : (γ (u₀, p)).1 = (κ i).symm (halfPoint 0 0))
    (hpos : 0 < derivWithin (fun t => (κ i (γ (u₀, t)).1).1 1) (Icc (-1) 1) p) :
    ∃ ψ : ℝ → ℝ, ∃ ε > 0,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (κ i (γ (q.1, ψ q.2)).1).1 1)
        (Metric.ball u₀ ε ×ˢ Icc (-1) 1) ∧
      ∀ u ∈ Metric.ball u₀ ε, u ∈ Icc (0 : ℝ) 1 → IsEnd B κ i (γ (u, 0)).2 (fun t => γ (u, t)) ψ
        fun t => (κ i (γ (u, ψ t)).1).1 1 := by
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hU : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc hlt
  obtain ⟨f, hf, hfN⟩ := hκ.exists_coord i
  -- the coordinate, extended over the plane
  obtain ⟨G, hG, hGγ⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex (P := ℝ)
    (V := ℝ) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ hlt
    (f := fun q => f (γ q).1)
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn
      h.contMDiffOn)))
  rw [univ_prod_univ, contDiffOn_univ] at hG
  replace hGγ : ∀ u, ∀ t ∈ Icc (-1 : ℝ) 1, G (u, t) = f (γ (u, t)).1 := fun u t ht =>
    hGγ u trivial t ht
  have hD : ∀ u t, HasDerivAt (fun t => G (u, t)) (fderiv ℝ G (u, t) (0, 1)) t := fun u t =>
    (hG.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))
  have hDc : Continuous fun q => fderiv ℝ G q (0, 1) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hN : ∀ᶠ q in 𝓝[univ ×ˢ Icc (-1 : ℝ) 1] (u₀, p),
      (γ q).1 ∈ (κ i).source ∧ f (γ q).1 = (κ i (γ q).1).1 1 := by
    have hc : Tendsto (fun q => (γ q).1) (𝓝[univ ×ˢ Icc (-1 : ℝ) 1] (u₀, p)) (𝓝 (γ (u₀, p)).1) :=
      continuous_fst.comp_continuousOn h.contMDiffOn.continuousOn (u₀, p) ⟨trivial, hp⟩
    rw [hpi] at hc
    exact hc.eventually hfN
  have hDp : 0 < fderiv ℝ G (u₀, p) (0, 1) := by
    have hline : Tendsto (fun t : ℝ => (u₀, t)) (𝓝[Icc (-1) 1] p)
        (𝓝[univ ×ˢ Icc (-1 : ℝ) 1] (u₀, p)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) p).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun t ht => ⟨trivial, ht⟩)
    have he : (fun t => (κ i (γ (u₀, t)).1).1 1) =ᶠ[𝓝[Icc (-1) 1] p] fun t => G (u₀, t) := by
      filter_upwards [hline.eventually hN, self_mem_nhdsWithin] with t ht htI
      rw [hGγ u₀ t htI, ht.2]
    rwa [he.derivWithin_eq_of_mem hp, (hD u₀ p).hasDerivWithinAt.derivWithin (hU p hp)] at hpos
  have hGp : G (u₀, p) = 0 := by
    rw [hGγ u₀ p hp, hpi, hfN.self_of_nhds.2, hκ.apply_symm, halfPoint_val_one]
  have hall : ∀ᶠ q in 𝓝 (u₀, p), (q.2 ∈ Icc (-1 : ℝ) 1 → (γ q).1 ∈ (κ i).source ∧
      f (γ q).1 = (κ i (γ q).1).1 1) ∧ 0 < fderiv ℝ G q (0, 1) ∧ |G q| < 1 := by
    refine ((eventually_nhdsWithin_iff.1 hN).mono fun q hq h2 => hq ⟨trivial, h2⟩).and
      (((hDc.tendsto _).eventually_const_lt hDp).and ?_)
    exact (hG.continuous.abs.tendsto (u₀, p)).eventually_lt_const (by rw [hGp]; simp)
  obtain ⟨ε₁, hε₁, hb⟩ := Metric.eventually_nhds_iff_ball.1 hall
  -- the sub-arc
  set δ := min 1 (ε₁ / 3) with hδd
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : 2 * δ < ε₁ := by linarith [min_le_right 1 (ε₁ / 3)]
  set ψ : ℝ → ℝ := fun t => (1 - δ) * p + δ * t with hψd
  have hψ : IsSubArcParam ψ := IsSubArcParam.affine hδ (by nlinarith [hp.1]) (by nlinarith [hp.2])
  have hkey : ∀ u ∈ Metric.ball u₀ ε₁, ∀ t ∈ Icc (-1 : ℝ) 1, (γ (u, ψ t)).1 ∈ (κ i).source ∧
      f (γ (u, ψ t)).1 = (κ i (γ (u, ψ t)).1).1 1 ∧ 0 < fderiv ℝ G (u, ψ t) (0, 1) ∧
      |G (u, ψ t)| < 1 := fun u hu t ht => by
    have hψt : ψ t ∈ Metric.ball p ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq, show ψ t - p = δ * (t - p) by simp only [hψd]; ring,
        abs_mul, abs_of_pos hδ]
      have : |t - p| ≤ 2 := abs_le.2 ⟨by linarith [ht.1, hp.2], by linarith [ht.2, hp.1]⟩
      nlinarith
    obtain ⟨h1, h2⟩ := hb (u, ψ t) (by rw [← ball_prod_same]; exact ⟨hu, hψt⟩)
    exact ⟨(h1 (hψ.2.2 ht)).1, (h1 (hψ.2.2 ht)).2, h2⟩
  have hval : ∀ u ∈ Metric.ball u₀ ε₁, ∀ t ∈ Icc (-1 : ℝ) 1,
      (κ i (γ (u, ψ t)).1).1 1 = G (u, ψ t) := fun u hu t ht => by
    rw [hGγ u _ (hψ.2.2 ht), (hkey u hu t ht).2.1]
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_const.mul contDiff_id)
  -- the marked points stay in the sub-arc
  have hV : {t | ψ (-1) < t ∨ ψ (-1) = -1} ∩ {t | t < ψ 1 ∨ ψ 1 = 1} ∈ 𝓝 p := by
    refine inter_mem ?_ ?_
    · rcases hp.1.eq_or_lt with h1 | h1
      · exact univ_mem' fun t => Or.inr (by simp only [hψd, ← h1]; ring)
      · exact mem_of_superset (Ioi_mem_nhds (by simp only [hψd]; nlinarith)) fun t ht => Or.inl ht
    · rcases hp.2.eq_or_lt with h1 | h1
      · exact univ_mem' fun t => Or.inr (by simp only [hψd, h1]; ring)
      · exact mem_of_superset (Iio_mem_nhds (by simp only [hψd]; nlinarith)) fun t ht => Or.inl ht
  obtain ⟨ε₂, hε₂, hm⟩ := Metric.eventually_nhds_iff_ball.1
    (h.eventually_mem (hκ.range_eq ▸ finite_range _) hu₀ hp (by
      rw [hpi, ← hκ.range_eq]; exact mem_range_self i) (inter_mem hV (Metric.ball_mem_nhds p hε₁)))
  refine ⟨ψ, min ε₁ ε₂, lt_min hε₁ hε₂, ?_, fun u hu hu1 => ?_⟩
  · refine ContDiffOn.congr (f := fun q : ℝ × ℝ => G (q.1, ψ q.2))
      (hG.comp (contDiff_fst.prodMk (hψs.comp contDiff_snd))).contDiffOn fun q hq => ?_
    exact hval q.1 (Metric.ball_subset_ball (min_le_left _ _) hq.1) q.2 hq.2
  · have hu' := Metric.ball_subset_ball (min_le_left _ _) hu
    have hGu : ∀ t, HasDerivAt (fun t => G (u, ψ t)) (fderiv ℝ G (u, ψ t) (0, 1) * δ) t :=
        fun t => by
      have h1 : HasDerivAt ψ (δ * 1) t := ((hasDerivAt_id t).const_mul δ).const_add ((1 - δ) * p)
      rw [mul_one] at h1
      exact (hD u (ψ t)).comp t h1
    refine ⟨hψ, ⟨?_, fun t ht => ?_, fun t ht => ?_⟩, fun t ht => Prod.ext ?_ ?_, ?_⟩
    · exact (hG.comp (contDiff_const.prodMk hψs)).contDiffOn.congr (hval u hu')
    · rw [derivWithin_congr (hval u hu') (hval u hu' t ht), (hGu t).hasDerivWithinAt.derivWithin
        (hU t ht)]
      exact mul_pos (hkey u hu' t ht).2.2.1 hδ
    · beta_reduce
      rw [hval u hu' t ht]
      exact abs_le.1 (hkey u hu' t ht).2.2.2.le
    · exact (symm_halfPoint_of_mem_boundary (hkey u hu' t ht).1
        (h.mem_boundary u hu1 _ (hψ.2.2 ht))).symm
    · exact h.snd_eq u hu1 _ (hψ.2.2 ht)
    · obtain ⟨t, ⟨ht, htB⟩, hut⟩ := h.existsUnique u hu1
      obtain ⟨ht1, ht2⟩ := hm u (Metric.ball_subset_ball (min_le_right _ _) hu) hu1 t ht htB
      have hs := ((hb (u, t) (by rw [← ball_prod_same]; exact ⟨hu', ht2⟩)).1 ht).1
      rw [← hκ.range_eq] at htB
      obtain ⟨j, hj⟩ := htB
      obtain rfl : j = i := hκ.eq_of_mem (hj ▸ hκ.symm_mem j _) hs
      exact ⟨t, ht, Prod.ext hj.symm (h.snd_eq u hu1 t ht), ht1.1, ht1.2,
        fun s hs hsB => hut s ⟨hs, hsB⟩⟩

end IsMovingEnd

end MixedLemmas.Skein
