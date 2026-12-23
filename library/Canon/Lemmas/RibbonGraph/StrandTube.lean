/-
A tube of space in which a diagram is one straight ribbon.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A straight tube round an inner point of a ribbon

About an inner point of a ribbon of a diagram there is an orientation-preserving chart of space,
defined on any given ball, in which the diagram is the vertical axis through the centre of the
square, directed upwards and framed by the first coordinate direction.

## Main results

* `RibbonGraphB.Diagram.exists_strandTube`.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B)


/-- **A straight tube round an inner point of a ribbon.** -/
theorem exists_strandTube (ρ : Fin D.graph.ribbons) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hmem : D.strand ρ s₀ ∈ N) {r : ℝ} (hr : 0 < r) :
    ∃ (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (U : Set (ℝ × ℝ × ℝ)),
      IsOpen U ∧ closedBall (1 / 2, 1 / 2, 1 / 2) r ⊆ U ∧ ContDiff ℝ ∞ Ψ ∧ InjOn Ψ U ∧
      MapsTo Ψ U N ∧ Ψ (1 / 2, 1 / 2, 1 / 2) = D.strand ρ s₀ ∧
      (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Ψ p) ∧
      (∀ c, ∀ q ∈ unitSquare, D.plaque c q ∉ Ψ '' U) ∧
      ∀ S ⊆ U, {z ∈ D.figure.1 | z.1 ∈ Ψ '' S} =
        (fun z => (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1, fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2)) ''
          {z | ∃ t, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ S ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
            z = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, w), D.colouring.ribbon ρ)} := by
  set γ := D.strand ρ with hγ
  set ν := D.framing ρ with hν
  set σ : ℝ := outward (D.graph.dir ρ) with hσ
  have hσσ : σ * σ = 1 := by rw [hσ]; cases D.graph.dir ρ <;> simp [outward]
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσσ
  have hγc := D.strand_contDiff ρ
  have hνc := D.framing_contDiff ρ
  have hγd : Differentiable ℝ γ := hγc.differentiable (by simp)
  have hνd : Differentiable ℝ ν := hνc.differentiable (by simp)
  -- the third vector of the frame
  obtain ⟨b, hb⟩ : ∃ b, 0 < det3 (ν s₀) b (σ • deriv γ s₀) := by
    suffices hi : LinearIndependent ℝ ![σ • deriv γ s₀, ν s₀] by
      refine ⟨cross3 (σ • deriv γ s₀) (ν s₀), lt_of_lt_of_eq (det3_cross3_pos hi) ?_⟩
      simp only [det3]
      ring
    have h := LinearIndependent.pair_iff.1 (D.framing_independent ρ s₀ (Ioo_subset_Icc_self hs₀))
    exact LinearIndependent.pair_iff.2 fun a c hac => by
      obtain ⟨ha, hc⟩ := h (a * σ) c (by rw [← hac, smul_smul])
      exact ⟨(mul_eq_zero.1 ha).resolve_right hσ0, hc⟩
  -- the parametrisation
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun p => γ (s₀ + σ * p.2.2) + p.1 • ν (s₀ + σ * p.2.2) + p.2.1 • b with hΦ
  have harg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => s₀ + σ * p.2.2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hΦc : ContDiff ℝ ∞ Φ :=
    ((hγc.comp harg).add (contDiff_fst.smul (hνc.comp harg))).add
      ((contDiff_fst.comp contDiff_snd).smul contDiff_const)
  have hΦd : Differentiable ℝ Φ := hΦc.differentiable (by simp)
  have haxis : ∀ u : ℝ, Φ (0, 0, u) = γ (s₀ + σ * u) := fun u => by simp [hΦ]
  have hdΦ : ∀ u : ℝ, ∀ v : ℝ × ℝ × ℝ, fderiv ℝ Φ (0, 0, u) v =
      v.1 • ν (s₀ + σ * u) + v.2.1 • b + (v.2.2 * σ) • deriv γ (s₀ + σ * u) := by
    intro u v
    have hlin : HasDerivAt (fun t : ℝ => ((0 : ℝ), (0 : ℝ), u) + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((0 : ℝ), (0 : ℝ), u)
    have h := (hΦd (((0 : ℝ), (0 : ℝ), u) + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hlin
    have ha : HasDerivAt (fun t : ℝ => s₀ + σ * (u + t * v.2.2)) (σ * v.2.2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add u).const_mul σ).const_add
        s₀
    have hg := (hγd (s₀ + σ * (u + 0 * v.2.2))).hasDerivAt.scomp (0 : ℝ) ha
    have hn := (hνd (s₀ + σ * (u + 0 * v.2.2))).hasDerivAt.scomp (0 : ℝ) ha
    have h' := (hg.add (((hasDerivAt_id (0 : ℝ)).mul_const v.1).smul hn)).add
      (((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).smul_const b)
    have e := h.unique (h'.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [hΦ, smul_eq_mul]))
    simp only [zero_smul, add_zero] at e
    rw [e]
    simp [mul_comm σ, add_comm, add_left_comm]
  -- it is a local diffeomorphism at the centre
  have hdet : 0 < det3 (fderiv ℝ Φ 0 (1, 0, 0)) (fderiv ℝ Φ 0 (0, 1, 0))
      (fderiv ℝ Φ 0 (0, 0, 1)) := by
    have h0 := hdΦ 0
    simp only [mul_zero, add_zero] at h0
    rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, h0, h0, h0]
    simpa using hb
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (LinearEquiv.ofBijective
    (fderiv ℝ Φ 0 : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    ⟨injective_of_det3_pos _ hdet,
      LinearMap.injective_iff_surjective.1 (injective_of_det3_pos _ hdet)⟩).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt Φ (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) 0 :=
    hΦc.contDiffAt.hasStrictFDerivAt' (hΦd 0).hasFDerivAt (by simp)
  set e := hstrict.toOpenPartialHomeomorph Φ with he
  have hsrc : (0 : ℝ × ℝ × ℝ) ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hdetev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), 0 < det3 (fderiv ℝ Φ p (1, 0, 0))
      (fderiv ℝ Φ p (0, 1, 0)) (fderiv ℝ Φ p (0, 0, 1)) := by
    have hv : ∀ v, Continuous fun p => fderiv ℝ Φ p v := fun v =>
      (hΦc.continuous_fderiv (by simp)).clm_apply continuous_const
    have := hv (1, 0, 0)
    have := hv (0, 1, 0)
    have := hv (0, 0, 1)
    exact continuousAt_const.eventually_lt (by unfold det3; fun_prop) hdet
  have hNev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), Φ p ∈ N :=
    hΦd.continuous.continuousAt.eventually_mem (hN.mem_nhds (by
      rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, haxis]; simpa using hmem))
  obtain ⟨R, hR, hRball⟩ := Metric.eventually_nhds_iff_ball.1
    (((e.open_source.eventually_mem hsrc).and hdetev).and hNev)
  -- the rest of the diagram misses a smaller ball
  set η := min R (min s₀ (1 - s₀)) with hη
  have hη0 : 0 < η := lt_min hR (lt_min hs₀.1 (sub_pos.2 hs₀.2))
  let K : Set (ℝ × ℝ × ℝ) := (⋃ r' : {r' // r' ≠ ρ}, D.strand r'.1 '' Icc 0 1) ∪
    γ '' (Icc 0 1 \ Ioo (s₀ - η) (s₀ + η)) ∪ ⋃ c, D.plaque c '' unitSquare
  have hK : IsClosed K := by
    refine ((IsClosed.union (isClosed_iUnion_of_finite fun r' => ?_) ?_)).union
      (isClosed_iUnion_of_finite fun c => ?_)
    · exact (isCompact_Icc.image (D.strand_contDiff r'.1).continuous).isClosed
    · exact ((isCompact_Icc.diff isOpen_Ioo).image hγc.continuous).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous).isClosed
  have hqK : γ s₀ ∉ K := by
    rintro ((h | h) | h)
    · obtain ⟨r', s, hs, h⟩ := mem_iUnion.1 h
      exact r'.2 (D.strand_injective r'.1 ρ s s₀ hs (Ioo_subset_Icc_self hs₀) h).1
    · obtain ⟨s, ⟨hs, hs'⟩, h⟩ := h
      rcases (D.strand_injective ρ ρ s s₀ hs (Ioo_subset_Icc_self hs₀) h).2 with rfl | ⟨-, h1⟩
      · exact hs' ⟨by linarith, by linarith⟩
      · rcases abs_eq (zero_le_one' ℝ) |>.1 h1 with h1 | h1 <;>
          linarith [hs.1, hs.2, hs₀.1, hs₀.2]
    · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 h
      obtain ⟨e', top, -, hl, -⟩ := D.strand_plaque ρ c s₀ q (Ioo_subset_Icc_self hs₀) hq h.symm
      cases e' <;> simp only [level, if_true, Bool.false_eq_true, if_false] at hl <;>
        linarith [hs₀.1, hs₀.2]
  have hKev : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ × ℝ), Φ p ∉ K :=
    hΦd.continuous.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds (by
      rw [show (0 : ℝ × ℝ × ℝ) = (0, 0, 0) from rfl, haxis]; simpa using hqK))
  obtain ⟨R', hR', hR'ball⟩ := Metric.eventually_nhds_iff_ball.1 hKev
  set δ := min η R' with hδ
  have hδ0 : 0 < δ := lt_min hη0 hR'
  -- rescale
  set l := δ / (r + 1) with hl
  have hl0 : 0 < l := div_pos hδ0 (by linarith)
  let c : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  let a : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => l • (p - c)
  let U : Set (ℝ × ℝ × ℝ) := a ⁻¹' ball 0 δ
  have hac : ContDiff ℝ ∞ a := (contDiff_id.sub contDiff_const).const_smul l
  have hball : ∀ p ∈ U, a p ∈ ball (0 : ℝ × ℝ × ℝ) R ∧ a p ∈ ball (0 : ℝ × ℝ × ℝ) R' :=
    fun p hp => ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp,
      ball_subset_ball (min_le_right _ _) hp⟩
  have hsub : closedBall c r ⊆ U := fun p hp => by
    rw [mem_closedBall, dist_eq_norm] at hp
    show dist (l • (p - c)) 0 < δ
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hl0]
    calc l * ‖p - c‖ ≤ l * r := mul_le_mul_of_nonneg_left hp hl0.le
      _ < l * (r + 1) := by gcongr; linarith
      _ = δ := div_mul_cancel₀ δ (by linarith)
  have hfd : ∀ p v, fderiv ℝ (Φ ∘ a) p v = fderiv ℝ Φ (a p) (l • v) := fun p v => by
    have h : HasFDerivAt a (l • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
      ((hasFDerivAt_id p).sub_const c).const_smul l
    rw [((hΦd (a p)).hasFDerivAt.comp p h).fderiv]
    rfl
  have haaxis : ∀ t : ℝ, a (1 / 2, 1 / 2, t) = (0, 0, l * (t - 1 / 2)) := fun t => by
    simp [a, c]
  have hfaxis : ∀ (t : ℝ) (v : ℝ × ℝ × ℝ), fderiv ℝ (Φ ∘ a) (1 / 2, 1 / 2, t) v =
      (l * v.1) • ν (s₀ + σ * (l * (t - 1 / 2))) + (l * v.2.1) • b +
        (l * v.2.2 * σ) • deriv γ (s₀ + σ * (l * (t - 1 / 2))) := fun t v => by
    rw [hfd, haaxis, hdΦ]
    simp
  refine ⟨Φ ∘ a, U, isOpen_ball.preimage hac.continuous, hsub, hΦc.comp hac, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro p hp p' hp' h
    have h' := e.injOn (hRball _ (hball p hp).1).1.1 (hRball _ (hball p' hp').1).1.1
      (by rw [he, hstrict.toOpenPartialHomeomorph_coe]; exact h)
    exact sub_left_injective (smul_right_injective _ hl0.ne' h')
  · exact fun p hp => (hRball _ (hball p hp).1).2
  · show Φ (a _) = _
    rw [haaxis, haxis]
    simp
  · intro p hp
    refine preservesAt_space_of_det3_pos ?_
    simp only [hfd, map_smul]
    have h := (hRball _ (hball p hp).1).1.2
    rw [det3_smul_smul_smul]
    positivity
  · rintro c' q hq ⟨p, hp, h⟩
    exact hR'ball _ (hball p hp).2 (show Φ (a p) ∈ K from
      mem_of_eq_of_mem h (Or.inr (mem_iUnion.2 ⟨c', q, hq, rfl⟩)))
  intro S hS
  ext z
  constructor
  · rintro ⟨⟨r', s, hs, x, hx, y, hy, w, rfl⟩, p, hp, hpz⟩
    replace hpz : Φ (a p) = D.strand r' s := hpz
    have hK' := hR'ball _ (hball p (hS hp)).2
    by_cases hr' : r' = ρ
    swap
    · exact (hK' (hpz ▸ Or.inl (Or.inl (mem_iUnion.2 ⟨⟨r', hr'⟩, s, hs, rfl⟩)))).elim
    subst r'
    have hs' : s ∈ Ioo (s₀ - η) (s₀ + η) := by
      by_contra hs'
      exact hK' (hpz ▸ Or.inl (Or.inr ⟨s, ⟨hs, hs'⟩, rfl⟩))
    -- the point of the axis over `s`
    set t := 1 / 2 + σ * (s - s₀) / l with ht
    have e' : l * (t - 1 / 2) = σ * (s - s₀) := by rw [ht]; field_simp; ring
    have hu : s₀ + σ * (l * (t - 1 / 2)) = s := by
      rw [e']
      linear_combination (s - s₀) * hσσ
    have htb : (0, 0, l * (t - 1 / 2)) ∈ ball (0 : ℝ × ℝ × ℝ) R := by
      have hab : |σ * (s - s₀)| < R := by
        rw [abs_mul]
        have : |σ| = 1 := by rw [hσ]; cases D.graph.dir ρ <;> simp [outward]
        rw [this, one_mul, abs_lt]
        constructor <;> linarith [hs'.1, hs'.2, min_le_left R (min s₀ (1 - s₀))]
      rw [e', mem_ball, dist_zero_right]
      simpa [Prod.norm_def, Real.norm_eq_abs] using And.intro hR hab
    have hpt : a p = (0, 0, l * (t - 1 / 2)) := by
      refine e.injOn (hRball _ (hball p (hS hp)).1).1.1 (hRball _ htb).1.1 ?_
      rw [he, hstrict.toOpenPartialHomeomorph_coe, hpz, haxis, hu]
    have hp' : p = (1 / 2, 1 / 2, t) := by
      refine sub_left_injective (b := c) (smul_right_injective _ hl0.ne' ?_)
      exact hpt.trans (haaxis t).symm
    refine ⟨_, ⟨t, hp' ▸ hp, x / l, div_pos hx hl0, y / l, div_pos hy hl0, σ * w / l, rfl⟩, ?_⟩
    simp only [hfaxis, hu, mul_zero, zero_smul, add_zero, zero_add]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show Φ (a _) = D.strand ρ s
      rw [haaxis, haxis, hu]
    · rw [mul_div_cancel₀ _ hl0.ne']
    · simp only [mul_div_cancel₀ _ hl0.ne', show σ * w * σ = w by linear_combination w * hσσ]
      rfl
  · rintro ⟨_, ⟨t, htS, x, hx, y, hy, w, rfl⟩, rfl⟩
    have hs : s₀ + σ * (l * (t - 1 / 2)) ∈ Icc (0 : ℝ) 1 := by
      have hb' : a (1 / 2, 1 / 2, t) ∈ ball (0 : ℝ × ℝ × ℝ) δ := hS htS
      rw [haaxis, mem_ball, dist_eq_norm, sub_zero] at hb'
      have h3 : |σ * (l * (t - 1 / 2))| < δ := by
        rw [abs_mul]
        have : |σ| = 1 := by rw [hσ]; cases D.graph.dir ρ <;> simp [outward]
        rw [this, one_mul]
        exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hb'
      have h4 : δ ≤ min s₀ (1 - s₀) := (min_le_left _ _).trans (min_le_right _ _)
      rw [abs_lt] at h3
      constructor <;> linarith [h3.1, h3.2, min_le_left s₀ (1 - s₀), min_le_right s₀ (1 - s₀)]
    refine ⟨⟨ρ, s₀ + σ * (l * (t - 1 / 2)), hs, l * x, by positivity, l * y, by positivity,
      l * w * σ, ?_⟩, (1 / 2, 1 / 2, t), htS, rfl⟩
    simp only [hfaxis, mul_zero, zero_smul, add_zero, zero_add]
    refine Prod.ext ?_ rfl
    show Φ (a _) = _
    rw [haaxis, haxis]

end Diagram

end RibbonGraphB

end
