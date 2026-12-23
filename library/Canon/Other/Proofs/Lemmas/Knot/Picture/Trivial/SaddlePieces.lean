import Canon.Other.Proofs.Lemmas.Analysis.HyperbolaConvexity
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Branch
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.CriticalParam
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.LocalPiece

/-!
# The hyperbolas of a saddle over a small disc

Let space be parametrised immersively by the plane near a point over a place, with a projection
that collapses neither diagonal. Then each branch of a small hyperbola meets a small disc about
the place in one arc crossing the rim transversally, and the two diagonals give branches along
which the distance from the place grows.

## Main results

* `eventually_saddle_arc`;
* `LinkCobordism.exists_diagonalBranch`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

open LinkCobordism

variable {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {x : ℝ × ℝ}

/-- The projection of space to the plane. -/
private def planeMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))

private lemma planeMap_apply (v : EuclideanSpace ℝ (Fin 3)) : planeMap v = (v 0, v 1) := rfl

/-- The second derivative at a point over the place of the squared distance from it. -/
private lemma fderiv_distSq_comp (hg : ContDiffAt ℝ 2 g 0) (hg0 : (g 0 0, g 0 1) = x) :
    ContDiffAt ℝ 2 (fun y => distSq x (g y)) 0 ∧ fderiv ℝ (fun y => distSq x (g y)) 0 = 0 ∧
      ∀ v, fderiv ℝ (fderiv ℝ fun y => distSq x (g y)) 0 v v =
        2 * ((fderiv ℝ g 0 v 0) ^ 2 + (fderiv ℝ g 0 v 1) ^ 2) := by
  obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hg0
  have hev : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  set P : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj
  have hd : ∀ i : Fin 3, ∀ c : ℝ, ∀ y, DifferentiableAt ℝ g y →
      HasFDerivAt (fun y => g y i - c) ((P i).comp (fderiv ℝ g y)) y := fun i c y hy =>
    ((P i).hasFDerivAt.comp y hy.hasFDerivAt).sub_const c
  have hF : ∀ᶠ y in 𝓝 0, fderiv ℝ (fun y => distSq x (g y)) y =
      (2 * (g y 0 - x.1)) • (P 0).comp (fderiv ℝ g y) +
        (2 * (g y 1 - x.2)) • (P 1).comp (fderiv ℝ g y) := hev.mono fun y hy => by
    have hy' := hy.differentiableAt (by simp)
    have h : HasFDerivAt (fun y => distSq x (g y)) _ y :=
      ((hd 0 x.1 y hy').pow 2).fun_add ((hd 1 x.2 y hy').pow 2)
    rw [h.fderiv]
    ext <;> simp
  have h0 : DifferentiableAt ℝ g 0 := hg.differentiableAt (by simp)
  refine ⟨?_, ?_, fun v => ?_⟩
  · unfold distSq
    fun_prop
  · rw [hF.self_of_nhds, show g 0 0 - x.1 = 0 by simp [← h₀],
      show g 0 1 - x.2 = 0 by simp [← h₁]]
    simp
  · have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
      ((hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
    have hc : ∀ i : Fin 3, HasFDerivAt (fun y => (P i).comp (fderiv ℝ g y))
        (((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3)) ℝ) (P i)).comp
          (fderiv ℝ (fderiv ℝ g) 0)) 0 := fun i =>
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 3)) ℝ)
        (P i)).hasFDerivAt.comp 0 h2
    have h := ((((hd 0 x.1 0 h0).const_mul 2).smul (hc 0)).fun_add
      (((hd 1 x.2 0 h0).const_mul 2).smul (hc 1))).congr_of_eventuallyEq hF
    rw [h.fderiv]
    simp [show g 0 0 - x.1 = 0 by simp [← h₀], show g 0 1 - x.2 = 0 by simp [← h₁], P]
    ring

/-- A branch of a small hyperbola meets a small disc in one arc with transversal ends. -/
theorem eventually_saddle_arc (hg : ContDiffAt ℝ 2 g 0) (hg0 : (g 0 0, g 0 1) = x)
    (hplus : (fderiv ℝ g 0 (1, 1) 0, fderiv ℝ g 0 (1, 1) 1) ≠ 0)
    (hminus : (fderiv ℝ g 0 (1, -1) 0, fderiv ℝ g 0 (1, -1) 1) ≠ 0) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ η₀ ∈ Ioc 0 η₁, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∃ S₁ S₂ : ℝ,
      -η₀ < S₁ ∧ S₁ < 0 ∧ 0 < S₂ ∧ S₂ < η₀ ∧
      distSq x (g (√(κ + S₁ ^ 2), S₁)) = r ^ 2 ∧ distSq x (g (√(κ + S₂ ^ 2), S₂)) = r ^ 2 ∧
      {η ∈ Icc (-η₀) η₀ | distSq x (g (√(κ + η ^ 2), η)) ≤ r ^ 2} = Icc S₁ S₂ ∧
      ∀ η ∈ Ioo S₁ S₂, distSq x (g (√(κ + η ^ 2), η)) < r ^ 2 := by
  obtain ⟨hF, hD, hH⟩ := fderiv_distSq_comp hg hg0
  have hpos : ∀ v, planeMap (fderiv ℝ g 0 v) ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ fun y => distSq x (g y)) 0 v v := fun v hv => by
    rw [hH]
    rcases not_and_or.1 fun h : _ ∧ _ => hv (Prod.mk_eq_zero.2 h) with h | h
    · have : 0 < (fderiv ℝ g 0 v 0) ^ 2 := pow_two_pos_of_ne_zero h
      nlinarith [sq_nonneg (fderiv ℝ g 0 v 1)]
    · have : 0 < (fderiv ℝ g 0 v 1) ^ 2 := pow_two_pos_of_ne_zero h
      nlinarith [sq_nonneg (fderiv ℝ g 0 v 0)]
  obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hg0
  obtain ⟨η₀, hη₀, hev⟩ := eventually_hyperbola_sublevel_eq_Icc hF
    (by simp [distSq, ← h₀, ← h₁]) hD (hpos _ hplus) (hpos _ hminus) hη₁
  refine ⟨η₀, hη₀, ?_⟩
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left
      (Continuous.tendsto' (by fun_prop) 0 0 (by norm_num)) nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) => pow_pos hr 2⟩
  filter_upwards [hsq.eventually hev] with r hr
  filter_upwards [hr] with κ hκ
  obtain ⟨S₁, S₂, a₁, a₂, a₃, a₄, a₅, a₆, -, -, a₇, a₈⟩ := hκ
  exact ⟨S₁, S₂, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A line in Morse coordinates along which the time stands still gives a branch through the
critical point, arbitrarily short. -/
theorem exists_diagonalBranch {p : SpaceTime} {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {σ ρ : ℝ}
    (hf : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y) (hinj : Injective (fderiv ℝ f 0))
    (hloc : ∀ᶠ y in 𝓝 0, (f y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) ∈ T.carrier ∧
      ∀ v, v ∈ tangentSpan T.carrier (f y, p.2 + σ * y.1 ^ 2 + ρ * y.2 ^ 2) ↔
        ∃ u : ℝ × ℝ, (fderiv ℝ f y u, 2 * σ * y.1 * u.1 + 2 * ρ * y.2 * u.2) = v)
    (hσ : σ ≠ 0) (hρ : ρ = -σ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hdir : (fderiv ℝ f 0 (ε, 1) 0, fderiv ℝ f 0 (ε, 1) 1) ≠ 0) (hx : (f 0 0, f 0 1) = x)
    {W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝 0) :
    ∃ B : T.Branch x p.2, (∀ s ∈ Icc (-B.width) B.width, (ε * s, s) ∈ W) ∧
      ∀ s, B.curve s = f (ε * s, s) := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((ε * s, s) : ℝ × ℝ)) (ε, 1) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul ε).prodMk (hasDerivAt_id s)
  have hlim : Tendsto (fun s : ℝ => ((ε * s, s) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => f (ε * s, s)
  have hc : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ c s := (hlim.eventually hf).mono fun s hs =>
    ContDiffAt.comp (f := fun u : ℝ => ((ε * u, u) : ℝ × ℝ)) s hs (by fun_prop)
  have hd : ∀ᶠ s in 𝓝 0, HasDerivAt c (fderiv ℝ f (ε * s, s) (ε, 1)) s :=
    (hlim.eventually hf).mono fun s hs =>
      HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((ε * u, u) : ℝ × ℝ)) s
        (hs.differentiableAt (by simp)).hasFDerivAt (hline s)
  have hne : ∀ᶠ s in 𝓝 0, fderiv ℝ f (ε * s, s) (ε, 1) ≠ 0 := by
    have hcont : ContinuousAt (fun s : ℝ => fderiv ℝ f (ε * s, s) (ε, 1)) 0 := by
      have h : ContinuousAt (fderiv ℝ f) ((fun s : ℝ => ((ε * s, s) : ℝ × ℝ)) 0) := by
        simp only [mul_zero]
        exact ((hf.self_of_nhds.of_le (m := 1) (by simp)).fderiv_right (m := 0) le_rfl).continuousAt
      exact (ContinuousAt.comp (f := fun u : ℝ => ((ε * u, u) : ℝ × ℝ)) h (by fun_prop)).clm_apply
        continuousAt_const
    refine hcont.eventually_ne ?_
    simp only [mul_zero]
    intro h0
    have := hinj (h0.trans (map_zero _).symm)
    simp at this
  have hsign : ∀ᶠ s in 𝓝 0, s ≠ 0 → 0 < s * deriv (fun u => distSq x (c u)) s := by
    have hd2 : DifferentiableAt ℝ (fun s : ℝ => planeMap (fderiv ℝ f (ε * s, s) (ε, 1))) 0 := by
      have h : DifferentiableAt ℝ (fderiv ℝ f) ((fun s : ℝ => ((ε * s, s) : ℝ × ℝ)) 0) := by
        simp only [mul_zero]
        exact ((hf.self_of_nhds.of_le (m := 2) (by
          simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).fderiv_right (m := 1)
            le_rfl).differentiableAt (by simp)
      exact planeMap.differentiableAt.comp 0
        ((DifferentiableAt.comp (f := fun u : ℝ => ((ε * u, u) : ℝ × ℝ)) 0 h
          (hline 0).differentiableAt).clm_apply (differentiableAt_const _))
    have h := eventually_mul_radialDeriv_pos (γ := fun s => planeMap (c s) - x)
      (γ' := fun s => planeMap (fderiv ℝ f (ε * s, s) (ε, 1)))
      (hd.mono fun s hs => (planeMap.hasFDerivAt.comp_hasDerivAt s hs).sub_const x)
      hd2.hasDerivAt (by simp [c, planeMap_apply, Prod.mk_zero_zero, ← hx])
      (.inl (by simpa [Prod.mk_zero_zero, planeMap_apply] using hdir))
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h, hd] with s hs hsd hs0
    have h₁ := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      hsd).sub_const x.1).pow 2
    have h₂ := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      hsd).sub_const x.2).pow 2
    have h₃ : deriv (fun u => distSq x (c u)) s = _ := (h₁.fun_add h₂).deriv
    rw [h₃]
    have := hs hs0
    simp [planeMap_apply] at this ⊢
    linarith
  obtain ⟨V, hV, hVinj⟩ : ∃ V ∈ 𝓝 (0 : ℝ × ℝ), InjOn f V := by
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (fderiv ℝ f 0).toLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    have hc : (0 : ℝ) < (2 * ((K : ℝ) + 1))⁻¹ := by positivity
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hf.self_of_nhds.hasStrictFDerivAt (by simp)).isLittleO.def hc)
    refine ⟨Metric.ball 0 ρ, Metric.ball_mem_nhds _ hρ, fun a ha b hb hab => ?_⟩
    have h := hball (a, b) (by
      rw [show ((0 : ℝ × ℝ), (0 : ℝ × ℝ)) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (mem_ball_zero_iff.1 ha) (mem_ball_zero_iff.1 hb))
    simp only [hab, sub_self, zero_sub, norm_neg] at h
    have h' : ‖a - b‖ ≤ K * ‖fderiv ℝ f 0 (a - b)‖ := by
      have := hK.le_mul_dist (a - b) 0
      rwa [map_zero, dist_zero_right, dist_zero_right] at this
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    have := h'.trans (mul_le_mul_of_nonneg_left h K.coe_nonneg)
    rw [← mul_assoc] at this
    have hlt : (K : ℝ) * (2 * ((K : ℝ) + 1))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith [K.coe_nonneg]
    nlinarith [norm_nonneg (a - b)]
  have hoff : ∀ᶠ s in 𝓝 0, s ≠ 0 → ¬ T.IsCriticalPoint (c s, p.2) := by
    filter_upwards [hlim.eventually hloc] with s ⟨hs, hspan⟩ hs0 hcrit
    have hh : p.2 + σ * (ε * s) ^ 2 + ρ * s ^ 2 = p.2 := by
      rcases hε with rfl | rfl <;> rw [hρ] <;> ring
    simp only [hh] at hspan
    have := hcrit.2 _ ((hspan _).2 ⟨(1, 0), rfl⟩)
    simp at this
    rcases hε with rfl | rfl <;> simp [hσ, hs0] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.and (hd.and hne)).and
    ((hsign.and hoff).and ((hlim.eventually_mem (inter_mem hW hV)).and
      (hlim.eventually hloc).eventually_nhds)))
  have hin : ∀ s ∈ Icc (-(δ / 2)) (δ / 2), _ := fun s hs => hball s (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.2 hs).trans_lt (half_lt_self hδ))
  refine ⟨⟨c, δ / 2, half_pos hδ, by simp [c, shadowPoint, Prod.mk_zero_zero, ← hx],
    fun s hs => (hin s hs).1.1,
    fun s hs => (hin s hs).1.2.1.deriv ▸ (hin s hs).1.2.2, fun s hs => ?_,
    fun a ha b hb hab => ?_, fun s hs => (hin s hs).2.1.1 , fun s hs => (hin s hs).2.1.2⟩,
    fun s hs => (hin s hs).2.2.1.1, fun s => rfl⟩
  · refine (hin s hs).2.2.2.mono fun u hu => ?_
    have hh : p.2 + σ * (ε * u) ^ 2 + ρ * u ^ 2 = p.2 := by
      rcases hε with rfl | rfl <;> rw [hρ] <;> ring
    simpa [hh] using hu.1
  · exact (Prod.ext_iff.1 (hVinj (hin a ha).2.2.1.2 (hin b hb).2.2.1.2 hab)).2

end LinkCobordism

end Canon
