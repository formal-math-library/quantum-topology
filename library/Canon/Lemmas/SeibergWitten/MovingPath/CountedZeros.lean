/-
The points of a surface are limits of the zeros of solutions that count one across it.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.BallSection
import Canon.Lemmas.SeibergWitten.MovingPath.DiscCount

/-!
# Zeros near each point of a surface

Let the zeros of solutions of the Seiberg-Witten equations tend to a surface, and let them count one
on discs across it. Then there are zeros near each point of the surface.

## Main result

* `SeibergWitten.MovingPath.CountsOneOver.eventually_exists_mem_zeroSet`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold Metric Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

/-- A function on the disc that turns along the boundary has a zero. -/
private theorem exists_eq_zero_of_hasWinding {w : ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 1))
    {k : ℤ} (hk : k ≠ 0) (h : HasWinding (fun t => w (exp (2 * Real.pi * t * I))) 1 k) :
    ∃ x ∈ closedBall (0 : ℂ) 1, w x = 0 := by
  by_contra! h0
  have h1 (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ) :
      a * exp (2 * Real.pi * t * I) ∈ closedBall (0 : ℂ) 1 := by
    have h2 := norm_exp_ofReal_mul_I (2 * Real.pi * t)
    push_cast at h2
    rw [mem_closedBall_zero_iff, norm_mul, h2, norm_real, Real.norm_of_nonneg ha.1, mul_one]
    exact ha.2
  let F (p : ℝ × ℝ) : ℂ := w (p.1 * exp (2 * Real.pi * p.2 * I))
  have h3 : ContinuousOn F (Icc 0 1 ×ˢ univ) :=
    hw.comp (f := fun p : ℝ × ℝ => (p.1 : ℂ) * exp (2 * Real.pi * p.2 * I)) (by fun_prop)
      fun p hp => h1 p.1 hp.1 p.2
  have h4 : HasWinding (fun t => F (0, t)) 1 k :=
    .of_isPreconnected isPreconnected_Icc h3 (fun a ha t => h0 _ (h1 a ha t)) one_pos
      (fun a _ t => by simp [F, mul_add, add_mul, exp_add]) (right_mem_Icc.2 zero_le_one)
      (left_mem_Icc.2 zero_le_one) (by simpa [F] using h)
  refine hk (h4.unique ?_)
  simpa [F, exp_log (h0 0 (mem_closedBall_self zero_le_one))] using
    hasWinding_exp (T := 1) (continuous_const (y := log (w 0))) rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)}
  {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
  (hz : HaveBoundsOver he u r W d O z) {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}

include hdir hn hκ hr hz

/-- **Zeros near each point of a surface**, if the zeros of the solutions tend to the surface and
count one across it. -/
theorem CountsOneOver.eventually_exists_mem_zeroSet (hS : IsSteadySurface he d S O d' L) {j : ι}
    (hc : CountsOneOver he u r W d S O (z j)) (h0 : ∀ A, IsCompact A → A ⊆ O → ∀ η > 0,
      ∀ᶠ n in atTop, IsNearOver κ A η (zeroSet he u (W n) (z j n)) S)
    {p : ℝ × Y} (hp : p ∈ S) (hpO : p.2 ∈ O) {U : Set (ℝ × Y)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ n in atTop, ∃ q ∈ U, q ∈ zeroSet he u (W n) (z j n) := by
  obtain ⟨K, A, hA, hAO, hchart⟩ := hS.exists_isAxisChart {p.2} isCompact_singleton
    (singleton_subset_iff.2 hpO)
  obtain ⟨Ψ, J, rfl, hΨ, hΨA⟩ := hchart p hp rfl
  obtain ⟨A₁, C, hA₁, hA₁O, hC, hsmall⟩ := hz.exists_norm_snd_le hdir hn hκ hr hA hS.isOpen hAO K
  obtain ⟨D, hD⟩ := hz A hA hAO
  -- the disc of the points that are in `U`
  obtain ⟨δ, hδ, hδ1, hδU⟩ : ∃ δ > 0, δ < 1 ∧ ∀ x : ℂ, ‖x‖ ≤ δ → Ψ (0, x) ∈ U := by
    have h1 : ContinuousAt (fun x : ℂ => Ψ (0, x)) 0 :=
      ContinuousAt.comp (f := fun x : ℂ => ((0 : ℂ), x)) (hΨ.contMDiffOn.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (by simp))) (by fun_prop)
    obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.preimage_mem_nhds hU)
    exact ⟨min δ (1 / 2), by positivity, by linarith [min_le_right δ (1 / 2)],
      fun x hx => h2 (mem_closedBall_zero_iff.2 (hx.trans (min_le_left _ _)))⟩
  obtain ⟨η, hη, hηδ⟩ : ∃ η > 0, C * η = δ / 3 :=
    ⟨δ / 3 / C, by positivity, mul_div_cancel₀ _ hC.ne'⟩
  filter_upwards [hsmall, hD, h0 A₁ hA₁ hA₁O η hη, hr.eventually_gt_atTop 0, hc A K hA hAO,
    hz.eventually_exists_isUnitSection hdir hn hr hA hAO hΨ.toIsFieldChart hΨA,
    (Real.tendsto_sqrt_atTop.comp hr).eventually_gt_atTop (3 * C / δ)]
    with n h1 h2 h3 hr0 h4 h5 hr1
  obtain ⟨l, v, hlv, hD⟩ := h2
  obtain ⟨q, hq⟩ := h5
  have hR : 0 < √(r n) := Real.sqrt_pos.2 hr0
  have hCδ : C * (η + 1 / √(r n)) < δ := by
    rw [Function.comp_apply, div_lt_iff₀ hδ] at hr1
    have h6 : C * (1 / √(r n)) < δ / 3 := by
      rw [mul_one_div, div_lt_iff₀ hR]
      linarith
    linarith
  set z' : ℝ → MonopoleFloer.Field Y := fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2) with hz'
  have hb (x : ℂ) (hx : ‖x‖ ≤ 1) : ((0 : ℂ), x) ∈ closedBall (0 : ℂ × ℂ) 1 := by simpa using hx
  have hb2 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  -- the length of the coordinate
  have hlen (p : ℂ × ℂ) (hp : p ∈ ball 0 2) :
      0 < fieldLength (r n) (W n) (Ψ p).1 (Ψ p).2 ∧
        ‖fieldCoordinate he u (fieldLength (r n) (W n)) z' Ψ q p‖ =
          ‖alphaField he u (fieldDirection (W n)) z' (Ψ p).1 (Ψ p).2‖ /
            √(fieldLength (r n) (W n) (Ψ p).1 (Ψ p).2) := by
    obtain ⟨h6, h7, -⟩ := hlv (Ψ p).1 (Ψ p).2 (hΨA hp).2
    have h8 := h7.eventually_dotProduct_self.self_of_nhds
    refine ⟨(fieldLength_eq hr0 h7.length_bounds.2.1.le h8 h6).symm ▸ h7.length_bounds.2.1,
      norm_fieldCoordinate hn ?_ (hq.2 p hp).1 (hq.2 p hp).2⟩
    rwa [fieldDirection_eq (mul_pos hr0 h7.length_bounds.2.1) h8 h6]
  have hsm (x : ℂ) (hx : ‖x‖ ≤ 1)
      (h : ‖fieldCoordinate he u (fieldLength (r n) (W n)) z' Ψ q (0, x)‖ ^ 2 < 3 / 4) :
      ‖x‖ < δ := by
    obtain ⟨h6, h7⟩ := hlen _ (hb2 (hb x hx))
    rw [h7, div_pow, Real.sq_sqrt h6.le, div_lt_iff₀ h6] at h
    exact (h1 j η S d Ψ J (by linarith) h3 hΨ hΨA _ (hb x hx) h).trans_lt hCδ
  obtain ⟨hw, hk⟩ := exists_hasWinding_discCount (D := D) hdir hr0
    (fun t y hy => ⟨(hlv t y hy).1, (hlv t y hy).2.1⟩)
    ((hD j).1 0 _ (hΨA (mem_ball_self two_pos)).2).smooth hΨ.contMDiffOn hΨA hq
  obtain ⟨k, hk, hk1⟩ := hk fun x hx => by
    by_contra! h6
    exact (hsm x hx.le h6).not_ge (hx ▸ hδ1.le)
  have hk0 : k = 1 := by
    rw [h4 Ψ J q hΨ hΨA hq] at hk1
    exact_mod_cast hk1.symm
  obtain ⟨x, hx, hx0⟩ := exists_eq_zero_of_hasWinding
    (hw.comp (f := fun x : ℂ => ((0 : ℂ), x)) (by fun_prop) fun x hx =>
      hb2 (hb x (mem_closedBall_zero_iff.1 hx))) (hk0 ▸ one_ne_zero) hk
  rw [mem_closedBall_zero_iff] at hx
  have hx0' : fieldCoordinate he u (fieldLength (r n) (W n)) z' Ψ q (0, x) = 0 := hx0
  refine ⟨_, hδU x (hsm x hx (by rw [hx0']; norm_num)).le, ?_⟩
  obtain ⟨h6, h7⟩ := hlen _ (hb2 (hb x hx))
  rw [hx0', norm_zero, eq_comm, div_eq_zero_iff, or_iff_left (Real.sqrt_pos.2 h6).ne',
    norm_eq_zero, hz', (alphaField_smul _).1, smul_eq_zero_iff_right (inv_ne_zero hR.ne')] at h7
  exact h7

end SeibergWitten.MovingPath
