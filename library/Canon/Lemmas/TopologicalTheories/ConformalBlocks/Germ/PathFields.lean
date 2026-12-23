/-
Motions and fields without zero or pole at two points, with bounds uniform near a time.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathCritical
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Family
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.MotionShift

/-!
# Motions and fields near a time

Near a time of a smooth path with fixed points there are motions whose expansions have poles of
bounded order and coefficients growing at most geometrically, uniformly in time.  The quotient of
a function vanishing at the critical points of a function `g` by the differential of `g` is a
field, so functions times one such field, without zero or pole at two given points and with such
bounds, are motions of the constant paths.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_motion_bound`: the motions.
* `FarTopology.ConformalBlocks.PointedCurve.IsCriticalFrame.eventually_exists_multipliers`: the
  expansions of the quotients by the differential.
* `FarTopology.ConformalBlocks.PointedCurve.eventually_exists_unitField`: the fields.
-/

noncomputable section

open BordismB CFT Metric Set Filter
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}

/-- **Motions near a time**: their expansions have poles of bounded order and coefficients of
geometric growth, uniformly nearby. -/
theorem eventually_exists_motion_bound (hc : IsSmoothPath c) (s₀ : ℝ) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀, ∃ V ℓ, IsMotion c s V ℓ ∧
      (∀ i, ∀ j < -(n : ℤ), (ℓ i).coeff j = 0) ∧
      ∀ i (j : ℤ), ‖(ℓ i).coeff j‖ ≤ M * R ^ j.natAbs := by
  have hc' := isSmoothFamily_iff_isSmoothPath.2 hc
  obtain ⟨κ, _, J, N, M', g, x, e, F, hsJ, -, h⟩ :=
    hc'.exists_isCriticalFrame s₀ (hc'.exists_functionFamily_eq s₀) 0
  obtain ⟨ℓ, hV, -, -, hQ⟩ := h.exists_motion_series hc'
  choose r Q hr hQs hQd hQe using hQ 1
  choose M R hM hR hev using fun i =>
    eventually_norm_coeff_le h.isOpen hsJ (hr i) (hQs i).continuousOn (hQd i) (hQe i)
  have hMi : ∀ i, M i ≤ ∑ i, M i := fun i =>
    Finset.single_le_sum (fun i _ => hM i) (Finset.mem_univ i)
  have hRi : ∀ i, R i ≤ 1 + ∑ i, R i := fun i =>
    (Finset.single_le_sum (fun i _ => zero_le_one.trans (hR i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨Finset.univ.sup M', ∑ i, M i, 1 + ∑ i, R i, Finset.sum_nonneg fun i _ => hM i,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hR i)), ?_⟩
  filter_upwards [h.isOpen.eventually_mem hsJ, eventually_all.2 hev] with s hs he
  obtain ⟨V, hmot⟩ := hV s hs 1
  have hmot' : IsMotion c (0 + s) V (ℓ s 1) :=
    IsMotion.of_shift (by simpa only [smul_eq_mul, mul_one, add_comm s] using hmot)
  rw [zero_add] at hmot'
  refine ⟨V, ℓ s 1, hmot', fun i j hj => (he i).1 j (lt_of_lt_of_le hj ?_), fun i j =>
    ((he i).2 j).trans (mul_le_mul (hMi i) (pow_le_pow_left₀ (zero_le_one.trans (hR i)) (hRi i) _)
      (pow_nonneg (zero_le_one.trans (hR i)) _) (Finset.sum_nonneg fun i _ => hM i))⟩
  have := Finset.le_sup (f := M') (Finset.mem_univ i)
  omega

/-- **Quotients by the differential**: near a time there are series of zeros of order exactly one
above the poles of the function of a frame, of geometric growth, whose products with the
expansions of the functions vanishing at its critical points are fields of the constant paths. -/
theorem IsCriticalFrame.eventually_exists_multipliers (hc : IsSmoothFamily c) {κ : Type*}
    [Fintype κ] {J : Set ℝ} {N M' : PointIndex S m → ℕ} {g : ℝ → S.surface.carrier → ℂ}
    {x : κ → ℝ → S.surface.carrier} {e : κ → OpenPartialHomeomorph S.surface.carrier ℂ}
    {F : κ → ℝ → S.surface.carrier → ℂ} (h : IsCriticalFrame c J N M' g x e F) {s₀ : ℝ}
    (hs₀ : s₀ ∈ J) :
    ∃ (M R α : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ 0 < α ∧ ∀ᶠ s in 𝓝 s₀,
      ∃ μ : PointIndex S m → LaurentSeries ℂ,
        (∀ i, ∀ j < ((N i + 1 : ℕ) : ℤ), (μ i).coeff j = 0) ∧
        (∀ i (j : ℤ), ‖(μ i).coeff j‖ ≤ M * R ^ j.natAbs) ∧
        (∀ i, α ≤ ‖(μ i).coeff ((N i + 1 : ℕ) : ℤ)‖) ∧
        ∀ φ f : markedFunctions (c s).insertion, (∀ y, φ.1 (x y s) = 0) →
          ∃ V, IsMotion (fun _ => c s) 0 V (expansionHom (c s).insertion f *
            (expansionHom (c s).insertion φ * μ)) := by
  classical
  have hJ := h.isOpen
  choose r H Kg hr hH hHd hK' hKd hK0 hread using h.exists_reading
  have hQd : ∀ i, ∀ s ∈ J, DifferentiableOn ℂ (fun z => (Kg i (s, z))⁻¹) (ball 0 (r i)) :=
    fun i s hs => (hKd i s hs).inv fun z hz => hK0 i _ ⟨hs, hz⟩
  choose u hu hue using fun i => exists_seriesFamily_div_pow (Q := fun a => (Kg i a)⁻¹) hJ (hr i)
    ((hK' i).inv (hK0 i)) (hQd i) 0
  choose Mu Ru hMu hRu hev using fun i => eventually_norm_coeff_le (Q := fun a => (Kg i a)⁻¹) hJ
    hs₀ (hr i) ((hK' i).inv (hK0 i)).continuousOn (hQd i) (hue i)
  have hu0 : ∀ i, ∀ s ∈ J, ∀ j < (0 : ℤ), (u i s).coeff j = 0 := fun i s hs j hj =>
    coeff_eq_zero_of_isExpansionAtZero_div_pow
      ((hQd i s hs).analyticAt (ball_mem_nhds 0 (hr i))) (hue i s hs) (by simpa using hj)
  have hune : ∀ i, (u i s₀).coeff 0 ≠ 0 := fun i h0 => by
    obtain ⟨dK, hdK, hdK0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt
      ((hKd i s₀ hs₀).analyticAt (ball_mem_nhds 0 (hr i)))
    have h1 : u i s₀ * dK = HahnSeries.single 0 1 := ((hue i s₀ hs₀).mul_series hdK).eq_series
      ((LaurentSeries.isExpansionAtZero_monomial 0 1).of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr i))] with z hz
        simp [inv_mul_cancel₀ (hK0 i (s₀, z) ⟨hs₀, hz⟩)]))
    have h2 := congrArg (fun f : LaurentSeries ℂ => f.coeff 0) h1
    simp [coeff_mul_eq_sum (hu0 i s₀ hs₀) hdK0, h0] at h2
  obtain ⟨α, hα, hαi⟩ : ∃ α, 0 < α ∧ ∀ i, α < ‖(u i s₀).coeff 0‖ := by
    obtain ⟨α, hα1, hα2⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
      (eventually_lt_nhds (norm_pos_iff.2 (hune i))).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioi 0 ∧ ∀ i, α < ‖(u i s₀).coeff 0‖).exists
    exact ⟨α, hα1, hα2⟩
  set E : ℕ := Finset.univ.sup N + 1
  set R : ℝ := 1 + ∑ i, Ru i
  have hR : 1 ≤ R :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hRu i))
  have hS : 0 ≤ ∑ i, Mu i := Finset.sum_nonneg fun i _ => hMu i
  refine ⟨(∑ i, Mu i) * R ^ E, R, α, by positivity, hR, hα, ?_⟩
  filter_upwards [hJ.eventually_mem hs₀, eventually_all.2 hev, eventually_all.2 fun i =>
    (((hu i).1 0).continuousOn.continuousAt (hJ.mem_nhds hs₀)).norm.eventually_const_le (hαi i)]
    with s hs hus hαs
  refine ⟨fun i => HahnSeries.single ((N i + 1 : ℕ) : ℤ) (1 : ℂ) * u i s, fun i j hj => ?_,
    fun i j => ?_, fun i => ?_, fun φ f hφ => ?_⟩
  · rw [HahnSeries.coeff_single_mul, one_mul]
    exact hu0 i s hs _ (by omega)
  · rw [HahnSeries.coeff_single_mul, one_mul]
    refine ((hus i).2 _).trans ?_
    have hE : N i + 1 ≤ E := Nat.succ_le_succ (Finset.le_sup (f := N) (Finset.mem_univ i))
    have hRi : Ru i ≤ R :=
      (Finset.single_le_sum (fun i _ => zero_le_one.trans (hRu i)) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    calc Mu i * Ru i ^ (j - ((N i + 1 : ℕ) : ℤ)).natAbs
        ≤ (∑ i, Mu i) * R ^ (j - ((N i + 1 : ℕ) : ℤ)).natAbs :=
          mul_le_mul (Finset.single_le_sum (fun i _ => hMu i) (Finset.mem_univ i))
            (pow_le_pow_left₀ (zero_le_one.trans (hRu i)) hRi _)
            (pow_nonneg (zero_le_one.trans (hRu i)) _) hS
      _ ≤ (∑ i, Mu i) * R ^ (E + j.natAbs) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) hS
      _ = (∑ i, Mu i) * R ^ E * R ^ j.natAbs := by rw [pow_add]; ring
  · rw [HahnSeries.coeff_single_mul, one_mul, sub_self]
    exact hαs i
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun w : ℝ × S.surface.carrier => (s, w.2)) := contMDiff_const.prodMk contMDiff_snd
  refine exists_isMotion_of_function (c := fun _ : ℝ => c s)
    (isSmoothFamily_iff_isSmoothPath.1 (hc.comp contDiff_const)) (t := 0) (g := fun _ => g s)
    (O := {w : ℝ × S.surface.carrier | w.2 ∉ range (c s).point})
    ((finite_range (c s).point).isClosed.isOpen_compl.preimage continuous_snd) (fun y hy => hy)
    (h.isFunctionFamily.contMDiffOn.comp hmap.contMDiffOn fun w hw => ⟨hs, hw⟩)
    (fun _ y hy => h.isFunctionFamily.isHolomorphicOn s hs y hy)
    (φ := fun y => f.1 y * φ.1 y) (fun y hy => (f.2.1 y hy).mul (φ.2.1 y hy))
    (fun y hy hb => ?_) fun i => ?_
  · obtain ⟨y', rfl⟩ := h.exists_eq s hs y hy hb
    refine ⟨?_, e y', (h.critical_mem y' s hs).2, (h.contMDiffOn_chart y').1,
      (h.contMDiffOn_chart y').2, h.isBigO y' s hs⟩
    simp [hφ]
  · set G : ℝ × ℂ → ℂ := fun w => H i (s, w.2) / w.2 ^ N i
    have hd : ∀ z ∈ ball (0 : ℂ) (r i), z ≠ 0 →
        DifferentiableAt ℂ (fun u => H i (s, u) / u ^ N i) z := fun z hz hz0 =>
      ((hHd i s hs).differentiableAt (isOpen_ball.mem_nhds hz)).fun_div (differentiableAt_pow _)
        (pow_ne_zero _ hz0)
    have hG : ∀ z ∈ ball (0 : ℂ) (r i), z ≠ 0 → DifferentiableAt ℝ G (0, z) := fun z hz hz0 =>
      DifferentiableAt.comp ((0 : ℝ), z) (g := fun u => H i (s, u) / u ^ N i) (f := Prod.snd)
        ((hd z hz hz0).restrictScalars ℝ) differentiableAt_snd
    refine ⟨r i, hr i, univ, univ_mem, G, fun z hz hz0 => ?_,
      fun _ _ z hz hz0 => (hread i s hs z hz hz0).1, ?_⟩
    · obtain ⟨-, hder, hnot, -⟩ := hread i s hs z hz hz0
      refine ⟨hG z hz hz0, hd z hz hz0, ?_, hnot⟩
      show deriv (fun u => H i (s, u) / u ^ N i) z ≠ 0
      rw [hder]
      exact div_ne_zero (hK0 i _ ⟨hs, hz⟩) (pow_ne_zero _ hz0)
    · refine ((isExpansionAtZero_expansionHom (c s).insertion f i).mul_series
        ((isExpansionAtZero_expansionHom (c s).insertion φ i).mul_series
          ((LaurentSeries.isExpansionAtZero_monomial ((N i + 1 : ℕ) : ℤ) (1 : ℂ)).mul_series
            (hue i s hs)))).of_eventuallyEq ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (hr i)), self_mem_nhdsWithin]
        with z hz (hz0 : z ≠ 0)
      have htime : fderiv ℝ G (0, z) (1, 0) = 0 :=
        ((hG z hz hz0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun τ : ℝ => (τ, z))
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))).unique
          (hasDerivAt_const (0 : ℝ) (H i (s, z) / z ^ N i))
      rw [htime, sub_zero,
        show deriv (fun u => G (0, u)) z = _ from (hread i s hs z hz hz0).2.1,
        div_div_eq_mul_div, div_eq_mul_inv]
      show f.1 _ * (φ.1 _ * (1 * z ^ ((N i + 1 : ℕ) : ℤ) * ((Kg i (s, z))⁻¹ / z ^ 0))) = _
      rw [zpow_natCast, pow_zero, div_one, one_mul]
      simp only [coordInv]
      ring

/-- **Fields near a time**: a field without zero or pole at the two branches, with bounds uniform
nearby, which times every function with poles at the points is a motion of the constant path. -/
theorem eventually_exists_unitField (hc : IsSmoothPath c) (hpt : ∀ s, (c s).point = (c 0).point)
    {p q : S.points} (hpq : p ≠ q)
    (hp : ∀ x, ∃ k, (c 0).point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (s₀ : ℝ) {ρ : ℝ} {K : Set S.surface.carrier} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hK : IsCompact K)
    (hKp : ∀ i, (c s₀).point i ∉ K)
    (hev : ∀ᶠ s in 𝓝 s₀,
      IsDiscRadius (c s).insertion ρ ∧ discExterior (c s).insertion ρ ⊆ K) :
    ∃ (n : ℕ) (M R : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ ∀ᶠ s in 𝓝 s₀,
      ∃ (v : PointIndex S m → LaurentSeries ℂ) (w : Bool → LaurentSeries ℂ),
        IsUnitField p q n M R v w ∧ ∀ (f : markedFunctions (c s).insertion) (t : ℝ),
          ∃ V, IsMotion (fun _ => c s) t V (expansionHom (c s).insertion f * v) := by
  obtain ⟨κ, _, J, N, M', g, x, e, F, hs₀, h, L, A, α, hA, hα, hφev⟩ :=
    eventually_exists_vanishing hc hpt hpq hp s₀ hK hKp
  obtain ⟨Mμ, Rμ, β, hMμ, hRμ, hβ, hμev⟩ :=
    h.eventually_exists_multipliers (isSmoothFamily_iff_isSmoothPath.2 hc) hs₀
  set R₁ : ℝ := max ρ⁻¹ Rμ
  have hR₁ : 1 ≤ R₁ := hRμ.trans (le_max_right _ _)
  set M : ℝ := A * Mμ * ((L + 0 + 1 : ℕ) : ℝ) * R₁ ^ (2 * (L + 0))
  have hM : 0 ≤ M := by positivity
  have hαβ : 0 < α * β := mul_pos hα hβ
  have hx1 : 1 ≤ 1 + M / (α * β) := le_add_of_nonneg_right (div_nonneg hM hαβ.le)
  refine ⟨L, max M (α * β)⁻¹, (1 + M / (α * β)) * (2 * R₁), le_max_of_le_left hM,
    one_le_mul_of_one_le_of_one_le hx1 (by linarith), ?_⟩
  filter_upwards [hφev, hμev, hev] with s ⟨φ, hφ0, hφlow, hφbr, hφα, hφb⟩
    ⟨μ, hμ0, hμb, hμα, hmot⟩ hdisc
  let br : Bool → PointIndex S m := fun b => Sum.inl (cond b q p)
  set v : PointIndex S m → LaurentSeries ℂ := expansionHom (c s).insertion φ * μ
  have hφg : ∀ i (j : ℤ), ‖(expansionHom (c s).insertion φ i).coeff j‖ ≤ A * R₁ ^ j.natAbs :=
    fun i j => by
      refine (norm_coeff_expansionHom_le hdisc.1 (fun y hy => hφb y (hdisc.2 hy)) le_rfl
        (by linarith) i j).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rcases Int.natAbs_eq j with hj | hj
      · rw [hj, zpow_neg, zpow_natCast, Int.natAbs_natCast, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.2 hρ.le) (le_max_left _ _) _
      · rw [hj, neg_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
        exact pow_le_pow_left₀ hρ.le (hρ1.trans hR₁) _
  have hvg : ∀ i (j : ℤ), ‖(v i).coeff j‖ ≤ M * (2 * R₁) ^ j.natAbs := fun i j =>
    LaurentSeries.norm_coeff_mul_le (b := 0) hR₁ (hφlow i)
      (fun j hj => hμ0 i j (by omega)) (hφg i)
      (fun j => (hμb i j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hRμ) (le_max_right _ _) _) hMμ)) j
  have hvreg : ∀ b, ∀ j < (0 : ℤ), (v (br b)).coeff j = 0 := fun b j hj =>
    LaurentSeries.coeff_mul_eq_zero_of_lt (hφbr b) (hμ0 (br b)) (by simp only [br]; omega)
  have hv0 : ∀ b, α * β ≤ ‖(v (br b)).coeff 0‖ := fun b => by
    simp only [v, Pi.mul_apply]
    rw [coeff_mul_eq_sum (hφbr b) (hμ0 (br b)), zero_sub, Finset.Icc_self, Finset.sum_singleton,
      norm_mul, zero_sub, neg_neg]
    exact mul_le_mul (hφα b) (hμα _) hβ.le (norm_nonneg _)
  have hw : ∀ b, (v (br b))⁻¹ * v (br b) = 1 ∧
      (∀ j < (0 : ℤ), (v (br b))⁻¹.coeff j = 0) ∧
      ∀ j : ℕ, ‖(v (br b))⁻¹.coeff (j : ℤ)‖ ≤
        (α * β)⁻¹ * ((1 + M / (α * β)) * (2 * R₁)) ^ j := fun b =>
    LaurentSeries.norm_coeff_inv_le (by linarith) hαβ (hvreg b) (hv0 b)
      fun j => by simpa using hvg (br b) (j : ℤ)
  refine ⟨v, fun b => (v (br b))⁻¹, ⟨fun i j hj => ?_, hvreg, fun b => (hw b).2.1,
    fun b => (hw b).1, fun i j => ?_, fun b j => ((hw b).2.2 j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩, fun f t => ?_⟩
  · exact LaurentSeries.coeff_mul_eq_zero_of_lt (b := 0) (hφlow i)
      (fun j hj => hμ0 i j (by omega)) (by omega)
  · exact (hvg i j).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hx1) _) (by positivity)
      (le_max_of_le_left hM))
  · obtain ⟨V, hV⟩ := hmot φ f hφ0
    exact ⟨V, by simpa using IsMotion.of_shift (c := fun _ : ℝ => c s) (a := t) hV⟩

end FarTopology.ConformalBlocks.PointedCurve

end
