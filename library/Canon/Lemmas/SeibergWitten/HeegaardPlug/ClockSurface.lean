/-
Sections along surfaces that move with a clock.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.GivenEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff

/-!
# Surfaces that move with a clock

For each place and each speed there is a unit field, and at each place there is a closed set. A
clock leads from place to place. So it gives a moving field, and a moving surface. If the surface
that rests at one of the places has a section, then the surfaces of all slow clocks have sections:
one comes from this place to the beginning of the clock, and then one follows it.

## Main definition

* `SeibergWitten.VortexEnd.IsSlowClock`: slow clocks.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_clock`
-/

open Complex Filter Manifold SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- A clock with values in `[0, 1]` that comes to rest at both ends, and has at most the speed
`κ`. -/
structure IsSlowClock (κ : ℝ) (c : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ c
  hasCompactSupport : HasCompactSupport (deriv c)
  mem_Icc (t : ℝ) : c t ∈ Icc 0 1
  abs_deriv_le (t : ℝ) : |deriv c t| ≤ κ

/-- A slow clock leads from each place to each other one. -/
theorem exists_isSlowClock {κ s s' : ℝ} (hκ : 0 < κ) (hs : s ∈ Icc 0 1) (hs' : s' ∈ Icc 0 1) :
    ∃ c, IsSlowClock κ c ∧ ∃ b, (∀ t ≤ -b, c t = s) ∧ ∀ t ≥ b, c t = s' := by
  obtain ⟨θ, hθ, hθ1, hθs, h0, h1⟩ := exists_timeStep one_ne_zero (zero_lt_one (α := ℝ))
  obtain ⟨M, hM⟩ :=
    (contDiff_infty_iff_deriv.1 hθ).2.continuous.bounded_above_of_compact_support hθs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let δ := κ / (M + 1)
  have hδ : 0 < δ := by positivity
  have h2 (t : ℝ) : HasDerivAt (fun t => s + (s' - s) * θ (δ * t))
      ((s' - s) * δ * deriv θ (δ * t)) t := by
    have h2 := ((hθ.differentiable (by simp) (δ * t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul δ)).const_mul (s' - s)
    refine (h2.const_add s).congr_deriv ?_
    rw [mul_one]
    ring
  refine ⟨fun t => s + (s' - s) * θ (δ * t), ⟨by fun_prop, ?_, fun t => ?_, fun t => ?_⟩, δ⁻¹,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [funext fun t => (h2 t).deriv]
    exact (hθs.comp_isClosedEmbedding (Homeomorph.mulLeft₀ δ hδ.ne').isClosedEmbedding).mul_left
  · obtain ⟨h3, h4⟩ := hθ1 (δ * t)
    constructor <;> nlinarith [hs.1, hs.2, hs'.1, hs'.2]
  · have h3 : |s' - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2, hs'.1], by linarith [hs.1, hs'.2]⟩
    rw [(h2 t).deriv, abs_mul, abs_mul, abs_of_pos hδ]
    calc |s' - s| * δ * |deriv θ (δ * t)| ≤ 1 * δ * M :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hδ.le) (hM _) (abs_nonneg _) (by positivity)
      _ = κ * (M / (M + 1)) := by simp only [δ]; ring
      _ ≤ κ := mul_le_of_le_one_right hκ.le (div_le_one_of_le₀ (by linarith) (by linarith))
  · have h3 : δ * t ≤ δ * -δ⁻¹ := mul_le_mul_of_nonneg_left ht hδ.le
    rw [mul_neg, mul_inv_cancel₀ hδ.ne'] at h3
    simp [h0 (δ * t) (by linarith)]
  · have h3 : δ * δ⁻¹ ≤ δ * t := mul_le_mul_of_nonneg_left ht hδ.le
    rw [mul_inv_cancel₀ hδ.ne'] at h3
    simp [h1 (δ * t) (by linarith)]

/-- A slow clock has a beginning and an end. -/
theorem IsSlowClock.exists_eq {κ : ℝ} {c : ℝ → ℝ} (h : IsSlowClock κ c) :
    ∃ b, (∀ t ≤ -b, c t = c (-b)) ∧ ∀ t ≥ b, c t = c b := by
  obtain ⟨r, hr⟩ := h.hasCompactSupport.isCompact.isBounded.subset_ball 0
  have h0 (t : ℝ) (ht : r ≤ |t|) : deriv c t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h1 => (mem_ball_zero_iff.1 (hr h1)).not_ge ht
  have hd : Differentiable ℝ c := h.contDiff.differentiable (by simp)
  refine ⟨r + 1, fun t ht => ?_, fun t ht => ?_⟩
  · exact isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio hd.differentiableOn
      (fun t (ht : t < -r) => h0 t (by linarith [neg_le_abs t])) (show t < -r by linarith)
      (show -(r + 1) < -r by linarith)
  · exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hd.differentiableOn
      (fun t (ht : r < t) => h0 t (by linarith [le_abs_self t])) (show r < t by linarith)
      (show r < r + 1 by linarith)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} [Finite J] {N : StillSet he u J} {ι : Type*}
  [Finite ι] {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V O : Set Y} {L : ℝ → Set Y}
  {v : ℝ → ℝ → Y → Fin 3 → ℝ} {μ : ℝ → ℝ → Y → ℝ} {x : Y → ℍ[ℝ]} {s₁ κ : ℝ}

omit [T2Space Y] [CompactSpace Y] [Finite ι] in
/-- Sections near a point do not depend on the radius of the tubes. -/
theorem isMovingSectionAt_shrink {S : Set (ℝ × Y)} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    {p : ℝ × Y} (h : IsMovingSectionAt he u T k S v σ p) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hrT : ∀ i, r i ≤ (T i).radius) :
    IsMovingSectionAt he u (fun i => (T i).shrink (hr i) (hrT i)) k S v σ p :=
  ⟨h.eventually_contMDiffAt, h.eventually_imQ_mul, h.eventually_eq_zero_iff, h.eventually_defect,
    h.exists_ne_zero, h.exists_eq⟩

/-- **The surfaces of slow clocks** have sections, if the surface that rests at the place `s₁` has
one. On a closed set `K` where nothing moves all of them are this one. -/
theorem StillSet.HasSurface.exists_clock
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface (fun _ => v s₁ 0) (fun _ => μ s₁ 0) T k k k ν V (univ ×ˢ L s₁)
      (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => x) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hρT : ∀ i, ρ i ≤ (T i).radius) (hρ2 : ∀ i, ρ i ≤ (T i).radius / 2)
    (h' : N.HasSurface (fun _ => v s₁ 0) (fun _ => μ s₁ 0)
      (fun i => (T i).shrink (hρ i) (hρT i)) k k k ν V (univ ×ˢ L s₁)
      (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ => x) {d : ι → ℤ}
    (hxT : ∀ i p, ‖p.2‖ < (T i).radius →
      x (T i p) = orbitSpinor (exp (2 * Real.pi * I * d i * p.1 / (T i).period) * p.2 ^ k i))
    (hκ : 0 < κ) (hs₁ : s₁ ∈ Icc 0 1) (hO : IsOpen O) (hNO : N.carrier ∪ N.domain ⊆ O)
    {K : Set Y} (hK : IsClosed K) (hKO : K ⊆ O) (hOT : ∀ i, Disjoint O ((T i).image (T i).radius))
    (hL : ∀ s, IsClosed (L s)) (hLO : ∀ s, ∀ y ∈ O, y ∈ L s ↔ y ∈ L s₁)
    (hLT : ∀ s i, Disjoint (L s) ((T i).image (T i).radius))
    (hμ : ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ κ → ∀ y, c ≤ μ s r y)
    (hvO : ∀ s r, ∀ y ∈ O, v s r y = v s₁ 0 y ∧ μ s r y = μ s₁ 0 y)
    (hvT : ∀ s r i (p : ℝ × ℂ), ‖p.2‖ < (T i).radius →
      v s r (T i p) = ![1, 0, 0] ∧ μ s r (T i p) = 1)
    (hc : ∀ c, IsSlowClock κ c → IsSteady e (fun t => v (c t) (deriv c t)) ∧
      IsSteady e (fun t => μ (c t) (deriv c t)) ∧
      (∀ t y, v (c t) (deriv c t) y ⬝ᵥ v (c t) (deriv c t) y = 1) ∧
      ∀ p : ℝ × Y, p.2 ∉ V → (∃ τ, IsMovingSectionAt he u T k {p | p.2 ∈ L (c p.1)}
        (fun t => v (c t) (deriv c t)) τ p) ∧ (p.2 ∈ L (c p.1) → μ (c p.1) (deriv c p.1) p.2 = 1 ∧
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
            (fun q : ℝ × Y => μ (c q.1) (deriv c q.1) q.2) p = 0)) {c : ℝ → ℝ}
    (hcc : IsSlowClock κ c) :
    ∃ σ, N.HasSurface (fun t => v (c t) (deriv c t)) (fun t => μ (c t) (deriv c t))
      (fun i => (T i).shrink (hρ i) (hρT i)) k k k ν V {p | p.2 ∈ L (c p.1)} (fun _ _ _ => 0)
      (fun _ _ _ => 0) σ ∧ ∀ᶠ y in 𝓝ˢ K, ∀ t, σ t y = x y := by
  have h0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  -- the speed at the ends of a clock
  have hbot {c : ℝ → ℝ} {b s : ℝ} (h1 : ∀ t ≤ -b, c t = s) :
      ∀ᶠ t in atBot, c t = s ∧ deriv c t = 0 := by
    filter_upwards [eventually_lt_atBot (-b)] with t ht
    refine ⟨h1 t ht.le, ?_⟩
    rw [EventuallyEq.deriv_eq (f := fun _ => s)
      ((gt_mem_nhds ht).mono fun t ht => h1 t (le_of_lt ht)), deriv_const]
  have htop {c : ℝ → ℝ} {b s : ℝ} (h1 : ∀ t ≥ b, c t = s) :
      ∀ᶠ t in atTop, c t = s ∧ deriv c t = 0 := by
    filter_upwards [eventually_gt_atTop b] with t ht
    refine ⟨h1 t ht.le, ?_⟩
    rw [EventuallyEq.deriv_eq (f := fun _ => s)
      ((lt_mem_nhds ht).mono fun t ht => h1 t (le_of_lt ht)), deriv_const]
  -- from the place `s₁` to the beginning of the clock
  obtain ⟨b, hb, hb'⟩ := hcc.exists_eq
  obtain ⟨c₁, hc₁, b₁, hb₁, hb₁'⟩ := exists_isSlowClock hκ hs₁ (hcc.mem_Icc (-b))
  obtain ⟨m, hm, hμm⟩ := hμ
  obtain ⟨h1, h2, h3, h4⟩ := hc c₁ hc₁
  obtain ⟨σ₁, hσ₁, hσ₁x⟩ := h.exists_moved hn hn1 hO hNO hK hKO hOT h1 h3 h2
    ⟨m, hm, fun t => hμm _ (hc₁.mem_Icc t) _ (hc₁.abs_deriv_le t)⟩ (fun t => hvO _ _)
    (fun t => hvT _ _) (fun p hp => (h4 p hp).1) (fun t y hy => hLO _ y hy.1)
    (fun p hp i hi => disjoint_left.1 (hLT _ i) hp hi) (fun p hp hpV => (h4 p hpV).2 hp) (b := b₁)
    (fun t ht y _ => by simp [hb₁' t ht, hb₁' b₁ le_rfl]) (fun t ht y _ => by simp [hb₁ t ht])
    (fun i y hy hy' => disjoint_left.1 (hLT _ i) hy' hy)
    (fun y => tendsto_const_nhds.congr' ((hbot hb₁).mono fun t ht => by simp [ht]))
    (h.isSteady.contMDiff.comp h0) (h.imQ_mul 0) (fun y hy => h.isMovingSectionAt (0, y) hy) hxT
    fun _ _ => rfl
  -- the surface that rests there
  set s₀ := c (-b)
  obtain ⟨σ₀, hσ₀, hσ₁σ₀⟩ := hσ₁.isSteady.exists_tendsto (he := he) 1
  have hlim := htop hb₁'
  have h5 := hσ₁.limit_of_slices hn hn1 1 (hL s₀) (hLT s₀) (fun U hU => by
      filter_upwards [hlim] with t ht
      rw [Units.val_one, Int.cast_one, one_mul]
      exact ⟨fun y _ _ hy => ⟨y, by rwa [← ht.1], subset_of_mem_nhdsSet hU (mem_diagonal y)⟩,
        fun y hy => ⟨y, by simpa [ht.1] using hy.1, subset_of_mem_nhdsSet hU (mem_diagonal y)⟩⟩)
    (v' := v s₀ 0) (μ' := μ s₀ 0)
    (fun y => tendsto_const_nhds.congr' (hlim.mono fun t ht => by simp [ht]))
    (fun y => tendsto_const_nhds.congr' (hlim.mono fun t ht => by simp [ht])) hσ₁σ₀
  obtain ⟨d', hd'⟩ := h5.isSheetedEnd_right.exists_tendsto
  have hσ₀x : ∀ᶠ y in 𝓝ˢ (N.carrier ∪ N.domain ∪ K), σ₀ y = x y := hσ₁x.mono fun y hy =>
    tendsto_nhds_unique (hσ₁σ₀ y) (tendsto_const_nhds.congr fun t => (hy _).symm)
  obtain ⟨O', hO', hNO', hO'x⟩ := eventually_nhdsSet_iff_exists.1 hσ₀x
  -- the surface of the clock
  obtain ⟨h1, h2, h3, h4⟩ := hc c hcc
  have hTρ (i : ι) : ((T i).shrink (hρ i) (hρT i)).image ((T i).shrink (hρ i) (hρT i)).radius ⊆
      (T i).image (T i).radius := image_mono fun p hp => lt_of_lt_of_le hp (hρT i)
  obtain ⟨σ, hσ, hσx⟩ := h'.exists_moved hn hn1 (hO.inter hO')
    (subset_inter hNO (subset_union_left.trans hNO')) hK
    (subset_inter hKO (subset_union_right.trans hNO'))
    (fun i => (hOT i).mono inter_subset_left (hTρ i)) h1 h3 h2
    ⟨m, hm, fun t => hμm _ (hcc.mem_Icc t) _ (hcc.abs_deriv_le t)⟩ (fun t y hy => hvO _ _ y hy.1)
    (fun t i p hp => hvT _ _ i p (hp.trans_le (hρT i)))
    (fun p hp => (h4 p hp).1.imp fun τ hτ => isMovingSectionAt_shrink hτ hρ hρT)
    (fun t y hy => hLO _ y hy.1.1) (fun p hp i hi => disjoint_left.1 (hLT _ i) hp (hTρ i hi))
    (fun p hp hpV => (h4 p hpV).2 hp) (b := b) (fun t ht y _ => by simp [hb' t ht])
    (fun t ht y _ => by simp [hb t ht, s₀])
    (fun i y hy hy' => disjoint_left.1 (hLT _ i) hy' (hTρ i hy))
    (fun y => tendsto_const_nhds.congr' ((hbot hb).mono fun t ht => by simp [ht, s₀])) hσ₀
    (h5.imQ_mul 0) (fun y hy => isMovingSectionAt_shrink (h5.isMovingSectionAt (0, y) hy) hρ hρT)
    (d := d') (fun i p hp => tendsto_nhds_unique tendsto_const_nhds
      (hd' i p (hp.trans_le (hρ2 i)))) fun y hy => hO'x y hy.2
  exact ⟨σ, hσ, hσx.filter_mono (nhdsSet_mono subset_union_right)⟩

end SeibergWitten.VortexEnd
