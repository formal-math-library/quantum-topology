/-
Normal sections of a surface that are given near a closed set.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSections

/-!
# Normal sections with a given part

The normal section of a surface may be given near a closed set, if there it is a positive multiple
of the section whose zeros are the surface. So the approximate solutions along different surfaces
are the same where the surfaces are.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.IsGivenSection`: a section that is given near a closed set.
* `SeibergWitten.VortexEnd.AgreesNear`: a section that is equal to the given one there.

## Main result

* `SeibergWitten.VortexEnd.StillSet.IsGivenSection.exists_joined`: a normal section can be joined to
  the given one.
-/

open Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*}

/-- **A normal section that is given near the closed set `K`.** On a larger closed set `K'`, off the
set of `N` and the tubes `T`, the section `σ` is normal, and it is a positive multiple of `σ₀`. In
the flat coordinates of `N` it is explicit. It does not move on `K'`, and `foot` retracts this set
onto the zeros of `σ`, with the differential `R`. -/
structure StillSet.IsGivenSection (N : StillSet he u J) (v : ℝ → Y → Fin 3 → ℝ)
    (T : ι → LinearTube e) (σ₀ : ℝ → Y → ℍ[ℝ]) (K K' : Set Y) (σ P B : ℝ → Y → ℍ[ℝ])
    (foot : Y → Y) (R : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  isClosed : IsClosed K
  isClosed' : IsClosed K'
  subset_interior : K ⊆ interior K'
  disjoint_carrier : Disjoint K' N.carrier
  disjoint_tube (i : ι) : Disjoint K' ((T i).image (T i).radius)
  isSteady (j : Fin 3) : IsSteady e (![σ, P, B] j)
  isNormalSection : IsNormalSection he u v {p | p.2 ∈ K'} σ P B
  exists_smul : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝ˢ K', ∀ t, ∃ f ∈ Icc c C, σ t y = f • σ₀ t y
  eventually_eq (j : J) (p : ℝ × ℂ) (hp : p ∈ closure (N.chart j).region)
    (hK : (N.chart j).toFun p ∈ K') : ∀ᶠ y in 𝓝 ((N.chart j).toFun p), ∀ t,
      σ t y = ‖(N.chart j).rate‖⁻¹ • alphaPart (v t y) (direction he u y) (N.chart j).spinor ∧
      P t y = 0 ∧ B t y = (2 * ‖(N.chart j).rate‖) •
        betaPart (v t y) (direction he u y) (N.chart j).spinor
  -- the retraction
  eq_zero_time (t : ℝ) (y : Y) (hy : y ∈ K') : σ t y = σ 0 y
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ foot (interior K')
  mapsTo : MapsTo foot (interior K') {y ∈ K' | σ 0 y = 0}
  eq_self (y : Y) (hy : y ∈ interior K') (h0 : σ 0 y = 0) : foot y = y
  mfderiv_apply (t : ℝ) (y : Y) (hy : y ∈ interior K') (h : ℍ[ℝ]) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℝ × Y => (p.1, foot p.2)) (t, y)
      (tangentVector e (t, y) h) = tangentVector e (t, foot y) (R y h)
  apply_normalVector (y : Y) (hy : y ∈ interior K') (h0 : σ 0 y = 0) (w : ℍ[ℝ]) :
    R y (normalVector e σ 0 y w) = 0

/-- Near the closed set `K` the normal section `σ` with its retraction is the given one, and over
the set `S` its tube lies in `K`. -/
structure AgreesNear (K S : Set Y) (σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]) (foot₁ : Y → Y)
    (R₁ : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y)
    (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  eventually_eq : ∀ᶠ y in 𝓝ˢ K, ∀ t, σ t y = σ₁ t y ∧ P t y = P₁ t y ∧ B t y = B₁ t y
  eventually_foot_eq : ∀ᶠ y in 𝓝ˢ K, ∀ t, ‖σ t y‖ < d →
    foot (t, y) = (t, foot₁ y) ∧ R t y = R₁ y
  mem (t : ℝ) (y : Y) (hσ : ‖σ t y‖ < d) (hS : (foot (t, y)).2 ∈ S) : y ∈ K

variable {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
  {V K K' : Set Y} {σ₀ σ P B σ₁ P₁ B₁ : ℝ → Y → ℍ[ℝ]} {f₁ : Y → Y} {R₁ : Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- A section that is joined to the given one still continues the vacuum. -/
theorem StillSet.IsGivenSection.isJoined (h : N.IsGivenSection v T σ₀ K K' σ₁ P₁ B₁ f₁ R₁)
    (h₀ : N.IsContinued V v μ σ₀) (hV : V ⊆ interior N.carrier) (hμ : ∀ t y, 0 < μ t y)
    (hσ : N.IsJoined (interior N.carrier) v μ σ P B) {χ : Y → ℝ} (h01 : ∀ y, χ y ∈ Icc 0 1)
    (hχ : ∀ y ∉ K', χ y = 0) :
    N.IsJoined (interior N.carrier) v μ (fun t y => σ t y + χ y • (σ₁ t y - σ t y))
      (fun t y => P t y + χ y • (P₁ t y - P t y)) fun t y => B t y + χ y • (B₁ t y - B t y) := by
  -- off `K'` nothing changes
  have hoff {y : Y} (hy : y ∉ K') : ∀ᶠ z in 𝓝 y, χ z = 0 :=
    eventually_of_mem (h.isClosed'.isOpen_compl.mem_nhds hy) hχ
  obtain ⟨c₁, C, hc₁, h1⟩ := h.exists_smul
  obtain ⟨c₀, hc₀, h2⟩ := h₀.exists_vacuum_eq
  obtain ⟨c₂, hc₂, h3⟩ := hσ.exists_vacuum_eq
  refine ⟨⟨⟨min c₂ (c₁ * c₀), by positivity, ?_⟩, fun j p hp hpN => ?_⟩, fun j p hp hpN => ?_⟩
  · refine eventually_nhdsSet_iff_forall.2 fun y hy => ?_
    have h3 := eventually_nhdsSet_iff_forall.1 h3 y hy
    by_cases hyK : y ∈ K'
    · filter_upwards [h3, eventually_nhdsSet_iff_forall.1 h2 y ⟨hy.1, fun h => hy.2 (hV h)⟩,
        eventually_nhdsSet_iff_forall.1 h1 y hyK] with z hz hz₀ hz₁ t
      obtain ⟨h4, h5⟩ := hz t
      obtain ⟨h6, h7⟩ := hz₀ t
      obtain ⟨f, hf, h8⟩ := hz₁ t
      have h9 := Real.sqrt_pos.2 (hμ t z)
      have h10 : 0 < ‖σ t z‖ := hc₂.trans_le h4
      have h11 : 0 < ‖σ₀ t z‖ := hc₀.trans_le h6
      have key {s : ℍ[ℝ]} (hs : 0 < ‖s‖) (h : N.vacuum z = (√(μ t z) / ‖s‖) • s) :
          s = (‖s‖ / √(μ t z)) • N.vacuum z := by
        rw [h, smul_smul, div_mul_div_cancel₀ h9.ne', div_self hs.ne', one_smul]
      have h12 : ‖N.vacuum z‖ = √(μ t z) := by
        rw [h5, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h10.ne']
      set a := (1 - χ z) * ‖σ t z‖ + χ z * (f * ‖σ₀ t z‖) with ha
      have h13 : min c₂ (c₁ * c₀) ≤ a := by
        have h14 := mul_le_mul_of_nonneg_left ((min_le_left c₂ (c₁ * c₀)).trans h4)
          (sub_nonneg.2 (h01 z).2)
        have h15 := mul_le_mul_of_nonneg_left ((min_le_right c₂ (c₁ * c₀)).trans
          (mul_le_mul hf.1 h6 hc₀.le (hc₁.le.trans hf.1))) (h01 z).1
        linarith
      have h16 : 0 < a := lt_of_lt_of_le (by positivity) h13
      have h17 : σ t z + χ z • (σ₁ t z - σ t z) = (a / √(μ t z)) • N.vacuum z := by
        have h18 := key h10 h5
        have h19 := key h11 h7
        calc _ = (1 - χ z) • σ t z + (χ z * f) • σ₀ t z := by
              rw [h8]
              module
          _ = (1 - χ z) • (‖σ t z‖ / √(μ t z)) • N.vacuum z +
              (χ z * f) • (‖σ₀ t z‖ / √(μ t z)) • N.vacuum z := by rw [← h18, ← h19]
          _ = _ := by
              rw [ha, smul_smul, smul_smul, ← add_smul]
              congr 1
              ring
      have h20 : ‖σ t z + χ z • (σ₁ t z - σ t z)‖ = a := by
        rw [h17, norm_smul, h12, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h9.ne']
      rw [h20]
      refine ⟨h13, ?_⟩
      rw [h17, smul_smul, div_mul_div_cancel₀ h16.ne', div_self h9.ne', one_smul]
    · filter_upwards [h3, hoff hyK] with z hz hz' t
      rw [hz', zero_smul, add_zero]
      exact ⟨(min_le_left _ _).trans (hz t).1, (hz t).2⟩
  · by_cases hpK : (N.chart j).toFun p ∈ K'
    · filter_upwards [hσ.eventually_eq j p hp hpN, h.eventually_eq j p hp hpK] with y hy hy' t
      refine ⟨(hy t).1, ?_⟩
      rw [(hy' t).1, (hy t).2, sub_self, smul_zero, add_zero]
    · filter_upwards [hσ.eventually_eq j p hp hpN, hoff hpK] with y hy hy' t
      rw [hy', zero_smul, add_zero]
      exact hy t
  · by_cases hpK : (N.chart j).toFun p ∈ K'
    · filter_upwards [hσ.eventually_spinor_eq j p hp hpN, h.eventually_eq j p hp hpK]
        with y hy hy' t
      rw [(hy' t).2.1, (hy' t).2.2, (hy t).1, (hy t).2]
      simp
    · filter_upwards [hσ.eventually_spinor_eq j p hp hpN, hoff hpK] with y hy hy' t
      rw [hy', zero_smul, add_zero, zero_smul, add_zero]
      exact hy t

variable [T2Space Y] [CompactSpace Y] {Ω : Set (ℝ × Y)} {ε : ℝ}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [CompactSpace Y] in
/-- The given section and its multiples: on `Ω` the section `σ` is a positive multiple of the given
one, up to terms of second order. -/
private theorem exists_multiple {p : ℝ × Y} {C d c C₁ f g : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hf : d ≤ f ∧ f ≤ C ∧ ‖σ p.1 p.2 - f • σ₀ p.1 p.2‖ ≤ C * ‖σ₀ p.1 p.2‖ ^ 2)
    (hg : g ∈ Icc c C₁) (h : σ₁ p.1 p.2 = g • σ₀ p.1 p.2) :
    ∃ x ∈ Icc (d / C₁) (max (C / c) (C / c ^ 2)),
      ‖σ p.1 p.2 - x • σ₁ p.1 p.2‖ ≤ max (C / c) (C / c ^ 2) * ‖σ₁ p.1 p.2‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hf
  have hg0 : 0 < g := hc.trans_le hg.1
  have hf0 : 0 < f := hd.trans_le h1
  have hC : 0 < C := hf0.trans_le h2
  refine ⟨f / g, ⟨?_, (le_max_left _ _).trans' ?_⟩, ?_⟩
  · gcongr
    exact hg.2
  · gcongr
    exact hg.1
  · rw [h, smul_smul, div_mul_cancel₀ _ hg0.ne', norm_smul, Real.norm_of_nonneg hg0.le]
    refine h3.trans ?_
    calc C * ‖σ₀ p.1 p.2‖ ^ 2 ≤ C / c ^ 2 * (g * ‖σ₀ p.1 p.2‖) ^ 2 := by
          rw [mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h4 := pow_le_pow_left₀ hc.le hg.1 2
          nlinarith [mul_nonneg hC.le (sq_nonneg ‖σ₀ p.1 p.2‖)]
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

/-- **A normal section can be joined to the given one.** -/
theorem StillSet.IsGivenSection.exists_joined (h : N.IsGivenSection v T σ₀ K K' σ₁ P₁ B₁ f₁ R₁)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsTransverseSection he u v σ)
    (hσn : IsNormalSection he u v Ω σ P B) (hs : ∀ j, IsSteady e (![σ, P, B] j))
    (hp : IsPositiveMultiple Ω ε σ₀ σ) (hΩ : ∀ᶠ y in 𝓝ˢ K', ∀ t, (t, y) ∈ Ω) :
    ∃ χ : Y → ℝ, (∀ y, χ y ∈ Icc 0 1) ∧ (∀ y ∉ K', χ y = 0) ∧ (∀ᶠ y in 𝓝ˢ K, χ y = 1) ∧
      let j (x x₁ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) := x t y + χ y • (x₁ t y - x t y)
      IsTransverseSection he u v (j σ σ₁) ∧ IsNormalSection he u v Ω (j σ σ₁) (j P P₁) (j B B₁) ∧
        (∀ i, IsSteady e (![j σ σ₁, j P P₁, j B B₁] i)) ∧ IsPositiveMultiple Ω ε σ₀ (j σ σ₁) := by
  obtain ⟨χ, hχ1, hχ0, hχ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) h.isClosed h.subset_interior
  refine ⟨χ, hχ01, hχ0, hχ1, ?_⟩
  intro j
  have hχs : IsSteady e fun _ : ℝ => (χ : Y → ℝ) := .const he χ.contMDiff
  have hχt : (tsupport fun p : ℝ × Y => χ p.2) ⊆ {p | p.2 ∈ K'} :=
    closure_minimal (fun p hp => by
      by_contra h
      exact hp (hχ0 p.2 h)) (h.isClosed'.preimage continuous_snd)
  have hUK {y : Y} (hy : χ y ≠ 0) : y ∈ K' := by
    by_contra h
    exact hy (hχ0 y h)
  obtain ⟨C, d, hd, hf⟩ := hp
  obtain ⟨c, C₁, hc, hg⟩ := h.exists_smul
  have hpt {y : Y} (hy : y ∈ K') (t : ℝ) : (t, y) ∈ Ω ∧ ∃ g ∈ Icc c C₁, σ₁ t y = g • σ₀ t y :=
    ⟨(hΩ.self_of_nhdsSet y hy) t, (hg.self_of_nhdsSet y hy) t⟩
  -- both sections have the same zeros and derivatives
  have h0 (p : ℝ × Y) (hp : p ∈ tsupport fun p : ℝ × Y => χ p.2) (h0 : σ p.1 p.2 = 0) :
      σ₁ p.1 p.2 = 0 ∧ ∀ a, pathDeriv e σ₁ p.1 p.2 a = pathDeriv e σ p.1 p.2 a := by
    obtain ⟨h1, g, hg1, hg2⟩ := hpt (hχt hp) p.1
    have h2 : σ₀ p.1 p.2 = 0 := by
      obtain ⟨f, h2, -, h3, -⟩ := hf p h1
      have h4 : 0 < f := hd.trans_le h2
      rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg h4.le] at h3
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (a := f / 2) (by linarith) (by linarith))
    have h3 : σ₁ p.1 p.2 = 0 := by rw [hg2, h2, smul_zero]
    have hC₁ : 0 < C₁ := hc.trans_le (hg1.1.trans hg1.2)
    refine ⟨h3, fun a => (hσn.pathDeriv_eq h.isNormalSection hn hv.contMDiff h1 (hχt hp) h0 h3
      (C := max (C / c) (C / c ^ 2)) (d := d / C₁) (by positivity) ?_ a).symm⟩
    filter_upwards [continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 hΩ _ (hχt hp)),
      continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 hg _ (hχt hp))] with q hq hq'
    obtain ⟨f, h6, h7, -, h8, -⟩ := hf q (hq q.1)
    obtain ⟨g, h9, h10⟩ := hq' q.1
    exact exists_multiple hd hc ⟨h6, h7, h8⟩ h9 h10
  have hc' (t : ℝ) (y : Y) (hy : χ y ≠ 0) :
      2 * c / (9 * (|C| + 1)) * ‖σ t y‖ ^ 2 ≤ ⟪σ t y, σ₁ t y⟫ := by
    obtain ⟨h1, g, hg1, hg2⟩ := hpt (hUK hy) t
    obtain ⟨f, h2, h3, h4, -⟩ := hf (t, y) h1
    dsimp only at h4
    have hf0 : 0 < f := hd.trans_le h2
    have hg0 : 0 < g := hc.trans_le hg1.1
    have h5 : f / 2 * ‖σ₀ t y‖ ^ 2 ≤ ⟪σ t y, σ₀ t y⟫ := by
      have h6 : ⟪σ t y, σ₀ t y⟫ = f * ‖σ₀ t y‖ ^ 2 + ⟪σ t y - f • σ₀ t y, σ₀ t y⟫ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      have h7 := (abs_le.1 ((abs_real_inner_le_norm (σ t y - f • σ₀ t y) (σ₀ t y)).trans
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)))).1
      linarith
    have h6 : ‖σ t y‖ ≤ 3 / 2 * f * ‖σ₀ t y‖ := by
      have h7 := norm_sub_norm_le (σ t y) (f • σ₀ t y)
      rw [norm_smul, Real.norm_of_nonneg hf0.le] at h7
      linarith
    rw [hg2, real_inner_smul_right, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc 2 * c * ‖σ t y‖ ^ 2 ≤ 2 * g * (3 / 2 * f * ‖σ₀ t y‖) ^ 2 := by
          gcongr
          exact hg1.1
      _ = g * (f / 2 * ‖σ₀ t y‖ ^ 2) * (9 * f) := by ring
      _ ≤ g * ⟪σ t y, σ₀ t y⟫ * (9 * (|C| + 1)) := by
          have h7 : 0 ≤ f / 2 * ‖σ₀ t y‖ ^ 2 := by positivity
          gcongr
          · exact mul_nonneg hg0.le (h7.trans h5)
          · linarith [le_abs_self C]
  have hs₁ := h.isSteady
  obtain ⟨hσ', hσn'⟩ := IsNormalSection.joined hn hn1 hv hv1 hσ hσn h.isNormalSection
    (fun i : Fin 6 => by
      fin_cases i
      exacts [hs 0, hs 1, hs 2, hs₁ 0, hs₁ 1, hs₁ 2]) (χ := fun _ => χ) hχs
    (fun _ => hχ01) h0 (by positivity) hc'
  refine ⟨hσ', hσn'.mono fun p hp => ⟨fun _ => hp, hUK⟩, fun i => ?_,
    IsPositiveMultiple.add_smul_sub (K := {p | p.2 ∈ K'}) ⟨C, d, hd, hf⟩ ⟨C₁, c, hc,
      fun p hp => ?_⟩ (fun p => hχ01 p.2) fun p hp => hχ0 p.2 hp⟩
  · have h2 {x x₁ : ℝ → Y → ℍ[ℝ]} (hx : IsSteady e x) (hx₁ : IsSteady e x₁) :
        IsSteady e (j x x₁) := hx.add he (hχs.smul he (hx₁.sub he hx))
    fin_cases i
    exacts [h2 (hs 0) (hs₁ 0), h2 (hs 1) (hs₁ 1), h2 (hs 2) (hs₁ 2)]
  · obtain ⟨-, g, hg1, hg2⟩ := hpt hp p.1
    have h1 := hc.trans_le hg1.1
    have h2 := h1.trans_le hg1.2
    refine ⟨g, hg1.1, hg1.2, ?_, ?_, fun _ => hg2⟩ <;>
    · rw [hg2, sub_self, norm_zero]
      positivity

end SeibergWitten.VortexEnd
