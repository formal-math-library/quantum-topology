/-
Wide curves with the same ends have near modes.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndLifts
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowModes

/-!
# Modes at the ends of wide curves

If two curves with functions on a wide strip have the same limits at an end of the time, then the
modes of late functions are near each other, up to a gauge transformation.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_four_le_weight`: the weights at late points.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_pathMean_turned_sub_le`: the modes are near
  each other.
-/

open Complex Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set Topology
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Points with a field lie over the supports of the cut-off functions. -/
private theorem exists_ne_of_isSeen {Y : Type*} {g : ℕ} {χ : Fin g → ℂ → ℝ}
    {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {p : ℝ × Y} (h : IsSeen χ π L L' p) :
    ∃ j, χ j (π p) ≠ 0 := by
  by_contra h1
  push Not at h1
  obtain ⟨b, hb⟩ := h
  have h2 : (.toLp 2 fun j => χ j (π p) • b j : EuclideanSpace ℂ (Fin g)) = 0 := by
    ext j
    simp [h1]
  rw [h2, map_zero, map_zero] at hb
  simp at hb

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Functions on smaller parts of the strip, with larger bounds. -/
theorem IsStripLift.mono {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {K K' : ℝ} {W W' : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) (hK : K ≤ K') (hW : ∀ j, W' j ⊆ W j) :
    IsStripLift he u v Ω σ P B d foot K' W' π L L' A A' C where
  mem_interior i t y h0 hi := h.mem_interior i t y h0 (hW i hi)
  exists_field a ha := h.exists_field a fun i => ⟨(ha i).1, (ha i).2, (ha i).3.trans (hW i)⟩
  exists_conormal a ha := h.exists_conormal a fun i => ⟨(ha i).1, (ha i).2, (ha i).3.trans (hW i)⟩
  curveIntegral_le φ hφ a ha h0 := (h.curveIntegral_le φ hφ a
    (fun i => ⟨(ha i).1, (ha i).2, (ha i).3.trans (hW i)⟩) h0).trans
      (mul_le_mul_of_nonneg_right hK (integral_nonneg fun _ => sq_nonneg _))

/-- Fields that are near each other up to a gauge transformation, with small changes of both. -/
private theorem pathMean_turned_sub_le [CompactSpace Y] {V V' V₁ V₁' : ℝ → Y → SpinorPair}
    (hV : IsCompactPath V) (hV' : IsCompactPath V') (hV₁ : IsCompactPath V₁)
    (hV₁' : IsCompactPath V₁') (hn : Continuous (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {w : Y → ℂ} (hw : Continuous w)
    (hw1 : ∀ y, ‖w y‖ = 1) {a a₁ E : ℝ} (h : pathMean e (fun t y => V t y - V' t y) ≤ a)
    (h₁ : pathMean e (fun t y => V₁ t y - V₁' t y) ≤ a₁) :
    let q (y : Y) (V : SpinorPair) : SpinorPair :=
      .toLp 2 (V.fst, spinorSMul (direction he u y) (w y) V.snd)
    pathMean e (fun t y => V' t y - q y (V₁' t y)) ≤ E →
      pathMean e (fun t y => V t y - q y (V₁ t y)) ≤ a + a₁ + E := by
  intro q h2
  have hq (y : Y) (V : SpinorPair) : ‖q y V‖ = ‖V‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    exact congrArg (_ + · ^ 2) (norm_spinorSMul (by rw [← hn1 y, Matrix.vec3_dotProduct]; ring)
      (hw1 y) _)
  have hqc {V : ℝ → Y → SpinorPair} (hV : IsCompactPath V) : IsCompactPath fun t y => q y (V t y) :=
    hV.of_eq_zero ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.comp
      (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hV.1).prodMk
        (contDiff_spinorSMul.continuous.comp ((hn.comp continuous_snd).prodMk
          ((hw.comp continuous_snd).prodMk ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp hV.1))))))
      fun t y h => by rw [← norm_eq_zero, hq, h, norm_zero]
  have h3 : pathMean e (fun t y => q y (V₁' t y - V₁ t y)) =
      pathMean e (fun t y => V₁ t y - V₁' t y) := by
    simp only [pathMean, hq, norm_sub_rev]
  have h4 := (hV.sub hV').pathMean_add_le he (hqc (hV₁'.sub hV₁))
  have h5 := ((hV.sub hV').add (hqc (hV₁'.sub hV₁))).pathMean_add_le he (hV'.sub (hqc hV₁'))
  refine le_trans (le_of_eq (congrArg (pathMean e) (funext₂ fun t y => ?_)))
    (h5.trans (add_le_add (h4.trans (add_le_add h (h3.trans_le h₁))) h2))
  have h6 : q y (V₁' t y - V₁ t y) = q y (V₁' t y) - q y (V₁ t y) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [q, spinorSMul, sub_mul]))
  rw [h6]
  abel

namespace WideCurve

variable [T2Space Y] [CompactSpace Y] {K K₁ κ κ' κ₁ A A₁ r ℓ ℓ₁ α β b b₁ c ς T ε : ℝ}
  {p q q' p₁ q₁ : Fin g → Bool → ℝ} {X X₁ : WideCurve Y g} {Q : LiftEnd Y g} {χ : Fin g → ℂ → ℝ}
  {x x₁ ν ν₁ : Y → ℍ[ℝ]} {f : ℂ → ℝ}

/-- The weight is large near the points of the strip. -/
private theorem IsWide.eventually_four_le (hX : X.IsWide he u K κ A r ℓ α β b p q q')
    {l : Filter (ℝ × Y)} (h0 : Tendsto (fun p => ‖X.σ p.1 p.2‖) l (𝓝 0))
    (h : ∀ᶠ p in l, ∃ j, X.π (X.foot p) ∈ stripPart r X.Z q' j) : ∀ᶠ p in l, 4 ≤ X.w p.1 p.2 := by
  obtain ⟨C, hC⟩ := hX.isCurveSetting.exists_abs_sub_foot_le hX.isTransverseSection hX.weight
  have h1 : Tendsto (fun p : ℝ × Y => C * ‖X.σ p.1 p.2‖) l (𝓝 0) := by simpa using h0.const_mul C
  filter_upwards [h, h1.eventually_lt_const zero_lt_one,
    h0.eventually_lt_const hX.isCurveSetting.isRetraction.pos] with p ⟨j, hj⟩ h1 h2
  have h3 := hX.le_weight _ _ (hX.isCurveSetting.isRetraction.eq_zero p h2) j hj
  have h4 := (abs_le.1 (hC p.1 p.2 h2)).1
  linarith

/-- Modes at late scales are continuous. -/
private theorem IsWide.exists_isCompactPath (hX : X.IsWide he u K κ A r ℓ α β b p q q')
    (hf : IsProfile κ' f) (hκ : 0 < κ') : ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin g)),
      ρ₀ ≤ ρ → (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
        IsCompactPath (X.mode he u κ' f ρ a) ∧ IsCompactPath (X.comode he u κ' f ρ a) := by
  obtain ⟨_, -, h1⟩ := hX.exists_abs_integral_mode_sub_le hf hκ
  obtain ⟨ρ₀, h2⟩ := hX.exists_pathMean_comode_le hf hκ
  exact ⟨max 1 ρ₀, fun ρ a hρ ha => ⟨(h1 ρ a a ((le_max_left _ _).trans hρ) ha ha).1.isCompactPath,
    (h2 ρ a ((le_max_right _ _).trans hρ) ha).1.isCompactPath⟩⟩

/-- Functions that are cut off, in terms of the energy on the strip. -/
private theorem sqrt_integral_le {χ : Fin g → ℂ → ℝ} {M : ℝ} (hM : ∀ j z, |χ j z| ≤ M)
    (hχ : ∀ j z, z.re ∉ Icc α β → χ j z = 0) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) :
    √(∫ z, ‖(.toLp 2 fun j => χ j z • a z j : EuclideanSpace ℂ (Fin g))‖ ^ 2) ≤
      |M| * √(∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2)) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg M), ← integral_const_mul]
  refine Real.sqrt_le_sqrt ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z : ℂ | z.re ∈ Icc α β})
    fun z hz => ?_]
  · have h1 : Integrable fun z => M ^ 2 * (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2) :=
      (((ha.continuous.memLp_of_hasCompactSupport hac).integrable_norm_pow two_ne_zero).add
        (((ha.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
          (hac.fderiv ℝ)).integrable_norm_pow two_ne_zero)).const_mul _
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) h1.integrableOn
      (ae_of_all _ fun z => ?_)
    have h2 : ‖(.toLp 2 fun j => χ j z • a z j : EuclideanSpace ℂ (Fin g))‖ ^ 2 ≤
        M ^ 2 * ‖a z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hM j z) 2) (sq_nonneg _)
    exact h2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  · rw [show (.toLp 2 fun j => χ j z • a z j : EuclideanSpace ℂ (Fin g)) = 0 from
      PiLp.ext fun j => by simp [hχ j z hz], norm_zero, zero_pow two_ne_zero]

variable (hX : X.IsWide he u K κ A r ℓ α β b p q q')
  (hX₁ : X₁.IsWide he u K₁ κ₁ A₁ r ℓ₁ α β b₁ p₁ q₁ q') (hr : 0 < r)
  (h : Q.IsEnd e c ς (fun j => Icc (q' j false - r / 2) (q' j true + r / 2)) X.σ X.π X.L X.L')
  (h₁ : Q.IsEnd e c ς (fun j => Icc (q' j false - r / 2) (q' j true + r / 2)) X₁.σ X₁.π X₁.L X₁.L')
  (hc : 0 < c) (hς : |ς| = 1) (hxc : Continuous x) (hx : HasEnd e x fun t => X.σ (ς * t))
  (hxc₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x₁) (hx₁ : HasEnd e x₁ fun t => X₁.σ (ς * t))
  (h0 : ∀ y ∈ Q.Z, ∀ᶠ z in 𝓝 y, x z = 0 ↔ x₁ z = 0) (hν : Continuous ν) (hν₁ : Continuous ν₁)
  (hv : HasEnd e ν fun t y => imQ (X.v (ς * t) y))
  (hv₁ : HasEnd e ν₁ fun t y => imQ (X₁.v (ς * t) y)) (hνν : ∀ y ∈ Q.Z, ν y = ν₁ y)
  (hQ : IsClosed Q.Z)
  (hne : ∀ y ∈ Q.Z, ∃ j b, Q.s y ∈ Ioo (q' j false - r) (q' j true + r) ∧
    pathDeriv e (fun _ => x₁) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0)
  (hT : ∀ z ∈ X.Z ∪ X₁.Z, ς * z.im + r ≤ T)
include hX hX₁ hr h h₁ hc hς hxc hx hxc₁ hx₁ h0 hν hν₁ hv hv₁ hνν hQ hne hT

/-- Wide curves with the same ends have near lifts, in narrow tubes. -/
private theorem IsWide.exists_areNearLifts (hχT : ∀ j, ∀ z ∈ tsupport (χ j),
      T ≤ ς * z.im ∧ z.re ∈ Icc (q' j false - r / 2) (q' j true + r / 2)) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ F F' F₁ F₁' H H₁ D D₁, ∀ᶠ K in atTop, AreNearLifts e X.v X₁.v X.σ
      X₁.σ d d X.foot X₁.foot K ς χ X.π X₁.π X.L X.L' X₁.L X₁.L' F F' F₁ F₁' H H₁ D D₁ := by
  obtain ⟨K₁', hL₁⟩ := hX₁.isWideLift.exists_isStripLift
  refine h.exists_areNearLifts h₁ hc hς hX.isCurveSetting hX.isTransverseSection
    hX₁.isCurveSetting hX₁.isTransverseSection hL₁ hxc hx hxc₁ hx₁ h0 hν hν₁ hv hv₁ hνν hQ
    (fun y hy => ?_)
    fun j z hz => (hχT j z (subset_tsupport _ hz)).2
  obtain ⟨j, b, hs, hb⟩ := hne y hy
  exact ⟨j, b, mem_of_superset (inter_mem_inf (preimage_mem_comap (Ici_mem_atTop T))
    (preimage_mem_comap (isOpen_Ioo.mem_nhds hs))) fun z hz =>
      ⟨fun h => by linarith [hT z (.inr h), show T ≤ ς * z.im from hz.1], hz.2⟩, hb⟩

/-- **The weights of both curves are large** at the late points of the strips of both. -/
theorem IsWide.exists_four_le_weight (hχT : ∀ j, ∀ z ∈ tsupport (χ j),
      T ≤ ς * z.im ∧ z.re ∈ Icc (q' j false - r / 2) (q' j true + r / 2)) :
    ∃ T', ∀ p : ℝ × Y, T' ≤ ς * p.1 → X.σ p.1 p.2 = 0 ∧ IsSeen χ X.π X.L X.L' p ∨
      X₁.σ p.1 p.2 = 0 ∧ IsSeen χ X₁.π X₁.L X₁.L' p → 4 ≤ X.w p.1 p.2 ∧ 4 ≤ X₁.w p.1 p.2 := by
  obtain ⟨d, hd, hN⟩ := hX.exists_areNearLifts hX₁ hr h h₁ hc hς hxc hx hxc₁ hx₁ h0 hν hν₁ hv hv₁
    hνν hQ hne hT hχT
  obtain ⟨F, F', F₁, F₁', H, H₁, D, D₁, hN⟩ := hN d ⟨hd, le_rfl⟩
  obtain ⟨K, hN⟩ := hN.exists
  have k1 {j : Fin g} {z z₁ : ℂ} (hz : z ∈ tsupport (χ j)) (hz₁ : ‖z - z₁‖ < r / 2) :
      z₁ ∈ stripPart r X.Z q' j ∧ z₁ ∈ stripPart r X₁.Z q' j := by
    obtain ⟨h1, h2⟩ := hχT j z hz
    have h3 := abs_lt.1 ((abs_re_le_norm _).trans_lt hz₁)
    have h4 : |ς * (z - z₁).im| < r / 2 := by
      rw [abs_mul, hς, one_mul]
      exact (abs_im_le_norm _).trans_lt hz₁
    rw [sub_re] at h3
    rw [sub_im, mul_sub, abs_lt] at h4
    have h5 : z₁.re ∈ Ioo (q' j false - r) (q' j true + r) :=
      ⟨by linarith [h2.1], by linarith [h2.2]⟩
    exact ⟨⟨fun h => by linarith [hT z₁ (.inl h)], h5⟩, fun h => by linarith [hT z₁ (.inr h)], h5⟩
  set S : Set (ℝ × Y) := {p | X.σ p.1 p.2 = 0 ∧ IsSeen χ X.π X.L X.L' p ∨
    X₁.σ p.1 p.2 = 0 ∧ IsSeen χ X₁.π X₁.L X₁.L' p}
  set l := comap (fun p : ℝ × Y => ς * p.1) atTop ⊓ 𝓟 S
  have l1 : ∀ᶠ p in l, p ∈ S := eventually_inf_principal.2 (.of_forall fun _ h => h)
  obtain ⟨-, j1, -, j2, -⟩ := hN.tendsto (l := l) (tendsto_comap.mono_left inf_le_left)
    (tendsto_const_nhds.congr' (l1.mono fun p hp => by
      obtain h3 | h3 := hp <;> simp [h3.1])) (l1.mono fun p hp => hp.imp (fun h3 => by
        rw [hX.isCurveSetting.isRetraction.eq_self p h3.1, h3.1, norm_zero]
        exact ⟨hd, h3.2⟩) fun h3 => by
        rw [hX₁.isCurveSetting.isRetraction.eq_self p h3.1, h3.1, norm_zero]
        exact ⟨hd, h3.2⟩)
  have j3 : ∀ᶠ p in l, ∃ j, X.π (X.foot p) ∈ stripPart r X.Z q' j ∧
      X₁.π (X₁.foot p) ∈ stripPart r X₁.Z q' j := by
    have j2 := j2.norm
    rw [norm_zero] at j2
    have h4 (z : ℂ) : ‖z - z‖ < r / 2 := by simpa using hr
    filter_upwards [l1, j2.eventually_lt_const (half_pos hr)] with p hp h3
    obtain ⟨h5, h6⟩ | ⟨h5, h6⟩ := hp
    · rw [hX.isCurveSetting.isRetraction.eq_self p h5] at h3 ⊢
      obtain ⟨j, hj⟩ := exists_ne_of_isSeen h6
      exact ⟨j, (k1 (subset_tsupport _ hj) (h4 _)).1, (k1 (subset_tsupport _ hj) h3).2⟩
    · rw [hX₁.isCurveSetting.isRetraction.eq_self p h5] at h3 ⊢
      obtain ⟨j, hj⟩ := exists_ne_of_isSeen h6
      exact ⟨j, (k1 (subset_tsupport _ hj) (by rwa [norm_sub_rev])).1,
        (k1 (subset_tsupport _ hj) (h4 _)).2⟩
  have j4 := hX.eventually_four_le (l := l) (squeeze_zero (fun p => norm_nonneg _)
    (fun p => le_add_of_nonneg_right (norm_nonneg _)) j1) (j3.mono fun p ⟨j, hj, _⟩ => ⟨j, hj⟩)
  have j5 := hX₁.eventually_four_le (l := l) (squeeze_zero (fun p => norm_nonneg _)
    (fun p => le_add_of_nonneg_left (norm_nonneg _)) j1) (j3.mono fun p ⟨j, _, hj⟩ => ⟨j, hj⟩)
  obtain ⟨T', -, hT'⟩ := ((atTop_basis.comap _).inf_principal S).eventually_iff.1 (j4.and j5)
  exact ⟨T', fun p hp hp' => hT' ⟨hp, hp'⟩⟩

/-- Narrow tubes of wide curves with the same ends have near modes. -/
private theorem IsWide.exists_pathMean_turned_narrow_sub_le (hf : IsProfile κ' f) (hκ : 0 < κ')
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hχT : ∀ j, ∀ z ∈ tsupport (χ j), T ≤ ς * z.im ∧
      z.re ∈ Icc (q' j false - r / 2) (q' j true + r / 2))
    (hχK : ∃ K, ∀ j z, |χ j z| ≤ K ∧ ‖fderiv ℝ (χ j) z‖ ≤ K) :
    ∃ d > 0, 2 * d ≤ X.d ∧ 2 * d ≤ X₁.d ∧ ∀ ε > 0, ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (w : Y → ℂ),
      ρ₀ ≤ ρ → Continuous w → (∀ y, ‖w y‖ = 1) →
      (∀ᶠ t in atTop, ∀ y, 0 < X.w (ς * t) y → 0 < X₁.w (ς * t) y →
        ‖√(X.μ (ς * t) y) • vortexSpinor κ' f ρ X.σ X.B (ς * t) y -
          spinorSMul (direction he u y) (w y)
            (√(X₁.μ (ς * t) y) • vortexSpinor κ' f ρ X₁.σ X₁.B (ς * t) y)‖ ≤ δ * ρ) →
      ∃ T, ∀ a : ℂ → EuclideanSpace ℂ (Fin g), ContDiff ℝ ∞ a → HasCompactSupport a →
        (∀ z ∈ tsupport a, T ≤ ς * z.im) →
        let X' : WideCurve Y g := { X with d := d }
        let X₁' : WideCurve Y g := { X₁ with d := d }
        let b (z : ℂ) : EuclideanSpace ℂ (Fin g) := .toLp 2 fun j => χ j z • a z j
        let q (y : Y) (V : SpinorPair) : SpinorPair :=
          .toLp 2 (V.fst, spinorSMul (direction he u y) (w y) V.snd)
        let E := √(∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2))
        pathMean e (fun t y => X'.mode he u κ' f ρ b t y - q y (X₁'.mode he u κ' f ρ b t y)) ≤
            ε * E ∧
          pathMean e (fun t y => X'.comode he u κ' f ρ b t y -
            q y (X₁'.comode he u κ' f ρ b t y)) ≤ ε * E := by
  obtain ⟨d₀, hd₀, hN⟩ := hX.exists_areNearLifts hX₁ hr h h₁ hc hς hxc hx hxc₁ hx₁ h0 hν hν₁ hv hv₁
    hνν hQ hne hT hχT
  have hdp := hX.isCurveSetting.isRetraction.pos
  have hdp₁ := hX₁.isCurveSetting.isRetraction.pos
  obtain ⟨d, hd, hd', hdX, hdX₁⟩ : ∃ d > 0, d ≤ d₀ ∧ 2 * d ≤ X.d ∧ 2 * d ≤ X₁.d := by
    refine ⟨min d₀ (min (X.d / 2) (X₁.d / 2)), by positivity, ?_⟩
    rw [← le_div_iff₀' two_pos, ← le_div_iff₀' two_pos]
    simp only [← le_min_iff, le_refl]
  obtain ⟨F, F', F₁, F₁', H, H₁, D, D₁, hN⟩ := hN d ⟨hd, hd'⟩
  refine ⟨d, hd, hdX, hdX₁, fun ε hε => ?_⟩
  obtain ⟨T', hT'⟩ := hX.exists_four_le_weight hX₁ hr h h₁ hc hς hxc hx hxc₁ hx₁ h0 hν hν₁ hv hv₁
    hνν hQ hne hT hχT
  have hX := hX.narrow hd hdX
  have hX₁ := hX₁.narrow hd hdX₁
  obtain ⟨K', hL⟩ := hX.isWideLift.exists_isStripLift
  obtain ⟨K₁', hL₁⟩ := hX₁.isWideLift.exists_isStripLift
  obtain ⟨K₂, hχK⟩ := hχK
  obtain ⟨K, hN, hK, hK', hK''⟩ := (hN.and ((eventually_ge_atTop K').and
    ((eventually_ge_atTop K₁').and (eventually_ge_atTop K₂)))).exists
  let m (t : ℝ) (y : Y) : ℝ :=
    2 * Real.smoothTransition (X.w t y) * Real.smoothTransition (X₁.w t y)
  have hm : HasBoundedDerivs e m := (hX.weight.prodMk he hX₁.weight).comp he
    (Φ := fun p : ℝ × ℝ => 2 * Real.smoothTransition p.1 * Real.smoothTransition p.2)
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (Real.smoothTransition.contDiff.comp contDiff_snd))
  have hmΩ (t : ℝ) (y : Y) (h : 0 < m t y) : (0 < X.w t y ∧ 0 < X₁.w t y) ∧
      (t, y) ∈ X.Ω ∩ X₁.Ω := by
    have h1 : 0 < X.w t y := by
      by_contra h1
      simp [m, Real.smoothTransition.zero_of_nonpos (not_lt.1 h1)] at h
    have h2 : 0 < X₁.w t y := by
      by_contra h2
      simp [m, Real.smoothTransition.zero_of_nonpos (not_lt.1 h2)] at h
    exact ⟨⟨h1, h2⟩, hX.mem_of_weight_pos t y h1, hX₁.mem_of_weight_pos t y h2⟩
  obtain ⟨ρ₀, δ, hδ, h2⟩ := hN.exists_pathMean_sub_le hX.isCurveSetting hX₁.isCurveSetting
    hX.isTransverseSection hX₁.isTransverseSection hf hκ hX.exists_strength_sub_le
    hX₁.exists_strength_sub_le (W := stripPart r (X.Z ∪ X₁.Z) q')
    (hL.mono hK fun j z hz => ⟨fun h => hz.1 (.inl h), hz.2⟩)
    (hL₁.mono hK' fun j z hz => ⟨fun h => hz.1 (.inr h), hz.2⟩) (α := α) (β := β)
    (fun j => ⟨hχ j, fun z hz => ⟨fun h => by linarith [hT z h, (hχT j z hz).1],
      by linarith [(hχT j z hz).2.1], by linarith [(hχT j z hz).2.2]⟩, r / 2, by positivity,
      fun z hz => ⟨by linarith [(hχT j z hz).2.1, (hX.hasBarriers.left j).1],
        by linarith [(hχT j z hz).2.2, (hX.hasBarriers.right j).2.2.2]⟩⟩)
    (fun j z => ⟨(hχK j z).1.trans hK'', (hχK j z).2.trans hK''⟩) hm (fun t y h => (hmΩ t y h).2)
    ⟨T', fun p hp hp' => by
      obtain ⟨h3, h4⟩ := hT' p hp hp'
      simp [m, Real.smoothTransition.one_of_one_le (show 1 ≤ X.w p.1 p.2 by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ X₁.w p.1 p.2 by linarith)]⟩ hε
  exact ⟨ρ₀, δ, hδ, fun ρ w hρ hw hw1 hev => h2 ρ w hρ hw hw1 (hev.mono fun t ht y hy =>
    ht y (hmΩ _ y hy).1.1 (hmΩ _ y hy).1.2)⟩

/-- **Wide curves with the same ends have near modes** at late times, up to a gauge
transformation. -/
theorem IsWide.exists_pathMean_turned_sub_le (hf : IsProfile κ' f) (hκ : 0 < κ')
    (hχ : ∀ j, ContDiff ℝ ∞ (χ j)) (hχT : ∀ j, ∀ z ∈ tsupport (χ j), T ≤ ς * z.im ∧
      z.re ∈ Icc (q' j false - r / 2) (q' j true + r / 2))
    (hχK : ∃ K, ∀ j z, |χ j z| ≤ K ∧ ‖fderiv ℝ (χ j) z‖ ≤ K) (hε : 0 < ε) :
    ∃ ρ₀ δ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (w : Y → ℂ), ρ₀ ≤ ρ → Continuous w → (∀ y, ‖w y‖ = 1) →
      (∀ᶠ t in atTop, ∀ y, 0 < X.w (ς * t) y → 0 < X₁.w (ς * t) y →
        ‖√(X.μ (ς * t) y) • vortexSpinor κ' f ρ X.σ X.B (ς * t) y -
          spinorSMul (direction he u y) (w y)
            (√(X₁.μ (ς * t) y) • vortexSpinor κ' f ρ X₁.σ X₁.B (ς * t) y)‖ ≤ δ * ρ) →
      ∃ T, ∀ a : ℂ → EuclideanSpace ℂ (Fin g), ContDiff ℝ ∞ a → HasCompactSupport a →
        (∀ z ∈ tsupport a, T ≤ ς * z.im) →
        let b (z : ℂ) : EuclideanSpace ℂ (Fin g) := .toLp 2 fun j => χ j z • a z j
        let q (y : Y) (V : SpinorPair) : SpinorPair :=
          .toLp 2 (V.fst, spinorSMul (direction he u y) (w y) V.snd)
        let E := √(∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z‖ ^ 2 + ‖fderiv ℝ a z‖ ^ 2))
        pathMean e (fun t y => X.mode he u κ' f ρ b t y - q y (X₁.mode he u κ' f ρ b t y)) ≤ ε * E ∧
          pathMean e (fun t y => X.comode he u κ' f ρ b t y - q y (X₁.comode he u κ' f ρ b t y)) ≤
            ε * E := by
  obtain ⟨d, hd, hdX, hdX₁, h1⟩ := hX.exists_pathMean_turned_narrow_sub_le hX₁ hr h h₁ hc hς hxc hx
    hxc₁ hx₁ h0 hν hν₁ hv hv₁ hνν hQ hne hT hf hκ hχ hχT hχK
  have hS := hX.isCurveSetting
  have hX' := hX.narrow hd hdX
  have hX₁' := hX₁.narrow hd hdX₁
  obtain ⟨C, hC, h2⟩ := hX.exists_pathMean_narrow_sub_le hf hκ hd hdX
  obtain ⟨C₁, hC₁, h3⟩ := hX₁.exists_pathMean_narrow_sub_le hf hκ hd hdX₁
  obtain ⟨M, hM⟩ := hχK
  obtain ⟨ρ₁, k1⟩ := hX.exists_isCompactPath hf hκ
  obtain ⟨ρ₂, k2⟩ := hX'.exists_isCompactPath hf hκ
  obtain ⟨ρ₃, k3⟩ := hX₁.exists_isCompactPath hf hκ
  obtain ⟨ρ₄, k4⟩ := hX₁'.exists_isCompactPath hf hκ
  obtain ⟨ρ₀, δ, hδ, h1⟩ := h1 (ε / 2) (by positivity)
  refine ⟨max (max ρ₀ 1) (max (max (max ρ₁ ρ₂) (max ρ₃ ρ₄)) ((C + C₁) * |M| / (ε / 2))), δ, hδ,
    fun ρ w hρ hw hw1 hev => ?_⟩
  simp only [max_le_iff, div_le_iff₀ (half_pos hε)] at hρ
  obtain ⟨⟨r0, r1⟩, ⟨⟨r2, r3⟩, r4, r5⟩, r6⟩ := hρ
  obtain ⟨T', hT'⟩ := h1 ρ w r0 hw hw1 hev
  refine ⟨T', fun a ha hac haT => ?_⟩
  intro b q E
  have hb {Z : Set ℂ} (hZ : Z ⊆ X.Z ∪ X₁.Z) (j : Fin g) :
      IsPlaneTest (stripPart r Z q' j) fun z => b z j := by
    refine ⟨(hχ j).smul ((contDiff_piLp 2).1 ha j), hac.mono fun z hz h0 => hz ?_,
      (tsupport_smul_subset_left _ _).trans fun z hz => ?_⟩
    · change χ j z • a z j = 0
      rw [show a z = 0 from h0, PiLp.zero_apply, smul_zero]
    · obtain ⟨h4, h5⟩ := hχT j z hz
      exact ⟨fun h => by linarith [hT z (hZ h)], by linarith [h5.1], by linarith [h5.2]⟩
  have hbE : √(∫ z, ‖b z‖ ^ 2) ≤ |M| * E := by
    refine sqrt_integral_le (fun j z => (hM j z).1) (fun j z hz => by_contra fun h4 => hz ?_) ha hac
    obtain ⟨-, h5⟩ := hχT j z (subset_tsupport _ h4)
    exact ⟨by linarith [h5.1, (hX.hasBarriers.left j).1],
      by linarith [h5.2, (hX.hasBarriers.right j).2.2.2]⟩
  have hE : C / ρ * √(∫ z, ‖b z‖ ^ 2) + C₁ / ρ * √(∫ z, ‖b z‖ ^ 2) + ε / 2 * E ≤ ε * E := by
    have h4 : (C + C₁) / ρ * √(∫ z, ‖b z‖ ^ 2) ≤ ε / 2 * E := by
      refine (mul_le_mul_of_nonneg_left hbE (by positivity)).trans ?_
      rw [← mul_assoc, div_mul_eq_mul_div]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [div_le_iff₀ (one_pos.trans_le r1), mul_comm (ε / 2)]
      exact r6
    rw [add_div, add_mul] at h4
    linarith
  have hn := (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero).continuous
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have b1 := hb subset_union_left
  have b2 := hb subset_union_right
  obtain ⟨h4, h5⟩ := hT' a ha hac haT
  exact ⟨(pathMean_turned_sub_le (k1 ρ b r2 b1).1 (k2 ρ b r3 b1).1 (k3 ρ b r4 b2).1
      (k4 ρ b r5 b2).1 hn hn1 hw hw1 (h2 ρ b r1 b1).1 (h3 ρ b r1 b2).1 h4).trans hE,
    (pathMean_turned_sub_le (k1 ρ b r2 b1).2 (k2 ρ b r3 b1).2 (k3 ρ b r4 b2).2
      (k4 ρ b r5 b2).2 hn hn1 hw hw1 (h2 ρ b r1 b1).2 (h3 ρ b r1 b2).2 h5).trans hE⟩

end WideCurve

end SeibergWitten.VortexSurface
