/-
The solutions of the Seiberg-Witten equations at an end and near a multiple core of a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndField
import Canon.Lemmas.SeibergWitten.VortexEnd.NearTube
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeSize
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPolynomial

/-!
# Fields near a multiple core

Several sheets of an end can lie on its core. The same section of the line bundle is given by the
polynomials of the end, and by a power near the core, with different phases. The solutions for both
are close to each other near the core.

## Main results

* `SeibergWitten.VortexEnd.IsTubeSection.exp_mul_norm_eq`: the phases.
* `SeibergWitten.VortexEnd.IsTubeSection.exists_norm_sub_core_le`: the fields at the end and at the
  core are close to each other.
* `SeibergWitten.VortexEnd.IsTubeSection.exists_coreField`: the fields at the core.
-/

open Complex Filter Manifold MonopoleFloer Polynomial SeibergWitten.LargeField
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}

/-- The phases of a section at an end and at a multiple core. -/
theorem IsTubeSection.exp_mul_norm_eq (hT : T.IsAdapted he u v b₀) {ν ς j j' : ℝ} {m : ℕ}
    {a : Fin m → ℂ → ℂ} {J : Finset (Fin m)} {L L' : Set (ℝ × ℝ × ℂ)} {σ : ℝ → Y → ℍ[ℝ]}
    {θ θ' h h' : ℝ → Y → ℝ} (hθ : IsTubeSection he u T ν ς j a L σ θ h)
    (hθ' : IsTubeSection he u T ν 1 j' (fun _ : Fin J.card => 0) L' σ θ' h') {s t : ℝ} {z : ℂ}
    (hJ : ∀ i ∈ J, a i ⟨ς * s, ς * t⟩ = 0) (hz : ‖z‖ < T.radius) (hL : L ∩ L' ∈ 𝓝 (s, t, z)) :
    exp ((θ' s (T (t, z)) - θ s (T (t, z)) : ℝ) * I) * exp (j' * t * I) *
        ‖∏ i ∈ Jᶜ, (exp (-(ν * t * I)) * z - a i ⟨ς * s, ς * t⟩)‖ =
      exp (j * t * I) * ∏ i ∈ Jᶜ, (exp (-(ν * t * I)) * z - a i ⟨ς * s, ς * t⟩) := by
  -- off the core
  have key (w : ℂ) (hw : (s, t, w) ∈ L ∩ L') (hwr : ‖w‖ < T.radius) (hw0 : w ≠ 0) :
      exp ((θ' s (T (t, w)) - θ s (T (t, w)) : ℝ) * I) * exp (j' * t * I) *
          ‖∏ i ∈ Jᶜ, (exp (-(ν * t * I)) * w - a i ⟨ς * s, ς * t⟩)‖ =
        exp (j * t * I) * ∏ i ∈ Jᶜ, (exp (-(ν * t * I)) * w - a i ⟨ς * s, ς * t⟩) := by
    have h1 := (hθ.eq_smul s (t, w) hw.1).symm.trans (hθ'.eq_smul s (t, w) hw.2)
    rw [hT.direction_eq _ hwr, smul_orbitSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor,
      spinorSMul_orbitSpinor] at h1
    replace h1 := orbitSpinor_injective h1
    set x := exp (-(ν * t * I)) * w with hx
    set Q := ∏ i ∈ Jᶜ, (x - a i ⟨ς * s, ς * t⟩) with hQ
    have hx0 : x ≠ 0 := mul_ne_zero (exp_ne_zero _) hw0
    have h2 : (sheetPolynomial 1 a ⟨ς * s, ς * t⟩).eval x = x ^ J.card * Q := by
      rw [sheetPolynomial, eval_prod, ← Finset.prod_mul_prod_compl J,
        Finset.prod_congr rfl fun i hi => (by simp [hJ i hi] :
          eval x (X - C (((1 : ℝ) : ℂ) * a i ⟨ς * s, ς * t⟩)) = x), Finset.prod_const]
      simp [hQ]
    simp only [sheetPolynomial_zero, eval_pow, eval_X, h2] at h1
    obtain ⟨c, hc, hh⟩ := hθ.exists_pos
    obtain ⟨c', hc', hh'⟩ := hθ'.exists_pos
    have h3 : 0 < h s (T (t, w)) := hc.trans_le (hh _ _)
    have h4 : 0 < h' s (T (t, w)) := hc'.trans_le (hh' _ _)
    replace h1 : exp (θ s (T (t, w)) * I) * h s (T (t, w)) * (exp (j * t * I) * Q) =
        exp (θ' s (T (t, w)) * I) * h' s (T (t, w)) * exp (j' * t * I) :=
      mul_left_cancel₀ (pow_ne_zero J.card hx0) (by linear_combination h1)
    have h5 : h s (T (t, w)) * ‖Q‖ = h' s (T (t, w)) := by
      have h6 := congrArg norm h1
      have h7 (a : ℝ) : ‖exp (a * t * I)‖ = 1 := by
        rw [← ofReal_mul, norm_exp_ofReal_mul_I]
      simpa only [norm_mul, norm_exp_ofReal_mul_I, h7, norm_real, Real.norm_of_nonneg h3.le,
        Real.norm_of_nonneg h4.le, one_mul, mul_one] using h6
    have h6 : exp (θ s (T (t, w)) * I) * h s (T (t, w)) ≠ 0 :=
      mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2 h3.ne')
    refine mul_left_cancel₀ h6 ?_
    rw [h1, ← h5, ofReal_sub, sub_mul, exp_sub, ofReal_mul]
    field_simp
  -- on the core
  rcases eq_or_ne z 0 with rfl | hz0
  · have h1 : ContinuousAt (fun w : ℂ => T (t, w)) 0 :=
      (T.contMDiffAt (p := (t, 0)) hz).continuousAt.comp (by fun_prop)
    have h2 (θ : ℝ → Y → ℝ) (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × Y => θ p.1 p.2) :
        ContinuousAt (fun w : ℂ => θ s (T (t, w))) 0 :=
      (h.continuous.comp (by fun_prop : Continuous fun y => (s, y))).continuousAt.comp h1
    have h3 := h2 θ hθ.contMDiff_phase
    have h4 := h2 θ' hθ'.contMDiff_phase
    have h5 : ContinuousAt (fun w : ℂ =>
        ∏ i ∈ Jᶜ, (exp (-(ν * t * I)) * w - a i ⟨ς * s, ς * t⟩)) 0 := by
      fun_prop
    have h6 : ∀ᶠ w : ℂ in 𝓝 0, (s, t, w) ∈ L ∩ L' ∧ ‖w‖ < T.radius :=
      ((Continuous.tendsto (by fun_prop : Continuous fun w : ℂ => (s, t, w)) 0).eventually hL).and
        (continuous_norm.continuousAt.eventually (gt_mem_nhds hz))
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ)) (ContinuousAt.tendsto
      ((((continuous_ofReal.continuousAt.comp (h4.sub h3)).mul_const I).cexp.mul_const _).mul
        (continuous_ofReal.continuousAt.comp h5.norm)) |>.mono_left nhdsWithin_le_nhds)
      ((h5.const_mul _).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds h6, self_mem_nhdsWithin] with w hw hw0 using
      key w hw.1 hw.2 hw0
  · exact key z (mem_of_mem_nhds hL) hz hz0

/-- **The fields at an end and at a multiple core** are close where both are defined. -/
theorem IsTubeSection.exists_norm_sub_core_le
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hT : T.IsAdapted he u v b₀)
    {κ ν : ℝ} (hκ : 0 < κ) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {ς S S' d : ℝ}
    (hς : ς = 1 ∨ ς = -1) {m k : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets T.period (ς * ν * T.period) S a) (hd : 0 < d)
    {J : Finset (Fin m)} (hJk : J.card = k) (hJ : ∀ i ∈ J, ∀ b, S < b.re → a i b = 0)
    (hJd : ∀ i ∉ J, ∀ b, S < b.re → b.re < S' → 2 * d ≤ ‖a i b‖) {j j' : ℝ}
    {L L' : Set (ℝ × ℝ × ℂ)} {σ : ℝ → Y → ℍ[ℝ]} {θ θ' h h' : ℝ → Y → ℝ}
    (hθ : IsTubeSection he u T ν ς j a L σ θ h)
    (hθ' : IsTubeSection he u T ν 1 j' (fun _ : Fin k => 0) L' σ θ' h') :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (g : ℂ → ℂ → ℝ), ρ₀ ≤ ρ →
      IsNearPotential κ ρ T.period (ς * ν * T.period) S 1 (sheetPolynomial ρ a) g →
      IsEndVortex κ ρ S (sheetPolynomial ρ a) g → ∀ s p, S + d < ς * s → ς * s + d < S' →
      ‖p.2‖ < d → ‖p.2‖ < T.radius → L ∩ L' ∈ 𝓝 (s, p) →
      ‖tubeForm ν j ρ (fun b => g (ς * b)) s p - 2 * pathGradient e θ s (T p) -
          (tubeForm ν j' ρ (fun _ => potential κ (X ^ k)) s p -
            2 * pathGradient e θ' s (T p))‖ ≤ C / ρ ∧
        ‖spinorSMul (direction he u (T p)) (exp (θ s (T p) * I)) (tubeSpinor κ ν j ρ
            (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) s p) -
          spinorSMul (direction he u (T p)) (exp (θ' s (T p) * I)) (tubeSpinor κ ν j' ρ
            (fun _ => X ^ k) (fun _ => potential κ (X ^ k)) s p)‖ ≤ C / ρ := by
  subst hJk
  obtain ⟨C, ρ₀, h1⟩ := ha.exists_norm_sub_core_le hT hκ hν hς j j' hd hJ hJd rfl
  refine ⟨C, ρ₀, fun ρ g hρ hg hgv s p hs hs' hp hpr hL => ?_⟩
  have h2 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), S < ς * x.1 :=
    (continuous_const.mul continuous_fst).continuousAt.eventually (lt_mem_nhds (by simp; linarith))
  have h3 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖x.2.2‖ < T.radius :=
    continuous_snd.snd.norm.continuousAt.eventually (gt_mem_nhds hpr)
  obtain ⟨h4, h5⟩ := h1 ρ g (fun t y => θ' t y - θ t y) hρ hg hgv
    (hθ'.contMDiff_phase.sub hθ.contMDiff_phase) s p hs hs' hp hpr (by
      filter_upwards [h2, h3, eventually_eventually_nhds.2 hL] with x hx hxr hxL
      exact hθ.exp_mul_norm_eq hT hθ' (fun i hi => hJ i hi _ hx) hxr hxL)
  constructor
  · refine le_trans (le_of_eq (congrArg _ ?_)) h4
    have h6 := pathGradient_add (e := e) (t := s) (y := T p) (g := fun t y => θ' t y - θ t y)
      (hθ.contMDiff_phase.mdifferentiable (by simp) _)
      ((hθ'.contMDiff_phase.sub hθ.contMDiff_phase).mdifferentiable (by simp) _)
    simp only [add_sub_cancel] at h6
    rw [h6, mul_add]
    abel
  · rwa [← norm_spinorSMul_sub (hn1 (T p)) (norm_exp_ofReal_mul_I (θ s (T p))),
      spinorSMul_spinorSMul (sum_sq_eq_one (hn1 _)), ← exp_add, ← add_mul, ← ofReal_add,
      sub_add_cancel] at h5

/-- The phase has bounded derivatives up to the second order. -/
theorem IsTubeSection.exists_abs_pathDerivs_le {ν ς k : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    {L : Set (ℝ × ℝ × ℂ)} {σ : ℝ → Y → ℍ[ℝ]} {θ h : ℝ → Y → ℝ}
    (hθ : IsTubeSection he u T ν ς k a L σ θ h) :
    ∃ K, ∀ l : List (Fin 4), l.length ≤ 2 → ∀ s y, |pathDerivs e θ l s y| ≤ K := by
  choose C hC using hθ.exists_le
  obtain ⟨K, hK⟩ := ((List.finite_length_le (Fin 4) 2).image C).bddAbove
  exact ⟨K, fun l hl s y => (hC l s y).1.trans (hK ⟨l, hl, rfl⟩)⟩

/-- **Fields at a multiple core.** -/
theorem IsTubeSection.exists_coreField [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hT : T.IsAdapted he u v b₀) {κ ν : ℝ} (hκ : 0 < κ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {f : ℂ → ℝ} (hf : IsProfile κ f) {k : ℕ}
    {S r j d : ℝ} {L : Set (ℝ × ℝ × ℂ)} {Ω : Set (ℝ × Y)} {σ σ₀ P B : ℝ → Y → ℍ[ℝ]}
    {θ h : ℝ → Y → ℝ} (hr : 0 < r) (hrT : 4 * r < T.radius) (hd : 0 < d)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)
    (hθ : IsTubeSection he u T ν 1 j (fun _ : Fin k => 0) L σ₀ θ h)
    (hQ : ∀ s p, |s| ≤ S → r ≤ ‖p.2‖ → ‖p.2‖ ≤ 4 * r →
      (s, p) ∈ L ∧ (s, T p) ∈ Ω ∧ σ₀ s (T p) = σ s (T p)) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ A φ : ℝ → Y → ℍ[ℝ], ∀ s p, |s| < S → ‖p.2‖ < T.radius →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => A q.1 q.2) (s, T p) ∧
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => φ q.1 q.2) (s, T p) ∧
      (A s (T p) = tubeForm ν j ρ (fun _ => potential κ (X ^ k)) s p -
          2 * pathGradient e θ s (T p) ∧
        φ s (T p) = spinorSMul (direction he u (T p)) (exp (θ s (T p) * I))
          (tubeSpinor κ ν j ρ (fun _ => X ^ k) (fun _ => potential κ (X ^ k)) s p)) ∧
      (‖A s (T p)‖ ≤ C * ρ ∧ ‖φ s (T p)‖ ≤ C * ρ) ∧
      pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ s (T p) = 0 ∧
      (|s| + d ≤ S → r + d ≤ ‖p.2‖ → ‖p.2‖ + d ≤ 4 * r →
        ‖A s (T p) - vortexForm he u (fun _ => v) f ρ P σ s (T p)‖ ≤ C / ρ ∧
          ‖φ s (T p) - vortexSpinor κ f ρ σ B s (T p)‖ ≤ C / ρ) := by
  have ha := isSheets_zero k T.period (1 * ν * T.period) (-S - 1)
  obtain ⟨C₁, ε₁, S₁, hε₁, hS₁, h1⟩ := ha.exists_norm_tubeForm_le hκ ν j (.inl rfl)
  obtain ⟨S₂, -, h2⟩ := ha.exists_norm_sub_tubeForm_le hn hn1 hv hv1 hT hκ hν hf (.inl rfl)
  obtain ⟨c, hc, hch⟩ := hθ.exists_pos
  obtain ⟨C₂, ρ₂, h3⟩ := h2 (mul_pos hc (pow_pos hr k)) hd hσ hθ
  obtain ⟨K, hK⟩ := hθ.exists_abs_pathDerivs_le
  refine ⟨|C₁| + |C₂| + 8 * |K|, max ρ₂ 1, fun ρ hρ => ?_⟩
  obtain ⟨hρ2, hρ1⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨A, φ, h4⟩ := ha.exists_solution hT hn hν hκ.le (.inl rfl) hθ.exp_eq
    (isNearPotential_core k ρ T.period (1 * ν * T.period) (-S - 1) hκ zero_le_one)
    (isEndVortex_core k ρ (-S - 1) hκ) hθ.contMDiff_phase
  refine ⟨A, φ, fun s p hs hp => ?_⟩
  obtain ⟨h5, h6, h7, h8, h9⟩ := h4 s p (by linarith [neg_abs_le s]) hp
  simp only [sheetPolynomial_zero] at h5 h6
  obtain ⟨h10, h11⟩ := h1 ρ (max S₁ 0) _ hρ1 (le_max_left _ _) (isNearPotential_core k ρ T.period
    (1 * ν * T.period) (max S₁ 0) hκ hε₁.le) (max S₁ 0 + 1) p (by simp)
  refine ⟨h7, h8, ⟨h5, h6⟩, ⟨?_, ?_⟩, h9, fun h12 h13 h14 => ?_⟩
  · rw [h5, tubeForm_const ν j ρ _ s (max S₁ 0 + 1)]
    refine (norm_sub_le _ _).trans ((add_le_add h10 (norm_two_mul_pathGradient_le fun k =>
      hK [k] (by simp) s (T p))).trans ?_)
    have h12 := mul_le_mul_of_nonneg_right (le_abs_self C₁) hρ0.le
    have h13 := le_mul_of_one_le_right (show 0 ≤ |C₂| + 8 * |K| by positivity) hρ1
    linarith [le_abs_self K, abs_nonneg C₂]
  · rw [h6, norm_spinorSMul (sum_sq_eq_one (hn1 _)) (norm_exp_ofReal_mul_I _)]
    simp only [sheetPolynomial_zero] at h11
    refine h11.trans (mul_le_mul_of_nonneg_right ?_ hρ0.le)
    linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg K]
  · obtain ⟨h15, h16⟩ := h3 ρ _ hρ2 (isNearPotential_core k ρ T.period (1 * ν * T.period)
      (-S - 1) hκ zero_le_one) (isEndVortex_core k ρ (-S - 1) hκ) s p fun s' p' hs' hp' => by
      have h15 := abs_sub_abs_le_abs_sub s' s
      have h16 := (abs_norm_sub_norm_le p'.2 p.2).trans ((norm_snd_le (p' - p)).trans hp')
      rw [abs_le] at h16
      obtain ⟨h17, h18, h19⟩ := hQ s' p' (by linarith) (by linarith) (by linarith)
      have h20 : ‖p'.2‖ < T.radius := by linarith
      refine ⟨by linarith [neg_abs_le s'], h20, h17, h18, h19, .inl ?_⟩
      rw [← h19, hθ.eq_smul s' p' h17, norm_spinorSMul (sum_sq_eq_one (hn1 _))
        (norm_exp_ofReal_mul_I _), norm_smul, norm_orbitSpinor, norm_mul, sheetPolynomial_zero,
        eval_pow, eval_X, norm_pow, norm_mul, ← neg_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_neg,
        norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, one_mul, one_mul]
      exact mul_le_mul ((hch _ _).trans (le_abs_self _)) (pow_le_pow_left₀ hr.le (by linarith) k)
        (pow_nonneg hr.le k) (norm_nonneg _)
    rw [h5, h6, norm_sub_rev, norm_sub_rev (spinorSMul ..)]
    simp only [sheetPolynomial_zero] at h16
    have h17 : C₂ / ρ ≤ (|C₁| + |C₂| + 8 * |K|) / ρ :=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg C₁, le_abs_self C₂, abs_nonneg K]) hρ0.le
    exact ⟨h15.trans h17, h16.trans h17⟩

end SeibergWitten.VortexEnd
