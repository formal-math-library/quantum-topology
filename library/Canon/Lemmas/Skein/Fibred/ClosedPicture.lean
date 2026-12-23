/-
The closed picture of a core system over a disc of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.PositionStep

/-!
# The closed picture of a core system over a disc of a fibre chart

Let `p : M → F` be a fibred map, `ψ` a fibre chart over the chart `e` of `F`, and `c` a core
system whose shadows are regular over the complement of the closed disc of radius `r` of the
chart.  The shadows of the cores, read in the chart, are arcs of the plane which leave the plane
where the cores leave the fibre chart.  This file replaces them by closed plane curves which are
the chart shadows over a larger disc of radius `ρ`, stay outside this disc elsewhere, and are in
general position outside the disc of radius `r`: the local moves of the shadows over the disc
can then be read off from a family of closed plane curves.

The construction has two steps.  First the chart shadows are closed up far away: outside a large
disc the plane is inverted in the unit circle, the inverted arcs are joined to a point `Q` near
the origin by a cutoff, and the result is inverted back; for almost every `Q` the joined curve
misses the origin (`ParamTransversality.ae_ne_zero`).  Then the closed curves are perturbed
outside the disc of radius `ρ` by a small polynomial field which is generic
(`Reidemeister.Smooth.ae_regular_staticPert`); general position of the unperturbed points is
kept because it is an open condition (`Reidemeister.eventually_isGenericOn`).

## Main definitions and results

* `Reidemeister.IsGenericOn.comp_mul_left`: general position after a linear change of parameter.
* `Reidemeister.exists_isGenericOn_norm_gt`: closed plane curves in general position between two
  radii are put in general position outside the smaller radius, keeping a disc in between.
* `Skein.Fibred.closedShadow`, `Skein.Fibred.IsFibreChart.exists_closedShadow`: the chart
  shadows of a core system closed up far away.
* `Skein.Fibred.exists_closedPicture_static`: the closed picture of a core system.
-/

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open EuclideanGeometry (inversion)

noncomputable section

namespace Reidemeister

/-! ### General position after a change of parameter -/

/-- General position on sets of parameters after a linear change of the parameter: if the curves
`p i` of period `T` are in general position on the sets `R i`, then the curves `t ↦ p i (a * t)`
of period `T / a` are in general position on the preimages of these sets. -/
theorem IsGenericOn.comp_mul_left {ι : Type*} {T : ℝ} {p : ι → ℝ → EuclideanSpace ℝ (Fin 2)}
    {R : ι → Set ℝ} (h : IsGenericOn T p R) {a : ℝ} (ha : a ≠ 0) :
    IsGenericOn (T / a) (fun i t => p i (a * t)) fun i => {t | a * t ∈ R i} := by
  have hd : ∀ i t, deriv (fun t => p i (a * t)) t = a • deriv (p i) (a * t) := fun i t =>
    deriv_comp_mul_left a (p i) t
  have hsame : ∀ (i j : ι) (s t : ℝ), SameParam T i j (a * s) (a * t) →
      SameParam (T / a) i j s t := by
    rintro i j s t ⟨hij, k, hk⟩
    refine ⟨hij, k, ?_⟩
    field_simp
    linarith
  refine ⟨fun i t ht => ?_, fun i j s hs t ht hst hns => ?_,
    fun i j k s hs t ht u hu h1 h2 => ?_⟩
  · rw [hd]
    exact smul_ne_zero ha (h.deriv_ne_zero i _ ht)
  · rw [hd, hd, planeDet_smul_left, planeDet_smul_right]
    exact mul_ne_zero ha (mul_ne_zero ha
      (h.transversal i j _ hs _ ht hst fun hsp => hns (hsame _ _ _ _ hsp)))
  · rcases h.no_triple i j k _ hs _ ht _ hu h1 h2 with h3 | h3 | h3
    · exact Or.inl (hsame _ _ _ _ h3)
    · exact Or.inr (Or.inl (hsame _ _ _ _ h3))
    · exact Or.inr (Or.inr (hsame _ _ _ _ h3))

/-! ### A stack of circles, and general position outside a disc -/

/-- The `i`-th of a stack of unit circles of the horizontal planes of space, at the height `i`,
run through once in time `1`. -/
def stackCircle {n : ℕ} (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), ((i : ℕ) : ℝ)]

/-- The circles of the stack are smooth. -/
theorem contDiff_stackCircle {n : ℕ} (i : Fin n) : ContDiff ℝ ∞ (stackCircle i) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_const

/-- The circles of the stack have period `1`. -/
theorem periodic_stackCircle {n : ℕ} (i : Fin n) : Function.Periodic (stackCircle i) 1 := by
  intro t
  simp only [stackCircle]
  rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The circles of the stack have nowhere vanishing velocity. -/
theorem deriv_stackCircle_ne_zero {n : ℕ} (i : Fin n) (t : ℝ) : deriv (stackCircle i) t ≠ 0 := by
  intro h0
  have hd : HasDerivAt (stackCircle i) (deriv (stackCircle i) t) t :=
    ((contDiff_stackCircle i).differentiable (by simp) t).hasDerivAt
  have h1 : ∀ k : Fin 3, HasDerivAt (fun t => stackCircle i t k) 0 t := by
    intro k
    have := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
    rw [h0, map_zero] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hc := (h1 0).unique ((Real.hasDerivAt_cos _).comp t h2)
  have hs := (h1 1).unique ((Real.hasDerivAt_sin _).comp t h2)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hc' : Real.sin (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 hc.symm with h | h
    · simpa using h
    · exact absurd h hpi
  have hs' : Real.cos (2 * Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 hs.symm with h | h
    · exact h
    · exact absurd h hpi
  have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hc', hs'] at this
  norm_num at this

/-- Two parameter points of the stack of circles with the same position are the same point of
the circles. -/
theorem sameParam_of_stackCircle_eq {n : ℕ} {i j : Fin n} {s t : ℝ}
    (h : stackCircle i s = stackCircle j t) : SameParam 1 i j s t := by
  have h0 : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
    simpa [stackCircle] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
    simpa [stackCircle] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
    simpa [stackCircle] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  refine ⟨Fin.ext (Nat.cast_injective h2), ?_⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
  refine ⟨k, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have : 2 * Real.pi * (s - t) = 2 * Real.pi * (k * 1) := by linarith
  exact mul_left_cancel₀ hpi this

open Smooth in
/-- **General position outside a disc, keeping the curves in a larger disc.**  Let `σ i` be
smooth closed plane curves of period `1` which are in general position at the parameters where
their points have norm between `r` and `a`, and let `r < ρ < a` with `ρ` positive.  Then there
are smooth closed plane curves `σ' i` of period `1` which agree with the `σ i` where these lie in
the closed disc of radius `ρ`, lie outside this disc where the `σ i` do, and are in general
position at all parameters where their points have norm greater than `r`. -/
theorem exists_isGenericOn_norm_gt {n : ℕ} {σ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ∀ i, ContDiff ℝ ∞ (σ i)) (hper : ∀ i, Function.Periodic (σ i) 1) {r ρ a : ℝ}
    (hr : r < ρ) (hρ : 0 < ρ) (ha : ρ < a)
    (hgen : IsGenericOn 1 σ fun i => {t | r < ‖σ i t‖ ∧ ‖σ i t‖ < a}) :
    ∃ σ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ i, ContDiff ℝ ∞ (σ' i)) ∧
      (∀ i, Function.Periodic (σ' i) 1) ∧ (∀ i t, ‖σ i t‖ ≤ ρ → σ' i t = σ i t) ∧
      (∀ i t, ρ < ‖σ i t‖ → ρ < ‖σ' i t‖) ∧
      IsGenericOn 1 σ' fun i => {t | r < ‖σ' i t‖} := by
  -- the numbers of coefficients of the perturbing fields, and the radii
  obtain ⟨S, D, hS, hD⟩ : ∃ S D : ℕ, 42 < S ∧ 23 ≤ D := ⟨43, 23, by norm_num, le_rfl⟩
  set d : ℝ := min ((a - ρ) / 3) ((ρ - r) / 2) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hd1 : d ≤ (a - ρ) / 3 := min_le_left _ _
  have hd2 : d ≤ (ρ - r) / 2 := min_le_right _ _
  -- the damping functions, the auxiliary space curves and the closed sets of the old points
  set θ : Fin n → ℝ → ℝ := fun i t => expNegInvGlue (‖σ i t‖ ^ 2 - (ρ + d) ^ 2) with hθ
  have hθs : ∀ i, ContDiff ℝ ∞ (θ i) := fun i =>
    expNegInvGlue.contDiff.comp (((contDiff_norm_sq ℝ).comp (hσ i)).sub contDiff_const)
  have hθ0 : ∀ i t, θ i t = 0 ↔ ‖σ i t‖ ≤ ρ + d := by
    intro i t
    simp only [hθ]
    rw [expNegInvGlue.zero_iff_nonpos, sub_nonpos]
    exact sq_le_sq₀ (norm_nonneg _) (by linarith)
  have hθper : ∀ i, Function.Periodic (θ i) 1 := fun i t => by
    simp only [hθ]
    rw [hper i t]
  set R : Fin n → Set ℝ := fun i => {t | ρ - d ≤ ‖σ i t‖ ∧ ‖σ i t‖ ≤ ρ + d + d} with hR
  have hRc : ∀ i, IsClosed (R i) := fun i =>
    (isClosed_le continuous_const (hσ i).continuous.norm).inter
      (isClosed_le (hσ i).continuous.norm continuous_const)
  have hRper : ∀ i τ (m : ℤ), τ ∈ R i → τ - m * 1 ∈ R i := by
    intro i τ m hτ
    simp only [hR, mem_ofPred_eq] at hτ ⊢
    rw [(hper i).sub_int_mul_eq m]
    exact hτ
  -- the perturbed curves depend smoothly on the coefficients
  have hg : ∀ i, ContDiff ℝ 1
      fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        staticPert S D θ stackCircle σ z.1 i z.2 := fun i => by
    have hGz : ContDiff ℝ ∞
        fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
          stackCircle i z.2 := (contDiff_stackCircle i).comp contDiff_snd
    have h3 := (contDiff_pertField S D).comp (contDiff_fst.prodMk hGz)
    exact ((((hσ i).comp contDiff_snd).add
      (((hθs i).comp contDiff_snd).smul h3))).of_le (by simp)
  have hgper : ∀ i (b : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      Function.Periodic (fun x => staticPert S D θ stackCircle σ b i x) 1 := fun i b t => by
    simp only [staticPert]
    rw [hper i t, hθper i t, periodic_stackCircle i t]
  -- small coefficients move the curves little and keep the general position of the old points
  have hclose : ∀ᶠ b in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      ∀ i t, ‖θ i t • pertField S D b (stackCircle i t)‖ < d := by
    rw [eventually_all]
    intro i
    have hGz : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        stackCircle i z.2 := (contDiff_stackCircle i).continuous.comp continuous_snd
    have hθz : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        θ i z.2 := (hθs i).continuous.comp continuous_snd
    have h3 := (contDiff_pertField S D).continuous.comp (continuous_fst.prodMk hGz)
    have hc : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        θ i z.2 • pertField S D z.1 (stackCircle i z.2) := hθz.smul h3
    have h1 := eventually_forall_dist_lt (T := 1) one_pos hc
      (fun b t => by
        simp only
        rw [periodic_stackCircle i t, hθper i t])
      (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) hd0
    filter_upwards [h1] with b hb t
    have k := hb t
    simpa only [pertField_zero, smul_zero, dist_zero_right] using k
  have hopen := eventually_isGenericOn (T := 1) one_pos
    (g := fun i (z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ) =>
      staticPert S D θ stackCircle σ z.1 i z.2) hg hgper hRc hRper
    (a₀ := (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)))
    (by
      have e : (fun i x => staticPert S D θ stackCircle σ 0 i x) = σ := by
        funext i x
        simp [staticPert, pertField_zero]
      simp only [e]
      exact hgen.mono fun i t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- almost all coefficients put the new points in general position
  obtain ⟨b, ⟨hb1, hb2⟩, hb3, hb4, hb5⟩ := exists_and_of_eventually_of_ae Measure.addHaar _
    (hclose.and hopen)
    (ae_regular_staticPert hS hD hθs contDiff_stackCircle hσ
      Measure.addHaar)
  -- the three kinds of points of the perturbed curves
  have hF1 : ∀ i t, θ i t = 0 → staticPert S D θ stackCircle σ b i t = σ i t := by
    intro i t h0
    simp [staticPert, h0]
  have hF2 : ∀ i t, ‖staticPert S D θ stackCircle σ b i t - σ i t‖ < d := by
    intro i t
    simp only [staticPert, add_sub_cancel_left]
    exact hb1 i t
  have hF3 : ∀ i t, ‖σ i t‖ < ρ + d → staticPert S D θ stackCircle σ b i =ᶠ[𝓝 t] σ i := by
    intro i t ht
    filter_upwards [(isOpen_lt (hσ i).continuous.norm continuous_const).mem_nhds ht] with t' ht'
    exact hF1 i t' ((hθ0 i t').2 (le_of_lt ht'))
  have hlow : ∀ i t, ‖σ i t‖ - d < ‖staticPert S D θ stackCircle σ b i t‖ := by
    intro i t
    have h1 := norm_sub_norm_le (σ i t) (staticPert S D θ stackCircle σ b i t)
    rw [norm_sub_rev] at h1
    linarith [hF2 i t]
  have hupp : ∀ i t, ‖staticPert S D θ stackCircle σ b i t‖ < ‖σ i t‖ + d := by
    intro i t
    have h1 := norm_sub_norm_le (staticPert S D θ stackCircle σ b i t) (σ i t)
    linarith [hF2 i t]
  have hQ : ∀ i t, ‖staticPert S D θ stackCircle σ b i t‖ < ρ → ‖σ i t‖ < ρ := by
    intro i t ht
    by_cases h0 : θ i t = 0
    · rwa [hF1 i t h0] at ht
    · have h1 : ρ + d < ‖σ i t‖ := not_le.1 fun hle => h0 ((hθ0 i t).2 hle)
      linarith [hlow i t]
  have hRr : ∀ i t, ρ ≤ ‖staticPert S D θ stackCircle σ b i t‖ →
      ‖staticPert S D θ stackCircle σ b i t‖ ≤ ρ + d → t ∈ R i := by
    intro i t h1 h2
    exact ⟨by linarith [hupp i t], by linarith [hlow i t]⟩
  have hAc : ∀ i t, ρ + d < ‖staticPert S D θ stackCircle σ b i t‖ → θ i t ≠ 0 := by
    intro i t ht h0
    rw [hF1 i t h0] at ht
    exact absurd ((hθ0 i t).1 h0) (not_le.2 ht)
  have hQmem : ∀ i t, r < ‖staticPert S D θ stackCircle σ b i t‖ →
      ‖staticPert S D θ stackCircle σ b i t‖ < ρ →
      t ∈ {t | r < ‖σ i t‖ ∧ ‖σ i t‖ < a} ∧
        staticPert S D θ stackCircle σ b i t = σ i t ∧
        deriv (staticPert S D θ stackCircle σ b i) t = deriv (σ i) t := by
    intro i t h1 h2
    have h3 := hQ i t h2
    have h4 := hF3 i t (by linarith)
    refine ⟨⟨?_, by linarith⟩, h4.eq_of_nhds, h4.deriv_eq⟩
    rw [← h4.eq_of_nhds]
    exact h1
  refine ⟨staticPert S D θ stackCircle σ b, fun i => ?_, fun i => hgper i b,
    fun i t ht => hF1 i t ((hθ0 i t).2 (by linarith)), fun i t ht => ?_, ?_, ?_, ?_⟩
  · have h5 : ContDiff ℝ ∞ fun t : ℝ => pertField S D b (stackCircle i t) :=
      (contDiff_pertField_right S D b).comp (contDiff_stackCircle i)
    exact (hσ i).add ((hθs i).smul h5)
  · by_cases h0 : θ i t = 0
    · rwa [hF1 i t h0]
    · have h1 : ρ + d < ‖σ i t‖ := not_le.1 fun hle => h0 ((hθ0 i t).2 hle)
      linarith [hlow i t]
  · intro i t ht
    rcases lt_or_ge ‖staticPert S D θ stackCircle σ b i t‖ ρ with h1 | h1
    · obtain ⟨k1, -, k3⟩ := hQmem i t ht h1
      rw [k3]
      exact hgen.deriv_ne_zero i t k1
    · rcases le_or_gt ‖staticPert S D θ stackCircle σ b i t‖ (ρ + d) with h2 | h2
      · exact hb2.deriv_ne_zero i t (hRr i t h1 h2)
      · exact hb3 i t (hAc i t h2) (deriv_stackCircle_ne_zero i t)
  · intro i j s hs t ht heq hns
    have ht' : r < ‖staticPert S D θ stackCircle σ b j t‖ := ht
    have hs' : r < ‖staticPert S D θ stackCircle σ b i s‖ := hs
    rcases lt_or_ge ‖staticPert S D θ stackCircle σ b i s‖ ρ with h1 | h1
    · obtain ⟨k1, k2, k3⟩ := hQmem i s hs' h1
      obtain ⟨l1, l2, l3⟩ := hQmem j t ht' (heq ▸ h1)
      rw [k3, l3]
      exact hgen.transversal i j s k1 t l1 (by rw [← k2, ← l2, heq]) hns
    · rcases le_or_gt ‖staticPert S D θ stackCircle σ b i s‖ (ρ + d) with h2 | h2
      · exact hb2.transversal i j s (hRr i s h1 h2) t (hRr j t (heq ▸ h1) (heq ▸ h2)) heq hns
      · exact hb4 i j s t (hAc i s h2) (hAc j t (heq ▸ h2)) (deriv_stackCircle_ne_zero i s)
          (deriv_stackCircle_ne_zero j t) (fun hG => hns (sameParam_of_stackCircle_eq hG)) heq
  · intro i j k s hs t ht u hu h12 h23
    have hs' : r < ‖staticPert S D θ stackCircle σ b i s‖ := hs
    have ht' : r < ‖staticPert S D θ stackCircle σ b j t‖ := ht
    have hu' : r < ‖staticPert S D θ stackCircle σ b k u‖ := hu
    rcases lt_or_ge ‖staticPert S D θ stackCircle σ b i s‖ ρ with h1 | h1
    · obtain ⟨k1, k2, -⟩ := hQmem i s hs' h1
      obtain ⟨l1, l2, -⟩ := hQmem j t ht' (h12 ▸ h1)
      obtain ⟨m1, m2, -⟩ := hQmem k u hu' (h23 ▸ h12 ▸ h1)
      exact hgen.no_triple i j k s k1 t l1 u m1 (by rw [← k2, ← l2, h12])
        (by rw [← l2, ← m2, h23])
    · rcases le_or_gt ‖staticPert S D θ stackCircle σ b i s‖ (ρ + d) with h2 | h2
      · exact hb2.no_triple i j k s (hRr i s h1 h2) t (hRr j t (h12 ▸ h1) (h12 ▸ h2)) u
          (hRr k u (h23 ▸ h12 ▸ h1) (h23 ▸ h12 ▸ h2)) h12 h23
      · by_contra hcon
        rw [not_or, not_or] at hcon
        exact hb5 i j k s t u (hAc i s h2) (hAc j t (h12 ▸ h2)) (hAc k u (h23 ▸ h12 ▸ h2))
          (deriv_stackCircle_ne_zero i s) (deriv_stackCircle_ne_zero j t)
          (deriv_stackCircle_ne_zero k u)
          (fun hG => hcon.1 (sameParam_of_stackCircle_eq hG))
          (fun hG => hcon.2.1 (sameParam_of_stackCircle_eq hG))
          (fun hG => hcon.2.2 (sameParam_of_stackCircle_eq hG)) h12 h23

end Reidemeister

namespace Skein.Fibred

/-! ### The inversion of the plane -/

/-- The inversion of the plane in the unit circle inverts the norm. -/
theorem norm_inversion_zero_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖inversion 0 1 x‖ = ‖x‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center 0 x 1

/-- A smooth map of the plane which is the inversion in the unit circle outside the disc of
radius `a`. -/
def softInv (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖x‖ ^ 2 + expNegInvGlue (a ^ 2 - ‖x‖ ^ 2))⁻¹ • x

/-- The softened inversion is smooth. -/
theorem contDiff_softInv {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (softInv a) := by
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) =>
      ‖x‖ ^ 2 + expNegInvGlue (a ^ 2 - ‖x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
  refine (h1.inv fun x => ?_).smul contDiff_id
  have h2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  rcases lt_or_ge (‖x‖ ^ 2) (a ^ 2) with h3 | h3
  · have := expNegInvGlue.pos_of_pos (sub_pos.2 h3)
    linarith
  · have := expNegInvGlue.nonneg (a ^ 2 - ‖x‖ ^ 2)
    have : 0 < a ^ 2 := by positivity
    linarith

/-- Outside the disc of radius `a` the softened inversion is the inversion. -/
theorem softInv_of_le {a : ℝ} (ha : 0 ≤ a) {x : EuclideanSpace ℝ (Fin 2)} (hx : a ≤ ‖x‖) :
    softInv a x = inversion 0 1 x := by
  have h1 : a ^ 2 - ‖x‖ ^ 2 ≤ 0 := sub_nonpos.2 (pow_le_pow_left₀ ha hx 2)
  rw [softInv, expNegInvGlue.zero_of_nonpos h1, add_zero]
  simp [inversion]

/-! ### A generic point -/

/-- **A generic point is not on a curve of combinations.**  Let `ν` be a function and `W` a
curve in a vector space of dimension at least two, both continuously differentiable.  Then for
almost every point `Q` the curve `(1 - ν) • Q + W` does not pass through the origin at any
parameter at which `ν` is not `1`. -/
theorem ae_forall_one_sub_smul_add_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hV : 1 < Module.finrank ℝ V)
    (μ : Measure V) [μ.IsAddHaarMeasure] {ν : ℝ → ℝ} {W : ℝ → V} (hν : ContDiff ℝ 1 ν)
    (hW : ContDiff ℝ 1 W) : ∀ᵐ Q ∂μ, ∀ s, ν s ≠ 1 → (1 - ν s) • Q + W s ≠ 0 := by
  set G : V × ℝ → V := fun z => (1 - ν z.2) • z.1 + W z.2 with hG
  set Ω : Set (V × ℝ) := {z | ν z.2 ≠ 1} with hΩ
  have hΩo : IsOpen Ω := isOpen_ne_fun (hν.continuous.comp continuous_snd) continuous_const
  have hGs : ContDiff ℝ 1 G :=
    ((contDiff_const.sub (hν.comp contDiff_snd)).smul contDiff_fst).add (hW.comp contDiff_snd)
  have hdim : Module.finrank ℝ ℝ < Module.finrank ℝ V := by
    rw [Module.finrank_self]
    exact hV
  have hsurj : ∀ z ∈ Ω, G z = 0 →
      Function.Surjective (fderiv ℝ G z ∘L ContinuousLinearMap.inl ℝ V ℝ) := by
    rintro ⟨v, x⟩ hz -
    have hd : DifferentiableAt ℝ G (v, x) := hGs.differentiable (by simp) (v, x)
    have h0 : HasFDerivAt (fun v' : V => ((v', x) : V × ℝ))
        (ContinuousLinearMap.inl ℝ V ℝ) v :=
      (hasFDerivAt_id v).prodMk (hasFDerivAt_const x v)
    have h1 : HasFDerivAt (fun v' : V => G (v', x))
        ((fderiv ℝ G (v, x)).comp (ContinuousLinearMap.inl ℝ V ℝ)) v :=
      HasFDerivAt.comp (g := G) (f := fun v' : V => ((v', x) : V × ℝ)) v hd.hasFDerivAt h0
    have h2 : HasFDerivAt (fun v' : V => G (v', x))
        ((1 - ν x) • ContinuousLinearMap.id ℝ V) v := by
      have h3 : HasFDerivAt (fun v' : V => (1 - ν x) • v' + W x)
          ((1 - ν x) • ContinuousLinearMap.id ℝ V) v :=
        ((hasFDerivAt_id v).const_smul (1 - ν x)).add_const _
      exact h3
    have h4 := h1.unique h2
    have hne : 1 - ν x ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    intro y
    refine ⟨(1 - ν x)⁻¹ • y, ?_⟩
    rw [h4]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  filter_upwards [ParamTransversality.ae_ne_zero μ hΩo hGs.contDiffOn hdim hsurj] with Q hQ s hs
  exact hQ s hs

/-! ### Closing up the chart shadow of a curve far away -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A bump function on the plane which is `1` on the disc of radius `|b| + 1` about the origin
and vanishes outside the disc of radius `|b| + 2`. -/
def farBump (b : ℝ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨|b| + 1, |b| + 2, by positivity, by linarith⟩

/-- The far field of the curve `σ`: the combination of the point `Q` of the plane and of the
softened inversion `softInv a` of the chart shadow of `σ` with the weights `1 - ν` and `ν`, where
`ν` is the bump function `farBump b` of the chart shadow, extended by zero.  It is the softened
inversion of the chart shadow where the chart shadow has norm at most `|b| + 1`, and the point
`Q` where the chart shadow has norm at least `|b| + 2` or the shadow lies outside the domain of
the chart. -/
def farField (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (a b : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2)) (σ : ℝ → M) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - cutAlong p e (farBump b) σ s) • Q +
    cutAlong p e (farBump b) σ s • softInv a (e (p (σ s)))

open Classical in
/-- The chart shadow of the curve `σ` closed up far away: the chart shadow `e ∘ p ∘ σ` at the
parameters where it is defined and has norm less than `b`, and the inversion in the unit circle
of the far field at the other parameters. -/
def closedShadow (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (a b : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2)) (σ : ℝ → M) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if p (σ s) ∈ e.source ∧ ‖e (p (σ s))‖ < b then e (p (σ s))
  else inversion 0 1 (farField p e a b Q σ s)

omit [TopologicalSpace M] in
/-- The closed-up chart shadow depends only on the point of the curve. -/
theorem closedShadow_congr {a b : ℝ} {Q : EuclideanSpace ℝ (Fin 2)} {σ : ℝ → M} {s t : ℝ}
    (hst : σ s = σ t) : closedShadow p e a b Q σ s = closedShadow p e a b Q σ t := by
  unfold closedShadow farField
  rw [cutAlong_congr hst, hst]

omit [TopologicalSpace M] in
/-- Where the chart shadow is defined and has norm less than `b`, the closed-up chart shadow is
the chart shadow. -/
theorem closedShadow_of_lt {a b : ℝ} {Q : EuclideanSpace ℝ (Fin 2)} {σ : ℝ → M} {s : ℝ}
    (hs : p (σ s) ∈ e.source) (hb : ‖e (p (σ s))‖ < b) :
    closedShadow p e a b Q σ s = e (p (σ s)) :=
  if_pos ⟨hs, hb⟩

/-- The cutoff of the far field is smooth along a smooth curve of interior points. -/
theorem IsFibreChart.contDiff_cutAlong_farBump [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hint : ∀ s, I.IsInteriorPoint (σ s)) (b : ℝ) :
    ContDiff ℝ ∞ (cutAlong p e (farBump b) σ) := by
  have h1 := h.contDiff_cutAlong_smul hp hσ hint (f := farBump b) (farBump b).contDiff
    (x₀ := 0) (r := |b| + 2) (fun _ hx => (farBump b).zero_of_le_dist hx.le)
    (B := fun _ => (1 : ℝ)) (fun _ _ => contDiffAt_const)
  have h2 : cutAlong p e (farBump b) σ = fun s => cutAlong p e (farBump b) σ s • (1 : ℝ) := by
    funext s
    simp
  rw [h2]
  exact h1

/-- The weighted inverted chart shadow is smooth along a smooth curve of interior points. -/
theorem IsFibreChart.contDiff_cutAlong_smul_softInv [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hint : ∀ s, I.IsInteriorPoint (σ s)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContDiff ℝ ∞ fun s => cutAlong p e (farBump b) σ s • softInv a (e (p (σ s))) :=
  h.contDiff_cutAlong_smul hp hσ hint (f := farBump b) (farBump b).contDiff
    (x₀ := 0) (r := |b| + 2) (fun _ hx => (farBump b).zero_of_le_dist hx.le)
    (fun s hs => (contDiff_softInv ha).contDiffAt.comp s (h.contDiffAt_comp hσ (hint s) hs))

/-- The far field is smooth along a smooth curve of interior points. -/
theorem IsFibreChart.contDiff_farField [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hint : ∀ s, I.IsInteriorPoint (σ s)) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (Q : EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (farField p e a b Q σ) :=
  ((contDiff_const.sub (h.contDiff_cutAlong_farBump hp hσ hint b)).smul contDiff_const).add
    (h.contDiff_cutAlong_smul_softInv hp hσ hint ha b)

/-- For almost every point `Q` the far field does not vanish where its cutoff is not `1`. -/
theorem IsFibreChart.ae_farField_ne_zero [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hint : ∀ s, I.IsInteriorPoint (σ s)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᵐ Q ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ s, cutAlong p e (farBump b) σ s ≠ 1 → farField p e a b Q σ s ≠ 0 :=
  ae_forall_one_sub_smul_add_ne (by rw [finrank_euclideanSpace_fin]; norm_num) volume
    ((h.contDiff_cutAlong_farBump hp hσ hint b).of_le (by simp))
    ((h.contDiff_cutAlong_smul_softInv hp hσ hint ha b).of_le (by simp))

omit [TopologicalSpace M] in
/-- At the parameters where the chart shadow is not defined or has norm at least `b`, the far
field of a generic point `Q` of norm less than `1 / a` does not vanish and has norm less than
`1 / a`. -/
theorem farField_ne_zero_and_norm_lt {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {Q : EuclideanSpace ℝ (Fin 2)} (hQ : ‖Q‖ < a⁻¹) {σ : ℝ → M}
    (hne : ∀ s, cutAlong p e (farBump b) σ s ≠ 1 → farField p e a b Q σ s ≠ 0) {s : ℝ}
    (hs : ¬ (p (σ s) ∈ e.source ∧ ‖e (p (σ s))‖ < b)) :
    farField p e a b Q σ s ≠ 0 ∧ ‖farField p e a b Q σ s‖ < a⁻¹ := by
  by_cases hm : p (σ s) ∈ e.source
  · have hb : b ≤ ‖e (p (σ s))‖ := not_lt.1 fun hlt => hs ⟨hm, hlt⟩
    have hsoft : softInv a (e (p (σ s))) = inversion 0 1 (e (p (σ s))) :=
      softInv_of_le ha.le (hab.le.trans hb)
    have hpos : 0 < ‖e (p (σ s))‖ := (ha.trans hab).trans_le hb
    have hinv : ‖inversion 0 1 (e (p (σ s)))‖ < a⁻¹ := by
      rw [norm_inversion_zero_one]
      exact (inv_lt_inv₀ hpos ha).2 (hab.trans_le hb)
    refine ⟨?_, ?_⟩
    · by_cases h1 : cutAlong p e (farBump b) σ s = 1
      · rw [farField, h1, sub_self, zero_smul, zero_add, one_smul, hsoft]
        exact fun h0 => (norm_pos_iff.1 hpos)
          ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h0)
      · exact hne s h1
    · rw [farField, hsoft, cutAlong_of_mem hm]
      have h0 : 0 ≤ farBump b (e (p (σ s))) := (farBump b).nonneg
      have h1 : farBump b (e (p (σ s))) ≤ 1 := (farBump b).le_one
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_nonneg (sub_nonneg.2 h1)]
      rcases le_or_gt (farBump b (e (p (σ s)))) (1 / 2) with h2 | h2
      · nlinarith [mul_le_mul_of_nonneg_left hinv.le h0, norm_nonneg Q]
      · nlinarith [mul_le_mul_of_nonneg_left hQ.le (sub_nonneg.2 h1),
          norm_nonneg (inversion 0 1 (e (p (σ s))))]
  · have h1 : cutAlong p e (farBump b) σ s = 0 := cutAlong_of_notMem hm
    have h2 : farField p e a b Q σ s = Q := by
      rw [farField, h1, sub_zero, one_smul, zero_smul, add_zero]
    refine ⟨hne s (by rw [h1]; exact zero_ne_one), ?_⟩
    rw [h2]
    exact hQ

omit [TopologicalSpace M] in
/-- At the parameters where the chart shadow is not defined or has norm at least `b`, the
closed-up chart shadow of a generic point `Q` of norm less than `1 / a` has norm greater than
`a`. -/
theorem lt_norm_closedShadow {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {Q : EuclideanSpace ℝ (Fin 2)} (hQ : ‖Q‖ < a⁻¹) {σ : ℝ → M}
    (hne : ∀ s, cutAlong p e (farBump b) σ s ≠ 1 → farField p e a b Q σ s ≠ 0) {s : ℝ}
    (hs : ¬ (p (σ s) ∈ e.source ∧ ‖e (p (σ s))‖ < b)) :
    a < ‖closedShadow p e a b Q σ s‖ := by
  obtain ⟨h1, h2⟩ := farField_ne_zero_and_norm_lt ha hab hQ hne hs
  rw [closedShadow, if_neg hs, norm_inversion_zero_one]
  exact (lt_inv_comm₀ ha (norm_pos_iff.2 h1)).2 h2

/-- The closed-up chart shadow of a smooth curve of interior points, for a generic point `Q` of
norm less than `1 / a`, is smooth. -/
theorem IsFibreChart.contDiff_closedShadow [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ σ)
    (hint : ∀ s, I.IsInteriorPoint (σ s)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {Q : EuclideanSpace ℝ (Fin 2)} (hQ : ‖Q‖ < a⁻¹)
    (hne : ∀ s, cutAlong p e (farBump b) σ s ≠ 1 → farField p e a b Q σ s ≠ 0) :
    ContDiff ℝ ∞ (closedShadow p e a b Q σ) := by
  have hcont : Continuous fun s => p (σ s) := hp.continuous_comp hσ.continuous hint
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : p (σ s) ∈ e.source ∧ ‖e (p (σ s))‖ < b + 1
  · -- near `s` the closed-up shadow is the chart shadow
    have h1 : ContDiffAt ℝ ∞ (fun t => e (p (σ t))) s := h.contDiffAt_comp hσ (hint s) hs.1
    refine h1.congr_of_eventuallyEq ?_
    have hopen : IsOpen (e.source ∩ e ⁻¹' ball 0 (b + 1)) := e.isOpen_inter_preimage isOpen_ball
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds ⟨hs.1, mem_ball_zero_iff.2 hs.2⟩)] with t ht
    have ht1 : p (σ t) ∈ e.source := ht.1
    have ht2 : ‖e (p (σ t))‖ < b + 1 := mem_ball_zero_iff.1 ht.2
    by_cases hlt : ‖e (p (σ t))‖ < b
    · exact closedShadow_of_lt ht1 hlt
    · have hle : b ≤ ‖e (p (σ t))‖ := not_lt.1 hlt
      have h3 : cutAlong p e (farBump b) σ t = 1 := by
        rw [cutAlong_of_mem ht1]
        refine (farBump b).one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
        exact ht2.le.trans (by
          show b + 1 ≤ |b| + 1
          linarith [le_abs_self b])
      rw [closedShadow, if_neg fun hc => hlt hc.2, farField, h3, sub_self, zero_smul, zero_add,
        one_smul, softInv_of_le ha.le (hab.le.trans hle),
        EuclideanGeometry.inversion_inversion 0 one_ne_zero]
  · -- near `s` the closed-up shadow is the inversion of the far field
    have h1 : p (σ s) ∉ chartDisc e 0 b := by
      intro hmem
      obtain ⟨k1, k2⟩ := h.mem_chartDisc_iff.1 hmem
      rw [dist_zero_right] at k2
      exact hs ⟨k1, by linarith⟩
    have hfar : ∀ t, p (σ t) ∉ chartDisc e 0 b →
        ¬ (p (σ t) ∈ e.source ∧ ‖e (p (σ t))‖ < b) := by
      intro t ht hc
      exact ht (h.mem_chartDisc_iff.2 ⟨hc.1, by rw [dist_zero_right]; exact hc.2.le⟩)
    have h2 : closedShadow p e a b Q σ =ᶠ[𝓝 s]
        fun t => inversion 0 1 (farField p e a b Q σ t) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        ((h.isClosed_chartDisc 0 b).isOpen_compl.mem_nhds h1)] with t ht
      rw [closedShadow, if_neg (hfar t ht)]
    have h3 := (farField_ne_zero_and_norm_lt ha hab hQ hne (hfar s h1)).1
    exact (contDiffAt_const.inversion contDiffAt_const
      (h.contDiff_farField hp hσ hint ha b Q).contDiffAt h3).congr_of_eventuallyEq h2

/-! ### The closed picture -/

/-- **Closing up the chart shadows of a core system.**  Let `0 < a < b`.  There are smooth closed
plane curves of period `1` which are the chart shadows of the cores at the parameters where
these are defined and have norm less than `b`, and have norm greater than `a` at all other
parameters. -/
theorem IsFibreChart.exists_closedShadow [T2Space F] (h : IsFibreChart o p e ψ)
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ σ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ i, ContDiff ℝ ∞ (σ i)) ∧
      (∀ i, Function.Periodic (σ i) 1) ∧
      (∀ i s, p (c i s) ∈ e.source → ‖e (p (c i s))‖ < b → σ i s = e (p (c i s))) ∧
      ∀ i s, ¬ (p (c i s) ∈ e.source ∧ ‖e (p (c i s))‖ < b) → a < ‖σ i s‖ := by
  have hae : ∀ᵐ Q ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ∀ i s,
      cutAlong p e (farBump b) (c i) s ≠ 1 → farField p e a b Q (c i) s ≠ 0 :=
    ae_all_iff.2 fun i => h.ae_farField_ne_zero hp (hc.1 i) (hc.2.2.2.2 i) ha b
  have hev : ∀ᶠ Q in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ‖Q‖ < a⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (inv_pos.2 ha)] with Q hQ
    exact mem_ball_zero_iff.1 hQ
  obtain ⟨Q, hQ, hne⟩ := Reidemeister.Smooth.exists_and_of_eventually_of_ae volume _ hev hae
  exact ⟨fun i => closedShadow p e a b Q (c i),
    fun i => h.contDiff_closedShadow hp (hc.1 i) (hc.2.2.2.2 i) ha hab hQ (hne i),
    fun i s => closedShadow_congr (hc.2.1 i s), fun i s hs hb => closedShadow_of_lt hs hb,
    fun i s hs => lt_norm_closedShadow ha hab hQ (hne i) hs⟩

/-- **The closed picture of a core system over a disc of a fibre chart.**  Let the shadows of a
core system be regular over the complement of the closed disc of radius `r` of the base chart
`e` of a fibre chart, and let `r < ρ`.  Then there are smooth closed plane curves `σ i` of period
`2π` which are the shadows of the cores, read in the chart and with the parameter rescaled, at
all parameters whose shadow lies over the closed disc of radius `ρ`, stay outside this disc at
all other parameters, and are in general position at the parameters where they are outside the
closed disc of radius `r`. -/
theorem exists_closedPicture_static [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {r ρ : ℝ}
    (hρ : r < ρ) (hreg : IsRegularOver o p c (e.symm '' Metric.closedBall 0 r)ᶜ) :
    ∃ σ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2), (∀ i, ContDiff ℝ ∞ (σ i)) ∧
      (∀ i, Function.Periodic (σ i) (2 * Real.pi)) ∧
      (∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 ρ →
        σ i (2 * Real.pi * s) = e (p (c i s))) ∧
      (∀ i s, p (c i s) ∉ e.symm '' Metric.closedBall 0 ρ → ρ < ‖σ i (2 * Real.pi * s)‖) ∧
      Reidemeister.IsGenericOn (2 * Real.pi) σ fun i => {t | r < ‖σ i t‖} := by
  -- a positive radius `ρ'` at least `ρ`, and the chart shadows closed up beyond `ρ' + 2`
  set ρ' : ℝ := max ρ 1 with hρ'
  have h1 : ρ ≤ ρ' := le_max_left _ _
  have h2 : (0 : ℝ) < ρ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨σ₀, hσ₀s, hσ₀p, hσ₀eq, hσ₀far⟩ := hψ.exists_closedShadow hp hc (a := ρ' + 1)
    (b := ρ' + 2) (by linarith) (by linarith)
  have hreal : ∀ i t, ‖σ₀ i t‖ < ρ' + 1 →
      p (c i t) ∈ e.source ∧ ‖e (p (c i t))‖ < ρ' + 2 := by
    intro i t ht
    by_contra hcon
    exact absurd (hσ₀far i t hcon) (not_lt.2 ht.le)
  have hev : ∀ i t, ‖σ₀ i t‖ < ρ' + 1 → σ₀ i =ᶠ[𝓝 t] fun t => e (p (c i t)) := by
    intro i t ht
    obtain ⟨k1, k2⟩ := hreal i t ht
    filter_upwards [hp.eventually_mem_disc hc (x₀ := 0) k1
      (by rw [dist_zero_right]; exact k2)] with t' ht'
    exact hσ₀eq i t' ht'.1 (by rw [← dist_zero_right]; exact ht'.2)
  -- the closed-up shadows are in general position at the points of norm between `r` and `ρ' + 1`
  have hgen : Reidemeister.IsGenericOn 1 σ₀
      fun i => {t | r < ‖σ₀ i t‖ ∧ ‖σ₀ i t‖ < ρ' + 1} := by
    have hK : ∀ i t, r < ‖σ₀ i t‖ → ‖σ₀ i t‖ < ρ' + 1 →
        p (c i t) ∈ (e.symm '' closedBall 0 r)ᶜ := by
      intro i t k1 k2 hmem
      obtain ⟨-, k3⟩ := hψ.mem_symm_image_iff.1 hmem
      rw [(hev i t k2).eq_of_nhds] at k1
      exact absurd (mem_closedBall_zero_iff.1 k3) (not_le.2 k1)
    refine ⟨fun i t ht => ?_, fun i j s hs t ht heq hne => ?_,
      fun i j k s hs t ht u hu k1 k2 => ?_⟩
    · rw [(hev i t ht.2).deriv_eq]
      exact hreg.1 e ψ hψ i t (hK i t ht.1 ht.2) (hreal i t ht.2).1
    · rw [(hev i s hs.2).deriv_eq, (hev j t ht.2).deriv_eq]
      rw [(hev i s hs.2).eq_of_nhds, (hev j t ht.2).eq_of_nhds] at heq
      have k3 : p (c i s) = p (c j t) := e.injOn (hreal i s hs.2).1 (hreal j t ht.2).1 heq
      exact Diagram.planeDet_ne_zero_of_linearIndependent
        (hreg.2.1 e ψ hψ i j s t (hK i s hs.1 hs.2) (hreal i s hs.2).1 k3
          fun hsame => hne (sameParam_one_iff.2 hsame))
    · rw [(hev i s hs.2).eq_of_nhds, (hev j t ht.2).eq_of_nhds] at k1
      rw [(hev j t ht.2).eq_of_nhds, (hev k u hu.2).eq_of_nhds] at k2
      have e1 : p (c i s) = p (c j t) := e.injOn (hreal i s hs.2).1 (hreal j t ht.2).1 k1
      have e2 : p (c j t) = p (c k u) := e.injOn (hreal j t ht.2).1 (hreal k u hu.2).1 k2
      rcases hreg.2.2 i j k s t u (hK i s hs.1 hs.2) e1 e2 with k3 | k3 | k3
      · exact Or.inl (sameParam_one_iff.2 k3)
      · exact Or.inr (Or.inl (sameParam_one_iff.2 k3))
      · exact Or.inr (Or.inr (sameParam_one_iff.2 k3))
  -- general position outside the disc of radius `r`, keeping the disc of radius `ρ'`
  obtain ⟨σ₁, hσ₁s, hσ₁p, hσ₁eq, hσ₁far, hσ₁gen⟩ :=
    Reidemeister.exists_isGenericOn_norm_gt hσ₀s hσ₀p (lt_of_lt_of_le hρ h1) h2
      (lt_add_one ρ') hgen
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨fun i t => σ₁ i ((2 * Real.pi)⁻¹ * t),
    fun i => (hσ₁s i).comp (contDiff_const.mul contDiff_id), fun i t => ?_, fun i s hs => ?_,
    fun i s hs => ?_, ?_⟩
  · show σ₁ i ((2 * Real.pi)⁻¹ * (t + 2 * Real.pi)) = σ₁ i ((2 * Real.pi)⁻¹ * t)
    rw [mul_add, inv_mul_cancel₀ hpi]
    exact hσ₁p i _
  · show σ₁ i ((2 * Real.pi)⁻¹ * (2 * Real.pi * s)) = e (p (c i s))
    rw [inv_mul_cancel_left₀ hpi]
    obtain ⟨k1, k2⟩ := hψ.mem_symm_image_iff.1 hs
    have k3 : ‖e (p (c i s))‖ ≤ ρ := mem_closedBall_zero_iff.1 k2
    have k4 : σ₀ i s = e (p (c i s)) := hσ₀eq i s k1 (by linarith)
    rw [hσ₁eq i s (by rw [k4]; linarith), k4]
  · show ρ < ‖σ₁ i ((2 * Real.pi)⁻¹ * (2 * Real.pi * s))‖
    rw [inv_mul_cancel_left₀ hpi]
    rcases le_or_gt ‖σ₀ i s‖ ρ' with k3 | k3
    · obtain ⟨k1, k2⟩ := hreal i s (by linarith)
      rw [hσ₁eq i s k3, hσ₀eq i s k1 k2]
      by_contra hcon
      exact hs (hψ.mem_symm_image_iff.2 ⟨k1, mem_closedBall_zero_iff.2 (not_lt.1 hcon)⟩)
    · exact lt_of_le_of_lt h1 (hσ₁far i s k3)
  · have k1 := hσ₁gen.comp_mul_left (inv_ne_zero hpi)
    rw [one_div, inv_inv] at k1
    exact k1

end Skein.Fibred
