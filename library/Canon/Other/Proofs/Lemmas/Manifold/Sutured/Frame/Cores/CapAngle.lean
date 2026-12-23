import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CapJump
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.SwapCutoff

/-!
# An angle that loses a level inside a body

The jump across a cap, cut off in a band of small width outside the edge and added to the angle,
gives an angle that is the old one below the band, has inside the old whole turns less the cap, and
in the band has besides these one point on each line over the region of the cap.

## Main definitions

* `Canon.Sutured.IsCappedAngle`

## Main results

* `Canon.Sutured.IsCap.exists_isCappedAngle`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- What the capped angle `θ'` is: `θ` below the band of width `δ`, the turns of `θ` less `A` in
`0 ≤ k`, and in the band those away from the lines over `D` and `A`, on each of which it has one
more, where it decreases. -/
structure IsCappedAngle (k θ θ' : N → ℝ) (δ : ℝ) (Φ : ℝ → N → N)
    (X : (x : N) → TangentSpace (𝓡 3) x) (A D : Set N) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ'
  eq_below : ∀ x, k x ≤ -δ → θ' x = θ x
  mfderiv_end : ∀ x, k x = -δ → ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) =
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v)
  turn_iff : ∀ x, 0 ≤ k x →
    ((∃ n : ℤ, θ' x = 2 * π * n) ↔ (∃ n : ℤ, θ x = 2 * π * n) ∧ x ∉ A)
  turn_iff_band : ∀ x, k x ∈ Icc (-δ) 0 → lineFoot Φ k x ∉ D ∪ A →
    ((∃ n : ℤ, θ' x = 2 * π * n) ↔ ∃ n : ℤ, θ x = 2 * π * n)
  eventually_eq : ∀ x, -δ ≤ k x → lineFoot Φ k x ∉ D ∪ A → (∃ n : ℤ, θ x = 2 * π * n) →
    ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v)
  eq_zero : ∀ x, k x ∈ Icc (-δ) 0 → lineFoot Φ k x ∈ D ∪ A → (∃ n : ℤ, θ' x = 2 * π * n) →
    θ' x = 0
  existsUnique : ∀ p ∈ D ∪ (A ∩ {x | k x = 0}), ∃ s ∈ Ico (-δ) 0, θ' (Φ s p) = 0 ∧
    (s = -δ ↔ p ∈ A) ∧ ∀ s' ∈ Icc (-δ) 0, θ' (Φ s' p) = 0 → s' = s
  slope_neg : ∀ x, k x ∈ Ioc (-δ) 0 → lineFoot Φ k x ∈ D ∪ A → θ' x = 0 →
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) < 0
  exists_isEdgeLines : ∃ δ' ∈ Ioc 0 δ, ∃ η' > (0 : ℝ), ∃ M', IsEdgeLines k θ' δ' η' M' Φ X

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [SimplyConnectedSpace N]
  {k θ : N → ℝ} {δ₀ η M : ℝ} {Φ : ℝ → N → N} {X : (x : N) → TangentSpace (𝓡 3) x} {A D : Set N}

/-- **The capped angle.** A cap has a capped angle in a band of small width. -/
theorem IsCap.exists_isCappedAngle (hcap : IsCap k θ A D) (hl : IsEdgeLines k θ δ₀ η M Φ X)
    (hδ₀ : 0 < δ₀) (hη : 0 < η) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hK : IsCompact {x | -δ₀ ≤ k x})
    (hedge : IsPreconnected {x | k x = 0}) (hne : (D ∪ (A ∩ {x | k x = 0})).Nonempty) :
    ∃ δ ∈ Ioc 0 δ₀, ∃ θ', IsCappedAngle k θ θ' δ Φ X A D := by
  classical
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hkc := hk.continuous
  have hθc := hθ.continuous
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x => (hk x).mdifferentiableAt hd0
  have hθd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) θ x := fun x => (hθ x).mdifferentiableAt hd0
  obtain ⟨ε, d, L, hL⟩ := hcap.exists_isCapJump hl hδ₀ hη hkc hθ hK hedge hne
  set σ : ℝ → ℝ := slabStep ε
  have hσ1 : ∀ v, ε ≤ v → σ v = 1 := fun v => slabStep_eq_one hL.pos
  -- the cutoff
  set d' := min d 1
  have hd' : 0 < d' := lt_min hL.gap one_pos
  obtain ⟨δ, hδ, ρ₀, hρ₀, hρ₀m, hρ₀01, hρ₀0, hρ₀1, hρ₀p, -, hkey⟩ :=
    exists_swap_cutoff (δ₀ := δ₀ / 4) (η := η) (d := d') (by linarith) hη hd'
      (|M| * (2 * π) / d') (2 * π)
  set ρ : ℝ → ℝ := fun s => ρ₀ (2 * s + δ)
  have hρs : ContDiff ℝ ∞ ρ := hρ₀.comp (by fun_prop)
  have hρ01 : ∀ s, ρ s ∈ Icc (0 : ℝ) 1 := fun s => hρ₀01 _
  have hρ0 : ∀ s, s ≤ -δ → ρ s = 0 := fun s hs => hρ₀0 _ (by linarith)
  have hρ1 : ∀ s, -(δ / 2) ≤ s → ρ s = 1 := fun s hs => hρ₀1 _ (by linarith)
  have hρp : ∀ s, -δ < s → 0 < ρ s := fun s hs => hρ₀p _ (by linarith)
  have hρd : ∀ s, deriv ρ s = 2 * deriv ρ₀ (2 * s + δ) := fun s => by
    have h := ((hρ₀.differentiable (by simp)).differentiableAt (x := 2 * s + δ)).hasDerivAt.comp s
      (((hasDerivAt_id' s).const_mul 2).add_const δ)
    show deriv (ρ₀ ∘ fun x => 2 * x + δ) s = _
    refine h.deriv.trans ?_
    ring
  have hδ4 : δ ≤ δ₀ / 4 := hδ.2
  set θ' : N → ℝ := fun x => θ x + ρ (k x) * L x
  have hθ's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' := fun x => by
    refine (hθ x).add ?_
    rcases lt_or_ge (k x) (-δ) with h | h
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hkc.continuousAt.eventually (eventually_lt_nhds h)] with y hy
      rw [hρ0 _ hy.le, zero_mul]
    · exact ((hρs.contMDiff.comp hk) x).mul (hL.contMDiffAt x (by linarith [hδ.1]))
  have hband : ∀ x, k x ∈ Icc (-δ) 0 → k x ∈ Icc (-(δ₀ / 2)) 0 := fun x hx =>
    ⟨by linarith [hx.1], hx.2⟩
  -- the angle over the cap
  have hover : ∀ x, k x ∈ Icc (-δ) 0 → lineFoot Φ k x ∈ D ∪ A →
      0 ≤ θ x ∧ θ x ≤ 2 * π - d ∧ θ' x = θ x - 2 * π * ρ (k x) * σ (θ x) := fun x hx h => by
    obtain ⟨h1, h2, h3⟩ := hL.over x (hband x hx) h
    refine ⟨h1, h2, ?_⟩
    simp only [θ', h3, σ]
    ring
  have hturn : ∀ {v : ℝ}, v ∈ Ioo (-(2 * π)) 0 → ¬ ∃ n : ℤ, v = 2 * π * n := by
    rintro v ⟨h1, h2⟩ ⟨n, rfl⟩
    have h5 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by nlinarith [pi_pos])
    have h6 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by nlinarith [pi_pos])
    omega
  -- the differential where the jump is locally constant
  have hder : ∀ x, -δ ≤ k x → lineFoot Φ k x ∉ D ∪ A → (∃ n : ℤ, θ x = 2 * π * n) →
      ∃ c : ℝ, ∀ᶠ y in 𝓝 x, θ' y = θ y + c := by
    intro x hx hxC hn
    obtain ⟨c, ⟨-, -, h⟩ | ⟨hc, -⟩⟩ := hL.locally_eq x (by linarith [hδ.1])
    · exact absurd (.inr (h hn)) hxC
    rcases le_or_gt 0 (k x) with h0 | h0
    · refine ⟨c, ?_⟩
      filter_upwards [hc, hkc.continuousAt.eventually
        (eventually_gt_nhds (show -(δ / 2) < k x by linarith [hδ.1]))] with y hy hyk
      simp only [θ', hy, hρ1 _ hyk.le, one_mul]
    · have hc0 : c = 0 := by
        rw [← hc.self_of_nhds]
        rcases hL.off x (hband x ⟨hx, h0.le⟩) hxC with h | ⟨hv, -⟩
        exacts [h, absurd hn (hturn hv)]
      refine ⟨0, ?_⟩
      filter_upwards [hc] with y hy
      simp [θ', hy, hc0]
  have hslope : ∀ x, k x ∈ Ioc (-δ) 0 → lineFoot Φ k x ∈ D ∪ A → θ' x = 0 →
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) < 0 := by
    intro x hx hC he
    have hxI : k x ∈ Icc (-δ) 0 := ⟨hx.1.le, hx.2⟩
    obtain ⟨hv0, hvd, hform⟩ := hover x hxI hC
    rw [hform] at he
    have hρx := hρp _ hx.1
    have hvpos : 0 < θ x := lt_of_le_of_ne hv0 fun h => by
      rw [← h, show σ 0 = 1 / 2 from slabStep_zero hL.pos] at he
      nlinarith [pi_pos]
    have hw : d' ≤ 2 * π * σ (θ x) - θ x := by
      rcases lt_or_ge (θ x) ε with h | h
      · linarith [min_le_right d 1, hL.lt_one, show π ≤ 2 * π * σ (θ x) by
          nlinarith [half_le_slabStep hL.pos hv0, pi_pos], two_le_pi]
      · rw [hσ1 _ h]
        linarith [min_le_left d 1]
    have hk0 : k x < 0 := lt_of_le_of_ne hx.2 fun h => by
      rw [hρ1 _ (by linarith [hδ.1]), mul_one] at he
      linarith
    have hxI' : k x ∈ Icc (-δ₀) 0 := ⟨by linarith [hx.1], hx.2⟩
    have hD : lineFoot Φ k x ∈ D := hC.resolve_right fun hA => by
      have := (hl.lineFoot_sign hθc hxI'.1 0).1
      simp only [Int.cast_zero, mul_zero] at this
      exact hvpos.ne' (this.2 (hcap.subset hA).2)
    have hev : θ' =ᶠ[𝓝 x] fun y => θ y - 2 * π * ρ (k y) * σ (θ y) := by
      filter_upwards [hkc.continuousAt.eventually (Ioo_mem_nhds hx.1 hk0),
        (hl.continuous_lineFoot hkc).continuousAt.eventually (hcap.eventually_mem _ hD)]
        with y hy hyD
      exact (hover y ⟨hy.1.le, hy.2.le⟩ (.inl (hyD (hl.lineFoot_of_mem
        ⟨by linarith [hy.1], hy.2.le⟩).1))).2.2
    have hxk : |k x| ≤ δ₀ := abs_le.2 ⟨hxI'.1, by linarith⟩
    have hF := (hasFDerivAt_snd (𝕜 := ℝ) (p := (k x, θ x))).sub
      (((((hρs.differentiable (by simp)).differentiableAt (x := k x)).hasDerivAt.comp_hasFDerivAt
        (k x, θ x) hasFDerivAt_fst).const_mul (2 * π)).mul
        ((((contDiff_slabStep ε).differentiable (by simp)).differentiableAt (x := θ x)
          ).hasDerivAt.comp_hasFDerivAt (k x, θ x) hasFDerivAt_snd))
    have hformD := mfderiv_comp_pair_apply
      (F := fun p : ℝ × ℝ => p.2 - 2 * π * ρ p.1 * σ p.2) hF (hkd x) (hθd x) (X x)
    set Dv : ℝ := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (X x))
    have hfar : Dv ≠ 0 → η ≤ θ x ∧ deriv σ (θ x) = 0 := fun hDv => by
      have hsin : η < |sin (θ x / 2)| := lt_of_not_ge fun h => hDv (hl.still x hxk h)
      have habs := hsin.trans_le abs_sin_le_abs
      rw [abs_div, abs_two, abs_of_pos hvpos] at habs
      refine ⟨by linarith, ?_⟩
      rw [EventuallyEq.deriv_eq (slabStep_flat hL.pos (v := θ x)
        (by rw [abs_of_pos hvpos]; linarith [hL.lt_eta])).2, deriv_const]
    have hval : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) =
        Dv - 2 * π * deriv ρ (k x) * σ (θ x) := by
      rw [hev.mfderiv_eq]
      refine hformD.trans ?_
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x (X x)) = 1 from hl.speed x hxk]
      by_cases hDv : Dv = 0
      · simp [Dv] at hDv
        simp [hDv, Dv, σ]
        ring
      · simp [(hfar hDv).2, Dv, σ]
        ring_nf
    rw [hval, hρd]
    set u := 2 * π * σ (θ x)
    have h1ρ : (1 - ρ (k x)) * u = u - θ x := by
      simp only [u]
      linarith
    have hu : u ≤ 2 * π := by nlinarith [(slabStep_mem_Icc ε (θ x)).2, pi_pos]
    have hu0 : 0 < u := by linarith
    have hρlt : d' / (2 * π) ≤ 1 - ρ (k x) := by
      rw [div_le_iff₀ two_pi_pos]
      nlinarith [(hρ01 (k x)).2]
    have hρlt' : 0 < 1 - ρ (k x) := lt_of_lt_of_le (by positivity) hρlt
    have hDM : |Dv / (1 - ρ (k x))| ≤ |M| * (2 * π) / d' := by
      rw [abs_div, abs_of_pos hρlt', div_le_div_iff₀ hρlt' hd']
      have h1 : |Dv| ≤ |M| := (hl.bound x hxk).trans (le_abs_self M)
      rw [div_le_iff₀ two_pi_pos] at hρlt
      nlinarith [abs_nonneg M]
    have := hkey (2 * k x + δ) u (u - θ x) (Dv / (1 - ρ (k x))) (hρx) h1ρ hw hu hDM fun h => by
      have := (hfar fun h' => h (by rw [h', zero_div])).1
      linarith
    rw [show (1 - ρ₀ (2 * k x + δ)) = 1 - ρ (k x) from rfl,
      mul_div_cancel₀ _ hρlt'.ne'] at this
    have hmono : 0 ≤ deriv ρ₀ (2 * k x + δ) := hρ₀m.deriv_nonneg
    nlinarith [mul_nonneg hmono hu0.le]
  refine ⟨δ, ⟨hδ.1, by linarith⟩, θ', hθ's, fun x hx => by simp [θ', hρ0 _ hx], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- the end of the band
    intro x hx v
    have hxδ : -(δ₀ / 2) < k x := by linarith [hδ.1]
    have hρend : deriv ρ (-δ) = 0 := by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      rw [hρ0 _ le_rfl]
      exact (hρ01 s).1
    have hLd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) L x := (hL.contMDiffAt x hxδ).mdifferentiableAt hd0
    have hF := ((((hρs.differentiable (by simp)).differentiableAt (x := k x)).hasDerivAt
      ).comp_hasFDerivAt (k x, L x) hasFDerivAt_fst).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (k x, L x)))
    have hh := mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => ρ p.1 * p.2) hF (hkd x) hLd v
    have hpd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ρ (k y) * L y) x :=
      (((hρs.contMDiff.comp hk) x).mul (hL.contMDiffAt x hxδ)).mdifferentiableAt hd0
    refine (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 + p.2)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (θ x, ρ (k x) * L x))).add hasFDerivAt_snd)
      (hθd x) hpd v).trans ?_
    simp [hh, hx, hρend, hρ0 _ le_rfl]
    erw [add_zero]
  · -- the turns inside
    intro x hx
    have hρx : ρ (k x) = 1 := hρ1 _ (by linarith [hδ.1])
    obtain ⟨j, ⟨hj, hxA⟩ | ⟨hj, hv, hA⟩⟩ := hL.inside x hx
    · refine ⟨fun ⟨n, hn⟩ => ⟨⟨n - j, ?_⟩, hxA⟩, fun ⟨⟨n, hn⟩, _⟩ => ⟨n + j, ?_⟩⟩ <;>
        simp only [θ', hρx, hj, one_mul] at * <;> push_cast <;> linarith
    · refine iff_of_false (fun ⟨n, hn⟩ => hturn (sub_slabStep_small hL.pos hL.lt_one hv)
        ⟨n - j, ?_⟩) fun h => h.2 (hA h.1)
      simp only [θ', hρx, hj, one_mul] at hn
      push_cast
      linarith
  · -- the turns in the band off the cap
    intro x hx hxC
    rcases hL.off x (hband x hx) hxC with h | ⟨hv, h⟩
    · simp [θ', h]
    · refine iff_of_false (hturn ?_) (hturn hv)
      have := sub_slabStep_neg hL.pos hL.lt_one hv (hρ01 (k x))
      simpa [θ', h, sub_eq_add_neg, mul_comm, mul_assoc, mul_left_comm] using this
  · -- the differential off the cap
    intro x hx hxC hn v
    obtain ⟨c, hc⟩ := hder x hx hxC hn
    rw [Filter.EventuallyEq.mfderiv_eq (hc : θ' =ᶠ[𝓝 x] fun y => θ y + c)]
    refine (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 + c)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (θ x, θ x))).add_const c) (hθd x) (hθd x) v).trans ?_
    simp
    rfl
  · -- the turn over the cap
    rintro x hx h ⟨n, hn⟩
    obtain ⟨h1, h2, h3⟩ := hover x hx h
    obtain ⟨h4, h5⟩ := sub_slabStep_nonneg hL.pos (v := θ x)
      ⟨h1, by linarith [hL.gap]⟩ (hρ01 (k x))
    rw [h3] at hn ⊢
    have h6 : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by nlinarith [pi_pos])
    have h7 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by nlinarith [pi_pos])
    obtain rfl : n = 0 := by omega
    simpa using hn
  · -- one point on each line
    intro p hp
    have hp0 : k p = 0 := hp.elim (fun h => hcap.subset_edge h) And.right
    have hpC : p ∈ D ∪ A := hp.imp id And.left
    have hline : ∀ s ∈ Icc (-δ) 0, k (Φ s p) = s ∧ lineFoot Φ k (Φ s p) = p := fun s hs =>
      ⟨hl.height_foot hp0 (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩),
        hl.lineFoot_line hp0 ⟨by linarith [hs.1], hs.2⟩⟩
    have hval : ∀ s ∈ Icc (-δ) 0, 0 ≤ θ (Φ s p) ∧ θ (Φ s p) ≤ 2 * π - d ∧
        θ' (Φ s p) = θ (Φ s p) - 2 * π * ρ s * σ (θ (Φ s p)) ∧ (θ (Φ s p) = 0 ↔ p ∈ A) := by
      intro s hs
      obtain ⟨hk1, hf⟩ := hline s hs
      obtain ⟨h1, h2, h3⟩ := hover (Φ s p) (hk1.symm ▸ hs) (hf.symm ▸ hpC)
      refine ⟨h1, h2, by rwa [hk1] at h3, ?_⟩
      have hsgn := (hl.lineFoot_sign hθc (x := Φ s p) (by rw [hk1]; linarith [hs.1]) 0).1
      simp only [Int.cast_zero, mul_zero, hf] at hsgn
      rw [hsgn]
      refine ⟨fun h0 => hpC.resolve_left fun hD => ?_, fun hA => (hcap.subset hA).2⟩
      linarith [(hcap.mem_Ioo p hD).1]
    have hend : θ' (Φ (-δ) p) = θ (Φ (-δ) p) := by
      rw [(hval _ ⟨le_rfl, by linarith [hδ.1]⟩).2.2.1, hρ0 _ le_rfl, mul_zero, zero_mul, sub_zero]
    by_cases hA : p ∈ A
    · refine ⟨-δ, ⟨le_rfl, by linarith [hδ.1]⟩, ?_, iff_of_true rfl hA, fun s' hs' he => ?_⟩
      · rw [hend]
        exact (hval _ ⟨le_rfl, by linarith [hδ.1]⟩).2.2.2.2 hA
      · by_contra hne'
        obtain ⟨-, -, h3, h4⟩ := hval s' hs'
        rw [h4.2 hA] at h3
        rw [h3, show σ 0 = 1 / 2 from slabStep_zero hL.pos] at he
        nlinarith [hρp s' (lt_of_le_of_ne hs'.1 (Ne.symm hne')), pi_pos]
    have hpos : ∀ s ∈ Icc (-δ) 0, 0 < θ (Φ s p) := fun s hs =>
      lt_of_le_of_ne (hval s hs).1 fun h => hA ((hval s hs).2.2.2.1 h.symm)
    have hcont : Continuous fun s => θ' (Φ s p) := hθ's.continuous.comp
      (hl.continuous.comp (continuous_id.prodMk continuous_const))
    have h0 : θ' (Φ 0 p) < 0 := by
      have h0δ : (0 : ℝ) ∈ Icc (-δ) 0 := ⟨by linarith [hδ.1], le_rfl⟩
      obtain ⟨h1, h2, h3, -⟩ := hval 0 h0δ
      rw [h3, hρ1 0 (by linarith [hδ.1]), mul_one]
      rcases lt_or_ge (θ (Φ 0 p)) ε with hε' | hε'
      · nlinarith [half_le_slabStep hL.pos h1, two_le_pi, hL.lt_one]
      · rw [hσ1 _ hε']
        linarith [hL.gap]
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (by linarith [hδ.1] : -δ ≤ 0) hcont.continuousOn
      ⟨h0.le, hend.symm ▸ (hval _ ⟨le_rfl, by linarith [hδ.1]⟩).1⟩
    have hlt : -δ < s := lt_of_le_of_ne hs.1 fun h => by
      subst h
      exact (hpos _ hs).ne' (hend.symm.trans he)
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => h0.ne (by subst h; exact he)⟩, he,
      iff_of_false hlt.ne' hA, fun s' hs' he' => ?_⟩
    have hlt' : -δ < s' := lt_of_le_of_ne hs'.1 fun h => by
      subst h
      exact (hpos _ hs').ne' (hend.symm.trans he')
    have key : ∀ a b, a ≤ b → -δ < a → b ≤ 0 → θ' (Φ a p) = 0 → θ' (Φ b p) = 0 → a = b := by
      intro a b hab ha hb ea eb
      refine eq_of_zero_of_deriv_neg hab ea eb hcont.continuousOn fun z hz hz0 => ⟨_, ?_,
        hasDerivAt_comp_integralCurve (hl.integral p) ((hθ's _).mdifferentiableAt hd0)⟩
      have hzI : z ∈ Icc (-δ) 0 := ⟨by linarith [hz.1], hz.2.trans hb⟩
      exact hslope (Φ z p) ((hline z hzI).1.symm ▸ ⟨ha.trans_le hz.1, hzI.2⟩)
        ((hline z hzI).2.symm ▸ hpC) hz0
    rcases le_total s' s with h | h
    exacts [key _ _ h hlt' hs.2 he' he, (key _ _ h hlt hs'.2 he he').symm]
  · exact hslope
  · -- lines for the capped angle
    have hnear : ∀ x, |k x| ≤ δ / 4 → ∀ᶠ y in 𝓝 x, θ' y = θ y + L y := fun x hx => by
      filter_upwards [hkc.continuousAt.eventually
        (eventually_gt_nhds (show -(δ / 2) < k x by linarith [(abs_le.1 hx).1, hδ.1]))] with y hy
      simp only [θ', hρ1 _ hy.le, one_mul]
    have hin : ∀ {x}, |k x| ≤ δ / 4 → -(δ₀ / 2) < k x ∧ |k x| ≤ δ₀ := fun {x} hx =>
      ⟨by linarith [(abs_le.1 hx).1, hδ.1], by linarith [hδ.1]⟩
    have hX : ∀ x, |k x| ≤ δ / 4 → (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x)) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (X x)) := by
      intro x hx
      obtain ⟨c, ⟨hc, hv, -⟩ | ⟨hc, -⟩⟩ := hL.locally_eq x (hin hx).1
      · have hev : θ' =ᶠ[𝓝 x] fun y => θ y + (c + -(2 * π) * σ (θ y)) := by
          filter_upwards [hnear x hx, hc] with y h1 h2
          rw [h1, h2]
        have hσd : HasDerivAt σ (deriv σ (θ x)) (θ x) :=
          ((contDiff_slabStep ε).differentiable (by simp)).differentiableAt.hasDerivAt
        have hcomp : HasFDerivAt (fun p : ℝ × ℝ => σ p.1)
            (deriv σ (θ x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (θ x, θ x) :=
          hσd.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1) (θ x, θ x) hasFDerivAt_fst
        rw [hev.mfderiv_eq]
        refine (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 + (c + -(2 * π) * σ p.1))
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := (θ x, θ x))).add
            ((hcomp.const_mul (-(2 * π))).const_add c))
          (hθd x) (hθd x) _).trans ?_
        by_cases hD : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x (X x)) = 0
        · simp [hD]
        · have hsin : η < |sin (θ x / 2)| := lt_of_not_ge fun h => hD (hl.still x (hin hx).2 h)
          have habs := hsin.trans_le abs_sin_le_abs
          rw [abs_div, abs_two] at habs
          have h0 : deriv σ (θ x) = 0 := by
            rw [EventuallyEq.deriv_eq (slabStep_flat hL.pos
              (v := θ x) (by linarith [hL.lt_eta])).2, deriv_const]
          simp [h0]
          rfl
      · have hev : θ' =ᶠ[𝓝 x] fun y => θ y + c := by
          filter_upwards [hnear x hx, hc] with y h1 h2
          rw [h1, h2]
        rw [hev.mfderiv_eq]
        refine (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 + c)
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := (θ x, θ x))).add_const c) (hθd x) (hθd x) _).trans ?_
        simp
        rfl
    -- the jump is a whole turn away from the slab
    have hsplit : ∀ x, |k x| ≤ δ / 4 → |sin (θ' x / 2)| = |sin (θ x / 2)| ∨
        |θ x| ≤ ε ∧ ∀ n : ℤ, θ' x ≠ 2 * π * n := by
      intro x hx
      have hval : θ' x = θ x + L x := (hnear x hx).self_of_nhds
      have hint : ∀ j : ℤ, L x = j * (2 * π) → |sin (θ' x / 2)| = |sin (θ x / 2)| := fun j hj => by
        rw [hval, hj, show (θ x + j * (2 * π)) / 2 = θ x / 2 + j * π by ring, sin_add_int_mul_pi,
          abs_mul, abs_neg_one_zpow, one_mul]
      obtain ⟨j, hj⟩ : ∃ j : ℤ, L x = j * (2 * π) ∨ L x = -(2 * π) * σ (θ x) + j * (2 * π) := by
        rcases le_total 0 (k x) with h0 | h0
        · obtain ⟨j, ⟨h, -⟩ | ⟨h, -⟩⟩ := hL.inside x h0
          exacts [⟨j, .inl h⟩, ⟨j, .inr h⟩]
        · have hk0 : k x ∈ Icc (-(δ₀ / 2)) 0 := ⟨(hin hx).1.le, h0⟩
          refine ⟨0, ?_⟩
          by_cases hC : lineFoot Φ k x ∈ D ∪ A
          · exact .inr (by simp [(hL.over x hk0 hC).2.2, σ])
          · rcases hL.off x hk0 hC with h | ⟨-, h⟩
            exacts [.inl (by simp [h]), .inr (by simp [h, σ])]
      rcases hj with h | h
      · exact .inl (hint j h)
      rcases lt_or_ge ε |θ x| with hε' | hε'
      · rcases (slabStep_flat hL.pos hε').1 with h1 | h1
        · exact .inl (hint j (by rw [h, show σ (θ x) = 0 from h1]; ring))
        · exact .inl (hint (j - 1) (by rw [h, show σ (θ x) = 1 from h1]; push_cast; ring))
      · refine .inr ⟨hε', fun n hn => hturn (sub_slabStep_small hL.pos hL.lt_one
          (hε'.trans_lt hL.lt_one)) ⟨n - j, ?_⟩⟩
        rw [hval, h] at hn
        push_cast
        simp only [σ] at hn
        linarith
    have htr : ∀ x, |k x| ≤ δ / 4 → sin (θ' x / 2) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ' y)) x) := by
      intro x hx hs
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
      rcases hsplit x hx with h | ⟨-, h⟩
      swap
      · exact absurd (show θ' x = 2 * π * n by linarith) (h n)
      rw [hs, abs_zero, eq_comm, abs_eq_zero] at h
      have hsurj := hl.transverse x (hin hx).2 (by rw [h, abs_zero]; exact hη.le)
      obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h
      have hθn : ∃ m : ℤ, θ x = 2 * π * m := ⟨m, by linarith⟩
      have hθ'n : ∃ n : ℤ, θ' x = 2 * π * n := ⟨n, by linarith⟩
      have hxC : lineFoot Φ k x ∉ D ∪ A := by
        rintro (hD | hA)
        · have hp := (hl.lineFoot_sign hθc (x := x) (by linarith [(hin hx).1]) m).1.1 (by linarith)
          obtain ⟨h1, h2⟩ := hcap.mem_Ioo _ hD
          rw [hp] at h1 h2
          have h6 : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by nlinarith [pi_pos])
          have h7 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [pi_pos])
          omega
        · rcases le_or_gt 0 (k x) with h0 | h0
          · rw [hl.lineFoot_of_nonneg h0] at hA
            obtain ⟨j, ⟨-, h⟩ | ⟨hj, hv, -⟩⟩ := hL.inside x h0
            · exact h hA
            · refine hturn (sub_slabStep_small hL.pos hL.lt_one hv) ⟨n - j, ?_⟩
              have := (hnear x hx).self_of_nhds
              rw [hj] at this
              push_cast
              linarith
          · have hk0 : k x ∈ Icc (-δ) 0 := ⟨by linarith [(abs_le.1 hx).1, hδ.1], h0.le⟩
            obtain ⟨n', hn'⟩ := hθ'n
            obtain ⟨-, -, h3⟩ := hover x hk0 (.inr hA)
            have hx0 : θ x = 0 := by
              have := (hl.lineFoot_sign hθc (x := x) (by linarith [(hin hx).1]) 0).1
              simp only [Int.cast_zero, mul_zero] at this
              exact this.2 (hcap.subset hA).2
            rw [h3, hx0, hρ1 _ (by linarith [(abs_le.1 hx).1, hδ.1]),
              show σ 0 = 1 / 2 from slabStep_zero hL.pos] at hn'
            have h8 : ((2 * n' : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
              push_cast
              nlinarith [pi_pos]
            have := Int.cast_injective h8
            omega
      obtain ⟨c, hc⟩ := hder x (by linarith [(abs_le.1 hx).1, hδ.1]) hxC hθn
      intro q
      obtain ⟨v, hv, hv'⟩ := exists_mfderiv_pair (hkd x) (hθd x) hsurj
        (show ℝ × ℝ from q).1 (show ℝ × ℝ from q).2
      refine ⟨v, (mfderiv_pair_apply (hkd x) ((hθ's x).mdifferentiableAt hd0) v).trans
        (Prod.ext hv (Eq.trans ?_ hv'))⟩
      show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) = _
      rw [EventuallyEq.mfderiv_eq (hc : θ' =ᶠ[𝓝 x] fun y => θ y + c)]
      refine (mfderiv_comp_pair_apply (F := fun p : ℝ × ℝ => p.1 + c)
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (θ x, θ x))).add_const c) (hθd x) (hθd x) v).trans ?_
      simp
      rfl
    have hsinc : Continuous fun x => sin (θ' x / 2) :=
      continuous_sin.comp (hθ's.continuous.div_const 2)
    set U := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, θ' y)) x)}
    obtain ⟨η₁, hη₁, hη₁K⟩ := ((hK.of_isClosed_subset (isClosed_le hkc.abs continuous_const)
      fun x (hx : |k x| ≤ δ / 4) => show -δ₀ ≤ k x by
        linarith [(abs_le.1 hx).1, hδ.1]).diff (isOpen_interior : IsOpen U)
      ).exists_forall_le' (a := 0) hsinc.abs.continuousOn fun x hx =>
        abs_pos.2 fun h => hx.2 (mem_interior_iff_mem_nhds.2
          (eventually_surjective_mfderiv_prod hk hθ's (htr x hx.1 h)))
    set η' := min η (η₁ / 2)
    have hη' : 0 < η' := lt_min hη (half_pos hη₁)
    have hstill : ∀ x, |k x| ≤ δ / 4 → |sin (θ' x / 2)| ≤ η' →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x) = (0 : ℝ) := fun x hx hs => by
      refine (hX x hx).trans (by_contra fun hD => ?_)
      have hsin : η < |sin (θ x / 2)| := lt_of_not_ge fun h => hD (hl.still x (hin hx).2 h)
      rcases hsplit x hx with h | ⟨h, -⟩
      · linarith [h ▸ hs, min_le_left η (η₁ / 2)]
      · have habs := hsin.trans_le abs_sin_le_abs
        rw [abs_div, abs_two] at habs
        linarith [hL.lt_eta]
    refine ⟨δ / 8, ⟨by linarith [hδ.1], by linarith [hδ.1]⟩, η', hη', M, hl.continuous, hl.map_zero,
      hl.map_add, hl.integral, fun x hx => hl.speed x (by linarith [hδ.1]),
      fun x hx => ?_, fun x hx => hstill x (by linarith [hδ.1]), fun x hx hs => ?_,
      fun x τ hx hτ => hl.height x τ (by linarith [hδ.1]) (by linarith [hδ.1]), ?_⟩
    · show |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x (X x))| ≤ M
      rw [hX x (by linarith [hδ.1])]
      exact hl.bound x (by linarith [hδ.1])
    · exact interior_subset (by_contra fun h => by
        linarith [hη₁K x ⟨show |k x| ≤ δ / 4 by linarith [hδ.1], h⟩, min_le_right η (η₁ / 2)])
    · intro x τ n hx hτ hn
      have hseg : ∀ s ∈ Icc (min 0 τ) (max 0 τ), |k (Φ s x)| < δ / 4 := fun s hs => by
        have hs' : |k x + s| ≤ δ / 8 := by
          rw [abs_le] at hx hτ ⊢
          rcases le_total 0 τ with h | h <;> simp [h] at hs <;> constructor <;> linarith
        rw [hl.height x s (by linarith [hδ.1]) (by linarith [hδ.1])]
        linarith [hδ.1]
      have h := map_curve_eq_add_smul (v := (0 : ℝ)) (hl.integral x) hθ's.continuous
        (V := {y | |k y| < δ / 4 ∧ |sin (θ' y / 2)| < η'})
        ((isOpen_lt hkc.abs continuous_const).inter (isOpen_lt hsinc.abs continuous_const))
        (fun y hy => ⟨(hθ's y).mdifferentiableAt hd0, hstill y hy.1.le hy.2.le⟩)
        (t₀ := 0) (a := min 0 τ) (b := max 0 τ) ⟨min_le_left _ _, le_max_left _ _⟩
        (fun s hs he => ⟨hseg s hs, by
          simp only [hl.map_zero, smul_zero, add_zero] at he
          rw [he, hn, show 2 * π * n / 2 = n * π by ring, sin_int_mul_pi, abs_zero]
          exact hη'⟩) τ ⟨min_le_right _ _, le_max_right _ _⟩
      simp only [hl.map_zero, smul_zero, add_zero] at h
      exact h.trans hn

end Canon.Sutured

end
