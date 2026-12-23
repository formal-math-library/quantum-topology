import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.AngleFamily
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.NormalTransport
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Motion

/-!
# Carrying two strips to a germ

A directed motion carries two strips, given by an angle and a twist against level normals, along
with a normal. Where it ends the angles are moved to wanted ones, the times of the twist fixed, as
soon as the linking numbers of the shifts agree. So one piecewise affine homeomorphism of space
carries the sampled strips at the start to the wanted ones at the end, which form a straight
complex.

## Main results

* `Canon.Flyping.IsTwistLift.sin_half_eq_zero_iff`
* `Canon.Flyping.exists_eventually_complexCarries_germ`
-/

noncomputable section

open Set Filter Function Real
open scoped Topology RealInnerProductSpace

namespace Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The half sine of a twist vanishes exactly at its times, up to whole shifts. -/
theorem IsTwistLift.sin_half_eq_zero_iff {n : ℕ} {z : ℕ → ℝ} {f : ℝ → ℝ} (hf : IsTwistLift n z f)
    {s : ℝ} : sin (f s / 2) = 0 ↔ ∃ i ≤ n, ∃ m : ℤ, s = z i + m := by
  have hper := add_intCast_of_add_one hf.add_one
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : f (Int.fract s) = 2 * π * ((k - (n + 1) * ⌊s⌋ : ℤ) : ℝ) := by
      have := hper (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at this
      push_cast
      linarith
    obtain ⟨i, hi, e⟩ := hf.whole _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ _ h1
    exact ⟨i, hi, ⌊s⌋, by rw [← e, Int.fract_add_floor]⟩
  · rintro ⟨i, hi, m, rfl⟩
    refine ⟨i + (n + 1) * m, ?_⟩
    rw [hper, hf.value i hi]
    push_cast
    ring

/-- **The strips of a germ are carried.** A directed motion starts at curves with level directions,
an angle `β`, a twist `ρ` and a length, and ends at curves `Q i ∘ χ i` with level directions. If
the linking numbers along `β` and along the wanted angle `F i` agree, a piecewise affine
homeomorphism of space carries the two sampled strips at the start to those at the wanted angles
`F i` and `F i - T i`, which form a straight complex. -/
theorem exists_eventually_complexCarries_germ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H V : ℝ → ι → ℝ → Space} (hH : IsDirectedMotion H V) (hV0 : ∀ i t, V 0 i t 2 = 0)
    {β ρ ℓ : ι → ℝ → ℝ} {k K₀ K kF : ι → ℤ} {n : ι → ℕ} {z' z : ι → ℕ → ℝ}
    (hβ : ∀ i, Continuous (β i)) (hβp : ∀ i t, β i (t + 1) = β i t + 2 * π * k i)
    (hρ : ∀ i, IsTwistLift (n i) (z' i) (ρ i)) (hℓ : ∀ i, Continuous (ℓ i))
    (hℓp : ∀ i, Periodic (ℓ i) 1) (hℓpos : ∀ i t, 0 < ℓ i t)
    (hlk : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), loopLinking (H 0 i)
      (fun t => H 0 i t + s • angleField (levelNormal (V 0 i t)) (V 0 i t) (β i t)) = K₀ i)
    {Q v : ι → ℝ → Space} {F T : ι → ℝ → ℝ} {χ : ι → ℝ → ℝ}
    (hQ : ∀ i, Continuous (Q i)) (hQp : ∀ i, Periodic (Q i) 1)
    (hinj : ∀ i s t, Q i s = Q i t → ∃ m : ℤ, t = s + m)
    (hdir : ∀ i, ∃ c > 0, ∃ r > 0, ∀ s t, |t - s| < r →
      c * |t - s| ≤ |⟪v i s, Q i t - Q i s⟫|)
    (hv : ∀ i, Continuous (v i)) (hvp : ∀ i, Periodic (v i) 1) (hv1 : ∀ i t, ‖v i t‖ = 1)
    (hv2 : ∀ i t, v i t 2 = 0)
    (hlink : ∀ i, ∀ (θ : ℝ → ℝ) (m : ℤ), Continuous θ → (∀ t, θ (t + 1) = θ t + 2 * π * m) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), loopLinking (Q i)
        (fun t => Q i t + s • angleField (levelNormal (v i t)) (v i t) (θ t)) = K i + m)
    (hT : ∀ i, IsTwistLift (n i) (z i) (T i)) (hz : ∀ i, ∀ l < n i, z i l < z i (l + 1))
    (hF : ∀ i, Continuous (F i)) (hFp : ∀ i t, F i (t + 1) = F i t + 2 * π * kF i)
    (hχ : ∀ i, Continuous (χ i)) (hχm : ∀ i, StrictMono (χ i))
    (hχp : ∀ i t, χ i (t + 1) = χ i t + 1) (hz' : ∀ i, ∀ l ≤ n i, z' i l ∈ Ioo (0 : ℝ) 1)
    (hz'm : ∀ i, ∀ l < n i, z' i l < z' i (l + 1)) (hval : ∀ i, ∀ l ≤ n i, χ i (z' i l) = z i l)
    (hH1 : H 1 = fun i t => Q i (χ i t)) (hV1 : V 1 = fun i t => v i (χ i t))
    (hdeg : ∀ i, K₀ i = K i + kF i) :
    (∀ N, sharedNodes N (fun i t => T i (χ i t)) = sharedNodes N ρ) ∧
    ∃ lam₀ > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      (∀ i, ∀ l ≤ n i, ∃ j : ℤ, z' i l = 2 * j / N) →
        let Γ := stripTriangles (sharedNodes N ρ)
        let q := stripVertices (sharedNodes N ρ) (sampled N fun i t => Q i (χ i t))
          (stripSpokes N lam (fun i t => levelNormal (v i (χ i t))) (fun i t => v i (χ i t))
            (fun i t => F i (χ i t)) (fun i t => T i (χ i t)) ℓ)
        IsStraightComplex Γ q ∧ ComplexCarries Γ
          (stripVertices (sharedNodes N ρ) (sampled N (H 0))
            (stripSpokes N lam (fun i t => levelNormal (V 0 i t)) (V 0) β ρ ℓ)) q := by
  have hT' := fun i =>
    (hT i).comp (z' := z' i) (hz i) (hz' i) (hχ i) (hχm i) (hχp i) (hval i)
  refine ⟨fun N => Finset.filter_congr fun x _ =>
    (hT' x.1).sin_half_eq_zero_iff.trans (hρ x.1).sin_half_eq_zero_iff.symm, ?_⟩
  have hsh : ∀ {w : Space}, ‖w‖ = 1 → w 2 = 0 → 0 < w 0 ^ 2 + w 1 ^ 2 := fun {w} h1 h2 => by
    have := inner_self_eq_one h1
    rw [h2, mul_zero, add_zero] at this
    nlinarith
  have hV0c : ∀ i, Continuous (V 0 i) := fun i =>
    (hH.continuous_dir i).comp (continuous_const.prodMk continuous_id)
  obtain ⟨nr, hnc, hnp, hn, hn0⟩ := hH.exists_normal
    (n₀ := fun i t => levelNormal (V 0 i t))
    (fun i => continuous_levelNormal (hV0c i) fun t => hsh (hH.norm_dir 0 i t) (hV0 i t))
    (fun i t => by simp [hH.periodic_dir 0 i t])
    (fun i t => norm_levelNormal (hsh (hH.norm_dir 0 i t) (hV0 i t)))
    fun i t => inner_levelNormal _
  -- the linking numbers at the end
  have hend : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ), loopLinking (Q i ∘ χ i)
      (fun t => Q i (χ i t) + s • angleField (nr 1 i t) (v i (χ i t)) (β i t)) = K i + kF i := by
    intro i
    obtain ⟨s₁, hs₁, he⟩ := hH.exists_forall_loopLinking_eq i
      (w := fun u t => angleField (nr u i t) (V u i t) (β i t))
      (continuous_angleField (hnc i) (hH.continuous_dir i) ((hβ i).comp continuous_snd))
      (fun u t => by
        simp [hnp u i t, hH.periodic_dir u i t, hβp i t, angleField, mul_comm (2 * π),
          cos_add_int_mul_two_pi, sin_add_int_mul_two_pi])
      (fun u hu t => inner_angleField (hn u hu i t).2 _)
      fun u hu t e => by
        have := norm_angleField (hH.norm_dir u i t) (hn u hu i t).1 (hn u hu i t).2 (β i t)
        simp [e] at this
    filter_upwards [hlk i, Ioc_mem_nhdsGT hs₁] with s h0 hs
    have := he s hs
    rw [hn0, h0, hdeg i, hH1, hV1] at this
    exact this.symm
  choose c hc r hr hd using hdir
  choose B R hB hR hBp hRl hB0 hR0 hB1 using fun i => exists_angle_family (hQ i) (hQp i) (hinj i)
    (hc i) (hr i) (hd i) (hv i) (hvp i) (hv1 i) (fun t => hsh (hv1 i t) (hv2 i t)) (hlink i)
    (hT i) (hz i) (hF i) (hFp i) (hχ i) (hχm i) (hχp i) (hz' i) (hz'm i) (hval i)
    ((hnc i).comp (continuous_const.prodMk continuous_id) : Continuous (nr 1 i)) (hnp 1 i)
    (fun t => (hn 1 (right_mem_Icc.2 zero_le_one) i t).1)
    (fun t => by
      have := (hn 1 (right_mem_Icc.2 zero_le_one) i t).2
      rwa [hV1] at this)
    (hβ i) (hβp i) (hρ i) (hend i)
  have f₁ : IsSpokeField H V nr (fun _ => β) (fun _ => ρ) fun _ => ℓ :=
    { hH with
      continuous_normal := hnc
      periodic_normal := hnp
      normal := hn
      continuous_angle := fun i =>
        ⟨(hβ i).comp continuous_snd, (hρ i).continuous.comp continuous_snd⟩
      shift := fun _ i => ⟨k i, n i + 1, fun s =>
        ⟨hβp i s, by rw [(hρ i).add_one]; push_cast; ring⟩⟩
      continuous_length := fun i => (hℓ i).comp continuous_snd
      periodic_length := fun _ => hℓp
      length_pos := fun _ _ => hℓpos }
  have f₂ : IsSpokeField (fun _ => H 1) (fun _ => V 1) (fun _ => nr 1) (fun u i => B i u)
      (fun u i => R i u) fun _ => ℓ :=
    { hH.comp_time continuous_const fun _ _ => right_mem_Icc.2 zero_le_one with
      continuous_normal := fun i => (hnc i).comp (continuous_const.prodMk continuous_snd)
      periodic_normal := fun _ => hnp 1
      normal := fun _ _ => hn 1 (right_mem_Icc.2 zero_le_one)
      continuous_angle := fun i => ⟨hB i, hR i⟩
      shift := fun u i => ⟨k i, n i + 1, fun s =>
        ⟨hBp i u s, by rw [(hRl i u).add_one]; push_cast; ring⟩⟩
      continuous_length := fun i => (hℓ i).comp continuous_snd
      periodic_length := fun _ => hℓp
      length_pos := fun _ _ => hℓpos }
  obtain ⟨a, ha, hA⟩ := f₁.exists_eventually_complexCarries fun _ _ _ _ => Iff.rfl
  have hfix := fun (u : ℝ) (_ : u ∈ Icc (0 : ℝ) 1) i (s : ℝ) =>
    ((hRl i u).sin_half_eq_zero_iff (s := s)).trans ((hRl i 0).sin_half_eq_zero_iff).symm
  obtain ⟨b, hb, hC⟩ := f₂.exists_eventually_complexCarries hfix
  obtain ⟨d, hd', hS⟩ := f₂.exists_eventually_isStraightComplex hfix
  refine ⟨min (min a b) d, lt_min (lt_min ha hb) hd', fun lam hl => ?_⟩
  have hl' := lt_min_iff.1 hl.2
  filter_upwards [hA lam ⟨hl.1, hl'.1.trans_le (min_le_left _ _)⟩,
    hC lam ⟨hl.1, hl'.1.trans_le (min_le_right _ _)⟩, hS lam ⟨hl.1, hl'.2⟩]
    with N h1 h2 h3 hN heven hnode
  have hzero : ∀ i s, sin (ρ i s / 2) = 0 → ∃ j : ℤ, s = 2 * j / N := fun i s hs => by
    obtain ⟨l, hl, m, rfl⟩ := (hρ i).sin_half_eq_zero_iff.1 hs
    obtain ⟨j, hj⟩ := hnode i l hl
    obtain ⟨M, hM⟩ := heven
    refine ⟨j + m * M, ?_⟩
    have hN' : (N : ℝ) = M + M := by exact_mod_cast hM
    rw [hj, eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne N)), add_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N)), hN']
    push_cast
    ring
  have e1 := h1 hN heven hzero
  have hR0' : (fun i => R i 0) = ρ := funext hR0
  have hB0' : (fun i => B i 0) = β := funext hB0
  have e2 := h2 hN heven fun i s hs => hzero i s (by rwa [hR0 i] at hs)
  have e3 := h3 hN heven (fun i s hs => hzero i s (by rwa [hR0 i] at hs)) 1
    (right_mem_Icc.2 zero_le_one)
  rw [hR0', hB0'] at e2
  rw [hR0'] at e3
  rw [hn0] at e1
  intro Γ q
  have hq : q = stripVertices (sharedNodes N ρ) (sampled N (H 1))
      (stripSpokes N lam (nr 1) (V 1) (fun i => B i 1) (fun i => R i 1) ℓ) := by
    simp only [q]
    congr 1
    · rw [hH1]
    · funext d i j
      simp only [stripSpokes, nodeSpokes, sampled, hV1]
      cases d
      · exact congrArg _ (hB1 i _).1.symm
      · exact congrArg _ (hB1 i _).2.symm
  exact hq ▸ ⟨e3, e1.trans e2⟩

end Canon.Flyping
