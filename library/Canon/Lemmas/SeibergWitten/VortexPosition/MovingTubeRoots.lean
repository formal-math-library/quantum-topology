/-
The zeros of solutions for moving fields in the tube of a closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTubeSection
import Canon.Lemmas.SeibergWitten.VortexPosition.SequenceRoots
import Canon.Lemmas.SeibergWitten.VortexPosition.SheetWinding

/-!
# The zeros in the tube of an orbit

The zeros of solutions of the Seiberg-Witten equations in the tube of a closed orbit converge to the
orbit and to the stable sheets of a surface. Then they are everywhere as near to the sheets as where
the ends begin, up to a factor and errors that are smaller than all powers.

## Main result

* `SeibergWitten.VortexPosition.HasTubeLimit.exists_hasRootsNear`
-/

open Complex EmbeddedContact.Ends Filter Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexEnd
open SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (orbitSpinor)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The winding number on circles about the core does not change along a convex set. -/
theorem hasWinding_of_convex {w : ℂ × ℂ → ℂ} {J : Set ℂ} (hJ : Convex ℝ J) {s : ℂ}
    (hw : ContinuousOn w (J ×ˢ sphere 0 ‖s‖)) (h0 : ∀ p ∈ J ×ˢ sphere (0 : ℂ) ‖s‖, w p ≠ 0)
    {b c : ℂ} (hb : b ∈ J) (hc : c ∈ J) {m : ℤ}
    (h : HasWinding (fun t => w (b, s * exp (2 * Real.pi * t * I))) 1 m) :
    HasWinding (fun t => w (c, s * exp (2 * Real.pi * t * I))) 1 m := by
  let g (x : ℝ × ℝ) : ℂ × ℂ := (b + x.1 * (c - b), s * exp (2 * Real.pi * x.2 * I))
  have hg (x : ℝ × ℝ) (hx : x.1 ∈ Icc (0 : ℝ) 1) : g x ∈ J ×ˢ sphere (0 : ℂ) ‖s‖ := by
    refine ⟨by simpa [g] using hJ.add_smul_sub_mem hb hc hx, mem_sphere_zero_iff_norm.2 ?_⟩
    have h1 : (2 * Real.pi * x.2 * I : ℂ) = (2 * Real.pi * x.2 : ℝ) * I := by push_cast; rfl
    rw [norm_mul, h1, norm_exp_ofReal_mul_I, mul_one]
  have h2 := HasWinding.of_isPreconnected (isPreconnected_Icc (a := 0) (b := 1)) (F := w ∘ g)
    (k := m) (hw.comp (by fun_prop) fun x hx => hg x hx.1) (fun s hs t => h0 _ (hg _ hs)) one_pos
    (fun s _ t => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by simpa [g] using h)
  · simpa [g] using h2
  · have h1 : (2 * Real.pi * (t + 1 : ℝ) * I : ℂ) = 2 * Real.pi * t * I + 2 * Real.pi * I := by
      push_cast
      ring
    simp only [Function.comp_apply, g, h1, exp_add, exp_two_pi_mul_I, mul_one]

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν κ R S : ℝ} {k q q' : ℕ}
  {a : Fin q → ℂ → ℂ} {a' : Fin q' → ℂ → ℂ} {r : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (h : HasTubeLimit he u T ν κ R S k a a' r z)

include h

omit [CompactSpace Y] [T2Space Y] in
/-- The zeros near the orbit. -/
theorem HasTubeLimit.exists_forall_norm_le (hs : IsStableTube T.period (ν * T.period) S k a a')
    (hR : 0 < R) (M : ℝ) : ∃ ρ ∈ Ioc 0 (R / 2), ∀ η > 0, ∀ᶠ n in atTop, ∀ c x : ℂ,
      |c.re| < M → ‖x‖ ≤ ρ → ‖tubeSection he u T ν (z n) (c, x)‖ ^ 2 < 3 / 4 →
        k ≠ 0 ∧ ‖x‖ ≤ η := by
  obtain ⟨ρ, hρ, h1⟩ := h.exists_eventually_norm_le
  obtain ⟨c₁, hc₁, h2⟩ := hs.isSheets.exists_le_of_ne_zero hs.pos (fun c hc => (hs.ne_zero c hc).1)
    (lt_add_one S) M
  obtain ⟨c₂, hc₂, h3⟩ := hs.isSheets_neg.exists_le_of_ne_zero hs.pos
    (fun c hc => (hs.ne_zero c hc).2) (lt_add_one S) M
  obtain ⟨ρ', hρ', g1, g2, g3, g4⟩ :
      ∃ ρ', 0 < ρ' ∧ ρ' ≤ ρ ∧ ρ' ≤ R / 2 ∧ ρ' ≤ c₁ / 4 ∧ ρ' ≤ c₂ / 4 :=
    ⟨min (min ρ (R / 2)) (min (c₁ / 4) (c₂ / 4)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ', ⟨hρ', g2⟩, fun η hη => ?_⟩
  filter_upwards [h1 η hη, h.eventually_norm_sub_le (min η ρ') (by positivity)] with n h4 h5
  intro c x hc hx hw
  have h6 := min_le_right η ρ'
  have h7 {y : ℂ} {κ : ℝ} (hy : κ ≤ ‖y‖) (hκ : ρ' ≤ κ / 4) (hκ0 : 0 < κ) : ¬ ‖x - y‖ ≤ min η ρ' :=
    fun h8 => by linarith [norm_sub_norm_le y x, norm_sub_rev x y]
  rcases le_or_gt |c.re| (S + 1) with h8 | h8
  · exact h4 c x h8 (hx.trans g1) hw
  rcases lt_abs.1 h8 with h8 | h8
  · refine ((h5 c x (by linarith) (by linarith)).1 hw).elim
      (fun h9 => ⟨h9.1, h9.2.trans (min_le_left _ _)⟩) fun ⟨i, hi⟩ =>
        absurd hi (h7 ((h2 c h8 (abs_lt.1 hc).2).1 i) g3 hc₁)
  · have h9 := (h5 (-c) x (by rw [neg_re]; linarith) (by linarith)).2
    rw [neg_neg] at h9
    have h10 := h3 (-c) (by rwa [neg_re]) (by rw [neg_re]; linarith [(abs_lt.1 hc).1])
    exact (h9 hw).elim (fun h9 => ⟨h9.1, h9.2.trans (min_le_left _ _)⟩) fun ⟨i, hi⟩ =>
      absurd hi (h7 (h10.1 i) g4 hc₂)

omit [CompactSpace Y] [T2Space Y] in
theorem HasTubeLimit.eventually_isSmoothFamily (hR : 0 < R) :
    ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (z n) :=
  h.eventually_isBoundedOnTube.mono fun _ hn => (hn.isBoundedAt 0 0 (by simpa using hR)).smooth

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0)

include hdir hn hT

/-- **Zeros near the orbit** count its multiplicity. -/
theorem HasTubeLimit.eventually_hasRootsNear_core (hR : 0 < R) {M ρ : ℝ} (hM : S + 1 < M)
    (hρ : 0 < ρ) (hρT : ρ < T.radius) (h1 : ∀ η > 0, ∀ᶠ n in atTop, ∀ c x : ℂ, |c.re| < M →
      ‖x‖ ≤ ρ → ‖tubeSection he u T ν (z n) (c, x)‖ ^ 2 < 3 / 4 → k ≠ 0 ∧ ‖x‖ ≤ η) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ c : ℂ, |c.re| < M →
      HasRootsNear (fun x => tubeSection he u T ν (z n) (c, x)) ρ ε (0 : Fin k → ℂ) := by
  choose b hb h2 using fun i : Fin k => h.exists_hasWinding (Nat.ne_zero_of_lt i.2)
  obtain ⟨s, h3, hs⟩ := ((eventually_all.2 h2).and (Ioo_mem_nhdsGT (lt_min hε hρ))).exists
  have hsε := hs.2.trans_le (min_le_left _ _)
  have hsρ := hs.2.trans_le (min_le_right _ _)
  filter_upwards [h.eventually_isSmoothFamily hR, eventually_all.2 h3, h1 (s / 2) (half_pos hs.1)]
    with n g1 g2 g3
  intro c hc
  refine HasRootsNear.mono (hasRootsNear_tubeSection hdir hn hT g1 (Ω := {c | |c.re| < M})
    (B := fun _ _ => 0) ?_ (fun i c _ => contDiffAt_const) hρT hs.1
    (fun i c _ => by simpa using hsρ.le) (fun i j => .inl fun _ _ => rfl)
    (fun c hc x hx hw => ⟨⟨0, Nat.pos_of_ne_zero (g3 c x hc hx hw).1⟩, ?_⟩)
    (fun i => ⟨b i, (hb i).trans_lt hM, by simpa using g2 i⟩) c hc) le_rfl hsε.le
  · have h4 : {c : ℂ | |c.re| < M} = reLm ⁻¹' Ioo (-M) M := by
      ext c
      exact abs_lt (a := c.re)
    rw [h4]
    exact (convex_Ioo _ _).linear_preimage reLm
  · rw [sub_zero]
    linarith [(g3 c x hc hx hw).2, hs.1]

omit [MeasurableSpace Y] [BorelSpace Y] h in
open Classical in
/-- **The zeros near an end** where it begins. -/
theorem eventually_hasRootsNear_append (hz : ∀ᶠ n in atTop, MonopoleFloer.IsSmoothFamily (z n))
    {τ φ : ℝ} (hτ : 0 < τ) {f : Fin q → ℂ → ℂ} (hf : IsSheets τ φ S f)
    (h0 : ∀ c : ℂ, S < c.re → ∀ i, f i c ≠ 0) (hR : R ∈ Ioc 0 T.radius)
    (hfR : ∀ c : ℂ, S < c.re → ∀ i, ‖f i c‖ ≤ R / 2) {σ : ℝ} (hσ : σ * σ = 1)
    (hZ : ∀ η > 0, ∀ᶠ n in atTop, ∀ c x : ℂ, S < c.re → ‖x‖ < R →
      ‖tubeSection he u T ν (z n) (σ * c, x)‖ ^ 2 < 3 / 4 →
        (k ≠ 0 ∧ ‖x‖ ≤ η) ∨ ∃ i, ‖x - f i c‖ ≤ η)
    (hw₀ : k ≠ 0 → ∃ c : ℂ, S < c.re ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding
      (fun t => tubeSection he u T ν (z n) (σ * c, s * exp (2 * Real.pi * t * I))) 1 k)
    (hw : ∀ i, ∃ c : ℂ, S < c.re ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding
      (fun t => tubeSection he u T ν (z n) (σ * c, f i c + s * exp (2 * Real.pi * t * I))) 1 1)
    {s t : ℝ} (hs : S < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc s t →
      HasRootsNear (fun x => tubeSection he u T ν (z n) (σ * c, x)) (3 / 4 * R) ε
        (Fin.append (0 : Fin k → ℂ) (f · c)) := by
  have hσ2 (c : ℂ) : (σ : ℂ) * (σ * c) = c := by
    rw [← mul_assoc, ← ofReal_mul, hσ, ofReal_one, one_mul]
  let F (i : Fin (k + q)) (c : ℂ) : ℂ := Fin.append (0 : Fin k → ℂ) (f · c) i
  have h1 (i) : ∃ c : ℂ, S < c.re ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, HasWinding
      (fun t => tubeSection he u T ν (z n) (σ * c, F i c + s * exp (2 * Real.pi * t * I))) 1
        ({j | F j c = F i c} : Finset (Fin (k + q))).card := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨c, hc, h1⟩ := hw₀ (Nat.ne_zero_of_lt i.2)
      have h2 : ({j | F j c = F (Fin.castAdd q i) c} : Finset (Fin (k + q))).card = k := by
        rw [Finset.card_filter, Fin.sum_univ_add]
        simp [F, h0 c hc]
      refine ⟨c, hc, ?_⟩
      rw [h2]
      simpa [F] using h1
    · obtain ⟨c, hc, h1⟩ := hw i
      obtain ⟨κ, hκ, h3⟩ := hf.exists_le
      have h4 (j) : f j c = f i c ↔ j = i := by
        refine ⟨fun h4 => by_contra fun h5 => h0 c hc j ?_, fun h4 => h4 ▸ rfl⟩
        have h6 := h3 j i h5 c hc
        rw [h4, sub_self, norm_zero, ← h4] at h6
        exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h6 hκ)
      have h2 : ({j | F j c = F (Fin.natAdd k i) c} : Finset (Fin (k + q))).card = 1 := by
        rw [Finset.card_filter, Fin.sum_univ_add]
        simp [F, (h0 c hc i).symm, h4]
      refine ⟨c, hc, ?_⟩
      rw [h2]
      simpa [F] using h1
  choose c hc h1 using h1
  obtain ⟨lo, hlo, hlo'⟩ :=
    ((eventually_all.2 fun i => Ioo_mem_nhdsGT (hc i)).and (Ioo_mem_nhdsGT hs)).exists
  obtain ⟨hi, hhi, hhi'⟩ :=
    ((eventually_all.2 fun i => eventually_gt_atTop (c i).re).and (eventually_gt_atTop t)).exists
  obtain ⟨κ, hκ, h2⟩ := hf.exists_le_of_ne_zero hτ h0 hlo'.1 hi
  obtain ⟨s', h3, h4⟩ := ((eventually_all.2 h1).and
    (Ioo_mem_nhdsGT (lt_min hε (lt_min (div_pos hκ four_pos) (div_pos hR.1 four_pos))))).exists
  have h5 := h4.2.trans_le (min_le_left _ _)
  have h6 := h4.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h7 := h4.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hz, eventually_all.2 h3, hZ (s' / 2) (half_pos h4.1)] with n g1 g2 g3
  have g4 := hasRootsNear_tubeSection hdir hn hT (ν := ν) g1
    (Ω := {c : ℂ | (σ * c : ℂ).re ∈ Ioo lo hi}) (B := fun i c => F i (σ * c))
    (R := 3 / 4 * R) ?_ (fun i c hc => ?_) ?_ h4.1 (fun i c hc => ?_) (fun i j => ?_)
    (fun c hc x hx hw => ?_) fun i => ⟨σ * c i, ?_, ?_⟩
  · intro b hb
    have g5 := HasRootsNear.mono (g4 (σ * b) (by simpa only [mem_ofPred_eq, hσ2] using
      ⟨hlo'.2.trans_le hb.1, hb.2.trans_lt hhi'⟩)) le_rfl h5.le
    simpa only [hσ2] using g5
  · rw [show {c : ℂ | (σ * c : ℂ).re ∈ Ioo lo hi} = (σ • reLm) ⁻¹' Ioo lo hi by
      ext c
      simp]
    exact (convex_Ioo _ _).linear_preimage _
  · have g5 : S < (σ * c : ℂ).re := hlo'.1.trans hc.1
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [F] using contDiffAt_const
    · have g6 := ((hf.differentiableOn i).analyticAt ((isOpen_lt continuous_const
        continuous_re).mem_nhds g5)).contDiffAt.restrict_scalars (n := ∞) ℝ
      simp only [F, Fin.append_right]
      exact g6.comp c (by fun_prop)
  · linarith [hR.1, hR.2]
  · have g5 := hfR (σ * c) (hlo'.1.trans hc.1)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [F, Fin.append_left, Pi.zero_apply, norm_zero]
      linarith [hR.1]
    · simp only [F, Fin.append_right]
      linarith [g5 i]
  · have g5 (c : ℂ) (hc : (σ * c : ℂ).re ∈ Ioo lo hi) := h2 (σ * c) hc.1 hc.2
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact .inl fun c _ => by simp [F]
    · refine .inr fun c hc => ?_
      simp only [F, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_sub, norm_neg]
      linarith [(g5 c hc).1 j]
    · refine .inr fun c hc => ?_
      simp only [F, Fin.append_left, Fin.append_right, Pi.zero_apply, sub_zero]
      linarith [(g5 c hc).1 i]
    · by_cases hij : i = j
      · exact .inl fun c _ => by rw [hij]
      · refine .inr fun c hc => ?_
        simp only [F, Fin.append_right]
        linarith [(g5 c hc).2 i j hij]
  · have g5 := g3 (σ * c) x (hlo'.1.trans hc.1) (hx.trans_lt (by linarith [hR.1]))
    rw [hσ2] at g5
    rcases g5 hw with ⟨hk, g6⟩ | ⟨i, g6⟩
    · refine ⟨Fin.castAdd q ⟨0, Nat.pos_of_ne_zero hk⟩, ?_⟩
      simp only [F, Fin.append_left, Pi.zero_apply, sub_zero]
      linarith [h4.1]
    · refine ⟨Fin.natAdd k i, ?_⟩
      simp only [F, Fin.append_right]
      linarith [h4.1]
  · simpa only [mem_ofPred_eq, hσ2] using ⟨(hlo i).2, hhi i⟩
  · simpa only [hσ2] using g2 i

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν κ R S : ℝ} {k q q' : ℕ}
  {a : Fin q → ℂ → ℂ} {a' : Fin q' → ℂ → ℂ} {r : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
  (h : HasTubeLimit he u T ν κ R S k a a' r z)
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include h hdir hn hT hν

/-- **Solutions in the tube** are nearly holomorphic over convex sets where their zeros stay near
the orbit. -/
theorem HasTubeLimit.exists_isFlatSection (hR : R ≤ T.radius) {d ε : ℝ} (hε : 0 < ε)
    (hεd : 4 * ε ≤ d) (hd : d + ε < R) : ∃ K, 0 < K ∧ ∀ (J : Set ℂ) (m : ℕ), Convex ℝ J →
      (∀ᶠ n in atTop, ∀ c ∈ J, ∀ c' ∈ ball c ε, ∀ x : ℂ, d / 2 - ε ≤ ‖x‖ → ‖x‖ ≤ d + ε →
        3 / 4 ≤ ‖tubeSection he u T ν (z n) (c', x)‖ ^ 2) →
      (∀ᶠ n in atTop, ∃ c ∈ J, HasWinding
        (fun t => tubeSection he u T ν (z n) (c, 3 / 4 * d * exp (2 * Real.pi * t * I))) 1 m) →
      ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) d m J
        (tubeSection he u T ν (z n))
        (lineConnection he u (fun t => (z n t).1) (T.flatBox ν) fun _ => orbitSpinor 1) := by
  obtain ⟨K, hK, h1⟩ := exists_isFlatSection_of_isBoundedOnTube hdir hn hT hν κ hε hd hR
  have hd0 : 0 < d := by linarith
  refine ⟨K, hK, fun J m hJ h2 h3 => ?_⟩
  filter_upwards [h.eventually_isBoundedOnTube, h.tendsto_atTop.eventually_ge_atTop K, h2, h3,
    h.eventually_isSmoothFamily (by linarith)] with n g1 g2 g3 ⟨b, hb, g4⟩ g5
  refine h1 (r n) g2 _ g1 J m fun c hc => ⟨g3 c hc, hasWinding_of_convex hJ ?_ ?_ hb hc g4⟩
  all_goals rw [show ‖(3 / 4 * d : ℂ)‖ = 3 / 4 * d by simp [abs_of_pos hd0]]
  · refine (contDiffOn_lineCoordinate hdir (T.contMDiffOn_flatBox ν) contDiffOn_const
      contMDiff_const g5).continuousOn.mono fun p hp => ?_
    exact (mem_sphere_zero_iff_norm.1 hp.2).trans_lt (by linarith)
  · intro p hp h0
    have g6 := mem_sphere_zero_iff_norm.1 hp.2
    have g7 := g3 p.1 hp.1 p.1 (mem_ball_self hε) p.2 (by linarith) (by linarith)
    rw [h0, norm_zero] at g7
    norm_num at g7

variable (hs : IsStableTube T.period (ν * T.period) S k a a') (hR : R ∈ Ioc 0 T.radius)
  (haR : ∀ c : ℂ, S < c.re → (∀ i, ‖a i c‖ ≤ R / 2) ∧ ∀ i, ‖a' i c‖ ≤ R / 2)

include hs hR haR

/-- **The zeros in the tube**: they are near the sheets everywhere, if they are so where the ends
begin. -/
theorem HasTubeLimit.exists_hasRootsNear :
    ∃ S' d d₀ C : ℝ, S < S' ∧ 0 < d₀ ∧ d₀ < d ∧ d < R / 2 ∧ ∀ᶠ n in atTop,
      let w (c x : ℂ) := tubeSection he u T ν (z n) (c, x)
      ∀ δ ≥ 0, (∀ c x : ℂ, S' < c.re → c.re < S' + 3 → ‖x‖ < d →
          (w c x = 0 → ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - a j c‖ ≤ δ) ∧
          (w (-c) x = 0 → ‖x‖ ≤ d₀ ∨ ∃ j, ‖x - a' j c‖ ≤ δ)) →
        (∀ c : ℂ, S' < c.re →
          HasRootsNear (w c) d (C * δ + 1 / r n) (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
          HasRootsNear (w (-c)) d (C * δ + 1 / r n) (Fin.append (0 : Fin k → ℂ) (a' · c))) ∧
        ∀ c : ℂ, |c.re| < S' + 1 → HasRootsNear (w c) d₀ (1 / r n) (0 : Fin k → ℂ) := by
  obtain ⟨D, hD⟩ : ∃ D, D = R / 4 := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact div_pos hR.1 four_pos
  obtain ⟨S', D₁, hS, hS', hD₁, hD₁D, h1, h2⟩ := hs.exists_start (D := D / 8) (by positivity)
  obtain ⟨ρ, hρ, h3⟩ := h.exists_forall_norm_le hs hR.1 (S' + 3 + D)
  obtain ⟨D₀, hD₀, h4, h5⟩ : ∃ D₀, 0 < D₀ ∧ 2 * D₀ ≤ D₁ ∧ 2 * D₀ ≤ ρ :=
    ⟨min (D₁ / 2) (ρ / 2), lt_min (half_pos hD₁) (half_pos hρ.1),
      by linarith [min_le_left (D₁ / 2) (ρ / 2)], by linarith [min_le_right (D₁ / 2) (ρ / 2)]⟩
  -- the zeros where the ends begin
  have hz := h.eventually_isSmoothFamily hR.1
  have hcore {ε : ℝ} (hε : 0 < ε) := h.eventually_hasRootsNear_core hdir hn hT hR.1
    (M := S' + 3 + D) (by linarith) hρ.1 (by linarith [hρ.2, hR.1, hR.2]) h3 hε
  have hcore' (σ : ℝ) (hσ : |σ| = 1) : ∃ c : ℂ, S < c.re ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ᶠ n in atTop, HasWinding
        (fun t => tubeSection he u T ν (z n) (σ * c, s * exp (2 * Real.pi * t * I))) 1 k := by
    refine ⟨S', by rw [ofReal_re]; linarith, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hρ.1] with s hs
    filter_upwards [hcore (half_pos hs.1)] with n g1
    refine (g1 (σ * S') ?_).hasWinding_of_norm_add_lt hs.1 hs.2 (fun i => ?_) (half_pos hs.1).le
    · rw [← ofReal_mul, ofReal_re, abs_mul, hσ, one_mul, abs_of_pos hS']
      linarith
    · rw [Pi.zero_apply, norm_zero]
      linarith [hs.1]
  have hZ {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ c x : ℂ, S < c.re → ‖x‖ < R →
      ‖tubeSection he u T ν (z n) ((1 : ℝ) * c, x)‖ ^ 2 < 3 / 4 →
        (k ≠ 0 ∧ ‖x‖ ≤ η) ∨ ∃ i, ‖x - a i c‖ ≤ η := by
    filter_upwards [h.eventually_norm_sub_le η hη] with n hn c x hc hx
    simpa using (hn c x hc hx).1
  have hZ' {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ∀ c x : ℂ, S < c.re → ‖x‖ < R →
      ‖tubeSection he u T ν (z n) ((-1 : ℝ) * c, x)‖ ^ 2 < 3 / 4 →
        (k ≠ 0 ∧ ‖x‖ ≤ η) ∨ ∃ i, ‖x - a' i c‖ ≤ η := by
    filter_upwards [h.eventually_norm_sub_le η hη] with n hn c x hc hx
    simpa using (hn c x hc hx).2
  have hend {ε : ℝ} (hε : 0 < ε) := eventually_hasRootsNear_append hdir hn hT hz hs.pos
    hs.isSheets (fun c hc => (hs.ne_zero c hc).1) hR (fun c hc => (haR c hc).1) (one_mul 1)
    (fun η hη => hZ hη) (fun _ => hcore' 1 abs_one) (by simpa using h.exists_hasWinding_late)
    (s := S') (t := S' + 3) (by linarith) hε
  have hend' {ε : ℝ} (hε : 0 < ε) := eventually_hasRootsNear_append hdir hn hT hz hs.pos
    hs.isSheets_neg (fun c hc => (hs.ne_zero c hc).2) hR (fun c hc => (haR c hc).2)
    (by norm_num : (-1 : ℝ) * -1 = 1) (fun η hη => hZ' hη) (fun _ => hcore' (-1) (by simp))
    (by simpa using h.exists_hasWinding_early) (s := S') (t := S' + 3) (by linarith) hε
  -- the sections over the ends
  obtain ⟨K, hK, h6⟩ := h.exists_isFlatSection hdir hn hT hν hR.2 (d := D) (ε := D / 8)
    (by positivity) (by linarith) (by linarith)
  have hflat {l : ℕ} {f : Fin l → ℂ → ℂ} {σ : ℝ} (hσ : |σ| = 1)
      (hf : ∀ c : ℂ, S' - D / 8 ≤ c.re → ∀ i, ‖f i c‖ ≤ D / 8)
      (hZ : ∀ᶠ n in atTop, ∀ c x : ℂ, S < c.re → ‖x‖ < R →
        ‖tubeSection he u T ν (z n) (σ * c, x)‖ ^ 2 < 3 / 4 →
          (k ≠ 0 ∧ ‖x‖ ≤ D / 8) ∨ ∃ i, ‖x - f i c‖ ≤ D / 8)
      (hend : ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc S' (S' + 3) → HasRootsNear
        (fun x => tubeSection he u T ν (z n) (σ * c, x)) (3 / 4 * R) (D / 8)
          (Fin.append (0 : Fin k → ℂ) (f · c))) :
      ∀ᶠ n in atTop, IsFlatSection K (r n) (Real.exp (-(√(r n) / K))) D (k + l)
        {c | S' < (σ * c : ℂ).re} (tubeSection he u T ν (z n))
        (lineConnection he u (fun t => (z n t).1) (T.flatBox ν) fun _ => orbitSpinor 1) := by
    have hσ2 (c : ℂ) : (σ : ℂ) * (σ * c) = c := by
      rw [← mul_assoc, ← ofReal_mul, ← abs_mul_abs_self, hσ, one_mul, ofReal_one, one_mul]
    refine h6 _ (k + l) ?_ ?_ ?_
    · rw [show {c : ℂ | S' < (σ * c : ℂ).re} = (σ • reLm) ⁻¹' Ioi S' by
        ext c
        simp]
      exact (convex_Ioi _).linear_preimage _
    · filter_upwards [hZ] with n g1 c hc c' hc' x hx hx'
      by_contra! g2
      have g3 : S' - D / 8 < (σ * c' : ℂ).re := by
        have g4 := ((abs_re_le_norm (σ * (c' - c))).trans_eq (by
          rw [norm_mul, norm_real, Real.norm_eq_abs, hσ, one_mul])).trans_lt
            (mem_ball_iff_norm.1 hc')
        rw [mul_sub, sub_re] at g4
        linarith [(abs_lt.1 g4).1, show S' < (σ * c : ℂ).re from hc]
      have g4 := g1 (σ * c') x (by linarith) (by linarith)
      rw [hσ2] at g4
      rcases g4 g2 with ⟨-, g5⟩ | ⟨i, g5⟩
      · linarith
      · linarith [norm_sub_norm_le x (f i (σ * c')), hf (σ * c') g3.le i]
    · filter_upwards [hend] with n g1
      have g2 (i : Fin (k + l)) : ‖Fin.append (0 : Fin k → ℂ) (f · (S' + 1 : ℝ)) i‖ ≤ D / 8 := by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simpa using (div_pos hD0 (by norm_num : (0 : ℝ) < 8)).le
        · simpa using hf (S' + 1 : ℝ) (by rw [ofReal_re]; linarith) j
      have g3 := (g1 (S' + 1 : ℝ) (by rw [ofReal_re]; constructor <;> linarith)
        ).hasWinding_of_norm_add_lt (s := 3 / 4 * D) (by positivity) (by linarith)
          (fun i => by linarith [g2 i]) (by positivity)
      refine ⟨σ * (S' + 1 : ℝ), ?_, by simpa using g3⟩
      rw [hσ2, ofReal_re]
      linarith
  -- the sections near the orbit
  obtain ⟨K₀, hK₀, h7⟩ := h.exists_isFlatSection hdir hn hT hν hR.2 (d := D₀) (ε := D₀ / 8)
    (by positivity) (by linarith) (by linarith [hρ.2, hR.1])
  have hflat₀ : ∀ᶠ n in atTop, IsFlatSection K₀ (r n) (Real.exp (-(√(r n) / K₀))) D₀ k
      {c | |c.re| < S' + 3} (tubeSection he u T ν (z n))
      (lineConnection he u (fun t => (z n t).1) (T.flatBox ν) fun _ => orbitSpinor 1) := by
    refine h7 _ k ?_ ?_ ?_
    · rw [show {c : ℂ | |c.re| < S' + 3} = reLm ⁻¹' Ioo (-(S' + 3)) (S' + 3) by
        ext c
        exact abs_lt (a := c.re)]
      exact (convex_Ioo _ _).linear_preimage _
    · filter_upwards [h3 (D₀ / 4) (by positivity)] with n g1 c hc c' hc' x hx hx'
      by_contra! g2
      have g3 := (abs_re_le_norm (c' - c)).trans_lt (mem_ball_iff_norm.1 hc')
      rw [sub_re] at g3
      have g4 := abs_sub_abs_le_abs_sub c'.re c.re
      have g5 : |c.re| < S' + 3 := hc
      linarith [(g1 c' x (by linarith) (by linarith) g2).2]
    · filter_upwards [hcore (half_pos hD₀)] with n g1
      have g2 := (g1 0 (by rw [zero_re, abs_zero]; linarith)).hasWinding_of_norm_add_lt
        (s := 3 / 4 * D₀) (by positivity) (by linarith) (fun i => by
          rw [Pi.zero_apply, norm_zero]
          linarith) (by positivity)
      exact ⟨0, by simpa using (by linarith : 0 < S' + 3), by simpa using g2⟩
  have hs1 : {c : ℂ | S' < ((1 : ℝ) * c : ℂ).re} = {c | S' < c.re} := by simp
  have hs2 : {c : ℂ | S' < ((-1 : ℝ) * c : ℂ).re} = {c | c.re < -S'} := by simp [lt_neg]
  have hroots (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ c : ℂ, S' < c.re → c.re < S' + 3 →
      HasRootsNear (fun x => tubeSection he u T ν (z n) (c, x)) (3 / 4 * D) ε
        (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
      HasRootsNear (fun x => tubeSection he u T ν (z n) (-c, x)) (3 / 4 * D) ε
        (Fin.append (0 : Fin k → ℂ) (a' · c)) := by
    filter_upwards [hend hε, hend' hε] with n g1 g2 c hc hc'
    exact ⟨by simpa using (g1 c ⟨hc.le, hc'.le⟩).mono (by linarith) le_rfl,
      by simpa using (g2 c ⟨hc.le, hc'.le⟩).mono (by linarith) le_rfl⟩
  obtain ⟨C, hC⟩ := hs.exists_eventually_hasRootsNear (by linarith) hS'.le hD₀ (D := D)
    (by linarith) (fun c hc hc' =>
      ⟨fun i => ⟨h4.trans ((h2 c hc hc').1 i), (h1 c (by linarith)).1 i⟩,
        fun i => ⟨h4.trans ((h2 c hc hc').2 i), (h1 c (by linarith)).2 i⟩⟩) h.tendsto_atTop
    ⟨K, hK, hs1 ▸ hflat abs_one (fun c hc => (h1 c hc).1) (hZ (by positivity))
      (hend (by positivity))⟩
    ⟨K, hK, hs2 ▸ hflat (by simp) (fun c hc => (h1 c hc).2) (hZ' (by positivity))
      (hend' (by positivity))⟩ (fun _ => ⟨K₀, hK₀, hflat₀⟩) (.of_forall fun n c x hx =>
        have hx' : ‖x‖ < T.radius := (mem_ball_zero_iff.1 hx).trans (by linarith [hR.1, hR.2])
        ⟨lineCoordinate_flatBox_add_period _ _ hx', fun y =>
          lineConnection_flatBox_add_period _ _ hx' y⟩) hroots
  refine ⟨S', 5 / 8 * D, 5 / 8 * D₀, C, by linarith, by positivity, by linarith, by linarith, ?_⟩
  filter_upwards [hC, hcore one_pos] with n g1 g2
  intro w δ hδ hw
  refine ⟨(g1 δ hδ hw).1, fun c hc => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · have g3 := (g2 c (by linarith)).mono (d' := 5 / 8 * D₀) (by linarith) le_rfl
    exact ⟨fun x hx h0 => (g3.1 x hx h0).elim fun i => i.elim0,
      fun x s hs hx _ => g3.2 x s hs hx fun i => i.elim0⟩
  · exact (g1 δ hδ hw).2 hk c hc

end SeibergWitten.VortexPosition
