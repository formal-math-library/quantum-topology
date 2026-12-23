/-
The sign of a generator near a limit exists and is unique.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalTerms
import Canon.Lemmas.MonopoleFloer.Signs.GaugeRoots
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.MonopoleFloer.Signs.PairTerms
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearLimits

/-!
# The sign of an end

Two representatives of a generator whose terms are near the same limit differ by a gauge
transformation which moves this limit little, so that it is a square.  Gauge transformations keep
the signs of segments, and so the segments from the limit to the two terms have the same sign.

Generators for small perturbations which tend to a monopole for a one-form have representatives
which do so with all derivatives.  Their terms tend to that of the monopole, so that the segments to
them have signs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsPathSign.exists_eq_of_areJoined_smul`: segments to a
  term and to its image under a square.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.exists_eq_of_hasEndSign`: **the sign of an end
  is unique**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.eventually_exists_hasEndSign`: **the sign of an
  end exists**.
-/

open scoped BoundedContinuousFunction Topology
open Set Filter MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- Numbers between zero and one. -/
private theorem abs_clamp_le (t : ℝ) : |max 0 (min t 1)| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_right _ _)

/-- Terms which lead from `β` to `β'`. -/
private def segmentTerm (β β' : D.ZeroTerm) : ℝ →ᵇ D.ZeroTerm :=
  .ofNormedAddCommGroup (fun t => β + max 0 (min t 1) • (β' - β)) (by fun_prop) (‖β‖ + ‖β' - β‖)
    fun t => (norm_add_le _ _).trans (add_le_add_right (by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_clamp_le t)) _)

private theorem tendsto_segmentTerm (β β' : D.ZeroTerm) :
    Tendsto (segmentTerm β β') atTop (𝓝 β') ∧ Tendsto (segmentTerm β β') atBot (𝓝 β) := by
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    change β' = β + max 0 (min t 1) • (β' - β)
    rw [min_eq_right ht, max_eq_right zero_le_one, one_smul, add_sub_cancel]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    change β = β + max 0 (min t 1) • (β' - β)
    rw [min_eq_left (ht.trans zero_le_one), max_eq_left ht, zero_smul, add_zero]

private theorem norm_segmentTerm_sub_le (β β' : D.ZeroTerm) (t : ℝ) :
    ‖segmentTerm β β' t - β‖ ≤ ‖β' - β‖ := by
  change ‖β + max 0 (min t 1) • (β' - β) - β‖ ≤ _
  rw [add_sub_cancel_left, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_clamp_le t)

/-- Operators with no conditions. -/
private theorem isInvertible_withForms_of_isInvertible {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F}
    (hL : L.IsInvertible) (ℓ : E →L[ℝ] Fin 0 → ℝ) : (withForms L ℓ).IsInvertible := by
  have h1 : withForms L ℓ = (ContinuousLinearEquiv.prodUnique ℝ F (Fin 0 → ℝ)).symm ∘L L ∘L
      (ContinuousLinearEquiv.prodUnique ℝ E (Fin 0 → ℝ) : _ →L[ℝ] _) :=
    ContinuousLinearMap.ext fun v => Prod.ext rfl (Subsingleton.elim _ _)
  rwa [h1, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

/-- Terms near an invertible one give invertible operators. -/
private theorem exists_isInvertible_line (T : D.PlacedTerm) : ∃ δ > 0, ∀ b : ℝ →ᵇ D.ZeroTerm,
    (∀ t, ‖b t - T.1.2‖ ≤ δ) → (D.line b).IsInvertible := by
  obtain ⟨C, hC, h1⟩ := exists_norm_line_sub_le_mul D
  obtain ⟨L, hL⟩ := T.2.2
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhds_iff.1 (ContinuousLinearEquiv.nhds L)
  refine ⟨η / (2 * (C + 1)), by positivity, fun b hb => h2 ?_⟩
  rw [mem_ball_iff_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (M := C * (η / (2 * (C + 1)))) (by positivity)
    fun v => ?_).trans_lt ?_
  · rw [hL]
    exact h1 (b := .const ℝ T.1.2) hb v
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

variable {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hρ : D.IsLimitLine ρ) {σ : D.LimitPath → ℤ} (hσ : IsPathSign ρ σ)
include hρ hσ

/-- **Signs of segments to a term and to its image under a square.** -/
theorem IsPathSign.exists_eq_of_areJoined_smul (T : D.PlacedTerm) : ∃ δ > 0,
    ∀ {S : D.PlacedTerm} {g : D.turns} {ε ε' : ℤ}, ‖S.1.2 - T.1.2‖ ≤ δ →
      ‖(g • S).1.2 - T.1.2‖ ≤ δ → ‖((g * g) • S).1.2 - T.1.2‖ ≤ δ →
      AreJoined σ T S ε → AreJoined σ T ((g * g) • S) ε' → ε = ε' := by
  obtain ⟨δ, hδ, h1⟩ := exists_isInvertible_line T
  refine ⟨δ, hδ, fun {S g ε ε'} hS hg hgg h h' => ?_⟩
  have h2 {X X' : D.ZeroTerm} (hX : ‖X - T.1.2‖ ≤ δ) (hX' : ‖X' - T.1.2‖ ≤ δ) {z : ℝ}
      (hz : z ∈ Icc (0 : ℝ) 1) : ‖(1 - z) • X + z • X' - T.1.2‖ ≤ δ := by
    have h3 := (convex_closedBall T.1.2 δ) (mem_closedBall_iff_norm.2 hX)
      (mem_closedBall_iff_norm.2 hX') (sub_nonneg.2 hz.2) hz.1 (by ring)
    exact mem_closedBall_iff_norm.1 h3
  let ℓ : D.spinc.pairs.jets →L[ℝ] Fin 0 → ℝ := 0
  let R (X : D.PlacedTerm) : ℤ :=
    ρ (.inl X) (.inl T) (withForms (D.line (segmentTerm T.1.2 X.1.2)) ℓ)
  have h3 {X : D.PlacedTerm} (hX : ‖X.1.2 - T.1.2‖ ≤ δ) :
      (withForms (D.line (segmentTerm T.1.2 X.1.2)) ℓ).IsInvertible :=
    isInvertible_withForms_of_isInvertible
      (h1 _ fun t => (norm_segmentTerm_sub_le T.1.2 X.1.2 t).trans hX) ℓ
  obtain ⟨c, hc, h4⟩ := hσ.exists_areJoined (S := T) (T := T) fun z hz => h1 _ fun t =>
    h2 (by simpa using hδ.le) (by simpa using hδ.le) hz
  have h5 {X X' : D.PlacedTerm} (hX : ‖X.1.2 - T.1.2‖ ≤ δ) (hX' : ‖X'.1.2 - T.1.2‖ ≤ δ) {α : ℤ}
      (hα : AreJoined σ X X' α) : R X' = α * c * R X :=
    (hσ.eq_of_areJoined hα h4 (tendsto_segmentTerm _ _).1 (tendsto_segmentTerm _ _).1
      (tendsto_segmentTerm _ _).2 (tendsto_segmentTerm _ _).2 (h3 hX) fun z hz v hv _ => by
        obtain ⟨L, hL⟩ := h1 ((1 - z) • segmentTerm T.1.2 X.1.2 + z • segmentTerm T.1.2 X'.1.2)
          fun t => h2 ((norm_segmentTerm_sub_le _ _ t).trans hX)
            ((norm_segmentTerm_sub_le _ _ t).trans hX') hz
        rw [← hL] at hv
        exact L.map_eq_zero_iff.1 hv).2
  have hT : ‖T.1.2 - T.1.2‖ ≤ δ := by simpa using hδ.le
  obtain ⟨β, hβ, h6⟩ := hσ.exists_areJoined (S := S) (T := g • S) fun z hz => h1 _ fun t =>
    h2 hS hg hz
  have h7 := hσ.areJoined_smul h6 g
  rw [← mul_smul] at h7
  have h8 : R T * R T = 1 := (hρ.orients (.inl T) (.inl T)).mul_self
    (line_mem_lines_of_tendsto (tendsto_segmentTerm _ _).2 (tendsto_segmentTerm _ _).1) (h3 hT)
  have h9 := h5 hT hS h
  have h10 := h5 hT hgg h'
  have h11 := h5 hS hg h6
  have h12 := h5 hg hgg h7
  rw [h10, h11, h9] at h12
  have h13 : (c * R T) * (c * R T) = 1 := by linear_combination R T * R T * hc + h8
  linear_combination -(c * R T) * h12 + (ε' - ε) * h13 -
    ε * ((c * R T) * (c * R T)) * (c * c * hβ + hc)

/-- **The sign of an end is unique.** -/
theorem IsLimitAt.exists_eq_of_hasEndSign {w : D.Slice → Fin 3 → ℝ}
    {x : MonopoleFloer.Field D.Slice} {s : D.Limit} (hs : D.IsLimitAt w x s) : ∃ r > 0,
      ∀ (c : D.Change) (hc : c.datum.HasRegularLines) {a : c.datum.CriticalClass}
        {e : c.datum.Label → ℤ} {E₀ E₁ : ℤ}, (∀ (g : c.datum.turns) s, e (g • s) = e s) →
        c.HasEndSign hc σ e r s a E₀ → c.HasEndSign hc σ e r s a E₁ → E₀ = E₁ := by
  obtain ⟨h, hx, T, hT, rfl⟩ := hs
  have hx0 : x.2 ≠ 0 := fun h0 => T.2.1 (by
    rw [hT]
    simp [blowUp, h0])
  obtain ⟨δ, hδ, h1⟩ := hσ.exists_eq_of_areJoined_smul hρ T
  obtain ⟨r, hr, h2⟩ := exists_mul_self_eq (D := D.perturb h) rfl hx hx0 (half_pos hδ)
  have h3 (g : D.turns) (hg : ‖turnTerm g T.1.2 - T.1.2‖ ≤ r) :
      ∃ k : D.turns, k * k = g ∧ ‖turnTerm k T.1.2 - T.1.2‖ ≤ δ / 2 := by
    have h4 := h2 g
    rw [hT] at hg ⊢
    exact h4 hg
  refine ⟨min (r / 2) (δ / 2), by positivity, fun c hc {a e E₀ E₁} he h4 h5 => ?_⟩
  obtain ⟨y, T₀, S, ε, hT₀, hy, hyS, hS, hε, rfl⟩ := h4
  obtain ⟨y', T₁, S', ε', hT₁, hy', hyS', hS', hε', rfl⟩ := h5
  obtain rfl := Sum.inl_injective hT₀
  obtain rfl := Sum.inl_injective hT₁
  obtain ⟨g, hg, hgy⟩ := (CriticalClass.IsRepresentedBy.iff hy).1 hy'
  obtain ⟨G, rfl⟩ : ∃ G : D.turns, (fun p => (G.1 p : ℂ)) = g :=
    ⟨⟨fun p => ⟨g p, mem_sphere_zero_iff_norm.2 (hg.2 p)⟩, hg.1⟩, rfl⟩
  have h6 : SMul.smul (M := c.datum.turns) (α := c.datum.Label) G (.inl y) = .inl y' :=
    congrArg Sum.inl (Subtype.ext hgy.symm)
  have h7 : S' = G • S := by
    have h8 := c.toLimit_smul hc G (.inl y)
    rw [h6, hyS, hyS'] at h8
    exact Sum.inl_injective h8
  subst h7
  have h8 (k : D.turns) (b b' : D.ZeroTerm) : ‖turnTerm k b - turnTerm k b'‖ ≤ ‖b - b'‖ :=
    (carriesTerm_turnTerm k b).norm_sub_le (carriesTerm_turnTerm k b')
  have h9 := min_le_left (r / 2) (δ / 2)
  have h10 := min_le_right (r / 2) (δ / 2)
  have h11 : ‖T.1.2 - S.1.2‖ ≤ min (r / 2) (δ / 2) := by rwa [norm_sub_rev]
  obtain ⟨k, rfl, hk⟩ := h3 G (by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (turnTerm G S.1.2) _).trans
      ((add_le_add ((h8 G _ _).trans h11) hS').trans ?_)
    linarith)
  have h12 : ‖(k • S).1.2 - T.1.2‖ ≤ δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (turnTerm k T.1.2) _).trans
      ((add_le_add ((h8 k _ _).trans hS) hk).trans ?_)
    linarith
  rw [h1 (hS.trans (by linarith)) h12 (hS'.trans (by linarith)) hε hε', ← h6]
  exact congrArg (· * ε') (he (k * k) (.inl y)).symm

omit hρ in
/-- **The sign of an end exists** for small perturbations. -/
theorem IsLimitAt.eventually_exists_hasEndSign {w : D.Slice → Fin 3 → ℝ}
    {x : MonopoleFloer.Field D.Slice} {s : D.Limit} (hs : D.IsLimitAt w x s) {r : ℝ} (h0 : 0 < r)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
    {c : ℕ → D.Change} (hc : ∀ n x, (c n).perturbation x = (w, 0) + Q.map (ε n) x)
    {a : ∀ n, (c n).datum.CriticalClass} (ha : ∀ r > 0, ∀ᶠ n in atTop, ∃ x',
      (a n).IsRepresentedBy x' ∧ IsNearPair D.isLocalFrameOn D.field 0 r x' x) :
    ∀ᶠ n in atTop, ∀ (hc : (c n).datum.HasRegularLines) (e : (c n).datum.Label → ℤ),
      (∀ s, e s * e s = 1) → ∃ μ : ℤˣ, (c n).HasEndSign hc σ e r s (a n) μ := by
  obtain ⟨h, hx, T, hT, rfl⟩ := hs
  obtain ⟨δ, hδ, h1⟩ := exists_isInvertible_line T
  by_contra hcon
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have hεφ := hε.comp hφ.tendsto_atTop
  have hq (n : ℕ) : (c n).perturbation = ((D.perturb h).change Q (ε n)).perturbation :=
    funext (hc n)
  choose x' hx' using fun n => (a n).exists_isRepresentedBy
  obtain ⟨ψ, hψ, g, hg, hlim⟩ := (isTameFamily_change (D := D.perturb h) (Q := Q)
    hεφ).exists_subseq_of_isNearPair D.contMDiff_field D.field_ne_zero h
      (fun x hx => tendsto_perturbation_change hεφ hx) (y := fun n => x' (φ n))
        (fun n => hq (φ n) ▸ (hx' (φ n)).isMonopole.toIsStationary) hx fun r hr => by
      filter_upwards [hφ.tendsto_atTop.eventually (ha r hr)] with n ⟨y, hy, h3⟩
      obtain ⟨g, hg, h4⟩ := (CriticalClass.IsRepresentedBy.iff hy).1 (hx' (φ n))
      exact h4 ▸ h3.gaugeField D.field_ne_zero hg
  let y (n : ℕ) : (c (φ (ψ n))).datum.Monopole := ⟨_, ((hx' _).gaugeField (hg n)).isGenerator⟩
  have h3 : Tendsto (fun n => (c (φ (ψ n))).datum.limitTerm (y n).2.smooth) atTop (𝓝 T.1.2) := by
    rw [hT]
    exact tendsto_of_isPairTerm Q (hεφ.comp hψ.tendsto_atTop) h (hlim 2)
      (fun n => (congrArg (D.IsPairTerm · _ _) (hq _)).mp
        (isPairTerm_limitTerm (D := (c (φ (ψ n))).datum) (y n).2.smooth))
          (isPairTerm_limitTerm (D := D.perturb h) hx)
  obtain ⟨n, h4⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 h3).eventually_le_const
    (lt_min h0 hδ)).exists
  refine h2 (ψ n) fun hc e he => ?_
  obtain ⟨T', hT', h5⟩ : ∃ T', (c (φ (ψ n))).toLimit hc (.inl (y n)) = .inl T' ∧
    ‖T'.1.2 - T.1.2‖ ≤ min r δ := ⟨_, rfl, h4⟩
  obtain ⟨ε', hε', h6⟩ := hσ.exists_areJoined (S := T) (T := T') fun z hz => h1 _ fun t => by
    change ‖(1 - z) • T.1.2 + z • T'.1.2 - T.1.2‖ ≤ δ
    rw [show (1 - z) • T.1.2 + z • T'.1.2 - T.1.2 = z • (T'.1.2 - T.1.2) by module, norm_smul,
      Real.norm_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans (h5.trans (min_le_right r δ))
  exact ⟨.mkOfMulEqOne (e (.inl (y n)) * ε') (e (.inl (y n)) * ε') (by
    rw [mul_mul_mul_comm, he, hε', one_mul]), y n, T, T', ε', rfl, (hx' _).gaugeField (hg n), hT',
      h5.trans (min_le_left r δ), h6, rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum
