/-
The bands of a flat event, pushed apart at the common point by bumps.
-/
import Canon.Lemmas.Skein.Transparency.Event
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.Kauffman.CrossingChangeBands
import Canon.Lemmas.Skein.CableInvariance

/-!
# The bands of a flat event pushed apart

In a flat event (`Skein.IsFlatEvent`) the moving band at the time `0` and the fixed band are two
horizontal strips along the axes of the coordinates, and meet in one point of their cores.  The
family `Skein.eventBands` replaces the time of the moving band by a function `c + a · hill` of
the parameter and lifts the fixed band by `b · hill`, both bumps being supported `ε` around the
common point.  For small `ε`, `a`, `b`, `c` with `c + a ≠ b` these are germs of bands; this
connects the bands of the event shortly before and after the time `0` with the two crossings.

## Main definitions

* `Skein.eventBands`: the bands pushed apart.

## Main results

* `Skein.IsFlatEvent.exists_box`: a box about the common point, which the cores reach only along
  the flat pieces.
* `Skein.IsFlatEvent.isBandGerm_eventBands`: the germs.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

open StripSurgery (gap coord clamp)
open KauffmanSphere (windowHill)

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The parameter near a point of the circle -/

/-- The difference `s - t₀` reduced to the nearest representative modulo `1`. -/
def eventOffset (t₀ s : ℝ) : ℝ := coord t₀ 1 s

/-- The size of the eventOffset is the distance to the nearest integer. -/
theorem abs_eventOffset (t₀ s : ℝ) : |eventOffset t₀ s| = gap (s - t₀) := by
  simp [eventOffset, StripSurgery.abs_coord]

/-- The eventOffset has period `1`. -/
theorem eventOffset_add_one (t₀ s : ℝ) : eventOffset t₀ (s + 1) = eventOffset t₀ s :=
  StripSurgery.coord_add_one t₀ 1 s

/-- A parameter is its base point plus its eventOffset plus an integer. -/
theorem add_eventOffset (t₀ s : ℝ) : t₀ + eventOffset t₀ s + round (s - t₀) = s := by
  have := StripSurgery.mul_coord one_ne_zero t₀ s
  rwa [one_mul] at this

/-- The eventOffset of `t₀ + x + k` is `x` when `|x| < 1/2`. -/
theorem eventOffset_apply (t₀ : ℝ) {x : ℝ} (hx : |x| < 1 / 2) (k : ℤ) :
    eventOffset t₀ (t₀ + x + k) = x := by
  have := StripSurgery.coord_apply one_ne_zero t₀ (t := x) (by rwa [one_mul]) k
  rwa [one_mul] at this

/-- Two parameters with the same eventOffset differ by an integer. -/
theorem exists_int_of_eventOffset_eq {t₀ s s' : ℝ} (h : eventOffset t₀ s = eventOffset t₀ s') :
    ∃ k : ℤ, s' = s + k := by
  refine ⟨round (s' - t₀) - round (s - t₀), ?_⟩
  have h1 := add_eventOffset t₀ s
  have h2 := add_eventOffset t₀ s'
  push_cast
  linarith

/-- The eventOffset at a translate of `t₀` by an integer vanishes. -/
theorem gap_sub_eq_zero {t₀ : ℝ} (k : ℤ) : gap (t₀ + k - t₀) = 0 := by
  rw [← abs_eventOffset, show t₀ + (k : ℝ) = t₀ + 0 + k by ring, eventOffset_apply _ (by norm_num), abs_zero]

/-- Near a parameter closer than `1/2` to `t₀ + ℤ` the eventOffset is a translation. -/
theorem eventually_eventOffset_eq {t₀ s : ℝ} (h : gap (s - t₀) < 1 / 2) :
    ∀ᶠ s' in 𝓝 s, eventOffset t₀ s' = s' - t₀ - round (s - t₀) := by
  have hev : ∀ᶠ x in 𝓝 (s - t₀), round x = round (s - t₀) := StripSurgery.eventually_round_eq h
  have hcont : ContinuousAt (fun s' : ℝ => s' - t₀) s := by fun_prop
  filter_upwards [hcont.eventually hev] with s' hs'
  simp [eventOffset, coord, hs']

/-- The distance to `t₀ + ℤ` depends continuously on the parameter. -/
theorem continuous_gap_sub (t₀ : ℝ) : Continuous fun s : ℝ => gap (s - t₀) :=
  StripSurgery.continuous_gap.comp (continuous_id.sub continuous_const)

/-- The eventOffset is smooth away from the points opposite to `t₀`. -/
theorem contDiffAt_eventOffset {t₀ s : ℝ} (h : gap (s - t₀) < 1 / 2) :
    ContDiffAt ℝ ∞ (eventOffset t₀) s :=
  ((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const).congr_of_eventuallyEq
    (eventually_eventOffset_eq h)

/-- The bump over a window is a function of the eventOffset. -/
theorem windowHill_eq (t₀ ε s : ℝ) : windowHill t₀ ε s = hill (eventOffset t₀ s / ε) := by
  simp [windowHill, eventOffset, coord]

/-- The bump vanishes at distance at least `ε` from the centre. -/
theorem windowHill_eq_zero_of_le {t₀ ε s : ℝ} (hε : 0 < ε) (h : ε ≤ gap (s - t₀)) :
    windowHill t₀ ε s = 0 := by
  rw [windowHill_eq]
  refine hill_of_one_le ?_
  rwa [abs_div, abs_eventOffset, abs_of_pos hε, one_le_div hε]

/-- The bump takes values in `[0, 1]`. -/
theorem abs_windowHill_le (t₀ ε s : ℝ) : |windowHill t₀ ε s| ≤ 1 := by
  rw [windowHill_eq, abs_of_nonneg (hill_nonneg _)]
  exact hill_le_one _

/-- A height `c + a * bump` is bounded by `|c| + |a|`. -/
theorem abs_add_mul_windowHill_le (t₀ ε s a c : ℝ) :
    |c + a * windowHill t₀ ε s| ≤ |c| + |a| := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_windowHill_le t₀ ε s, abs_nonneg a, abs_nonneg (windowHill t₀ ε s)]

/-- A smooth function of the variable across the band with values in `[-r, r]`, the identity on
`|t| ≤ 3r/4`. -/
def eventSquash (r t : ℝ) : ℝ := r / 2 * clamp (t / (r / 2))

/-- The squashed variable is smooth. -/
theorem contDiff_eventSquash (r : ℝ) : ContDiff ℝ ∞ (eventSquash r) :=
  contDiff_const.mul (StripSurgery.contDiff_clamp.comp (contDiff_id.div_const _))

/-- Squashing fixes `|t| ≤ 3r/4`. -/
theorem eventSquash_of_abs_le {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 3 * r / 4) : eventSquash r t = t := by
  rw [eventSquash, StripSurgery.clamp_of_abs_le, mul_div_cancel₀ _ (by positivity)]
  rw [abs_div, abs_of_pos (half_pos hr), div_le_iff₀ (half_pos hr)]
  linarith

/-- Squashed values are at most `r` in size. -/
theorem abs_eventSquash_le {r : ℝ} (hr : 0 < r) (t : ℝ) : |eventSquash r t| ≤ r := by
  rw [eventSquash, abs_mul, abs_of_pos (half_pos hr)]
  have := mul_le_mul_of_nonneg_left (StripSurgery.abs_clamp_le (t / (r / 2))) (half_pos hr).le
  linarith

/-- A map with a linear left inverse up to translation has injective derivative. -/
theorem injective_fderiv_of_leftInverse_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ → F} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p) (π : F →L[ℝ] ℝ × ℝ)
    (v : ℝ × ℝ) (h : ∀ᶠ q in 𝓝 p, π (g q) = q + v) : Function.Injective (fderiv ℝ g p) := by
  have h1 : HasFDerivAt (fun q => π (g q)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    ((hasFDerivAt_id p).add_const v).congr_of_eventuallyEq h
  have h2 : π.comp (fderiv ℝ g p) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    (π.hasFDerivAt.comp p hg.hasFDerivAt).unique h1
  intro x y hxy
  have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L x) h2
  have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L y) h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3 h4
  rw [← h3, ← h4, hxy]

/-! ### The bands pushed apart -/

section Bands

variable {M : Type*} {n : ℕ}

open Function in
/-- The bands of an event pushed apart at the common point: the moving band is taken at the time
`c + a * hill ((s - s₂) / ε)`, and the fixed band is lifted to the height
`b * hill ((s - s₁) / ε)` of the coordinates. -/
def eventBands (B : ℝ → Fin n → ℝ × ℝ → M) (χ : E3 → M) (i₁ i₂ : Fin n) (s₁ s₂ r ε a c b : ℝ) :
    Fin n → ℝ × ℝ → M :=
  update (update (B 0) i₁ fun p =>
      if gap (p.1 - s₁) < r then χ !₂[eventSquash r p.2, eventOffset s₁ p.1, b * windowHill s₁ ε p.1]
      else B 0 i₁ (p.1, eventSquash r p.2)) i₂
    fun p => B (c + a * windowHill s₂ ε p.1) i₂ p

variable (B : ℝ → Fin n → ℝ × ℝ → M) (χ : E3 → M) {i₁ i₂ : Fin n} (s₁ s₂ r ε a c b : ℝ)

/-- The moving band pushed apart. -/
theorem eventBands_moving :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₂ = fun p => B (c + a * windowHill s₂ ε p.1) i₂ p :=
  Function.update_self ..

/-- The fixed band pushed apart. -/
theorem eventBands_fixed (hne : i₁ ≠ i₂) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i₁ = fun p =>
      if gap (p.1 - s₁) < r then χ !₂[eventSquash r p.2, eventOffset s₁ p.1, b * windowHill s₁ ε p.1]
      else B 0 i₁ (p.1, eventSquash r p.2) := by
  rw [eventBands, Function.update_of_ne hne, Function.update_self]

/-- The other bands are unchanged. -/
theorem eventBands_of_ne {i : Fin n} (h₁ : i ≠ i₁) (h₂ : i ≠ i₂) :
    eventBands B χ i₁ i₂ s₁ s₂ r ε a c b i = B 0 i := by
  rw [eventBands, Function.update_of_ne h₂, Function.update_of_ne h₁]

end Bands

/-! ### A flat event -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {B : ℝ → Fin n → ℝ × ℝ → M} {χ : E3 → M} {i₁ i₂ : Fin n} {s₁ s₂ δ r : ℝ}

/-- The parameter `s` of the band `i` is at distance at least `ρ` from the event. -/
def IsEventApart (i₁ i₂ : Fin n) (s₁ s₂ ρ : ℝ) (i : Fin n) (s : ℝ) : Prop :=
  (i = i₁ → ρ ≤ gap (s - s₁)) ∧ (i = i₂ → ρ ≤ gap (s - s₂))

namespace IsFlatEvent

/-- The moving band on the flat piece. -/
theorem moving_eq (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {u s t : ℝ} (hu : |u| ≤ r)
    (hs : gap (s - s₂) ≤ r) (ht : |t| ≤ r) : B u i₂ (s, t) = χ !₂[eventOffset s₂ s, t, u] := by
  have hx : |eventOffset s₂ s| ≤ r := by rwa [abs_eventOffset]
  conv_lhs => rw [← add_eventOffset s₂ s]
  rw [apply_add_int_of_periodic (h.periodic u i₂), h.moving u _ t hu hx ht]

/-- The fixed band on the flat piece. -/
theorem fixed_eq (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {s t : ℝ} (hs : gap (s - s₁) ≤ r)
    (ht : |t| ≤ r) : B 0 i₁ (s, t) = χ !₂[t, eventOffset s₁ s, 0] := by
  have hx : |eventOffset s₁ s| ≤ r := by rwa [abs_eventOffset]
  conv_lhs => rw [← add_eventOffset s₁ s]
  rw [apply_add_int_of_periodic (h.periodic 0 i₁), h.fixed_flat _ t hx ht]

/-- The fixed band is the same at all times. -/
theorem fixed_apply (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) (u : ℝ) (p : ℝ × ℝ) :
    B u i₁ p = B 0 i₁ p := by rw [h.fixed u i₁ h.ne]

/-- The origin of the coordinates is the common point. -/
theorem chart_zero (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) : χ 0 = B 0 i₁ (s₁, 0) := by
  have := h.fixed_flat 0 0 (by simpa using h.radius_pos.le) (by simpa using h.radius_pos.le)
  rw [add_zero] at this
  rw [this]
  congr 1
  ext k
  fin_cases k <;> simp

/-- The flat radius is inside the interval of times. -/
theorem mem_Icc_of_le (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {u : ℝ} (hu : |u| ≤ r) :
    u ∈ Icc (-δ) δ :=
  abs_le.1 (hu.trans h.radius_le)

/-- The points of the coordinates are interior. -/
theorem isInteriorPoint_chart [IsManifold I ∞ M] (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r)
    (q : E3) : I.IsInteriorPoint (χ q) :=
  (h.chart_smooth.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (h.chart_bijective q).2 BoundarylessManifold.isInteriorPoint

/-- An immersed map into the coordinates gives an immersed map into the manifold. -/
theorem injective_mfderiv_chart_comp (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) {f : ℝ × ℝ → M}
    {g : ℝ × ℝ → E3} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p)
    (hinj : Function.Injective (fderiv ℝ g p)) (heq : f =ᶠ[𝓝 p] fun q => χ (g q)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p) := by
  have hcomp := mfderiv_comp p (h.chart_smooth.mdifferentiableAt (by simp) : MDifferentiableAt
    𝓘(ℝ, E3) I χ (g p)) hg.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hcomp
  rw [heq.mfderiv_eq]
  change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (χ ∘ g) p)
  rw [hcomp]
  exact (h.chart_bijective (g p)).1.comp hinj

/-- **The box.**  For some `0 < ρ ≤ r/4`, the points of the bands at times `|u| ≤ ρ` at distance
`|t| ≤ ρ` from the cores miss the coordinate box of radius `ρ`, unless their parameters lie on
the flat pieces. -/
theorem exists_box (h : IsFlatEvent I B χ i₁ i₂ s₁ s₂ δ r) [T2Space M] :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r / 4 ∧ ∀ i s, IsEventApart i₁ i₂ s₁ s₂ r i s → ∀ u t : ℝ, ∀ q : E3,
      |u| ≤ ρ → |t| ≤ ρ → (∀ k, |q k| ≤ ρ) → B u i (s, t) ≠ χ q := by
  -- the compact set of parameters off the flat pieces
  obtain ⟨K, hK⟩ : ∃ K : Set (Fin n × ℝ),
      K = {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ IsEventApart i₁ i₂ s₁ s₂ r x.1 x.2} := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    refine IsCompact.of_isClosed_subset ((isCompact_univ (X := Fin n)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ (fun x hx => ⟨mem_univ _, (hK ▸ hx).1⟩)
    rw [hK]
    have hfst : ∀ j : Fin n, IsOpen {x : Fin n × ℝ | x.1 = j} := fun j =>
      (isOpen_discrete {j}).preimage continuous_fst
    exact (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_imp (hfst i₁) (isClosed_le continuous_const
          ((continuous_gap_sub s₁).comp continuous_snd))).inter
        (isClosed_imp (hfst i₂) (isClosed_le continuous_const
          ((continuous_gap_sub s₂).comp continuous_snd))))
  obtain ⟨f, hf⟩ : ∃ f : (Fin n × ℝ) × (ℝ × ℝ × E3) → M × M,
      f = fun x => (B x.2.1 x.1.1 (x.1.2, x.2.2.1), χ x.2.2.2) := ⟨_, rfl⟩
  have hfc : Continuous f := by
    rw [hf]
    refine Continuous.prodMk ?_ (h.chart_smooth.continuous.comp (by fun_prop))
    have : Continuous fun x : Fin n × ((ℝ × ℝ × ℝ)) => B x.2.1 x.1 x.2.2 :=
      continuous_prod_of_discrete_left.2 fun i => (h.smooth i).continuous
    exact this.comp (f := fun x : (Fin n × ℝ) × (ℝ × ℝ × E3) =>
      (x.1.1, x.2.1, x.1.2, x.2.2.1)) (by fun_prop)
  have hopen : IsOpen {x | (f x).1 ≠ (f x).2} :=
    (isClosed_eq (continuous_fst.comp hfc) (continuous_snd.comp hfc)).isOpen_compl
  have h0δ : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [h.pos], h.pos.le⟩
  have hne : ∀ x ∈ K, ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ × E3), x), (f (z.2, z.1)).1 ≠ (f (z.2, z.1)).2 := by
    rintro ⟨i, s⟩ hx
    rw [hK] at hx
    obtain ⟨-, hap⟩ := hx
    refine (hopen.preimage continuous_swap).mem_nhds ?_
    simp only [mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq, hf]
    show B 0 i (s, 0) ≠ χ 0
    rw [h.chart_zero]
    intro heq
    have hr0 := h.radius_pos
    by_cases hi₂ : i = i₂
    · subst hi₂
      obtain ⟨-, -, ⟨k, hk⟩, -⟩ := h.unique 0 h0δ i₁ h.ne s s₁ heq
      have := hap.2 rfl
      rw [hk, gap_sub_eq_zero] at this
      linarith
    · by_cases hi₁ : i = i₁
      · subst hi₁
        obtain ⟨k, hk⟩ := h.embedded 0 h0δ i s₁ s heq.symm
        have := hap.1 rfl
        rw [hk, gap_sub_eq_zero] at this
        linarith
      · exact h.disjoint i i₁ hi₂ h.ne hi₁ s s₁ heq
  have hev := hKc.eventually_forall_of_forall_eventually
    (P := fun z x => (f (x, z)).1 ≠ (f (x, z)).2) hne
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (r / 4) (ρ₀ / 4), lt_min (by linarith [h.radius_pos]) (by positivity),
    min_le_left _ _, fun i s hap u t q hu ht hq => ?_⟩
  have hle : min (r / 4) (ρ₀ / 4) ≤ ρ₀ / 4 := min_le_right _ _
  have hq2 : ‖q‖ < ρ₀ := by
    have hsq : ‖q‖ ^ 2 ≤ 3 * (ρ₀ / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hk : ∀ k, ‖q k‖ ^ 2 ≤ (ρ₀ / 4) ^ 2 := fun k =>
        pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact (hq k).trans hle) 2
      linarith [hk 0, hk 1, hk 2]
    nlinarith [norm_nonneg q]
  have hdist : dist ((u, t, q) : ℝ × ℝ × E3) 0 < ρ₀ := by
    simp only [dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨lt_of_le_of_lt (hu.trans hle) (by linarith), lt_of_le_of_lt (ht.trans hle) (by linarith),
      hq2⟩
  obtain ⟨s₀, k, hs₀, rfl⟩ : ∃ s₀ : ℝ, ∃ k : ℤ, s₀ ∈ Icc (0 : ℝ) 1 ∧ s = s₀ + k :=
    ⟨Int.fract s, ⌊s⌋, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      (Int.fract_add_floor s).symm⟩
  have hap' : IsEventApart i₁ i₂ s₁ s₂ r i s₀ := by
    constructor <;> intro hi
    · have := hap.1 hi
      rwa [show s₀ + k - s₁ = s₀ - s₁ + k by ring, StripSurgery.gap_add_int] at this
    · have := hap.2 hi
      rwa [show s₀ + k - s₂ = s₀ - s₂ + k by ring, StripSurgery.gap_add_int] at this
  have := hball hdist (i, s₀) (hK ▸ ⟨hs₀, hap'⟩)
  rw [hf] at this
  rwa [apply_add_int_of_periodic (h.periodic u i)]

end IsFlatEvent

end Skein
