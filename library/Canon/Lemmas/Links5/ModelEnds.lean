/-
Cauchy-Riemann operators on the strip with diagonal ends.
-/
import Canon.Lemmas.Published5.SphereSplicing
import Canon.Published5.ModelOrientation

/-!
# Diagonal ends

The ends `i diag a`, constant in `s`, where no `a k` is a multiple of `π`, are nondegenerate.  The
potentials that tend to such ends are those of the normal forms of the Cauchy-Riemann operators over
a Heegaard diagram, and deformations with fixed ends are the paths that are continuous uniformly on
the strip.

## Main definitions

* `Links5.diagonalEnds d`: the set of these ends.

## Main results

* `Links5.hasEnds_iff`: the potentials with diagonal ends.
* `Links5.isDeformation_iff`: their deformations.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ}

/-- The *diagonal ends*: the functions `b` of `s` with the constant value `i diag a`, where no `a k`
is a multiple of `π`. -/
def diagonalEnds (d : ℕ) : Set (ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  {b | ∃ a : Fin d → ℝ, (∀ k, ∀ n : ℤ, a k ≠ n * Real.pi) ∧
    ∀ s v k, b s v k = Complex.I * a k * v k}

/-- A diagonal end is the endomorphism `i diag a` at all `s`. -/
theorem mem_diagonalEnds_iff {b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} :
    b ∈ diagonalEnds d ↔ ∃ a, IsGeneric a ∧ b = fun _ => diagI a := by
  refine exists_congr fun a => and_congr Iff.rfl ⟨fun h => funext fun s =>
    ContinuousLinearMap.ext fun v => funext fun k => ?_, fun h s v k => ?_⟩
  · rw [h, diagI, FloerAnalysis.CR.diagTerm_apply, mul_comm Complex.I]
  · rw [h, diagI, FloerAnalysis.CR.diagTerm_apply, mul_comm Complex.I]

/-- Diagonal ends are nondegenerate. -/
theorem isNondegenerateEnd_diagI {a : Fin d → ℝ} (ha : IsGeneric a) :
    Published5.IsNondegenerateEnd fun _ => diagI a :=
  ⟨contDiffOn_const, Published5.SphereSplicing.bijOn_diagI ha⟩

/-- The vector `a` is determined by the endomorphism `i diag a`. -/
theorem diagI_injective : Function.Injective (diagI (d := d)) := fun a a' h => funext fun k => by
  have := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (L 1 k).im) h
  simpa [diagI] using this

/-- The potentials with diagonal ends are those of normal forms. -/
theorem hasEnds_iff {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {b c : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} :
    Published5.HasEnds (diagonalEnds d) B b c ↔ ∃ a a', IsGeneric a ∧ IsGeneric a' ∧
      IsPotential a a' B ∧ b = (fun _ => diagI a) ∧ c = fun _ => diagI a' := by
  refine ⟨fun ⟨hB, ⟨hb, _, hl⟩, hc, _, hr⟩ => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem_diagonalEnds_iff.1 hb
    obtain ⟨a', ha', rfl⟩ := mem_diagonalEnds_iff.1 hc
    exact ⟨a, a', ha, ha', ⟨hB, hl, hr⟩, rfl, rfl⟩
  · rintro ⟨a, a', ha, ha', hB, rfl, rfl⟩
    exact ⟨hB.contDiffOn,
      ⟨mem_diagonalEnds_iff.2 ⟨a, ha, rfl⟩, isNondegenerateEnd_diagI ha, hB.left⟩,
      mem_diagonalEnds_iff.2 ⟨a', ha', rfl⟩, isNondegenerateEnd_diagI ha', hB.right⟩

/-- A function that converges at an end is near its limit from some time on. -/
theorem exists_late_of_convergesAtEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : ConvergesAtEnd f l σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, ‖f (s, ((σ : ℤ) : ℝ) * t) - l s‖ < ε := by
  obtain ⟨δ, hδ, C, R, hC⟩ := h 0
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hlim : Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hδ))).const_mul C
  obtain ⟨R', hR'⟩ := eventually_atTop.1 (hlim.eventually_lt_const hε)
  refine ⟨max R (max R' 0), fun s hs t ht => ?_⟩
  simp only [ge_iff_le, max_le_iff] at ht
  have := hC (s, ((σ : ℤ) : ℝ) * t) ⟨hs, mem_univ _⟩ (by rw [← mul_assoc, hσ, one_mul]; exact ht.1)
  rw [norm_iteratedFDerivWithin_zero] at this
  refine this.trans_lt (lt_of_eq_of_lt ?_ (hR' t ht.2.1))
  congr 3
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_nonneg ht.2.2]

/-- A function that converges at an end has its limits there. -/
theorem tendsto_of_convergesAtEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : ConvergesAtEnd f l σ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Tendsto (fun t : ℝ => f (s, ((σ : ℤ) : ℝ) * t)) atTop (𝓝 (l s)) :=
  Metric.tendsto_atTop.2 fun ε hε => (exists_late_of_convergesAtEnd h hε).imp fun R hR t ht => by
    rw [dist_eq_norm]
    exact hR s hs t ht

/-- The ends of a normal form are determined by its potential. -/
theorem isPotential_unique {a b a' b' : Fin d → ℝ}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsPotential a b S) (h' : IsPotential a' b' S) :
    a = a' ∧ b = b' :=
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  ⟨diagI_injective (tendsto_nhds_unique (tendsto_of_convergesAtEnd h.left h0)
      (tendsto_of_convergesAtEnd h'.left h0)),
    diagI_injective (tendsto_nhds_unique (tendsto_of_convergesAtEnd h.right h0)
      (tendsto_of_convergesAtEnd h'.right h0))⟩

/-- Deformations with fixed diagonal ends are the paths of potentials that are continuous uniformly
on the strip. -/
theorem isDeformation_iff {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a a' : Fin d → ℝ}
    (ha : IsGeneric a) (ha' : IsGeneric a') :
    Published5.IsDeformation (diagonalEnds d) B (fun _ => diagI a) (fun _ => diagI a') ↔
      (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential a a' (B τ)) ∧ IsSupContinuous B (Icc 0 1) := by
  refine ⟨fun ⟨hB, hc, hl⟩ => ⟨fun τ hτ => ?_, ?_⟩, fun ⟨hB, hc⟩ => ⟨fun τ hτ =>
    hasEnds_iff.2 ⟨a, a', ha, ha', hB τ hτ, rfl, rfl⟩, ?_, ?_⟩⟩
  · obtain ⟨e, e', -, -, h, he, he'⟩ := hasEnds_iff.1 (hB τ hτ)
    rwa [diagI_injective (congrFun he 0), diagI_injective (congrFun he' 0)]
  · intro τ₀ hτ₀ ε hε
    obtain ⟨R, hR⟩ := hl (ε / 2) (half_pos hε)
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
      (hc.mono (prod_mono le_rfl (prod_mono le_rfl (subset_univ _))))) ε hε
    filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (Metric.ball_mem_nhds τ₀ hδ)]
      with τ hτ p hp
    rcases le_total |p.2| |R| with h | h
    · have := hu (τ, p) ⟨hτ.1, hp.1, abs_le.1 h⟩ (τ₀, p) ⟨hτ₀, hp.1, abs_le.1 h⟩ (by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hτ.2 hδ)
      rw [← dist_eq_norm]
      exact this.le
    · rcases le_total 0 p.2 with h0 | h0
      · have ht : R ≤ p.2 := (le_abs_self R).trans (by rwa [abs_of_nonneg h0] at h)
        have h1 := (hR τ hτ.1 p.1 hp.1 p.2 ht).2
        have h2 := (hR τ₀ hτ₀ p.1 hp.1 p.2 ht).2
        have := norm_sub_le (B τ p - diagI a') (B τ₀ p - diagI a')
        rw [sub_sub_sub_cancel_right] at this
        linarith
      · have ht : R ≤ -p.2 := (le_abs_self R).trans (by rwa [abs_of_nonpos h0] at h)
        have h1 := (hR τ hτ.1 p.1 hp.1 (-p.2) ht).1
        have h2 := (hR τ₀ hτ₀ p.1 hp.1 (-p.2) ht).1
        rw [neg_neg] at h1 h2
        have := norm_sub_le (B τ p - diagI a) (B τ₀ p - diagI a)
        rw [sub_sub_sub_cancel_right] at this
        linarith
  · rintro ⟨τ₀, p₀⟩ ⟨hτ₀, hp₀⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    rw [nhdsWithin_prod_eq]
    filter_upwards [(hc τ₀ hτ₀ (ε / 3) (by positivity)).prod_mk (eventually_mem_nhdsWithin.and
      (Metric.tendsto_nhds.1 ((hB τ₀ hτ₀).contDiffOn.continuousOn p₀ hp₀) (ε / 3) (by positivity)))]
      with x hx
    refine (dist_triangle _ (B τ₀ x.2) _).trans_lt ?_
    rw [dist_eq_norm (B x.1 x.2)]
    linarith [hx.1 x.2 hx.2.1, hx.2.2]
  · intro ε hε
    refine isCompact_Icc.induction_on (p := fun K => ∃ R : ℝ, ∀ τ ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R,
      ‖B τ (s, -t) - diagI a‖ < ε ∧ ‖B τ (s, t) - diagI a'‖ < ε) ⟨0, fun _ h => h.elim⟩
      (fun K K' hK ⟨R, h⟩ => ⟨R, fun τ hτ => h τ (hK hτ)⟩) (fun K K' ⟨R, h⟩ ⟨R', h'⟩ => ⟨max R R',
        fun τ hτ s hs t ht => hτ.elim (fun hτ => h τ hτ s hs t ((le_max_left _ _).trans ht))
          fun hτ => h' τ hτ s hs t ((le_max_right _ _).trans ht)⟩) fun τ₀ hτ₀ => ?_
    obtain ⟨R, hR⟩ := exists_late_of_convergesAtEnd (hB τ₀ hτ₀).left (half_pos hε)
    obtain ⟨R', hR'⟩ := exists_late_of_convergesAtEnd (hB τ₀ hτ₀).right (half_pos hε)
    refine ⟨_, hc τ₀ hτ₀ (ε / 2) (half_pos hε), max R R', fun τ hτ s hs t ht => ?_⟩
    have h1 := hR s hs t ((le_max_left _ _).trans ht)
    have h2 := hR' s hs t ((le_max_right _ _).trans ht)
    norm_num at h1 h2
    refine ⟨?_, ?_⟩
    · have := norm_add_le (B τ (s, -t) - B τ₀ (s, -t)) (B τ₀ (s, -t) - diagI a)
      rw [sub_add_sub_cancel] at this
      linarith [hτ (s, -t) ⟨hs, mem_univ _⟩]
    · have := norm_add_le (B τ (s, t) - B τ₀ (s, t)) (B τ₀ (s, t) - diagI a')
      rw [sub_add_sub_cancel] at this
      linarith [hτ (s, t) ⟨hs, mem_univ _⟩]

end Links5
