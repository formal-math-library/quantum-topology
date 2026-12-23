/-
Points that the discs of nearby structures miss.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.ComparedDiscs
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.MetPoints
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.NearlyPositive

/-!
# Missed points

Let paths of almost complex structures tend to one that is the complex structure at all tuples with
a point in a closed set.  A disc of these paths that meets the divisors of all points of an open
part of the set, but without positive multiplicities there, pays the area of this part with its
energy times a number that tends to zero.  So discs of bounded energy miss a point.

## Main results

* `RefinedNotions.SignedNaturality.eventually_exists_notMem_points`: the missed points.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric MeasureTheory SymmetricProductSpace FloerAnalysis

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Open sets have a positive area. -/
theorem lintegral_chartArea_pos
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x) {c : S}
    {O : Set S} (hO : IsOpen O) (hOc : O ⊆ (chartAt ℂ c).source) (hne : O.Nonempty) :
    0 < ∫⁻ y in chartAt ℂ c '' O, ENNReal.ofReal (chartArea g c y) := by
  have ho := (chartAt ℂ c).isOpen_image_of_subset_source hO hOc
  have hsub : chartAt ℂ c '' O ⊆ (chartAt ℂ c).target := by
    rintro _ ⟨q, hq, rfl⟩
    exact (chartAt ℂ c).map_source (hOc hq)
  rw [setLIntegral_congr_fun ho.measurableSet fun y hy =>
    (indicator_of_mem (hsub hy) fun y => ENNReal.ofReal (chartArea g c y)).symm, pos_iff_ne_zero,
    ne_eq, lintegral_eq_zero_iff (measurable_indicator_chartArea c)]
  intro h
  rw [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet] at h
  refine (ho.measure_pos volume (hne.image _)).ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h] with y h0 hy
  have := h0 hy
  rw [indicator_of_mem (hsub hy), Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
  exact (chartArea_pos c (hsub hy)).not_ge this

variable [Nonempty S] [CompactSpace S] {d : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W) {a b : Fin d → Set S}

include hF

/-- **Missed points.**  Let the limit be the complex structure on all tuples with a point of the
closed set `C`, and let `O ⊆ C` be open.  Eventually every disc of bounded energy whose
multiplicities at the points of `O` are not positive, compared with the first surface, misses a
point of `O`. -/
theorem eventually_exists_notMem_points (hN : IsChartNull (⋃ k, a k ∪ b k)) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hT : Disjoint V (torus a ∪ torus b)) (hg : IsInvariantI g) (hWV : W ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀)
    {ι : Type*} {l : Filter ι} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀))
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : Tendsto K l (𝓝 J₀))
    (hKac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (K i))
    (hKV : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, K i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x)
    {C O : Set S} (hC : IsClosed C) (hJC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : Fin d → S, (∃ k, p k ∈ C) →
      ∀ ξ : Fin d → ℂ, J₀ s (SymmetricProductSpace.mk p) ξ = Complex.I • ξ)
    (hO : IsOpen O) (hne : O.Nonempty) (hOC : O ⊆ C) (M : ℝ≥0) :
    ∀ᶠ i in l, ∀ (x y : SymmetricProductSpace S d) (φ : WhitneyClass (torus a) (torus b) x y)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (K i) (torus a) (torus b) x y φ →
      energy G (ball 0 1) (diskExtension u) ≤ M →
      (∀ q ∈ O \ ⋃ k, a k ∪ b k, ∀ n,
        HasClassMultiplicity SymmetricProductSpace.mk a b q φ n → n ≤ 0) →
      ∃ q ∈ O, ∀ z ∈ ball (0 : ℂ) 1, q ∉ points (comparisonMap h Φ (τ i) (diskExtension u z)) := by
  obtain ⟨c, hc⟩ := hne
  have hO' := hO.inter (chartAt ℂ c).open_source
  have hpos := lintegral_chartArea_pos g hO' inter_subset_right ⟨c, hc, mem_chart_source ℂ c⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.exists_eventually_sum_sq_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_eventually_path_sum_sq_le (g := g) hV hdiag hJ₀
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_sum_sq_le_inner_mkDeriv (g := g) G hV hdiag
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (d : ℝ≥0∞) * (ENNReal.ofReal (ε * C₃) * (2 * M)) <
      ∫⁻ y in chartAt ℂ c '' (O ∩ (chartAt ℂ c).source), ENNReal.ofReal (chartArea g c y) ∧
        0 < ε := by
    have h0 : Tendsto (fun ε : ℝ => (d : ℝ≥0∞) * (ENNReal.ofReal (ε * C₃) * (2 * M))) (𝓝 0)
        (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε * C₃)) (𝓝 0) (𝓝 0) :=
        (ENNReal.continuous_ofReal.comp (continuous_id.mul continuous_const)).tendsto' 0 0 (by simp)
      have h2 := ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞)) (ENNReal.Tendsto.mul_const h1
        (b := 2 * M) (.inr (by finiteness))) (.inr (by finiteness))
      simpa using h2
    exact (((h0.mono_left nhdsWithin_le_nhds).eventually_lt_const hpos).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  filter_upwards [hτ.eventually hC₁, (tendsto_nhdsWithin_iff.2 ⟨hK, hKac⟩).eventually hC₂,
    (tendsto_nhdsWithin_iff.2 ⟨hK, hKac⟩).eventually
      (eventually_neg_inner_le (g := g) hV hdiag hC hJ₀.1 hJC hε0),
    hτ.eventually (ball_mem_nhds a₀ hr), hKV] with i hsq htame hneg hir hJV x y φ u hu hfin hM
  have hsp := hasSignedPoints_comparisonMap hF hV hdiag hT hWV hrU hir hJV hu
  obtain ⟨-, -, -, hsm, hhol⟩ := hu
  by_contra! hmeet
  refine hε.not_ge ((lintegral_chartArea_le hg hO' inter_subset_right isOpen_ball hsp.countable
    hsp.exists_isLocalLift hN hsp.isCompact (fun q hq F ε' hF' hε' => hM q ⟨hq.1.1, hq.2⟩ _
      (hsp.multiplicity q hq.2 F ε' hF' hε')) (fun q hq => hmeet q hq.1)
    (h := fun z => ENNReal.ofReal (ε * C₃) * ENNReal.ofReal (energyDensity G (diskExtension u) z))
    fun z hz p v w hl k hk => ?_).trans (mul_le_mul' le_rfl ?_))
  · rw [← ENNReal.ofReal_mul (mul_nonneg hε0.le hC₃0)]
    by_cases hzV : diskExtension u z ∈ V
    · have h0 := (hF.sum_sq_le_of_isVectorLift (hrU hir) hWV hC₁0 hC₂0 hsq htame hJV hz hsm
        (hhol z hz) hl).2.2 hzV k
      exact (ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 h0)).trans_le zero_le
    · have hl' := isVectorLift_of_comparisonMap hF (hrU hir) isOpen_ball hsm hz
        (fun h => hzV (hWV h)) hl
      refine ENNReal.ofReal_le_ofReal ((hneg _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) p
        (hl'.1 ▸ hzV) v w ?_ k (hOC hk.1)).trans ?_)
      · rw [hl'.2.2.1, hl'.2.2.2, hl'.1]
        exact hhol z hz
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (sum_sq_le_energyDensity hC₃ hzV hl') hε0.le
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl ((ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).1 hfin)

end RefinedNotions.SignedNaturality
