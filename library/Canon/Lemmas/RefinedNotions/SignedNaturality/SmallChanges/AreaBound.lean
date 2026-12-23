/-
The energy of the discs of nearby structures, bounded by all their multiplicities.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.ComparedDiscs

/-!
# Energy and area near the diagonal

Let paths of almost complex structures tend to a nearly symmetric path and be, on one neighbourhood
of the diagonal, the pulled back complex structures of nearby surfaces.  Nothing is asked near the
tuples with a marked point.  One constant then bounds the energy of the discs of these paths by the
largest of their multiplicities: the energy is bounded by the integral of the area density, and this
by the areas that the disc covers.

## Main results

* `RefinedNotions.SignedNaturality.exists_energy_le_mul`: energy and area density.
* `RefinedNotions.SignedNaturality.exists_eventually_energy_le`: the bound for nearby structures.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric MeasureTheory SymmetricProductSpace FloerAnalysis

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  {a b : Fin d → Set S}

/-- **Energy and area.**  If the density of the energy of `f` is bounded by `C` times the area
density of `w`, the energy is bounded by `C` times any bound on the signed numbers of the
intersections of `w`, up to a constant of the surface. -/
theorem exists_energy_le_mul (hg : IsInvariantI g) (hN : IsChartNull (⋃ k, a k ∪ b k)) :
    ∃ A : ℝ≥0, ∀ {x y : SymmetricProductSpace S d} {φ : WhitneyClass (torus a) (torus b) x y}
      {f w : ℂ → SymmetricProductSpace S d} {C C' : ℝ≥0}, energy G (ball 0 1) f ≠ ⊤ →
      HasSignedPoints φ w →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ (p : Fin d → S) (v v' : Fin d → ℂ), IsVectorLift w z p v v' →
        0 ≤ ∑ k, g.inner (p k) (Complex.I * v k) (v' k) ∧
        energyDensity G f z ≤ C * ∑ k, g.inner (p k) (Complex.I * v k) (v' k) ∧
        ∑ k, ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (v' k)) ≤
          C' * ENNReal.ofReal (energyDensity G f z)) →
      ∀ {M : ℕ}, (∀ q ∉ ⋃ k, a k ∪ b k, ∀ n,
          HasClassMultiplicity SymmetricProductSpace.mk a b q φ n → n ≤ (M : ℤ)) →
      energy G (ball 0 1) f ≤ C * (A * M) := by
  obtain ⟨A, hA⟩ := exists_lintegral_areaDensity_le g hg
  refine ⟨A, fun {x y φ f w C C'} hfin hw hkey {M} hM => ?_⟩
  have henergy : energy G (ball 0 1) f =
    2⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (energyDensity G f z) := rfl
  have hD : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ areaDensity g w z := fun z hz => by
    by_cases hn : (points (w z)).Nodup
    · obtain ⟨p, hp⟩ := mk_surjective (w z)
      obtain ⟨v, v', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
      rw [areaDensity_eq_of_lift hl]
      exact (hkey z hz p v v' hl).1
    · exact (areaDensity_eq_zero_of_not_nodup hn).ge
  have hint : ∫⁻ z in ball (0 : ℂ) 1, C' * ENNReal.ofReal (energyDensity G f z) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top fun h' => hfin ?_
    rw [henergy, h', ENNReal.mul_top (by simp)]
  have hae : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (energyDensity G f z) ≤
      ∫⁻ z in ball (0 : ℂ) 1, C * ENNReal.ofReal (areaDensity g w z) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae
      (measure_eq_zero_iff_ae_notMem.1 (hw.countable.measure_zero volume))] with z hz hzZ
    obtain ⟨p, hp⟩ := mk_surjective (w z)
    have hn : (points (w z)).Nodup := not_not.1 fun hn => hzZ ⟨hz, hn⟩
    obtain ⟨v, v', hl⟩ := exists_isVectorLift hp (nodup_points_mk.1 (hp ▸ hn))
    rw [areaDensity_eq_of_lift hl, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (hkey z hz p v v' hl).2.1
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hae
  rw [henergy]
  calc 2⁻¹ * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (energyDensity G f z)
      ≤ 1 * (C * ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity g w z)) :=
        mul_le_mul' (ENNReal.inv_le_one.2 (by norm_num)) hae
    _ ≤ C * (A * M) := by
        rw [one_mul]
        exact mul_le_mul' le_rfl (hA d _ w isOpen_ball hw.countable hw.exists_isLocalLift hD _ hint
          (fun z hz p v v' hl => (hkey z hz p v v' hl).2.2) _ hN hw.isCompact M
          fun q hq F ε hF hε => hM q hq _ (hw.multiplicity q hq F ε hF hε))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)

include hF

/-- **The energy bound near a parameter**, for paths that are the pulled back complex structures on
one neighbourhood `V` of the diagonal.  One constant `C` bounds, eventually, the energy of the discs
of finite energy of the paths `K i` by `C` times any bound on the multiplicities of their
classes. -/
theorem exists_eventually_energy_le (hN : IsChartNull (⋃ k, a k ∪ b k)) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hT : Disjoint V (torus a ∪ torus b)) (hg : IsInvariantI g) (hWV : W ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀)
    {ι : Type*} {l : Filter ι} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀))
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : Tendsto K l (𝓝 J₀))
    (hKac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (K i))
    (hKV : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, K i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ (x y : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus a) (torus b) x y)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)),
      u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (K i) (torus a) (torus b) x y φ →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      ∀ M : ℕ, (∀ z ∉ ⋃ k, a k ∪ b k, ∀ n,
        HasClassMultiplicity SymmetricProductSpace.mk a b z φ n → n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨CG, hCG0, hCG⟩ := exists_eventually_inner_mfderiv_le (g := g) G hF.isOpen_params
    hF.base_mem hF.contMDiffOn_tupleMap
  obtain ⟨C₁, hC₁0, hC₁⟩ := hF.exists_eventually_sum_sq_le
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_eventually_path_sum_sq_le (g := g) hV hdiag hJ₀
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_forall_sum_sq_le_inner_mkDeriv (g := g) G hV hdiag
  obtain ⟨A, hA⟩ := exists_energy_le_mul G hg hN
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  refine ⟨(CG * (C₁ + C₂)).toNNReal * A, ?_⟩
  filter_upwards [hτ.eventually hCG, hτ.eventually hC₁,
    (tendsto_nhdsWithin_iff.2 ⟨hK, hKac⟩).eventually hC₂, hτ.eventually (ball_mem_nhds a₀ hr),
    hKV] with i hG hsq htame hir hJV x y φ u hu hfin M hM
  have hsp := hasSignedPoints_comparisonMap hF hV hdiag hT hWV hrU hir hJV hu
  obtain ⟨-, -, -, hsm, hhol⟩ := hu
  rw [ENNReal.coe_mul, mul_assoc]
  refine hA (C' := C₃.toNNReal) hfin hsp (fun z hz p v v' hl => ?_) hM
  obtain ⟨h0, hle, hnn⟩ := hF.sum_sq_le_of_isVectorLift (hrU hir) hWV hC₁0 hC₂0 hsq htame hJV hz hsm
    (hhol z hz) hl
  obtain ⟨hv, hv'⟩ := mfderiv_tupleMap_of_isVectorLift (τ i) isOpen_ball hsm hz hl
  have hpu : tupleMap h Φ (τ i) p = diskExtension u z := tupleMap_eq_of_comparisonMap hl.1.symm
  have hGle : ∀ {c : ℂ} {b : Fin d → ℂ},
      mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ (τ i)) p b =
        planeDeriv (diskExtension u) z c → G.inner (diskExtension u z)
          (planeDeriv (diskExtension u) z c) (planeDeriv (diskExtension u) z c) ≤
            CG * ∑ k, g.inner (p k) (b k) (b k) := fun {c b} hb => by
    rw [← hb, ← hpu]
    exact hG p b
  refine ⟨h0, ?_, ?_⟩
  · rw [Real.coe_toNNReal _ (mul_nonneg hCG0 (add_nonneg hC₁0.le hC₂0.le)), mul_assoc]
    refine (add_le_add (hGle hv) (hGle hv')).trans ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left hle hCG0
  by_cases hzV : diskExtension u z ∈ V
  · exact (Finset.sum_eq_zero fun k _ =>
      ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 (hnn hzV k))).trans_le zero_le
  · have hs0 : ∀ k, 0 ≤ g.inner (p k) (v k) (v k) + g.inner (p k) (v' k) (v' k) := fun k =>
      add_nonneg (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)
    refine (Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
      ((neg_inner_I_mul_le hg (p k) (v k) (v' k)).trans (half_le_self (hs0 k)))).trans
        (le_trans ?_ (ENNReal.ofReal_mul hC₃0).le)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hs0 k]
    exact ENNReal.ofReal_le_ofReal (sum_sq_le_energyDensity hC₃ hzV
      (isVectorLift_of_comparisonMap hF (hrU hir) isOpen_ball hsm hz (fun h => hzV (hWV h)) hl))

end RefinedNotions.SignedNaturality
