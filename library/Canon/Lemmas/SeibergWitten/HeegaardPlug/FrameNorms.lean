/-
The norms of functions on a strip and of their normal fields over the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MotionNorms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts

/-!
# Norms of functions over the pages

In a complex linear frame along a holomorphic disc whose inverses are bounded too, the norms of the
functions on a strip over the pages and of their normal fields are comparable.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_frameNorm_le`: the comparison.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}

/-- **Norms of functions over the pages**, with one bound for all discs and all parts. -/
theorem IsDiscPlan.exists_frameNorm_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    (hG : IsDiscFrame Φ ξ G) (hG' : ∃ C, ∀ q ∈ strip, ∀ v, ‖v‖ ≤ C * ‖G q v‖) :
    ∃ K' > 0, ∀ {t x₁ r : ℝ} {E : Set ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) f t}, 0 < r → D.IsOverPages x₁ r E →
      ∀ {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}, D.IsMotionMap Φ ξ E π N N' →
      ∀ m k : ℝ, k ∈ Icc (1 / 2) 2 → ∀ {a : ℂ → EuclideanSpace ℂ (Fin g)},
        IsPlaneTest ((fun ζ : ℂ => m + k * ζ) '' E) a →
        let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
        ∫ z, ‖a z‖ ^ 2 ≤ K' * curveIntegral D.field.frame D.σ D.foot (fun t y =>
            ‖N (t, y) (G ((π (t, y)).re, (π (t, y)).im) (e (a (m + k * π (t, y)))))‖ ^ 2) ∧
          curveIntegral D.field.frame D.σ D.foot (fun t y => ‖N' (t, y)
            (G ((π (t, y)).re, (π (t, y)).im) ((k * I : ℂ) • e (a (m + k * π (t, y)))))‖ ^ 2) ≤
              K' * ∫ z, ‖a z‖ ^ 2 := by
  obtain ⟨K₁, hK₁, hK⟩ := hP.exists_forall_curveIntegral_motion_le hD hu h hhol hξ
  obtain ⟨C, hC⟩ := hG.exists_norm_le
  obtain ⟨C', hC'⟩ := hG'
  let e' := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
  set B := ‖(e'.symm : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g))‖
  refine ⟨K₁ * (4 * (B * C') ^ 2 + 16 * C ^ 2 + 1), by positivity,
    fun {t x₁ r E D} hr hE {π N N'} hm m k hk a ha => ?_⟩
  intro e
  have hW (ζ : ℂ) (hζ : m + k * ζ ∈ (fun ζ : ℂ => m + k * ζ) '' E) : strip ∈ 𝓝 (ζ.re, ζ.im) :=
    hE.strip_mem_nhds hP.mem_Ioc (mem_of_add_mul_mem hk hζ)
  have ha0 : 0 ≤ ∫ z, ‖a z‖ ^ 2 := integral_nonneg fun ζ => sq_nonneg _
  constructor
  · obtain ⟨k1, k2, k3, -⟩ := motion_of_isPlaneTest hG.contDiffOn hC hk.1 hW ha (l := e)
      norm_coordinates_le
    obtain ⟨h1, -⟩ := hK hr hE hm k1 k2 fun ζ hζ =>
      mem_of_add_mul_mem hk (ha.tsupport_subset (k3 ζ hζ))
    have h2 : ∫ ζ : ℂ, ‖a (m + k * ζ)‖ ^ 2 ≤ (B * C') ^ 2 *
        ∫ ζ : ℂ, ‖G (ζ.re, ζ.im) (e (a (m + k * (ζ.re + ζ.im * I))))‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun ζ => sq_nonneg _) ?_
        (.of_forall fun ζ => ?_)
      · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact continuous_const.mul ((k1.continuous.comp
            equivRealProdCLM.continuous).norm.pow 2)
        · exact (k2.comp_homeomorph equivRealProdCLM.toHomeomorph).comp_left
            (g := fun v => (B * C') ^ 2 * ‖v‖ ^ 2) (by simp)
      · simp only [re_add_im]
        rw [← mul_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        by_cases h3 : m + k * ζ ∈ tsupport a
        · have h4 := hC' _ (mem_of_mem_nhds (hW ζ (ha.tsupport_subset h3))) (e (a (m + k * ζ)))
          rw [mul_assoc]
          exact ((e'.symm : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g)).le_opNorm_of_le h4).trans'
            (congrArg norm (e'.symm_apply_apply _)).ge
        · simp [image_eq_zero_of_notMem_tsupport h3]
    rw [integral_norm_sq_add_mul] at h2
    simp only [re_add_im] at h1 h2
    have h3 : 0 ≤ ∫ ζ : ℂ, ‖G (ζ.re, ζ.im) (e (a (m + k * ζ)))‖ ^ 2 :=
      integral_nonneg fun ζ => sq_nonneg _
    have h4 := nonneg_of_mul_nonneg_right (h3.trans h1) hK₁
    have h5 : k ^ 2 ≤ 4 := by nlinarith [hk.1, hk.2]
    have hk0 : k ≠ 0 := by linarith [hk.1]
    have h6 : ∫ z, ‖a z‖ ^ 2 = k ^ 2 * (|(k ^ 2)⁻¹| * ∫ z, ‖a z‖ ^ 2) := by
      rw [abs_of_nonneg (by positivity)]
      field_simp
    rw [h6]
    refine (mul_le_mul h5 h2 (by positivity) (by norm_num)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (B * C')),
      mul_nonneg (mul_nonneg hK₁.le (sq_nonneg C)) h4]
  · obtain ⟨k1, k2, k3, k4⟩ := motion_of_isPlaneTest hG.contDiffOn hC hk.1 hW ha
      (l := (k * I : ℂ) • e) (norm_smul_coordinates_le hk)
    obtain ⟨-, h1⟩ := hK hr hE hm k1 k2 fun ζ hζ =>
      mem_of_add_mul_mem hk (ha.tsupport_subset (k3 ζ hζ))
    simp only [re_add_im] at h1
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK₁.le
    simp only [re_add_im] at k4
    nlinarith [mul_nonneg (sq_nonneg (B * C')) ha0]

end SeibergWitten.HeegaardPlug
