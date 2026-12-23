/-
The adjoint of the linearised equation of a holomorphic curve along its cylinders.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneCylinder
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DualCover
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolution

/-!
# The adjoint equation on a cylinder

Let a part of a holomorphic curve be a cylinder on which the linearised equation is that of a
nondegenerate closed orbit. The adjoint equation can be solved there up to a small error, in a part
of the cylinder that is longer by a fixed length.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearlyDualSolvable_of_cylinder`
-/

open Complex EmbeddedContact.Ends FarFloer.Taubes Manifold MeasureTheory Set
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Coordinates

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {Ω : Set (ℝ × Y)} {K p : ℝ} {J : Set ℝ} {F : ℂ → ℝ × Y}
  {k : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {k' : ℝ → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {a : ℝ → ℂ → ℝ} (hp : 0 < p)
  (hF : ∀ c, IsDualChart he u v σ d foot Ω K {z | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)} F k (k' c) (a c))
  (hFp : Function.Periodic F (p * I))

include hp hF hFp

/-- Two points with the same image differ by a period. -/
private theorem exists_int_eq {z w : ℂ} (hz : z.re ∈ J) (hw : w.re ∈ J) (h : F z = F w) :
    ∃ m : ℤ, w = z + m * (p * I) := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp w.im z.im
  have h1 : (w + m * (p * I)).im = w.im + m • p ∧ (w + m * (p * I)).re = w.re := by simp
  obtain ⟨ε, hε⟩ : ∃ ε, 2 * ε = z.im + p - (w.im + m • p) :=
    ⟨(z.im + p - (w.im + m • p)) / 2, mul_div_cancel₀ _ two_ne_zero⟩
  have h2 := (hF (z.im - ε)).injOn (x₁ := z) (x₂ := w + m * (p * I))
    ⟨hz, by linarith [hm.2], by linarith [hm.1]⟩
    ⟨h1.2 ▸ hw, by linarith [hm.1, hm.2], by linarith [hm.2]⟩ (h.trans (hFp.int_mul m w).symm)
  exact ⟨-m, by rw [h2]; push_cast; ring⟩

/-- **Normal fields** as functions with a period. -/
private theorem exists_coordinates (hkp : Function.Periodic k (p * I))
    {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η)
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) (hηΩ : closure
      ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => η p.1 p.2) ⊆ Ω) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f (re ⁻¹' J) ∧ Function.Periodic f (p * I) ∧
      (∀ z : ℂ, z.re ∈ J → η (F z).1 (F z).2 = k z (f z)) ∧ (∀ z : ℂ, z.re ∉ J → f z = 0) ∧
      ∀ a b, Icc a b ⊆ J → ∀ c, ∫ z in Icc a b ×ℂ Icc c (c + p), ‖f z‖ ^ 2 ≤
        2 * K * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 := by
  classical
  choose f h1 h2 h3 using fun c => (hF c).exists_coordinates η hη hηv hηΩ
  set g : ℂ → ℂ := fun z => if z.re ∈ J then f (z.im - p / 2) z else 0 with hg
  have hzU (z : ℂ) (hz : z.re ∈ J) :
      z ∈ {x : ℂ | x.re ∈ J ∧ x.im ∈ Ioo (z.im - p / 2) (z.im - p / 2 + p)} :=
    ⟨hz, by linarith, by linarith⟩
  have hgk (z : ℂ) (hz : z.re ∈ J) : η (F z).1 (F z).2 = k z (g z) := by
    rw [hg]
    simp only [if_pos hz]
    exact h2 _ z (hzU z hz)
  have hgc (c : ℝ) (z : ℂ) (hz : z.re ∈ J ∧ z.im ∈ Ioo c (c + p)) : g z = f c z :=
    (hF c).injective hz ((hgk z hz.1).symm.trans (h2 c z hz))
  have hgs : ContDiffOn ℝ ∞ g (re ⁻¹' J) := fun z hz =>
    (((h1 _).contDiffAt ((hF _).isOpen.mem_nhds (hzU z hz))).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hF _).isOpen.mem_nhds (hzU z hz)) fun x hx =>
        hgc _ x hx)).contDiffWithinAt
  have hgp : Function.Periodic g (p * I) := fun z => by
    have h4 : (z + p * I).re = z.re := by simp
    by_cases hz : z.re ∈ J
    · refine (hF _).injective (hzU z hz) ?_
      rw [← hgk z hz, ← hFp z, ← hkp z]
      exact (hgk _ (h4.symm ▸ hz)).symm
    · rw [hg]
      simp only [h4, if_neg hz]
  refine ⟨g, hgs, hgp, hgk, fun z hz => if_neg hz, fun a b hab c => ?_⟩
  have hc : ContinuousOn (fun z => ‖g z‖ ^ 2) (re ⁻¹' Icc a b) :=
    (hgs.continuousOn.mono (preimage_mono hab)).norm.pow 2
  have hQ (s t : ℝ) : IsCompact (Icc a b ×ℂ Icc s t) := isCompact_Icc.reProdIm isCompact_Icc
  have hi (s t : ℝ) : IntegrableOn (fun z => ‖g z‖ ^ 2) (Icc a b ×ℂ Icc s t) :=
    (hc.mono fun z hz => hz.1).integrableOn_compact (hQ s t)
  -- one half of the period
  have h4 (s t c : ℝ) (hs : c < s) (ht : t < c + p) : ∫ z in Icc a b ×ℂ Icc s t, ‖g z‖ ^ 2 ≤
      K * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 := by
    have h5 (z : ℂ) (hz : z ∈ Icc a b ×ℂ Icc s t) : z.re ∈ J ∧ z.im ∈ Ioo c (c + p) :=
      ⟨hab hz.1, hs.trans_le hz.2.1, hz.2.2.trans_lt ht⟩
    refine (setIntegral_congr_fun (hQ s t).measurableSet fun z hz => ?_).trans_le
      (h3 c _ (fun z hz => h5 z hz) (hQ s t))
    simp only [hgc c z (h5 z hz)]
  have h5 (s : Set ℂ) : 0 ≤ᵐ[volume.restrict s] fun z => ‖g z‖ ^ 2 :=
    .of_forall fun z => sq_nonneg _
  rw [setIntegral_period_eq hp.le hc (fun z _ => by rw [hgp]) c 0, zero_add,
    ← integral_inter_add_sdiff (hQ 0 (p / 2)).measurableSet (hi 0 p), mul_assoc, two_mul]
  refine add_le_add ((setIntegral_mono_set (hi _ _) (h5 _) (.of_forall fun z hz => hz.2)).trans
    (h4 0 (p / 2) (-(p / 4)) (by linarith) (by linarith)))
    ((setIntegral_mono_set (hi _ _) (h5 _) (.of_forall fun z hz => ?_)).trans
      (h4 (p / 2) p (p / 4) (by linarith) (by linarith)))
  exact ⟨hz.1.1, by_contra fun h => hz.2 ⟨hz.1.1, hz.1.2.1, (not_le.1 h).le⟩, hz.1.2.2⟩

/-- The part of a normal field in a strip. -/
private theorem exists_normal_part {A A' C : ℂ → ℂ →L[ℝ] ℂ} {c : ℝ}
    (hF' : IsCurveChart he u v σ P B d foot K {z | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)} F k (k' c) A A'
      C) (hkp : Function.Periodic k (p * I)) (hK : 0 ≤ K) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ ∧
      ∀ t, ψ (t + p) = ψ t ∧ ψ t ∈ Icc 0 1 ∧ (|t - c| ≤ p / 8 → ψ t = 0)) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgp : Function.Periodic g (p * I)) {x₀ x₁ : ℝ} (hx : Icc x₀ x₁ ⊆ J)
    (hg0 : ∀ z : ℂ, z.re ∉ Icc x₀ x₁ → g z = 0) :
    ∃ (η : ℝ → Y → ℍ[ℝ]) (G : ℂ → ℂ), IsTestField univ η ∧
      IsPlaneTest (Icc x₀ x₁ ×ℂ Icc (c + p / 8) (c + p - p / 8)) G ∧
      (∀ z ∈ {z : ℂ | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)}, ∀ b,
        ⟪η (F z).1 (F z).2, k z b⟫ * a c z = ⟪G z, b⟫) ∧
      (∀ z : ℂ, z.re ∈ J → η (F z).1 (F z).2 = k z (ψ z.im • g z)) ∧
      (∀ t y, σ t y = 0 →
        (t, y) ∉ F '' (Icc x₀ x₁ ×ℂ Icc (c + p / 8) (c + p - p / 8)) → η t y = 0) ∧
      ∫ z, ‖G z‖ ^ 2 ≤ K ^ 2 * ∫ z in Icc x₀ x₁ ×ℂ Icc c (c + p), ‖g z‖ ^ 2 := by
  have hp8 : 0 < p / 8 := by positivity
  set Q := Icc x₀ x₁ ×ℂ Icc (c + p / 8) (c + p - p / 8) with hQ
  have hQc : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hQU : Q ⊆ {z : ℂ | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)} := fun z hz =>
    ⟨hx hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨φ, hφ, hφg, hφi⟩ := exists_isPlaneTest_strip (c := c) (c' := c + p) hp8 hg hg0 hψ.1
    (fun t => (hψ.2 t).2.1) fun t ht => ht.elim (hψ.2 t).2.2 fun ht => by
      rw [← sub_add_cancel t p, (hψ.2 _).1]
      exact (hψ.2 _).2.2 (by rwa [sub_right_comm, sub_sub])
  obtain ⟨η, w, hη, -, -, -, hηφ, hη0, -⟩ := hF'.exists_field φ (hφ.mono hQU)
  have h0 (t : ℝ) (y : Y) (h : σ t y = 0) (hy : η t y ≠ 0) : (t, y) ∈ F '' tsupport φ :=
    by_contra fun h1 => hy (hη0 t y h h1).1
  obtain ⟨G, hG, hGη, hGK⟩ := (hF c).exists_isPlaneTest hη hQc hQU fun t y h hy =>
    image_mono hφ.tsupport_subset (h0 t y h hy)
  refine ⟨η, G, hη, hG, hGη, fun z hz => ?_, fun t y h hy => by_contra fun h1 =>
    hy (image_mono hφ.tsupport_subset (h0 t y h h1)), hGK.trans ?_⟩
  · have hH : Function.Periodic (fun z : ℂ => ψ z.im • g z) (p * I) := fun z => by
      have h1 : (z + p * I).im = z.im + p := by simp
      simp only [h1, (hψ.2 _).1, hgp z]
    by_cases h : F z ∈ F '' tsupport φ
    · obtain ⟨x, hxφ, hxz⟩ := h
      have hxU := hQU (hφ.tsupport_subset hxφ)
      obtain ⟨m, hm⟩ := exists_int_eq hp hF hFp hz hxU.1 hxz.symm
      rw [← hxz, (hηφ x hxU).1, hφg x ⟨by linarith [hxU.2.1], by linarith [hxU.2.2]⟩, hm,
        hkp.int_mul]
      exact congrArg _ (hH.int_mul m z)
    · rw [not_not.1 (mt (h0 _ _ ((hF (z.im - p / 2)).eq_zero z ⟨hz, by linarith, by linarith⟩)) h)]
      by_contra h1
      obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp z.im c
      have h2 : (z + m * (p * I)).im = z.im + m • p := by simp
      refine h ⟨z + m * (p * I), subset_tsupport _ fun h3 => h1 ?_, hFp.int_mul m z⟩
      rw [hφg _ ⟨by linarith [hm.1], by linarith [hm.2]⟩] at h3
      have h4 : ψ z.im • g z = 0 := (hH.int_mul m z).symm.trans h3
      rw [h4, map_zero]
  · have h1 := (hF'.curveIntegral_le η hη.1.continuous _ hφ.hasCompactSupport
      (hφ.tsupport_subset.trans hQU) h0 φ (.inl fun z hz => (hηφ z hz).1)).1
    rw [sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral ?_ (.of_forall fun z => sq_nonneg _)).trans hφi) hK)) hK
    exact integrable_norm_sq hφ.contDiff.continuous hφ.hasCompactSupport

omit hFp in
/-- The part of a conormal spinor in a strip, and its product with a value of the equation. -/
private theorem exists_conormal_part {A A' C : ℂ → ℂ →L[ℝ] ℂ} {c : ℝ}
    (hF' : IsCurveChart he u v σ P B d foot K {z | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)} F k (k' c) A A'
      C) (hA : ContDiff ℝ ∞ A ∧ Function.Periodic A (p * I))
    (hA' : ContDiff ℝ ∞ A' ∧ Function.Periodic A' (p * I))
    (hC : ContDiff ℝ ∞ C ∧ Function.Periodic C (p * I)) (hK : 0 ≤ K) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ ∧ ∀ t, ψ (t + p) = ψ t ∧ ψ t ∈ Icc 0 1 ∧ (|t - c| ≤ p / 8 → ψ t = 0))
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfp : Function.Periodic f (p * I)) {y₀ y₁ : ℝ}
    (hy : Icc y₀ y₁ ⊆ J) (hf0 : ∀ z : ℂ, z.re ∉ Icc y₀ y₁ → f z = 0) :
    let Q := Icc y₀ y₁ ×ℂ Icc (c + p / 8) (c + p - p / 8)
    ∃ w : ℝ → Y → ℍ[ℝ], IsTestField univ w ∧ IsConormal he u v σ w ∧
      (∀ t y, σ t y = 0 → (t, y) ∉ F '' Q → w t y = 0) ∧
      (∀ Z : Set (ℝ × Y), (∀ z : ℂ, z.re ∈ Icc y₀ y₁ → F z ∈ Z) →
        IsTestField (curveRegion σ d foot Z) (spread σ d foot w)) ∧
      curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤
        K * ∫ z in Icc y₀ y₁ ×ℂ Icc c (c + p), ‖f z‖ ^ 2 ∧
      ∀ {g : ℝ → Y → ℍ[ℝ]} {G G' : ℂ → ℂ}, (Continuous fun p : ℝ × Y => g p.1 p.2) →
        (∀ t y, σ t y = 0 → (t, y) ∉ F '' Q → g t y = 0) → IsPlaneTest Q G →
        (∀ z ∈ {z : ℂ | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)}, ∀ b,
          ⟪g (F z).1 (F z).2, k z b⟫ * a c z = ⟪G z, b⟫) → Continuous G' →
        Function.Periodic G' (p * I) → (∀ z : ℂ, z.im ∈ Icc c (c + p) → G' z = G z) →
        ∀ {η w' : ℝ → Y → ℍ[ℝ]} {η₀ : ℂ → ℂ}, IsTestField univ η →
          IsTestField univ (spread σ d foot η) →
          (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField univ w' →
          (∀ t y, σ t y = 0 →
            w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
          ContDiffOn ℝ ∞ η₀ (re ⁻¹' J) → Function.Periodic η₀ (p * I) →
          (∀ z : ℂ, z.re ∈ J → η (F z).1 (F z).2 = k z (η₀ z)) →
          curveIntegral e σ foot (fun t y => ⟪g t y, η t y⟫ - ⟪w t y, w' t y⟫) =
            ∫ z in Icc y₀ y₁ ×ℂ Icc 0 (0 + p),
              ⟪G' z - planeAdjoint A A' C (fun z => ψ z.im • f z) z, η₀ z⟫ := by
  intro Q
  have hp8 : 0 < p / 8 := by positivity
  have hQc : IsCompact Q := isCompact_Icc.reProdIm isCompact_Icc
  have hQU : Q ⊆ {z : ℂ | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)} := fun z hz =>
    ⟨hy hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨φ, hφ, hφf, hφi⟩ := exists_isPlaneTest_strip (c := c) (c' := c + p) hp8 hf hf0 hψ.1
    (fun t => (hψ.2 t).2.1) fun t ht => ht.elim (hψ.2 t).2.2 fun ht => by
      rw [← sub_add_cancel t p, (hψ.2 _).1]
      exact (hψ.2 _).2.2 (by rwa [sub_right_comm, sub_sub])
  obtain ⟨w, hw, hwc, hw0, hwφ, hwΩ, hwK⟩ := (hF c).exists_conormal φ (hφ.mono hQU)
  have hw0' (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : (t, y) ∉ F '' Q) : w t y = 0 :=
    hw0 t y h0 fun h' => h (image_mono hφ.tsupport_subset h')
  refine ⟨w, hw, hwc, hw0', fun Z hZ => hwΩ _ ?_, hwK.trans (mul_le_mul_of_nonneg_left hφi hK), ?_⟩
  · rintro p - ⟨z, hz, hzp⟩ -
    exact hzp ▸ hZ z (hφ.tsupport_subset hz).1
  intro g G G' hg hg0 hG hgG hG' hG'p hGG' η w' η₀ hη hηs hηv hw' hηw hη₀ hη₀p hηk
  rw [(hF c).curveIntegral_inner_sub_eq hF' isOpen_univ hA.1.contDiffOn hA'.1.contDiffOn
    hC.1.contDiffOn hg hw.1.continuous hQc hQU (fun t y h0 h => ⟨hg0 t y h0 h, hw0' t y h0 h⟩)
    hG.contDiff.continuous (hφ.mono (subset_inter subset_rfl (subset_univ _))) hgG hwφ hη hηs hηv
    hw' hηw (hη₀.mono fun z hz => hz.1) fun z hz => hηk z hz.1]
  set H : ℂ → ℂ := fun z => ψ z.im • f z with hH
  have hHs : ContDiff ℝ ∞ H := (hψ.1.comp imCLM.contDiff).smul hf
  have hHp : Function.Periodic H (p * I) := fun z => by
    have h1 : (z + p * I).im = z.im + p := by simp
    simp only [hH, h1, (hψ.2 _).1, hfp z]
  have hD := continuous_planeAdjoint hA.1 hA'.1 hC.1 hHs
  have hDp := periodic_planeAdjoint hA.2 hA'.2 hC.2 hHp
  have hB : IsCompact (Icc y₀ y₁ ×ℂ Icc c (c + p)) := isCompact_Icc.reProdIm isCompact_Icc
  have h0 {g : ℂ → ℂ} (hg : IsPlaneTest Q g) {z : ℂ} (hz : z ∉ Q) : g =ᶠ[nhds z] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hg.tsupport_subset h)
  rw [setIntegral_period_eq (φ := fun z => ⟪G' z - planeAdjoint A A' C H z, η₀ z⟫) hp.le
      ((hG'.sub hD).continuousOn.inner (hη₀.continuousOn.mono (preimage_mono hy)))
      (fun z _ => by rw [hG'p, hDp, hη₀p]) 0 c,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hB.measurableSet (s := Q)
      (fun z hz => ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩) fun z hz => ?_]
  · refine setIntegral_congr_fun hB.measurableSet fun z hz => ?_
    have h1 : φ =ᶠ[nhds z] H := by
      filter_upwards [continuous_im.continuousAt.eventually_mem (Ioo_mem_nhds (a := c - p / 8)
        (b := c + p + p / 8) (by linarith [hz.2.1]) (by linarith [hz.2.2]))] with x hx
      exact hφf x hx
    simp only [planeAdjoint_congr h1, hGG' z hz.2]
  · rw [planeAdjoint_congr (h0 hφ hz.2), (h0 hG hz.2).eq_of_nhds]
    simp [planeAdjoint]

end Coordinates

/-- A bounded set of times is in an interval that can be made longer. -/
private theorem exists_Icc {J : Set ℝ} (hJ : J.OrdConnected) {X : Set ℝ}
    (hX : Bornology.IsBounded X) {L : ℝ}
    (h : ∀ t ∈ X, Icc (t - (L + 1)) (t + (L + 1)) ⊆ J) (hL : 0 ≤ L) :
    ∃ a b, X ⊆ Icc a b ∧ Icc (a - L) (b + L) ⊆ J := by
  rcases X.eq_empty_or_nonempty with rfl | hX0
  · refine ⟨1 + 2 * L, 0, empty_subset _, ?_⟩
    rw [Icc_eq_empty (by linarith)]
    exact empty_subset _
  · refine ⟨sInf X, sSup X, fun t ht => ⟨csInf_le hX.bddBelow ht, le_csSup hX.bddAbove ht⟩,
      hJ.out ?_ ?_⟩
    · obtain ⟨t, ht, h1⟩ := exists_lt_of_csInf_lt hX0 (lt_add_one (sInf X))
      exact h t ht ⟨by linarith, by linarith [csInf_le hX.bddBelow ht]⟩
    · obtain ⟨t, ht, h1⟩ := exists_lt_of_lt_csSup hX0 (sub_one_lt (sSup X))
      exact h t ht ⟨by linarith [le_csSup hX.bddAbove ht], by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The adjoint equation on a cylinder** with a nondegenerate flow can be solved. -/
theorem exists_isNearlyDualSolvable_of_cylinder {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S)
    (hn : IsNondegeneratePotential S) {p K : ℝ} (hp : 0 < p) (hK : 1 ≤ K) : ∃ N : ℝ, 0 ≤ N ∧
      ∀ δ > 0, ∃ L > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Z₀ Z Z' : Set (ℝ × Y)}
        {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {J J' : Set ℝ} {F : ℂ → ℝ × Y} {k : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {k' : ℝ → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
        {a : ℝ → ℂ → ℝ} {A A' C : ℂ → ℂ →L[ℝ] ℂ}, IsCurveSetting he u v Ω σ P B d foot R →
        IsOpen J → J'.OrdConnected → J' ⊆ J →
        (∀ z x, A z x = I * x ∧ A' z x = -x ∧ p * C z x = I * S (z.im / p) x) →
        (∀ c, IsCurveChart he u v σ P B d foot K {z | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)} F k (k' c)
          A A' C) → (∀ c, IsDualChart he u v σ d foot Ω K
            {z | z.re ∈ J ∧ z.im ∈ Ioo c (c + p)} F k (k' c) (a c)) →
        Function.Periodic F (p * I) → Function.Periodic k (p * I) → ContinuousOn F (re ⁻¹' J) →
        (∀ z : ℂ, z.re ∈ J → (F z).1 = z.re ∧ F z ∈ Ω) → IsClosed Z₀ ∧ Z₀ ⊆ Ω →
        (∀ q ∈ Z, σ q.1 q.2 = 0 → Icc (q.1 - L) (q.1 + L) ⊆ J' ∧ ∃ z : ℂ, z.re = q.1 ∧ F z = q) →
        (∀ z : ℂ, z.re ∈ J' → F z ∈ Z') →
          IsNearlyDualSolvable he u v σ P B d foot (curveRegion σ d foot Z₀)
            (curveRegion σ d foot Z) (curveRegion σ d foot Z') N δ
            {s | IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y = 0} := by
  obtain ⟨κ, hκ, hcut⟩ := exists_cut_planeAdjoint hS hn hp
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨6 * K ^ 2 * κ, by positivity, fun δ hδ => ?_⟩
  obtain ⟨L, hL, hcut⟩ := hcut (δ / (4 * K ^ 2)) (by positivity)
  refine ⟨L + 1, by positivity, ?_⟩
  intro e he u v Ω Z₀ Z Z' σ P B d foot R J J' F k k' a A A' C hs hJ hJ'c hJ' hA hF' hF hFp hkp hFc
    hFΩ hZ₀ hZ hZ' g hg hgs hgv hg1
  have hd := hs.isRetraction
  have hgZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : g t y ≠ 0) : (t, y) ∈ Z :=
    mem_of_isTestField_spread hd hgs h0 hy
  -- the times of the field
  obtain ⟨x₀, x₁, hx, hxJ⟩ := exists_Icc (X := {t | ∃ y, σ t y = 0 ∧ g t y ≠ 0}) hJ'c
    ((hg.2.1.isCompact.image continuous_fst).isBounded.subset (by
      rintro t ⟨y, -, hy⟩
      exact ⟨(t, y), subset_tsupport _ hy, rfl⟩)) (by
      rintro t ⟨y, h0, hy⟩
      exact (hZ _ (hgZ t y h0 hy) h0).1) hL.le
  have hxJ' : Icc (x₀ - L) (x₁ + L) ⊆ J := hxJ.trans hJ'
  have hxL : Icc x₀ x₁ ⊆ Icc (x₀ - L) (x₁ + L) := Icc_subset_Icc (by linarith) (by linarith)
  have hF1 (z : ℂ) (hz : z.re ∈ J) (hgz : g (F z).1 (F z).2 ≠ 0) : z.re ∈ Icc x₀ x₁ :=
    hx ⟨(F z).2, by
      rw [← (hFΩ z hz).1]
      exact ⟨(hF (z.im - p / 2)).eq_zero z ⟨hz, by linarith, by linarith⟩, hgz⟩⟩
  -- the field as a function on the cylinder
  have hQ (a b : ℝ) : IsCompact (Icc (x₀ - L) (x₁ + L) ×ℂ Icc a b) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hFQ (a b : ℝ) : IsClosed (F '' (Icc (x₀ - L) (x₁ + L) ×ℂ Icc a b)) :=
    ((hQ a b).image_of_continuousOn (hFc.mono fun z hz => hxJ' hz.1)).isClosed
  have hFQΩ (a b : ℝ) : F '' (Icc (x₀ - L) (x₁ + L) ×ℂ Icc a b) ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hFΩ z (hxJ' hz.1)).2
  have hgF (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : g t y ≠ 0) :
      (t, y) ∈ F '' (Icc (x₀ - L) (x₁ + L) ×ℂ Icc 0 p) := by
    obtain ⟨z, hz, hzt⟩ := (hZ _ (hgZ t y h0 hy) h0).2
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp z.im 0
    have h1 : (z + m * (p * I)).im = z.im + m • p ∧ (z + m * (p * I)).re = z.re := by simp
    refine ⟨z + m * (p * I), ⟨?_, ?_⟩, (hFp.int_mul m z).trans hzt⟩
    · rw [mem_preimage, h1.2, hz]
      exact hxL (hx ⟨y, h0, hy⟩)
    · rw [mem_preimage, h1.1]
      exact ⟨hm.1, by linarith [hm.2]⟩
  obtain ⟨f, hfs, hfp, hfg, hf0, hfi⟩ := exists_coordinates hp hF hFp hkp hg hgv
    ((closure_minimal (fun p hp => hgF _ _ hp.1 hp.2) (hFQ 0 p)).trans (hFQΩ 0 p))
  have hf1 (z : ℂ) (hz : z.re ∉ Icc x₀ x₁) : f z = 0 := by
    by_cases hzJ : z.re ∈ J
    · refine (hF (z.im - p / 2)).injective (z := z) ⟨hzJ, by linarith, by linarith⟩ ?_
      rw [← hfg z hzJ, map_zero]
      exact by_contra fun h => hz (hF1 z hzJ h)
    · exact hf0 z hzJ
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hzJ : z.re ∈ J
    · exact hfs.contDiffAt ((hJ.preimage continuous_re).mem_nhds hzJ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_re).mem_nhds
        fun h => hzJ (hxJ' (hxL h))] with x hx using hf1 x hx
  -- the parts of the field
  obtain ⟨b, ψ, hψ, hψ1⟩ := exists_periodic_partition hp
  choose g' G hg' hG hgG hg'f hg'0 hGi using fun j =>
    exists_normal_part hp hF hFp (hF' (b j)) hkp hK0.le (hψ j) hf hfp (hxL.trans hxJ') hf1
  have hGc (j : Fin 2) : IsPlaneTest {z : ℂ | z.im ∈ Ioo (b j) (b j + p)} (G j) :=
    (hG j).mono fun z hz => ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  choose G' hG's hG'p hG'G hG'0 using fun j => (hGc j).exists_periodic hp
  have hG'x (z : ℂ) (hz : z.re ∉ Icc x₀ x₁) : ∑ j, G' j z = 0 := by
    refine Finset.sum_eq_zero fun j _ => hG'0 j z.re (fun y => ?_) z.im
    exact image_eq_zero_of_notMem_tsupport fun h => hz ((hG j).tsupport_subset h).1
  -- the solution on the cylinder
  have hG'S : ContDiff ℝ ∞ fun z => ∑ j, G' j z := .sum fun j _ => hG's j
  obtain ⟨w₀, hw₀, hw₀p, hw₀0, hw₀i⟩ := hcut hA hG'S (fun z => by simp only [hG'p]) hG'x
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hA1 : ContDiff ℝ ∞ A ∧ Function.Periodic A (p * I) := by
    rw [show A = fun _ => ContinuousLinearMap.mul ℝ ℂ I from funext fun z => ContinuousLinearMap.ext
      fun x => (hA z x).1]
    exact ⟨contDiff_const, fun _ => rfl⟩
  have hA'1 : ContDiff ℝ ∞ A' ∧ Function.Periodic A' (p * I) := by
    rw [show A' = fun _ => -ContinuousLinearMap.id ℝ ℂ from funext fun z => ContinuousLinearMap.ext
      fun x => (hA z x).2.1]
    exact ⟨contDiff_const, fun _ => rfl⟩
  have hC1 : ContDiff ℝ ∞ C ∧ Function.Periodic C (p * I) := by
    rw [show C = fun z => p⁻¹ • (ContinuousLinearMap.mul ℝ ℂ I).comp (S (z.im / p)) from
      funext fun z => ContinuousLinearMap.ext fun x => by
        rw [← inv_mul_cancel_left₀ hp' (C z x), (hA z x).2.2]
        simp]
    have h2 : ContDiff ℝ ∞ fun z : ℂ => S (z.im / p) :=
      hS.contDiff.comp (imCLM.contDiff.div_const p)
    refine ⟨(contDiff_const.clm_comp h2).const_smul _, fun z => ?_⟩
    have h1 : (z + p * I).im = z.im + p := by simp
    simp only [h1]
    rw [add_div, div_self hp.ne', hS.periodic]
  choose w hw hwc hw0 hwZ hwi hwe using fun j =>
    exists_conormal_part hp hF (hF' (b j)) hA1 hA'1 hC1 hK0.le (hψ j) hw₀ hw₀p hxJ' hw₀0
  have hu := contMDiff_direction he u hs.contMDiff_field hs.field_ne_zero
  have hu1 (y : Y) := dotProduct_direction_self he u (hs.field_ne_zero y)
  -- the norm of the right side
  have hX (c : ℝ) : IsCompact (Icc (x₀ - L) (x₁ + L) ×ℂ Icc c (c + p)) := hQ c (c + p)
  have hG'i (c : ℝ) : ∫ z in Icc (x₀ - L) (x₁ + L) ×ℂ Icc c (c + p), ‖∑ j, G' j z‖ ^ 2 ≤
      8 * K ^ 3 := by
    have h1 (j : Fin 2) : ∫ z in Icc (x₀ - L) (x₁ + L) ×ℂ Icc c (c + p), ‖G' j z‖ ^ 2 ≤
        √(2 * K ^ 3) ^ 2 := by
      rw [setIntegral_period_eq (φ := fun z => ‖G' j z‖ ^ 2) hp.le
        ((hG's j).continuous.norm.pow 2).continuousOn (fun z _ => by rw [hG'p]) _ (b j),
        Real.sq_sqrt (by positivity)]
      calc _ = ∫ z in Icc (x₀ - L) (x₁ + L) ×ℂ Icc (b j) (b j + p), ‖G j z‖ ^ 2 :=
            setIntegral_congr_fun (hX (b j)).measurableSet fun z hz => by
              simp only [hG'G j z hz.2]
        _ ≤ ∫ z, ‖G j z‖ ^ 2 := setIntegral_le_integral (integrable_norm_sq
            (hG j).contDiff.continuous (hG j).hasCompactSupport) (.of_forall fun z => sq_nonneg _)
        _ ≤ K ^ 2 * (2 * K * 1) := (hGi j).trans (mul_le_mul_of_nonneg_left
            ((hfi x₀ x₁ (hxL.trans hxJ') (b j)).trans (mul_le_mul_of_nonneg_left hg1
              (by positivity))) (by positivity))
        _ = 2 * K ^ 3 := by ring
    have h2 (j : Fin 2) : IntegrableOn (fun z => ‖G' j z‖ ^ 2)
        (Icc (x₀ - L) (x₁ + L) ×ℂ Icc c (c + p)) :=
      ((hG's j).continuous.norm.pow 2).continuousOn.integrableOn_compact (hX c)
    have h3 : 0 < √(2 * K ^ 3) := Real.sqrt_pos.2 (by positivity)
    simp only [Fin.sum_univ_two]
    refine (integral_norm_add_sq_le (h2 0) (h2 1) h3 h3 (h1 0) (h1 1)).trans_eq ?_
    rw [← two_mul, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hZw : IsClosed (⋃ j, F '' (Icc (x₀ - L) (x₁ + L) ×ℂ Icc (b j) (b j + p))) :=
    isClosed_iUnion_of_finite fun j => hFQ _ _
  have hZwΩ : ⋃ j, F '' (Icc (x₀ - L) (x₁ + L) ×ℂ Icc (b j) (b j + p)) ⊆ Ω :=
    iUnion_subset fun j => hFQΩ _ _
  have hwj (j : Fin 2) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w j t y ≠ 0) :
      (t, y) ∈ ⋃ j, F '' (Icc (x₀ - L) (x₁ + L) ×ℂ Icc (b j) (b j + p)) := by
    obtain ⟨z, hz, hzt⟩ := not_imp_comm.1 (hw0 j t y h0) hy
    exact mem_iUnion.2 ⟨j, z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, hzt⟩
  refine ⟨fun _ _ => 0, ⟨⟨contMDiff_const, .zero, subset_univ _⟩, fun _ _ _ => rfl⟩,
    fun t y => ∑ j, w j t y, .sum hw, ?_, fun t y h0 x x' hx hx' => ?_, ?_,
    fun η w' hη hηs hηv hw' hηw => ?_⟩
  · have h1 : spread σ d foot (fun t y => ∑ j, w j t y) =
        fun t y => ∑ j, spread σ d foot (w j) t y := by
      funext t y
      simp only [spread, Finset.smul_sum]
    rw [h1]
    exact .sum fun j => hwZ j Z' fun z hz => hZ' z (hxJ hz)
  · rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ => hwc j t y h0 x x' hx hx'
  · refine (Real.sqrt_le_left (by positivity)).1 ?_
    refine (sqrt_curveIntegral_le_sum hu hu1 hs.contMDiff hs.exists_norm_pathDerivs_le
      hs.dotProduct_self hs.isNormalSection hd hs.exists_norm_le hZw hZwΩ
      (fun j => (hw j).isCompactPath) (IsTestField.sum hw).isCompactPath hwj
      fun t y _ => norm_sum_le _ _).trans ?_
    have h1 (j : Fin 2) : √(curveIntegral e σ foot fun t y => ‖w j t y‖ ^ 2) ≤ 3 * K ^ 2 * κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ K * (κ ^ 2 * (8 * K ^ 3)) := (hwi j).trans (mul_le_mul_of_nonneg_left
            ((hw₀i (b j)).1.trans (mul_le_mul_of_nonneg_left (hG'i _) (sq_nonneg κ))) hK0.le)
        _ ≤ _ := by nlinarith [sq_nonneg (K ^ 2 * κ)]
    rw [Fin.sum_univ_two]
    linarith [h1 0, h1 1]
  · -- the product with a value of the equation
    have hηΩ : closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩
        Function.support fun p : ℝ × Y => η p.1 p.2) ⊆ Ω :=
      (closure_minimal (fun p hp => mem_of_isTestField_spread hd hηs hp.1 hp.2) hZ₀.1).trans hZ₀.2
    obtain ⟨η₀, hη₀, hη₀p, hη₀k, -, hη₀i⟩ := exists_coordinates hp hF hFp hkp hη hηv hηΩ
    have h1 (j : Fin 2) := hwe j (hg' j).1.continuous (fun t y h0 h => hg'0 j t y h0
      fun ⟨z, hz, hzt⟩ => h ⟨z, ⟨hxL hz.1, hz.2⟩, hzt⟩)
      ((hG j).mono fun z hz => ⟨hxL hz.1, hz.2⟩) (hgG j) (hG's j).continuous (hG'p j) (hG'G j) hη
      ⟨hηs.1, hηs.2.1, subset_univ _⟩ hηv hw' hηw hη₀ hη₀p hη₀k
    have hgs (t : ℝ) (y : Y) (h0 : σ t y = 0) : g t y = ∑ j, g' j t y := by
      by_cases h2 : (t, y) ∈ F '' (re ⁻¹' Icc x₀ x₁)
      · obtain ⟨z, hz, hzt⟩ := h2
        have ht : t = (F z).1 := congrArg Prod.fst hzt.symm
        have hy : y = (F z).2 := congrArg Prod.snd hzt.symm
        have hzJ := hxJ' (hxL hz)
        rw [ht, hy, hfg z hzJ, ← one_smul ℝ (f z), ← hψ1 z.im, Finset.sum_smul, map_sum]
        exact Finset.sum_congr rfl fun j _ => (hg'f j z hzJ).symm
      · rw [Finset.sum_eq_zero fun j _ => hg'0 j t y h0 fun ⟨z, hz, hzt⟩ => h2 ⟨z, hz.1, hzt⟩]
        by_contra h3
        obtain ⟨z, hz, hzt⟩ := hgF t y h0 h3
        refine h2 ⟨z, hF1 z (hxJ' hz.1) ?_, hzt⟩
        rwa [hzt]
    have h2 (j : Fin 2) : IsCurveFunction σ Ω fun t y => ⟪g' j t y, η t y⟫ - ⟪w j t y, w' t y⟫ := by
      refine isCurveFunction_inner_sub hZw hZwΩ (hg' j).1.continuous hη.isCompactPath
        (hw j).1.continuous hw'.isCompactPath fun t y h0 h => ⟨.inl (hg'0 j t y h0 fun h2 => h ?_),
          not_imp_comm.1 (hwj j t y h0) h⟩
      obtain ⟨z, hz, hzt⟩ := h2
      exact mem_iUnion.2 ⟨j, z, ⟨hxL hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, hzt⟩
    rw [curveIntegral_sum hu hu1 hs.contMDiff hs.exists_norm_pathDerivs_le hs.dotProduct_self
      hs.isNormalSection hd hs.exists_norm_le h2 fun t y h0 => by
        beta_reduce
        rw [add_zero, hgs t y h0, sum_inner, sum_inner, Finset.sum_sub_distrib]]
    simp only [h1]
    have h3 (j : Fin 2) : ContDiff ℝ ∞ fun z : ℂ => ψ j z.im • w₀ z :=
      ((hψ j).1.comp imCLM.contDiff).smul hw₀
    have h4 (z : ℂ) : ∑ j, ⟪G' j z - planeAdjoint A A' C (fun z => ψ j z.im • w₀ z) z, η₀ z⟫ =
        ⟪∑ j, G' j z - planeAdjoint A A' C w₀ z, η₀ z⟫ := by
      rw [← sum_inner, Finset.sum_sub_distrib, ← planeAdjoint_sum hA1.1 hA'1.1 h3]
      simp only [← Finset.sum_smul, hψ1, one_smul]
    have h5 : ContinuousOn η₀ (Icc (x₀ - L) (x₁ + L) ×ℂ Icc 0 (0 + p)) :=
      hη₀.continuousOn.mono fun z hz => hxJ' hz.1
    rw [← integral_finsetSum _ fun j _ => (((hG's j).continuous.sub (continuous_planeAdjoint hA1.1
      hA'1.1 hC1.1 (h3 j))).continuousOn.inner h5).integrableOn_compact (hX 0)]
    simp only [h4]
    refine (abs_setIntegral_inner_le (hX 0) (hG'S.continuous.sub (continuous_planeAdjoint hA1.1
      hA'1.1 hC1.1 hw₀)).continuousOn h5).trans ?_
    have h6 := (hw₀i 0).2.trans (mul_le_mul_of_nonneg_left (hG'i 0) (sq_nonneg _))
    simp only [norm_sub_rev (planeAdjoint A A' C w₀ _)] at h6
    refine (mul_le_mul (Real.sqrt_le_sqrt h6) (Real.sqrt_le_sqrt (hη₀i _ _ hxJ' 0))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hδ.le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hδ.le]
    congr 1
    field_simp
    ring

end SeibergWitten.VortexSurface
