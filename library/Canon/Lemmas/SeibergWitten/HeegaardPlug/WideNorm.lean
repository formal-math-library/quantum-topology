/-
The norms of the fields of functions on a strip over the pages.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MotionNorm

/-!
# Norms of functions on a strip over the pages

In a frame along a holomorphic disc the motions of its tuples are functions on the strip with values
in `ℂ^g`. Their norms are bounded by those of the fields along the surface of the disc, and the
norms of right sides are bounded by those of the functions.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_integral_lift_le`: functions are bounded.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_curveIntegral_lift_le`: right sides are bounded.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsPageLift.exists_points`: the points over the pages.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer MeasureTheory
open Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Functions on a strip as motions of tuples, in the frame `G`. -/
private theorem motion_of_function {g : ℕ} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ContinuousOn G strip) {m k : ℝ} (hk : k ∈ Icc (1 / 2) 2)
    (l : EuclideanSpace ℂ (Fin g) →L[ℝ] (Fin g → ℂ)) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : Continuous a) (hac : HasCompactSupport a)
    (haS : ∀ ζ : ℂ, (m + k * ζ : ℂ) ∈ tsupport a → strip ∈ 𝓝 (ζ.re, ζ.im)) :
    ∃ X : ℝ × ℝ → Fin g → ℂ, Continuous X ∧ HasCompactSupport X ∧
      (∀ ζ : ℂ, X (ζ.re, ζ.im) = G (ζ.re, ζ.im) (l (a (m + k * ζ)))) ∧
      (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X → (m + k * ζ : ℂ) ∈ tsupport a) ∧
      (∀ C : ℝ, (∀ q ∈ strip, ∀ v, ‖G q (l v)‖ ≤ C * ‖v‖) →
        ∫ ζ : ℂ, ‖X (ζ.re, ζ.im)‖ ^ 2 ≤ 4 * C ^ 2 * ∫ z, ‖a z‖ ^ 2) ∧
      ∀ C : ℝ, (∀ q ∈ strip, ∀ v, ‖v‖ ≤ C * ‖G q (l v)‖) →
        (∀ ζ : ℂ, (m + k * ζ : ℂ) ∈ tsupport a → (ζ.re, ζ.im) ∈ tsupport X) ∧
          ∫ z, ‖a z‖ ^ 2 ≤ 4 * C ^ 2 * ∫ ζ : ℂ, ‖X (ζ.re, ζ.im)‖ ^ 2 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hk.1] : k ≠ 0)
  obtain ⟨e, he⟩ : ∃ e : ℝ × ℝ ≃ₜ ℂ, ∀ ζ : ℂ, e (ζ.re, ζ.im) = m + k * ζ :=
    ⟨equivRealProdCLM.symm.toHomeomorph.trans ((Homeomorph.mulLeft₀ (k : ℂ) hk0).trans
      (Homeomorph.addLeft (m : ℂ))), fun ζ => by simp [equivRealProdCLM_symm_apply, re_add_im]⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ × ℝ → Fin g → ℂ, ∀ q, X q = G q (l (a (e q))) := ⟨_, fun _ => rfl⟩
  have h1 : tsupport X ⊆ e ⁻¹' tsupport a := by
    refine closure_minimal (fun q hq => subset_tsupport _ fun h => hq ?_)
      ((isClosed_tsupport a).preimage e.continuous)
    rw [hX, h, map_zero, map_zero]
  have h2 (q : ℝ × ℝ) (hq : e q ∈ tsupport a) : strip ∈ 𝓝 q :=
    haS ⟨q.1, q.2⟩ ((he ⟨q.1, q.2⟩) ▸ hq)
  have h3 : Continuous X := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : q ∈ tsupport X
    · exact ((hG.continuousAt (h2 q (h1 hq))).clm_apply
        (l.continuous.comp (ha.comp e.continuous)).continuousAt).congr
          (.of_forall fun q => (hX q).symm)
    · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.1 hq).symm
  have h4 : HasCompactSupport X := .of_support_subset_isCompact (e.isCompact_preimage.2 hac)
    ((subset_tsupport X).trans h1)
  -- values off the support of `a` are zero
  have h5 (z : ℂ) : X (e.symm z) = G (e.symm z) (l (a z)) ∧ (e.symm z ∈ strip ∨ a z = 0) := by
    refine ⟨by rw [hX, e.apply_symm_apply], or_iff_not_imp_right.2 fun hz => ?_⟩
    exact mem_of_mem_nhds (h2 _ (by rw [e.apply_symm_apply]; exact subset_tsupport a hz))
  -- the change of the coordinate
  have h6 : ∫ z, ‖X (e.symm z)‖ ^ 2 = k ^ 2 * ∫ ζ : ℂ, ‖X (ζ.re, ζ.im)‖ ^ 2 := by
    have h6 := Measure.integral_comp_smul (volume : Measure ℂ)
      (fun z => ‖X (e.symm (m + z))‖ ^ 2) k
    simp only [real_smul, finrank_real_complex, ← he, e.symm_apply_apply] at h6
    rw [h6, integral_add_left_eq_self (fun z => ‖X (e.symm z)‖ ^ 2), smul_eq_mul,
      abs_of_nonneg (by positivity), mul_inv_cancel_left₀ (pow_ne_zero 2 (by linarith [hk.1]))]
  have h7 : Integrable fun z => ‖X (e.symm z)‖ ^ 2 :=
    ((h3.comp e.symm.continuous).norm.pow 2).integrable_of_hasCompactSupport
      ((h4.comp_homeomorph e.symm).mono fun z hz hz' => hz (by
        simp [show X (e.symm z) = 0 from hz']))
  have h8 : Integrable fun z => ‖a z‖ ^ 2 := (ha.norm.pow 2).integrable_of_hasCompactSupport
    (hac.mono fun z hz hz' => hz (by simp [hz']))
  have h9 : 0 ≤ ∫ ζ : ℂ, ‖X (ζ.re, ζ.im)‖ ^ 2 := integral_nonneg fun ζ => sq_nonneg _
  refine ⟨X, h3, h4, fun ζ => by rw [hX, he], fun ζ h => he ζ ▸ h1 h, fun C hC => ?_,
    fun C hC => ?_⟩
  · have h10 : ∫ z, ‖X (e.symm z)‖ ^ 2 ≤ C ^ 2 * ∫ z, ‖a z‖ ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono h7 (h8.const_mul _) fun z => ?_
      rw [← mul_pow, (h5 z).1]
      obtain h | h := (h5 z).2
      · exact pow_le_pow_left₀ (norm_nonneg _) (hC _ h _) 2
      · simp [h]
    rw [h6] at h10
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ 4 * k ^ 2 by nlinarith [hk.1]) h9]
  · have h10 (z : ℂ) : ‖a z‖ ≤ C * ‖X (e.symm z)‖ := by
      rw [(h5 z).1]
      obtain h | h := (h5 z).2
      · exact hC _ h _
      · simp [h]
    refine ⟨fun ζ h => ?_, ?_⟩
    · have h11 : tsupport a ⊆ e.symm ⁻¹' tsupport X := closure_minimal (fun z hz =>
        subset_tsupport _ fun h11 => hz (norm_le_zero_iff.1 ((h10 z).trans_eq (by simp [h11]))))
        ((isClosed_tsupport X).preimage e.symm.continuous)
      have h12 := h11 h
      rwa [mem_preimage, ← he, e.symm_apply_apply] at h12
    · have h11 : ∫ z, ‖a z‖ ^ 2 ≤ C ^ 2 * ∫ z, ‖X (e.symm z)‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono h8 (h7.const_mul _) fun z => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h10 z) 2
      rw [h6] at h11
      refine h11.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right (show k ^ 2 ≤ 4 by nlinarith [hk.1, hk.2])
        (mul_nonneg (sq_nonneg C) h9)]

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

/-- The norm of a function on a strip over the pages is bounded by that of a field along the surface
which is not shorter than the motion of the tuples. -/
private theorem IsDiscPlan.exists_integral_function_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContinuousOn G strip) {C : ℝ}
    (hC : ∀ q ∈ strip, ∀ v, ‖v‖ ≤ C * ‖G q v‖) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {t x₁ r : ℝ} {E : Set ℂ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t},
      D.IsOverPages x₁ r E → ∀ {π : ℝ × M → ℂ} {N₁ N₂ : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]},
      D.IsMotionMap Φ ξ E π N₁ N₂ → ∀ {m k : ℝ}, k ∈ Icc (1 / 2) 2 →
      ∀ {l : EuclideanSpace ℂ (Fin g) →L[ℝ] (Fin g → ℂ)} {C₁ C₂ : ℝ}, (∀ v, ‖v‖ ≤ C₁ * ‖l v‖) →
      ∀ {a : ℂ → EuclideanSpace ℂ (Fin g)} {φ : ℝ → M → ℍ[ℝ]}, Continuous a → HasCompactSupport a →
        (∀ ζ : ℂ, (m + k * ζ : ℂ) ∈ tsupport a → ζ ∈ E) →
        (Continuous fun p : ℝ × M => φ p.1 p.2) →
        (∀ t y, D.σ t y = 0 → φ t y ≠ 0 → (m + k * π (t, y) : ℂ) ∈ tsupport a) →
        (∀ t y, D.σ t y = 0 → ‖N₁ (t, y) (G ((π (t, y)).re, (π (t, y)).im)
          (l (a (m + k * π (t, y)))))‖ ≤ C₂ * ‖φ t y‖) →
        ∫ z, ‖a z‖ ^ 2 ≤
          N * (C₁ * C₂) ^ 2 * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2 := by
  obtain ⟨N, hN, hN'⟩ := hP.exists_integral_norm_sq_le hD hu h hhol hξ
  refine ⟨4 * C ^ 2 * N, by positivity, fun {t x₁ r E D} hE {π N₁ N₂} hm {m k} hk {l C₁ C₂} hl
    {a φ} ha hac haE hφ hφa hφN => ?_⟩
  obtain ⟨X, h1, h2, h3, h4, -, h5⟩ := motion_of_function hG hk l ha hac fun ζ hζ =>
    have h1 := hE.mem_strip hP.mem_Ioc ζ (haE ζ hζ)
    prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) Filter.univ_mem
  obtain ⟨h6, h7⟩ := h5 (|C₁| * C) fun q hq v => by
    rw [mul_assoc]
    exact (hl v).trans (mul_le_mul (le_abs_self C₁) (hC q hq _) (norm_nonneg _) (abs_nonneg C₁))
  rw [mul_pow, sq_abs] at h7
  refine h7.trans ((mul_le_mul_of_nonneg_left (hN' (C := C₂) hE hm h1 h2
    (fun ζ hζ => haE ζ (h4 ζ hζ)) hφ (fun t y h0 hy => h6 _ (hφa t y h0 hy))
    fun t y h0 => ?_) (by positivity)).trans_eq (by ring))
  rw [h3]
  exact hφN t y h0

/-- Over the places of `W₀` the fields `Λ` and `Λ'` along the surface are the motions of the tuples
in the frame `G` and the right sides for them, in the coordinate `m + k ζ` on the strip. -/
structure DiscSetting.IsPageLift
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t)
    (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g) (ξ : StripSections g p)
    (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (m k : ℝ) (E W₀ : Set ℂ) (π π' : ℝ × M → ℂ)
    (N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ])
    (Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) : Prop where
  isMotionMap : D.IsMotionMap Φ ξ E π N N'
  mem_Icc : k ∈ Icc (1 / 2) 2
  isOpen : IsOpen W₀
  mem (ζ : ℂ) (hζ : (m + k * ζ : ℂ) ∈ W₀) : ζ ∈ E
  place_eq (p : ℝ × M) (hp : π p ∈ E) : π' p = m + k * π p
  motion_eq (p : ℝ × M) (hp : π' p ∈ W₀) : π p ∈ E ∧ ∀ b : EuclideanSpace ℂ (Fin g),
    Λ p b = N p (G ((π p).re, (π p).im) b.ofLp) ∧
      Λ' p b = N' p (G ((π p).re, (π p).im) ((k * I : ℂ) • b.ofLp))

/-- **Lower bounds for the fields of functions** on a strip over the pages. The one for motions does
not depend on the distance from the places where points of the tuples come together. -/
theorem IsDiscPlan.exists_integral_lift_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContinuousOn G strip) {C : ℝ}
    (hC : ∀ q ∈ strip, ∀ v, ‖v‖ ≤ C * ‖G q v‖) :
    ∃ N₀ : ℝ, ∀ {A : Set ℂ} {x₁ : ℝ}, IsClosed A → 0 < x₁ → (∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))) →
      ∃ K₀ : ℝ, ∀ {t r m k : ℝ} {E W₀ : Set ℂ}
        {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t},
        D.IsOverPages x₁ r E → ∀ {π π' : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}
          {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]},
          D.IsPageLift Φ ξ G m k E W₀ π π' N N' Λ Λ' → (∀ ζ : ℂ, (m + k * ζ : ℂ) ∈ W₀ → ζ ∈ A) →
          ∀ {a : ℂ → EuclideanSpace ℂ (Fin g)} {φ : ℝ → M → ℍ[ℝ]}, IsPlaneTest W₀ a →
            (Continuous fun p : ℝ × M => φ p.1 p.2) →
            ((∀ t y, D.σ t y = 0 → φ t y = Λ (t, y) (a (π' (t, y)))) → ∫ z, ‖a z‖ ^ 2 ≤
              N₀ * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2) ∧
            ((∀ t y, D.σ t y = 0 → φ t y = Λ' (t, y) (a (π' (t, y)))) → ∫ z, ‖a z‖ ^ 2 ≤
              K₀ * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2) := by
  obtain ⟨N₀, -, hN⟩ := hP.exists_integral_function_le hD hu h hhol hξ hG hC
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
  let C₁ : ℝ := ‖(e.symm : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g))‖
  have hC₁ (v : EuclideanSpace ℂ (Fin g)) : ‖v‖ ≤ C₁ * ‖e v‖ := by
    have h1 := (e.symm : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g)).le_opNorm (e v)
    rwa [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h1
  refine ⟨N₀ * (C₁ * 1) ^ 2, fun {A x₁} hA hx₁ hA' => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hP.exists_norm_motion_le_value (Φ := Φ) (ξ := ξ) hhol hA hx₁ hA'
  refine ⟨N₀ * (2 * C₁ * |K₀|) ^ 2, fun {t r m k E W₀ D} hE {π π' N N' Λ Λ'} hl hWA {a φ} ha hφ =>
    ?_⟩
  have hk := hl.mem_Icc
  have haE (ζ : ℂ) (hζ : (m + k * ζ : ℂ) ∈ tsupport a) : ζ ∈ E := hl.mem ζ (ha.tsupport_subset hζ)
  have hkey {Λ₀ : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
      {l : EuclideanSpace ℂ (Fin g) →L[ℝ] (Fin g → ℂ)} {C₀ r : ℝ} (hl' : ∀ v, ‖v‖ ≤ C₀ * ‖l v‖)
      (hr : 0 ≤ r) (h1 : ∀ p, π' p ∈ W₀ → ∀ b,
        ‖N p (G ((π p).re, (π p).im) (l b))‖ ≤ r * ‖Λ₀ p b‖)
      (h2 : ∀ t y, D.σ t y = 0 → φ t y = Λ₀ (t, y) (a (π' (t, y)))) : ∫ z, ‖a z‖ ^ 2 ≤
        N₀ * (C₀ * r) ^ 2 * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2 := by
    refine hN hE hl.isMotionMap hk hl' ha.contDiff.continuous ha.hasCompactSupport haE hφ
      (fun t y h0 hy => ?_) fun t y h0 => ?_
    · rw [h2 t y h0] at hy
      have h3 : π' (t, y) ∈ tsupport a := subset_tsupport a fun h3 => hy (by rw [h3, map_zero])
      rwa [hl.place_eq _ (hl.motion_eq _ (ha.tsupport_subset h3)).1] at h3
    · by_cases h3 : (m + k * π (t, y) : ℂ) ∈ tsupport a
      · have h4 := hl.place_eq (t, y) (haE _ h3)
        rw [h2 t y h0, h4]
        exact h1 (t, y) (h4 ▸ ha.tsupport_subset h3) _
      · rw [image_eq_zero_of_notMem_tsupport h3, map_zero, map_zero, map_zero, norm_zero]
        positivity
  refine ⟨hkey (l := e) hC₁ zero_le_one fun p hp b => ?_,
    hkey (l := (k * I : ℂ) • e.toContinuousLinearMap) (fun v => ?_) (abs_nonneg K₀)
      fun p hp b => ?_⟩
  · rw [((hl.motion_eq p hp).2 b).1, one_mul]
    rfl
  · have h1 : ‖((k * I : ℂ) • e.toContinuousLinearMap) v‖ = k * ‖e v‖ := by
      rw [_root_.smul_apply, norm_smul, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith [hk.1])]
      rfl
    rw [h1]
    refine (hC₁ v).trans ?_
    nlinarith [mul_nonneg (norm_nonneg (e.symm : (Fin g → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin g)))
      (norm_nonneg (e v)), hk.1]
  · obtain ⟨h1, h2⟩ := hl.motion_eq p hp
    rw [(h2 b).2]
    exact (hK₀ hE hl.isMotionMap p (hWA _ (hl.place_eq p h1 ▸ hp)) _).trans
      (mul_le_mul_of_nonneg_right (le_abs_self K₀) (norm_nonneg _))

/-- **An upper bound for right sides** of functions on a strip over the pages. It does not depend on
the distance from the places where points of the tuples come together. -/
theorem IsDiscPlan.exists_curveIntegral_lift_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContinuousOn G strip) {C : ℝ}
    (hC : ∀ q ∈ strip, ‖G q‖ ≤ C) :
    ∃ N₀ : ℝ, ∀ {t x₁ r m k : ℝ} {E W₀ : Set ℂ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t},
      D.IsOverPages x₁ r E → ∀ {π π' : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}
        {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]},
        D.IsPageLift Φ ξ G m k E W₀ π π' N N' Λ Λ' →
        ∀ {a : ℂ → EuclideanSpace ℂ (Fin g)} {φ : ℝ → M → ℍ[ℝ]}, IsPlaneTest W₀ a →
          IsTestField univ φ → (∀ t y, D.σ t y = 0 → φ t y = Λ' (t, y) (a (π' (t, y)))) →
          curveIntegral D.field.frame D.σ D.foot (fun t y => ‖φ t y‖ ^ 2) ≤
            N₀ * ∫ z, ‖a z‖ ^ 2 := by
  obtain ⟨N₀, hN₀, hN⟩ := hP.exists_curveIntegral_value_le hD hu h hhol hξ
  refine ⟨N₀ * (4 * (2 * C) ^ 2), fun {t x₁ r m k E W₀ D} hE {π π' N N' Λ Λ'} hl {a φ} ha hφ hφa =>
    ?_⟩
  have hk := hl.mem_Icc
  have haE (ζ : ℂ) (hζ : (m + k * ζ : ℂ) ∈ tsupport a) : ζ ∈ E := hl.mem ζ (ha.tsupport_subset hζ)
  obtain ⟨X, h1, h2, h3, h4, h5, -⟩ := motion_of_function hG hk
    ((k * I : ℂ) • (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap)
    ha.contDiff.continuous ha.hasCompactSupport fun ζ hζ =>
      have h1 := hE.mem_strip hP.mem_Ioc ζ (haE ζ hζ)
      prod_mem_nhds (Icc_mem_nhds h1.1 h1.2) Filter.univ_mem
  have h6 := h5 (2 * C) fun q hq v => by
    refine ((G q).le_of_opNorm_le (hC q hq) _).trans ?_
    have h7 : ‖((k * I : ℂ) • (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g =>
        ℂ).toContinuousLinearMap) v‖ ≤ 2 * ‖v‖ := by
      rw [_root_.smul_apply, norm_smul, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith [hk.1])]
      exact mul_le_mul hk.2 ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i =>
        PiLp.norm_apply_le v i) (norm_nonneg _) zero_le_two
    exact (mul_le_mul_of_nonneg_left h7 ((norm_nonneg _).trans (hC q hq))).trans_eq (by ring)
  refine (hN hE hl.isMotionMap h1 h2 (fun ζ hζ => haE ζ (h4 ζ hζ)) hφ fun t y h0 => ?_).trans
    ((mul_le_mul_of_nonneg_left h6 hN₀).trans_eq (by ring))
  rw [hφa t y h0, h3]
  by_cases h7 : π' (t, y) ∈ W₀
  · obtain ⟨h8, h9⟩ := hl.motion_eq _ h7
    rw [(h9 _).2, hl.place_eq _ h8]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport fun h => h7 (ha.tsupport_subset h), map_zero]
    obtain ⟨h8, -⟩ | ⟨-, -, h8⟩ := hl.isMotionMap.exists_eq (t, y)
    · rw [hl.place_eq _ h8] at h7
      rw [image_eq_zero_of_notMem_tsupport fun h => h7 (ha.tsupport_subset h), map_zero, map_zero,
        map_zero]
    · rw [h8]
      rfl

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **The points over the pages** depend smoothly on the place in the strip. Values of functions are
determined by those of the right sides at these points. -/
theorem DiscSetting.IsPageLift.exists_points (hD : IsPlugDiagram a b c T)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r m k : ℝ} {E W₀ : Set ℂ} (hE : D.IsOverPages x₁ r E)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ∀ q ∈ strip, Function.Injective (G q))
    {π π' : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}
    {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    (hl : D.IsPageLift Φ ξ G m k E W₀ π π' N N' Λ Λ') {z₀ : ℂ} (hz₀ : z₀ ∈ W₀) :
    ∃ q : Fin g → ℂ → ℝ × M,
      (∀ᶠ z in 𝓝 z₀, (∀ j, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (q j) z ∧
        q j z ∈ D.domain ∧ D.σ (q j z).1 (q j z).2 = 0 ∧ π' (q j z) = z) ∧
        ∀ p, π' p = z → ∃ j, q j z = p) ∧ ∀ b, (∀ j, Λ' (q j z₀) b = 0) → b = 0 := by
  have hk : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [hl.mem_Icc.1])
  let ζ (z : ℂ) : ℂ := (z - m) / k
  have hζ' (z : ℂ) : (m + k * ζ z : ℂ) = z := by
    simp only [ζ]
    field_simp
    ring
  have hζE (z : ℂ) (hz : z ∈ W₀) : ζ z ∈ E := hl.mem _ ((hζ' z).symm ▸ hz)
  have hζ : ContDiff ℝ ∞ ζ := (contDiff_id.sub contDiff_const).div_const _
  have hπ (z : ℂ) (hz : z ∈ W₀) (p : ℝ × M) : π' p = z ↔ π p = ζ z := by
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have h2 := (hl.place_eq p (hl.motion_eq p (h1.symm ▸ hz)).1).symm.trans h1
      exact mul_left_cancel₀ hk (add_left_cancel (h2.trans (hζ' z).symm))
    · rw [hl.place_eq p (h1.symm ▸ hζE z hz), h1, hζ']
  obtain ⟨q, h1, h2⟩ := hP.exists_motion_points hD h hhol hξ hE hl.isMotionMap (hζE z₀ hz₀)
  refine ⟨fun j z => q j (ζ z), ?_, fun b hb => ?_⟩
  · filter_upwards [hζ.continuous.continuousAt.eventually h1, hl.isOpen.mem_nhds hz₀] with z hz hzW
    refine ⟨fun j => ?_, fun p hp => hz.2 p ((hπ z hzW p).1 hp)⟩
    obtain ⟨h3, h4, h5, h6⟩ := hz.1 j
    exact ⟨ContMDiffAt.comp z h3 hζ.contMDiff.contMDiffAt, interior_subset h4, h5,
      (hπ z hzW _).2 h6⟩
  · have h3 (j : Fin g) :
        N' (q j (ζ z₀)) (G ((ζ z₀).re, (ζ z₀).im) ((k * I : ℂ) • b.ofLp)) = 0 := by
      have h4 := (h1.self_of_nhds.1 j).2.2.2
      have h5 : Λ' (q j (ζ z₀)) b = 0 := hb j
      rwa [((hl.motion_eq _ (((hπ z₀ hz₀ _).2 h4).symm ▸ hz₀)).2 b).2, h4] at h5
    have h4 := hE.mem_strip hP.mem_Ioc _ (hζE z₀ hz₀)
    exact (WithLp.ofLp_eq_zero 2).1 ((smul_eq_zero.1 (hG _ ⟨⟨h4.1.le, h4.2.le⟩, mem_univ _⟩
      ((h2 _ h3).trans (map_zero _).symm))).resolve_left (mul_ne_zero hk I_ne_zero))

end SeibergWitten.HeegaardPlug
