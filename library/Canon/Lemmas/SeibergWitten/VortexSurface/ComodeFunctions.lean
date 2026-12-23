/-
Fields over a cylinder as functions on a strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FineModes
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Fields as functions on a strip

The products of a field with the variations of the second type of thin vortices define a function on
a strip. It is bounded by the field.

## Main results

* `SeibergWitten.VortexSurface.IsStripLift.exists_isComodeFunction`: **the function exists.**
* `SeibergWitten.VortexSurface.IsStripLift.exists_planeMean_le_of_isComodeFunction`: its norm.
-/

open FloerAnalysis Manifold MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface.IsStripLift

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {r κ K : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {f : ℂ → ℝ} {w : ℝ → Y → ℝ} {d : ℕ} {W : Fin d → Set ℂ} {π : ℝ × Y → ℂ}
  {L L' : ℝ × Y → EuclideanSpace ℂ (Fin d) →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  (h : IsStripLift he u v Ω σ P B r foot K W π L L' A A' C)
  (hS : IsCurveSetting he u v Ω σ P B r foot R)
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < r → ‖σ q.1 q.2‖ < r → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hσ : IsTransverseSection he u v σ) (hf : IsProfile κ f) (hκ : 0 < κ) (hw : HasBoundedDerivs e w)
  (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) (hW : ∀ i t y, σ t y = 0 → π (t, y) ∈ W i → 1 < w t y)

private theorem stripComode_add {ρ : ℝ} (a b : ℂ → EuclideanSpace ℂ (Fin d)) (t : ℝ) (y : Y) :
    stripComode he u κ f σ r foot π L ρ (a + b) t y =
      stripComode he u κ f σ r foot π L ρ a t y + stripComode he u κ f σ r foot π L ρ b t y := by
  simp only [stripComode, unitComode, comode, spread, Pi.add_apply, map_add, smul_add, mul_add,
    add_mul, Finset.sum_add_distrib, Quaternion.im_add, modeValue_add]

private theorem stripComode_smul {ρ : ℝ} (c : ℝ) (a : ℂ → EuclideanSpace ℂ (Fin d)) (t : ℝ)
    (y : Y) : stripComode he u κ f σ r foot π L ρ (c • a) t y =
      c • stripComode he u κ f σ r foot π L ρ a t y := by
  simp only [stripComode, unitComode, comode, spread, Pi.smul_apply, map_smul, smul_comm _ c,
    mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, Quaternion.im_smul, modeValue_smul]

private theorem exists_rangeSection {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (T : E →ₗ[ℝ] F) :
    ∃ g : LinearMap.range T →ₗ[ℝ] E, ∀ x : LinearMap.range T, T (g x) = (x : F) := by
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 T.surjective_rangeRestrict)
  exact ⟨g, fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)⟩

include h hS hΩ hσ hf hκ hw hwΩ hW

/-- **Fields as functions on the strip**: the products of a field with the variations of the second
type are products with a function. -/
theorem exists_isComodeFunction {ρ : ℝ} (hρ : 1 ≤ ρ) {V : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) : ∃ y, IsComodeFunction he u κ f σ r foot π L' W ρ V y := by
  obtain ⟨C₁, -, h1⟩ := h.exists_pathMean_le hS hΩ hσ hf hκ
  have h2 (b : componentTests W) := h1 ρ b.1 hρ b.2 _ (.inr rfl)
  have h3 (b : componentTests W) : |∫ p : ℝ × Y, ⟪V p.1 p.2,
      stripComode he u κ f σ r foot π L' ρ b.1 p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
        pathMean e V * C₁ * planeMean b.1 := by
    refine (hV.isCompactPath.abs_integral_inner_le he (h2 b).1.isCompactPath).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 b).2 (pathMean_nonneg V)
  let F : componentTests W →ₗ[ℝ] ℝ :=
    { toFun := fun b => ∫ p : ℝ × Y, ⟪V p.1 p.2,
        stripComode he u κ f σ r foot π L' ρ b.1 p.1 p.2⟫ ∂(volume.prod (frameVolume e))
      map_add' := fun a b => by
        rw [← integral_add (hV.isCompactPath.integrable_inner he (h2 a).1.isCompactPath)
          (hV.isCompactPath.integrable_inner he (h2 b).1.isCompactPath)]
        simp only [← inner_add_right, ← stripComode_add]
        rfl
      map_smul' := fun c b => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp only [← real_inner_smul_right, ← stripComode_smul]
        rfl }
  have hL (b : componentTests W) : MemLp b.1 2 := memLp_of_mem_componentTests b.2
  let T : componentTests W →ₗ[ℝ] Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure ℂ) :=
    { toFun := fun b => (hL b).toLp b.1
      map_add' := fun a b => MemLp.toLp_add (hL a) (hL b)
      map_smul' := fun c b => MemLp.toLp_const_smul c (hL b) }
  have hT (b : componentTests W) : planeMean b.1 = ‖T b‖ := by
    have h4 : ‖T b‖ ^ 2 = ∫ z, ‖b.1 z‖ ^ 2 := by
      refine (real_inner_self_eq_norm_sq (T b)).symm.trans
        ((L2.inner_def (𝕜 := ℝ) (T b) (T b)).trans (integral_congr_ae ?_))
      filter_upwards [(hL b).coeFn_toLp] with z hz
      exact (real_inner_self_eq_norm_sq _).trans
        (congrArg (fun x : EuclideanSpace ℂ (Fin d) => ‖x‖ ^ 2) hz)
    exact (congrArg Real.sqrt h4).symm.trans (Real.sqrt_sq (norm_nonneg _))
  have hF (b : componentTests W) : |F b| ≤ pathMean e V * C₁ * ‖T b‖ := by
    rw [← hT b]
    exact h3 b
  -- the functional factors through the classes of the tests, and is extended from there
  obtain ⟨g, hgT⟩ : ∃ g : LinearMap.range T →ₗ[ℝ] componentTests W,
      ∀ x : LinearMap.range T, T (g x) = x := exists_rangeSection T
  have hgn (x : LinearMap.range T) : ‖T (g x)‖ = ‖x‖ := congrArg norm (hgT x)
  have hFg (x : LinearMap.range T) : ‖(F ∘ₗ g) x‖ ≤ pathMean e V * C₁ * ‖x‖ := by
    rw [← hgn x]
    exact hF (g x)
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq (LinearMap.range T)
    ((F ∘ₗ g).mkContinuous (pathMean e V * C₁) hFg)
  have h5 (b : componentTests W) : F b = G (T b) := by
    have h6 : T (b - g (T.rangeRestrict b)) = 0 := by
      rw [map_sub, hgT]
      exact sub_self (T b)
    have h7 := hF (b - g (T.rangeRestrict b))
    rw [h6, norm_zero, mul_zero, abs_nonpos_iff, map_sub, sub_eq_zero] at h7
    exact h7.trans (hG (T.rangeRestrict b)).symm
  let y := (InnerProductSpace.toDual ℝ
    (Lp (EuclideanSpace ℂ (Fin d)) 2 (volume : Measure ℂ))).symm G
  refine ⟨y, Lp.memLp y, fun b hb => (h5 ⟨b, hb⟩).trans
    (InnerProductSpace.toDual_symm_apply.symm.trans
      ((L2.inner_def (𝕜 := ℝ) y (T ⟨b, hb⟩)).trans (integral_congr_ae ?_)))⟩
  filter_upwards [(hL ⟨b, hb⟩).coeFn_toLp] with z hz
  exact congrArg (inner ℝ (y z)) hz

/-- **The function of a field is bounded by the field**, where it is multiplied by functions `k`. -/
theorem exists_planeMean_le_of_isComodeFunction {N : ℝ}
    (hN : ∀ (η : ℝ → Y → ℍ[ℝ]) (b : ℂ → EuclideanSpace ℂ (Fin d)), IsTestField univ η →
      (∀ i, IsPlaneTest (W i) fun z => b z i) →
      (∀ t y, σ t y = 0 → η t y = L' (t, y) (b (π (t, y)))) →
        curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ N ^ 2 * ∫ z, ‖b z‖ ^ 2) :
    ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {V : ℝ → Y → SpinorPair} {y : ℂ → EuclideanSpace ℂ (Fin d)}
      {k : Fin d → ℂ → ℝ} {c : ℝ}, ρ₀ ≤ ρ → IsTestField univ V →
      IsComodeFunction he u κ f σ r foot π L' W ρ V y → (∀ i, ContDiff ℝ ∞ (k i)) → 0 ≤ c →
      (∀ i z, |k i z| ≤ c) → (∀ i, tsupport (k i) ⊆ W i) →
        planeMean (cutComponents k y) ≤ 2 * |N| * c * pathMean e V := by
  obtain ⟨C₁, hC₁, h1⟩ := h.exists_pathMean_le hS hΩ hσ hf hκ
  first
    | obtain ⟨ρ₀, h2⟩ := h.exists_pathMean_stripComode_le hS hΩ hf hκ hwΩ hW hN
    | obtain ⟨ρ₀, h2⟩ := h.exists_pathMean_stripComode_le hS hΩ hf hκ hN
  refine ⟨max 1 ρ₀, fun {ρ V y k c} hρ hV hy hk hc hkc hkW => ?_⟩
  obtain ⟨hρ1, hρ₀⟩ := max_le_iff.1 hρ
  have h3 : MemLp (cutComponents k y) 2 :=
    memLp_cutComponents (fun i => (hk i).continuous.measurable) hc hkc hy.memLp
  have hV0 := pathMean_nonneg (e := e) V
  have h4 : cutComponents (fun _ => (univ : Set ℂ).indicator 1) (cutComponents k y) =
      cutComponents k y := by
    funext z
    ext i
    simp [cutComponents]
  rw [← h4]
  refine planeMean_indicator_le (fun _ => isOpen_univ) h3 (by positivity) fun b hb => ?_
  have h5 : cutComponents k b ∈ componentTests W := fun i => by
    have h6 := (hb i).smul (hk i)
    exact ⟨h6.1, h6.2, (tsupport_smul_subset_left (k i) fun z => b z i).trans (hkW i)⟩
  have h6 : planeMean (cutComponents k b) ≤ c * planeMean b := by
    rw [← abs_of_nonneg hc, ← planeMean_smul]
    refine planeMean_mono ((memLp_of_mem_componentTests hb).const_smul _) fun z => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact norm_cutComponents_le hc fun i => hkc i z
  simp only [inner_cutComponents]
  rw [← hy.integral_eq _ h5]
  refine (le_abs_self _).trans ((hV.isCompactPath.abs_integral_inner_le he
    (h1 ρ _ hρ1 h5 _ (.inr rfl)).1.isCompactPath).trans ?_)
  have h7 := (h2 ρ _ hρ₀ h5).trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  exact (mul_le_mul_of_nonneg_left h7 hV0).trans_eq (by ring)

end SeibergWitten.VortexSurface.IsStripLift
