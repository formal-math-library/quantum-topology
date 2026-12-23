import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Displacements inside a band

A displacement of the strip that has the period of a band, vanishes outside a thin strip and ends
an isotopy of the plane gives an isotopy of the manifold inside the image of the thin strip. A
periodic displacement which vanishes with its derivative on the axis can be cut down to one of
derivative at most one half in a strip as thin as wanted.

## Main results

* `IsAnnularBand.exists_isIsotopicToIdIn_apply_eq_add`: the isotopy of a displacement;
* `exists_cutoff_of_flat`: cutting down a displacement flat on the axis.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A map commuting with the translation by one commutes with all integer translations. -/
theorem apply_add_int_prod {φ : ℝ × ℝ → ℝ × ℝ} (h : ∀ q, φ (q + (1, 0)) = φ q + (1, 0)) (m : ℤ)
    (q : ℝ × ℝ) : φ (q + ((m : ℝ), 0)) = φ q + ((m : ℝ), 0) := by
  induction m generalizing q with
  | zero =>
    rw [Int.cast_zero, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero, add_zero]
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one,
      show ((k : ℤ) : ℝ) + 1 = 1 + ((k : ℤ) : ℝ) from add_comm _ _,
      show ((1 + ((k : ℤ) : ℝ), 0) : ℝ × ℝ) = (1, 0) + (((k : ℤ) : ℝ), 0) by simp, ← add_assoc, ih,
      h, add_assoc]
  | pred k ih =>
    have h' := ih (q + (-1, 0))
    have h1 := h (q + (-1, 0))
    rw [add_assoc, show ((-1, 0) : ℝ × ℝ) + (1, 0) = 0 by simp, add_zero] at h1
    rw [Int.cast_sub, Int.cast_one,
      show (((-(k : ℤ) : ℤ) : ℝ) - 1, (0 : ℝ)) = ((-1, 0) : ℝ × ℝ) + (((-(k : ℤ) : ℤ) : ℝ), 0) by
        ext <;> simp [sub_eq_neg_add],
      ← add_assoc, h', h1, add_assoc]
    congr 1
    ext <;> simp

/-- A continuous function of one variable with period one is bounded. -/
theorem exists_forall_norm_le_of_periodic {G : Type*} [NormedAddCommGroup G] {g : ℝ → G}
    (hg : Continuous g) (hp : Periodic g 1) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 1))
  refine ⟨C, fun x => ?_⟩
  obtain ⟨y, hy, h⟩ := hp.exists_mem_Ico₀ one_pos x
  exact h ▸ hC y (Ico_subset_Icc_self hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- An isotopy of the plane that adds multiples of a periodic displacement supported in a strip
gives an isotopy of the manifold inside any set containing the image of the strip. -/
theorem IsAnnularBand.exists_isIsotopicToIdIn_apply_eq_add (he : IsAnnularBand I e)
    {X : ℝ × ℝ → ℝ × ℝ}
    (hX : ∀ q, X (q + (1, 0)) = X q) {r : ℝ} (hr : ∀ q : ℝ × ℝ, r ≤ |q.2| → X q = 0)
    (hT : ∃ T U : ℝ → ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ (uncurry T) ∧ ContDiff ℝ ∞ (uncurry U) ∧
      (∀ τ q, U τ (T τ q) = q) ∧ (∀ τ q, T τ (U τ q) = q) ∧ (∀ q, T 0 q = q) ∧
      (∀ q, T 1 q = q + X q) ∧ ∀ τ, ∃ c : ℝ, ∀ q, T τ q = q + c • X q)
    {V : Set M} (hV : ∀ x s, |s| ≤ r → e (x, s) ∈ V) :
    ∃ g, IsIsotopicToIdIn I V g ∧ ∀ q, g (e q) = e (q + X q) := by
  obtain ⟨T, U, hTs, hUs, hUT, hTU, h0, h1, hc⟩ := hT
  have hTp : ∀ τ q, T τ (q + (1, 0)) = T τ q + (1, 0) := fun τ q => by
    obtain ⟨c, hc⟩ := hc τ
    rw [hc, hc, hX]
    abel
  have hUp : ∀ τ q, U τ (q + (1, 0)) = U τ q + (1, 0) := fun τ q => by
    conv_lhs => rw [← hTU τ q, ← hTp]
    rw [hUT]
  have hcompat : ∀ φ : ℝ × ℝ → ℝ × ℝ, (∀ q, φ (q + (1, 0)) = φ q + (1, 0)) →
      ∀ a b, e a = e b → e (φ a) = e (φ b) := fun φ hφ a b h => by
    obtain ⟨h₂, m, h₁⟩ := he.injective_mod a b h
    rw [show b = a + ((m : ℝ), 0) from Prod.ext h₁ (by simp [h₂]), apply_add_int_prod hφ,
      show φ a + ((m : ℝ), 0) = ((φ a).1 + m, (φ a).2) by ext <;> simp, he.apply_add_int]
  set C : Set (ℝ × ℝ) := {q | |q.2| ≤ r}
  have hC : e '' C = e '' (Icc 0 1 ×ˢ Icc (-r) r) := by
    refine Subset.antisymm ?_ (image_mono fun q hq => abs_le.2 hq.2)
    rintro - ⟨⟨x, s⟩, hs, rfl⟩
    exact ⟨(Int.fract x, s), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, abs_le.1 hs⟩,
      he.apply_fract x s⟩
  refine ⟨extendById e (T 1), isIsotopicToIdIn_extendById he.isLocalDiffeomorph
    (C := C) ?_ hTs hUs hUT hTU h0 (fun τ => hcompat _ (hTp τ)) (fun τ => hcompat _ (hUp τ))
    (fun τ q hq => ?_) ?_, fun q => ?_⟩
  · rw [hC]
    exact (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous
  · obtain ⟨c, hc⟩ := hc τ
    rw [hc, hr q (le_of_lt (not_le.1 hq)), smul_zero, add_zero]
  · rintro - ⟨⟨x, s⟩, hs, rfl⟩
    exact hV x s hs
  · rw [extendById_apply_of_compatible (fun τ => hcompat _ (hTp τ)), h1]

/-- A periodic displacement defined on a strip which vanishes with its derivative on the axis
agrees near it with one supported in a given strip with derivative at most one half. -/
theorem exists_cutoff_of_flat {X : ℝ × ℝ → ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hX : ContDiffOn ℝ ∞ X {q | |q.2| < δ}) (hper : ∀ q, X (q + (1, 0)) = X q)
    (h0 : ∀ x, X (x, 0) = 0) (hd : ∀ x, fderiv ℝ X (x, 0) = 0) {r : ℝ} (hr : 0 < r) :
    ∃ Y : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ Y ∧ (∀ q, Y (q + (1, 0)) = Y q) ∧
      (∀ q : ℝ × ℝ, r ≤ |q.2| → Y q = 0) ∧ (∀ q, ‖fderiv ℝ Y q‖₊ ≤ 1 / 2) ∧
      (∀ q, X q = 0 → Y q = 0) ∧ ∃ ε > 0, ∀ q : ℝ × ℝ, |q.2| < ε → Y q = X q := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set η := 1 / (2 * (1 + 2 * C)) with hη
  have hη0 : 0 < η := by positivity
  have hop : IsOpen {q : ℝ × ℝ | |q.2| < δ} := isOpen_lt continuous_snd.abs continuous_const
  have hperm : ∀ (m : ℤ) q, X (q + ((m : ℝ), 0)) = X q := fun m q => by
    have h := (show Periodic X ((1 : ℝ), (0 : ℝ)) from hper).zsmul m q
    simpa using h
  obtain ⟨ρ₁, hρ₁, hW⟩ : ∃ ρ₁ > 0, ∀ x s, |s| ≤ ρ₁ →
      ((x, s) : ℝ × ℝ) ∈ {q : ℝ × ℝ | |q.2| < δ} ∩ {q | ‖fderiv ℝ X q‖ < η} := by
    refine exists_pos_forall_mem_strip ((hX.continuousOn_fderiv_of_isOpen hop
      (by simp)).norm.isOpen_inter_preimage hop isOpen_Iio) (fun x s h => ?_) fun x => ?_
    · have hf : fderiv ℝ X (x, s) = fderiv ℝ X (Int.fract x, s) := by
        conv_rhs => rw [← (funext (hperm ⌊x⌋) : (fun q => X (q + ((⌊x⌋ : ℝ), 0))) = X),
          fderiv_comp_add_right, Prod.mk_add_mk, Int.fract_add_floor, add_zero]
      exact ⟨h.1, show ‖fderiv ℝ X (x, s)‖ < η from hf ▸ h.2⟩
    · exact ⟨by simp [hδ], show ‖fderiv ℝ X (x, 0)‖ < η by simp [hd, hη0]⟩
  set ρ := min ρ₁ r / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (lt_min hρ₁ hr)
  have h2ρ : 2 * ρ ≤ ρ₁ ∧ 2 * ρ ≤ r := by
    rw [hρ]
    constructor <;> linarith [min_le_left ρ₁ r, min_le_right ρ₁ r]
  set ψ : ℝ × ℝ → ℝ := fun q => χ (q.2 / ρ) with hψ
  have hψs : ContDiff ℝ ∞ ψ := χ.contDiff.comp (contDiff_snd.div_const ρ)
  have hψ0 : ∀ q : ℝ × ℝ, 2 * ρ ≤ |q.2| → ψ q = 0 := fun q hq => χ.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hρ0, le_div_iff₀ hρ0]
    exact hq)
  set Y : ℝ × ℝ → ℝ × ℝ := fun q => ψ q • X q with hY
  have hYs : ContDiff ℝ ∞ Y := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : |q.2| < δ
    · exact hψs.contDiffAt.smul (hX.contDiffAt (hop.mem_nhds hq))
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      have hlt : 2 * ρ < |q.2| := by
        by_contra hle
        exact hq (hW q.1 q.2 ((not_lt.1 hle).trans h2ρ.1)).1
      filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds hlt] with p hp
      simp [hY, hψ0 p (le_of_lt hp)]
  refine ⟨Y, hYs, fun q => ?_, fun q hq => ?_, fun q => ?_, fun q hq => by simp [hY, hq], ρ, hρ0,
    fun q hq => ?_⟩
  · simp only [hY, hψ, hper, Prod.snd_add, add_zero]
  · simp [hY, hψ0 q (h2ρ.2.trans hq)]
  · rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    rcases lt_or_ge (2 * ρ) |q.2| with hlt | hle
    · have h : Y =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds hlt] with p hp
        simp [hY, hψ0 p (le_of_lt hp)]
      rw [h.fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
    · have hmem := hW q.1 q.2 (hle.trans h2ρ.1)
      have hdX := (hX.contDiffAt (hop.mem_nhds hmem.1)).differentiableAt (by simp)
      rw [hY, fderiv_fun_smul (hψs.differentiable (by simp) q) hdX]
      have hXb : ‖X q‖ ≤ η * (2 * ρ) := by
        have hconv : Convex ℝ (univ ×ˢ Icc (-ρ₁) ρ₁ : Set (ℝ × ℝ)) :=
          convex_univ.prod (convex_Icc _ _)
        have hseg := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := X)
          (fun p hp => (hX.contDiffAt
            (hop.mem_nhds (hW p.1 p.2 (abs_le.2 hp.2)).1)).differentiableAt (by simp))
          (C := η) (fun p hp => (hW p.1 p.2 (abs_le.2 hp.2)).2.le)
          (x := (q.1, 0)) ⟨trivial, by constructor <;> linarith⟩
          (y := q) ⟨trivial, abs_le.1 (hle.trans h2ρ.1)⟩
        rw [h0, sub_zero] at hseg
        refine hseg.trans (mul_le_mul_of_nonneg_left ?_ hη0.le)
        simpa [Prod.norm_def] using hle
      have hψd : ‖fderiv ℝ ψ q‖ ≤ C / ρ := by
        have h1 : HasFDerivAt ψ (ρ⁻¹ • ((fderiv ℝ χ (q.2 / ρ)).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
          have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2 / ρ)
              (ρ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
            simp_rw [div_eq_inv_mul]
            exact hasFDerivAt_snd.const_mul ρ⁻¹
          have h3 := ((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp q h2
          rwa [ContinuousLinearMap.comp_smul] at h3
        rw [h1.fderiv, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hρ0.le
        refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hC _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _) hC0)).trans ?_
        rw [mul_one]
      calc ‖ψ q • fderiv ℝ X q + (fderiv ℝ ψ q).smulRight (X q)‖
          ≤ ‖ψ q • fderiv ℝ X q‖ + ‖(fderiv ℝ ψ q).smulRight (X q)‖ := norm_add_le _ _
        _ ≤ 1 * η + C / ρ * (η * (2 * ρ)) := by
            rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
            refine add_le_add (mul_le_mul ?_ hmem.2.le (norm_nonneg _) zero_le_one)
              (mul_le_mul hψd hXb (norm_nonneg _) (by positivity))
            rw [Real.norm_of_nonneg χ.nonneg]
            exact χ.le_one
        _ = 1 / 2 := by
            rw [hη]
            field_simp
  · change ψ q • X q = X q
    rw [hψ]
    simp only
    rw [χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hρ0,
        div_le_one hρ0]
      exact hq.le), one_smul]

end Canon
