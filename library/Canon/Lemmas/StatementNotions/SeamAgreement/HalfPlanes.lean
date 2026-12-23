/-
Gauge fixings of glued surfaces that agree at a seam are those of half-planes.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting
import Canon.Lemmas.StatementNotions.SeamAgreement.PlaneCoordinate
import Canon.StatementNotions.SeamAgreement

/-!
# Half-planes at a seam

The propagators of glued surfaces that agree at the seam are to leading order those of the lower and
the upper half-plane.

## Main results

* `StatementNotions.AgreeAtSeam.exists_coordinate`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology ComplexConjugate
open BVBFV QuantisationTheory.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

/-- A point of a closed half-plane is the conjugate of one only on the boundary. -/
theorem eq_of_eq_conj {Z : EuclideanSpace ℝ (Fin 2) → ℂ} (hZ : Injective Z) {k : ℝ} (hk : k ≠ 0)
    (h : ∀ v, (Z v).im = k * v 0) {x y : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0)
    (hxy : Z x = conj (Z y)) : x = y := by
  have h1 := congrArg Complex.im hxy
  rw [Complex.conj_im, h, h, ← mul_neg] at h1
  have h2 : y 0 = 0 := by linarith [mul_left_cancel₀ hk h1]
  exact hZ (hxy.trans (Complex.conj_eq_iff_im.2 (by rw [h, h2, mul_zero])))

variable {P₁ P₂ P : PolarisedManifold 1} {G : BoundaryGluing P₁ P₂ P} {g₁ : GaugeFixing P₁}
  {g₂ : GaugeFixing P₂}

/-- **Half-planes at a seam.** -/
theorem AgreeAtSeam.exists_coordinate (h : AgreeAtSeam G g₁ g₂) (s : G.S) :
    ∃ T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ,
      let T₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x => T (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (G.fold ∘ Sum.inl) (P₁.incl (G.seam₁ s)) x)
      let T₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x => T (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (G.fold ∘ Sum.inr) (P₂.incl (G.seam₂ s)) x)
      let φ₁ := extChartAt (𝓡∂ 2) (P₁.incl (G.seam₁ s)) (P₁.incl (G.seam₁ s))
      let φ₂ := extChartAt (𝓡∂ 2) (P₂.incl (G.seam₂ s)) (P₂.incl (G.seam₂ s))
      ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → (T₁ x).im ≤ 0 ∧ 0 ≤ (T₂ x).im ∧
        ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ y 0 → x ≠ y → ∀ v w,
          Tendsto (fun ρ : ℝ => ρ * Manifold.formInChartB ((𝓡∂ 2).prod (𝓡∂ 2))
              (P₁.incl (G.seam₁ s), P₁.incl (G.seam₁ s)) g₁.propagator (φ₁ + ρ • x, φ₁ + ρ • y)
                fun _ => (v, w)) (𝓝[>] 0)
            (𝓝 ((2 * Real.pi)⁻¹ * ((T₁ v - T₁ w) / (T₁ x - T₁ y) -
              (T₁ v - conj (T₁ w)) / (T₁ x - conj (T₁ y))).im)) ∧
          Tendsto (fun ρ : ℝ => ρ * Manifold.formInChartB ((𝓡∂ 2).prod (𝓡∂ 2))
              (P₂.incl (G.seam₂ s), P₂.incl (G.seam₂ s)) g₂.propagator (φ₂ + ρ • x, φ₂ + ρ • y)
                fun _ => (v, w)) (𝓝[>] 0)
            (𝓝 ((2 * Real.pi)⁻¹ * ((T₂ v - T₂ w) / (T₂ x - T₂ y) -
              (conj (T₂ v) - T₂ w) / (conj (T₂ x) - T₂ y)).im)) := by
  obtain ⟨N, e, r, ⟨he, hinj, hde, ν, hν, hν0, hnear, hside⟩, hW⟩ := h
  obtain ⟨T, hT⟩ := exists_isPlaneCoordinate he hinj hde hν hν0 (hnear.mono fun x hx => hx.1)
    hside s
  obtain ⟨k₁, hk₁, h₁⟩ := hT.im_fst
  obtain ⟨k₂, hk₂, h₂⟩ := hT.im_snd
  obtain ⟨-, -, -, -, -, ⟨hfold, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  have hr : ∀ᶠ x in 𝓝 (G.seam s), e (r x) = e x - (2 * inner ℝ ν (e x)) • ν :=
    (hnear.filter_mono (nhds_le_nhdsSet (mem_range_self s))).mono fun x hx => hx.2
  have hconj : ∀ z : ℂ, (⟨z.re, (1 - 2) * z.im⟩ : ℂ) = conj z := fun z =>
    Complex.ext rfl (by simp; ring)
  have hT₁ := T.injective.comp (bijective_foldTangentFst G (P₁.incl (G.seam₁ s))).1
  have hT₂ := T.injective.comp (bijective_foldTangentSnd G (P₂.incl (G.seam₂ s))).1
  refine ⟨T, fun x hx => ⟨?_, ?_, fun y hy hxy v w => ⟨?_, ?_⟩⟩⟩
  · exact (h₁ x).trans_le (neg_nonpos.2 (mul_nonneg hk₁.le hx))
  · exact (mul_nonneg hk₂.le hx).trans_eq (h₂ x).symm
  · obtain ⟨γ, hγ, hη⟩ := (hW s).1
    have h3 := hT.tendsto_image_snd he hinj hde hν0 hr (b := P₁.incl (G.seam₁ s))
      (hfold.comp ContMDiff.inl) (congrFun hjp s) rfl hγ (κ := -1)
      (by simpa only [neg_one_smul, ← sub_eq_add_neg] using hη) hx hy
      ((bijective_foldTangentFst G _).1.ne hxy) (fun h0 => hxy (eq_of_eq_conj hT₁
        (neg_ne_zero.2 hk₁.ne') (fun v => (h₁ v).trans (neg_mul _ _).symm) hx hy
          (h0.trans (hconj _)))) v w
    simp only [hconj] at h3
    refine h3.trans_eq (congrArg 𝓝 (congrArg _ ?_))
    rw [neg_one_mul, ← sub_eq_add_neg, ← Complex.sub_im]
    rfl
  · obtain ⟨γ, hγ, hη⟩ := (hW s).2
    have h3 := hT.tendsto_image_fst he hinj hde hν0 hr (b := P₂.incl (G.seam₂ s))
      (hfold.comp ContMDiff.inr) (congrFun hjm s) rfl hγ (κ := -1)
      (by simpa only [neg_one_smul, ← sub_eq_add_neg] using hη) hx hy
      ((bijective_foldTangentSnd G _).1.ne hxy) (fun h0 => hxy (eq_of_eq_conj hT₂ hk₂.ne' h₂ hy hx
        (h0.symm.trans (hconj _))).symm) v w
    simp only [hconj] at h3
    refine h3.trans_eq (congrArg 𝓝 (congrArg _ ?_))
    rw [neg_one_mul, ← sub_eq_add_neg, ← Complex.sub_im]
    rfl

end StatementNotions
