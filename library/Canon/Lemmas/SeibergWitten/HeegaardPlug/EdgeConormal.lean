/-
Conormal spinors of the surface of a holomorphic disc near the edges of the page.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.EdgeAdjoint
import Canon.Lemmas.SeibergWitten.DiscSurface.PlaneEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.ConformalChart

/-!
# Conormal spinors at the edges

A linear form on the motions of the points of a holomorphic disc gives a conormal spinor along the
surface of the disc. If the form is zero on the motions along the edge, the spinor goes on behind
the edge, with a small value of the adjoint of the linearised equation, and ends at the barrier.

## Main result

* `SeibergWitten.HeegaardPlug.exists_edgeConormal`
-/

open Complex MeasureTheory Metric Set SymmetricProductSpace
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The number that gives the products of `-I * m` with the vectors of the frame `1`, `ν`, up to the
sign `s`. -/
private def conormalCoordinate (s : ℝ) (ν m : ℂ) : ℂ :=
  (s / √ν.im * (m.im * ν.re - m.re * ν.im) : ℝ) + (-(s / √ν.im) * m.im : ℝ) * I

private theorem inner_conormalCoordinate {s : ℝ} (hs : s * s = 1) {ν : ℂ} (m y : ℂ) :
    -s * ⟪conormalCoordinate s ν (I * m), I * y⟫ =
      ⟪m, ((√ν.im)⁻¹ • (y.re + y.im * ν) : ℂ)⟫ := by
  simp only [conormalCoordinate, Complex.inner]
  simp
  linear_combination (√ν.im)⁻¹ * (y.im * (m.re * ν.re + m.im * ν.im) + y.re * m.re) * hs

private theorem contDiffOn_conormalCoordinate (s : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => conormalCoordinate s p.1 p.2) {p | 0 < p.1.im} := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := imCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := reCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have h5 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => s / √p.1.im) {p | 0 < p.1.im} :=
    contDiffOn_const.div (h1.contDiffOn.sqrt fun p hp => hp.ne')
      fun p hp => (Real.sqrt_pos.2 hp).ne'
  exact (ofRealCLM.contDiff.comp_contDiffOn (h5.mul ((h3.mul h2).sub (h4.mul h1)).contDiffOn)).add
    ((ofRealCLM.contDiff.comp_contDiffOn (h5.neg.mul h3.contDiffOn)).mul contDiffOn_const)

section Charts

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- The conormal spinor of a function in a chart of a part of the zeros of a section, and the value
of the adjoint equation. -/
private theorem exists_isDualValue_of_setting (h : IsSurfaceChart he v K U F E A A' C)
    {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hK : 1 ≤ K)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) (hA : ContDiffOn ℝ ∞ A U)
    (hA' : ContDiffOn ℝ ∞ A' U) (hC : ContDiffOn ℝ ∞ C U) {g : ℂ → ℂ} (hg : IsPlaneTest U g) :
    ∃ w s : ℝ → Y → ℍ[ℝ], (IsTestField univ w ∧ IsConormal he u v σ w ∧ IsTestField univ s ∧
      (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) ∧
      (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport g → w t y = 0 ∧ s t y = 0) ∧
      (∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ F '' tsupport g → p ∈ Ω') →
        IsTestField Ω' (spread σ d foot w)) ∧
      curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ K ^ 6 * ∫ z, ‖g z‖ ^ 2 ∧
      ∀ Z : Set (ℝ × Y), IsClosed Z → Z ⊆ Ω →
        IsDualValue he u v σ P B d foot (curveRegion σ d foot Z) w s 0) ∧ ∀ z ∈ U,
      ‖s (F z).1 (F z).2‖ ^ 2 ≤ K ^ 6 * ‖planeAdjoint A A' C g z‖ ^ 2 ∧
      ((∀ b, A z b = I * b) → ∀ τ : ℝ, |τ| = 1 → (∀ b, A' z b = τ * b) → ∀ (h : ℍ[ℝ]) (b : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
          ⟪h * w (F z).1 (F z).2, derivMap e σ (F z) (E z b)⟫ = ⟪g z, I * b⟫) := by
  obtain ⟨k', hk', hkn⟩ := h.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK h0
  obtain ⟨a, ha⟩ := h.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK h0 hkn
  obtain ⟨w, s, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    ha.exists_isDualValue hk' hS.isRetraction hA hA' hC hg
  refine ⟨w, s, ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩, fun z hz => ⟨?_, fun hAz τ hτ hAz' h' b hh => ?_⟩⟩
  · have hp := h.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
      hS.isNormalSection h0 hz
    obtain ⟨b, -, hb⟩ := hp.exists_chartNormal_eq (h4 (F z).1 (F z).2)
    have h10 : (derivMap e σ (F z)).comp (E z) b.2 = s (F z).1 (F z).2 := by
      rw [← hb, chartNormal, surfaceMap, ContinuousLinearMap.coprod_comp_inr]
    have h11 := (h6 z hz b.2).2
    rw [h10, real_inner_self_eq_norm_sq] at h11
    have h12 := (hp.norm_chartNormal b.2).1
    rw [hb] at h12
    have h13 := hp.sqrt_bounds.1
    rw [← ha.density_eq z hz _ _ (h.mfderiv_eq hz 1) (h.mfderiv_eq hz I)] at h13
    have h14 : ‖s (F z).1 (F z).2‖ ^ 2 * a z ≤
        ‖planeAdjoint A A' C g z‖ * (K * ‖s (F z).1 (F z).2‖) :=
      h11.trans_le ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h12 (norm_nonneg _)))
    generalize ‖s (F z).1 (F z).2‖ = x at *
    generalize ‖planeAdjoint A A' C g z‖ = y at *
    have h15 : x ^ 2 ≤ K ^ 3 * y * x := by
      calc x ^ 2 ≤ x ^ 2 * (K ^ 2 * a z) := le_mul_of_one_le_right (sq_nonneg x) h13
        _ = K ^ 2 * (x ^ 2 * a z) := by ring
        _ ≤ K ^ 2 * (y * (K * x)) := mul_le_mul_of_nonneg_left h14 (sq_nonneg K)
        _ = _ := by ring
    nlinarith [sq_nonneg (x - K ^ 3 * y)]
  · exact h.inner_mul_eq hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
      hS.isNormalSection h0 hz hAz hτ hAz' hh (h.mfderiv_eq hz I) (fun b => hkn z hz b _ hh)
      (fun b => by
        rw [← ha.density_eq z hz _ _ hh (h.mfderiv_eq hz I)]
        exact (h6 z hz b).1) b

end Charts

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- **Conormal spinors at the edges**: a form on the motions of the points along the edge of a disc
goes on behind the edge, with a small value of the adjoint of the linearised equation. -/
theorem exists_edgeConormal {w d K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K)
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d)
    (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁) (hb₁ : b₁ + 1 ≤ H.tubeLength)
    (hH : ∀ t ≥ a₀, H.speed t = 1) (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1)
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {j : Fin g ⊕ Fin g}
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) (hν : IsSqueeze w δ (P j) (ν j))
    {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
    (hX : ContDiffOn ℝ ∞ (X j) {z | z.re ∈ Ioo 0 ℓ})
    (hXK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(X j z).im| ≤ δ / 2 ∧ ‖fderiv ℝ (X j) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hXq : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (X j z) ∈ points (q ⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩))
    {m : ℂ → ℂ} {K₁ : ℝ} {T' : Set ℝ} (hT : IsCompact T')
    (hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ioo 0 ℓ}) (hmK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      ‖m z‖ ≤ K₁ ∧ ‖fderiv ℝ m z‖ ≤ K₁ ∧ |(m z).re| ≤ K₁ * z.re ∧
        (m z ≠ 0 → z.re ≤ ℓ / 4 ∧ z.im ∈ T')) :
    ∃ C α₀ : ℝ, ∃ μ₀ > 0, ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
      {H' : Handle w d} {ε μ B η : ℝ} {N : AlignedField F A H' P ν ε δ μ B} {G : ℝ → ExactField o}
      {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
      {v : ℝ → M → Fin 3 → ℝ} {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)}
      {σ P₁ B₁ : ℝ → M → ℍ[ℝ]} {d₁ : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      0 < μ → μ ≤ μ₀ → μ ≤ ε → ε ≤ 1 / 4 → 0 < η → H.IsRaised H' a₁ b₁ →
      α₀ ≤ ∫ t in a₁..b₁, H'.rate t → H.radius (d + 1) + 1 ≤ B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
        F.page x ∉ A ∧ F.toExactField.IsProductAt F.height F.page x) →
      N.IsDiscSection K κ ℓ η a₀ q X G ξ V τ v Ω σ P₁ B₁ d₁ foot R →
      (∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) → 1 ≤ ‖F.winding p.2‖ →
        p ∈ interior Ω) →
      ∃ (y₀ : ℝ) (F₁ : ℂ → ℝ × M) (W' s : ℝ → M → ℍ[ℝ]) (Q : Set ℂ),
        let U := {z : ℂ | z.re ∈ Ioo y₀ (ℓ / 2)}
        y₀ < 0 ∧ InjOn F₁ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F₁ U ∧
        IsCompact Q ∧ Q ⊆ {z ∈ U | z.im ∈ T'} ∧
        (∀ z ∈ Q, √(2 * μ) < z.re → (z + μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ) ∈ tsupport m) ∧
        IsTestField univ W' ∧ IsConormal N.isFrame τ v σ W' ∧ IsTestField univ s ∧
        (∀ t y, imQ (v t y) * s t y = s t y * imQ (direction N.isFrame τ y)) ∧
        (∀ t y, σ t y = 0 → (t, y) ∉ F₁ '' Q → W' t y = 0 ∧ s t y = 0) ∧
        (∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖σ p.1 p.2‖ < d₁ → foot p ∈ F₁ '' Q → p ∈ Ω') →
          IsTestField Ω' (spread σ d₁ foot W')) ∧
        curveIntegral N.frame σ foot (fun t y => ‖W' t y‖ ^ 2) ≤ C ∧
        (∀ Z : Set (ℝ × M), IsClosed Z → Z ⊆ Ω →
          IsDualValue N.isFrame τ v σ P₁ B₁ d₁ foot (curveRegion σ d₁ foot Z) W' s 0) ∧
        ∫ z in {z ∈ U | z.re < √(2 * μ)}, ‖s (F₁ z).1 (F₁ z).2‖ ^ 2 ≤ C * √μ ∧
        ∀ z ∈ U, F₁ z ∈ N.surface q ξ ∧ (∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀) ∧
          ‖F.winding (F₁ z).2‖ = 1 ∧
          (∃ h h' : ℍ[ℝ], ‖h‖ ≤ C ∧ ‖h'‖ ≤ C ∧ LinearIndependent ℝ ![h, h'] ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector N.frame (F₁ z) h ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z I = tangentVector N.frame (F₁ z) h') ∧
          -- behind the page, and in the page
          (z.re ≤ 0 → (F₁ z).2 ∈ (N.handle j).target ∪
            N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2}) ∧
          (0 < z.re → let z' : ℂ := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
            let G₁ (y : ℂ) : ℝ × M := F.pageMap
              (narrowPoint ε μ (⟨1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im⟩, P j y))
            F₁ z = G₁ (X j z') ∧ (√(2 * μ) ≤ z.re → ∀ (b : ℂ) (h w : ℍ[ℝ]),
              mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector N.frame (F₁ z) h →
              mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (X j z') b = tangentVector N.frame (F₁ z) w →
                -zeroSign j * ⟪h * W' (F₁ z).1 (F₁ z).2, derivMap N.frame σ (F₁ z) w⟫ =
                  ⟪m z', b⟫)) := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hXK' (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) :
      |(X j z).im| ≤ δ / 2 ∧ ‖fderiv ℝ (X j) z‖ ≤ max K K₁ :=
    ⟨(hXK z hz).1, ((hXK z hz).2.trans (mul_le_of_le_one_right (by linarith)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le)
        (abs_nonneg _))))).trans (le_max_left _ _)⟩
  -- the form in the frame of the charts
  have hν₁ : ContDiffOn ℝ ∞ (fun x : ℂ => ν j (x, 0)) {x | |x.im| < δ} := hν.contDiffOn.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => ⟨hx, mem_univ _⟩
  have hm' (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : ‖fderiv ℝ (fun z => I * m z) z‖ = ‖fderiv ℝ m z‖ := by
    rw [fderiv_const_mul ((hm.contDiffAt ((isOpen_Ioo.preimage continuous_re).mem_nhds
      hz)).differentiableAt (by simp)), norm_smul, norm_I, one_mul]
  obtain ⟨hG₁, C₀, hG₁C⟩ := exists_forall_norm_comp_le hδ (by linarith [le_max_left K K₁]) hℓ
    (Γ := fun p => conormalCoordinate (zeroSign j) (ν j (p.1, 0)) p.2)
    (c := fun x => -(zeroSign j / √(ν j (x, 0)).im)) ((contDiffOn_conormalCoordinate _).comp
      ((hν₁.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk contDiff_snd.contDiffOn)
        fun p hp => hν.im_pos _ _ hp.1) (fun x => by simp [conormalCoordinate])
    (continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn
      (continuous_im.comp_continuousOn hν₁.continuousOn)) fun x hx =>
        (Real.sqrt_pos.2 (hν.im_pos _ _ hx)).ne').neg
    (fun x m => by simp [conormalCoordinate]) (m := fun z => I * m z) hT hX hXK'
    (contDiffOn_const.mul hm) fun z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hmK z hz
      rw [hm' z hz, norm_mul, norm_I, one_mul, I_mul_im]
      exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _), h3.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.1.le),
          fun h => (h4 (right_ne_zero_of_mul h)).2⟩
  have hG₀ (z : ℂ) (h : m z = 0) :
      conormalCoordinate (zeroSign j) (ν j (X j z, 0)) (I * m z) = 0 := by
    simp [conormalCoordinate, h]
  obtain ⟨K', α₀, hK', μ₁, hμ₁, main⟩ := exists_edgeSurface (o := o) (ι := ι) (a := a) (b := b)
    (T := T) (L := L) hw hd hK hκ hℓ hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1 hP hν hX hXK hXq
  obtain ⟨C₁, μ₂, hμ₂, hext⟩ := exists_dualEdgeExtension (K := K') (κ := K') (by linarith)
    (by linarith) hℓ hT hG₁ fun z hz => ⟨hG₁C z hz, fun h => (hmK z hz).2.2.2 fun h' =>
      h (hG₀ z h')⟩
  refine ⟨max K' (K' ^ 6 * C₁), α₀, min μ₁ μ₂, lt_min hμ₁.1 hμ₂.1, ?_⟩
  intro thin F A H' ε μ B η N G ξ V v τ Ω σ P₁ B₁ d₁ foot R hμ hμ₀ hμε hε hη hHr hα hB hF hN hΩ
  obtain ⟨F₁, E, B₂, m', c', A₁, A₁', Q, x₀, x₁, hF₁, hwall, hbar, hz⟩ := main hμ
    (hμ₀.trans (min_le_left _ _)) hμε hε hHr hα hB (fun x hx ht => (hF x hx ht).2) hN hΩ
  clear main
  have ht : μ / (1 - 2 * ε + 2 * μ) ∈ Icc 0 (2 * μ) :=
    ⟨div_nonneg hμ.le (by linarith), (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩
  obtain ⟨g₁, hg₁, hg₁T, hg₁G, hg₁i, hg₁C⟩ :=
    hext hμ (hμ₀.trans (min_le_right _ _)) ht hwall hbar
  have hUV : {z : ℂ | z.re ∈ Ioo (x₁ - 8 * μ) (ℓ / 2)} ⊆ {z | z.re < ℓ / 2} := fun z hz => hz.2
  obtain ⟨hA, hA', hQ, -⟩ := hwall.contDiffOn
  obtain ⟨W', s, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hs⟩ := exists_isDualValue_of_setting hF₁
    hN.isCurveSetting hK' (fun z hzU => ⟨(hz z hzU).1, (hz z hzU).2.1⟩) (hA.mono hUV)
    (hA'.mono hUV) (hQ.mono hUV) hg₁
  refine ⟨x₁ - 8 * μ, F₁, W', s, tsupport g₁, by linarith [hbar.le.trans hbar.nonpos], hF₁.injOn,
    hF₁.contMDiffOn, hg₁.hasCompactSupport, fun z hz => ⟨hg₁.tsupport_subset hz, ?_⟩,
    fun z hz hzμ => ?_, h1, h2, h3, h4, h5, h6, h7.trans ((mul_le_mul_of_nonneg_left hg₁i
      (by positivity)).trans (le_max_right _ _)), h8, ?_, fun z hzU => ?_⟩
  · exact closure_minimal (fun z hz => hg₁T z hz) (hT.isClosed.preimage continuous_im) hz
  · refine map_mem_closure (f := (· + (μ / (1 - 2 * ε + 2 * μ : ℝ) : ℂ)))
      (continuous_add_const _) ((isOpen_Ioi.preimage continuous_re).inter_closure ⟨hzμ, hz⟩)
      fun x hx h => hx.2 ((hg₁G x (le_of_lt hx.1)
        (hg₁.tsupport_subset (subset_tsupport _ hx.2)).2).trans (hG₀ _ ?_))
    rwa [ofReal_div]
  · have hD := isPlaneTest_planeAdjoint hF₁.isOpen (hA.mono hUV) (hA'.mono hUV) (hQ.mono hUV) hg₁
    refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
      ((integrable_norm_sq hD.contDiff.continuous hD.hasCompactSupport).const_mul
        (K' ^ 6)).integrableOn (ae_restrict_of_forall_mem (hF₁.isOpen.inter
          (isOpen_Iio.preimage continuous_re)).measurableSet fun z hz => (hs z hz.1).1)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hg₁C (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg μ)
  · obtain ⟨-, -, hz1, hz2, hz3, ⟨h, h', hh, hh', hh''⟩, hz4, hz5⟩ := hz z hzU
    refine ⟨hz1, hz2, hz3, ⟨h, h', hh.trans (le_max_left _ _), hh'.trans (le_max_left _ _), hh''⟩,
      hz4, fun h0 => ?_⟩
    obtain ⟨hz6, hz7, hz8⟩ := hz5 h0
    refine ⟨hz7, fun hzμ b h w hh hw => ?_⟩
    have hν₀ := hν.im_pos _ 0 ((hXK' _ hz6).1.trans_lt (half_lt_self hδ))
    have hb := smul_frameCoordinate hν₀ b
    have hA₀ := hwall.apply_eq (hUV hzU) ⟨h0.le, hzU.2.le⟩
    have hwE : w = E z (frameCoordinate (ν j (X j (z + μ / (1 - 2 * ε + 2 * μ : ℝ)), 0)) b) :=
      injective_tangentVector N.isFrame (p := F₁ z) (by rw [← hw, ← hz8, hb])
    have h9 := hg₁G z hzμ hzU.2
    rw [ofReal_div] at h9
    have hj : |(zeroSign j : ℝ)| = 1 ∧ (zeroSign j : ℝ) * zeroSign j = 1 := by
      cases j <;> simp [zeroSign]
    rw [hwE, (hs z hzU).2 (fun b => (hA₀ b).1) _ hj.1 (fun b => (hA₀ b).2) h _ hh, h9,
      inner_conormalCoordinate hj.2, hb]

end SeibergWitten.HeegaardPlug
