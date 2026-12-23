/-
Normal fields of the surface of a holomorphic disc near the edges of the page.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.EdgeFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion

/-!
# Fields at the edges

The points of a holomorphic disc run along a curve of the diagram on each edge of the page, and the
surface of the disc goes on behind the edge. A motion of the points that is tangent to the curve on
the edge is a normal field of the surface. It goes on behind the edge, with a small error in the
linearised equation, and ends at the barrier.

## Main result

* `SeibergWitten.HeegaardPlug.exists_edgeField`
-/

open Complex MeasureTheory Metric Set SymmetricProductSpace
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates are smooth. -/
private theorem contDiffOn_frameCoordinate :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => frameCoordinate p.1 p.2) {p | 0 < p.1.im} := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := imCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := reCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have h5 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => √p.1.im) {p | 0 < p.1.im} :=
    h1.contDiffOn.sqrt fun p hp => hp.ne'
  have h6 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => p.2.im / p.1.im) {p | 0 < p.1.im} :=
    h3.contDiffOn.div h1.contDiffOn fun p hp => hp.ne'
  exact (ofRealCLM.contDiff.comp_contDiffOn
    (h5.mul (h4.contDiffOn.sub (h6.mul h2.contDiffOn)))).add
      ((ofRealCLM.contDiff.comp_contDiffOn (h5.mul h6)).mul contDiffOn_const)

section Charts

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
  {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
  (h : IsSurfaceChart he v K U F E A A' C)
include h

/-- The linearised equation in a chart of a part of the zeros of a section, and the norms. -/
private theorem exists_isCurveChart_of_setting [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
    {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hK : 1 ≤ K)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) :
    ∃ k', IsCurveChart he u v σ P B d foot (K ^ 6) U F
        (fun z => (derivMap e σ (F z)).comp (E z)) k' A A' C ∧ ∀ z ∈ U, ∀ y : ℂ,
      ‖(derivMap e σ (F z)).comp (E z) y‖ ≤ K * ‖y‖ ∧ ‖k' z y‖ ≤ K ^ 2 * ‖y‖ := by
  obtain ⟨k', hk', hkn⟩ := h.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK h0
  refine ⟨k', hk', fun z hz y => ?_⟩
  have hp := h.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection h0 hz
  have h1 : chartNormal (derivMap e σ (F z)) (surfaceMap he F E z) =
      (derivMap e σ (F z)).comp (E z) := by
    rw [chartNormal, surfaceMap, ContinuousLinearMap.coprod_comp_inr]
  have h2 : k' z y = chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z))
      (surfaceMap he F E z) y := by
    refine mul_left_cancel₀ hp.apply_one_ne_zero ?_
    rw [hkn z hz y _ (h.mfderiv_eq hz 1), hp.mul_chartConormal, h1, ContinuousLinearMap.comp_apply]
  exact ⟨h1 ▸ (hp.norm_chartNormal y).2, h2 ▸ (hp.norm_chartConormal y).2⟩

end Charts

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- **Fields at the edges**: a motion of the points of a disc along its edge goes on behind the
edge, with a small error in the linearised equation. -/
theorem exists_edgeField {K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K)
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
      ‖m z‖ ≤ K₁ ∧ ‖fderiv ℝ m z‖ ≤ K₁ ∧ |(m z).im| ≤ K₁ * z.re ∧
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
      ∃ (y₀ : ℝ) (F₁ : ℂ → ℝ × M) (k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (A₁ A₁' Q : ℂ → ℂ →L[ℝ] ℂ)
        (g₁ : ℂ → ℂ), let U := {z : ℂ | z.re ∈ Ioo y₀ (ℓ / 2)}
        y₀ < 0 ∧ IsCurveChart N.isFrame τ v σ P₁ B₁ d₁ foot C U F₁ k k' A₁ A₁' Q ∧ InjOn F₁ U ∧
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F₁ U ∧ IsPlaneTest U g₁ ∧
        IntegrableOn (fun z => ‖g₁ z‖ ^ 2 + ‖planeOperator A₁ A₁' Q g₁ z‖ ^ 2)
          {z ∈ U | z.re < √(2 * μ)} ∧
        ∫ z in {z ∈ U | z.re < √(2 * μ)},
          (‖g₁ z‖ ^ 2 + ‖planeOperator A₁ A₁' Q g₁ z‖ ^ 2) ≤ C * √μ ∧
        ∀ z ∈ U, F₁ z ∈ N.surface q ξ ∧ (∀ i, (F₁ z).2 ∉ N.handle i '' closedBall 0 a₀) ∧
          ‖F.winding (F₁ z).2‖ = 1 ∧ (g₁ z ≠ 0 → z.im ∈ T') ∧
          (∃ h h' : ℍ[ℝ], ‖h‖ ≤ C ∧ ‖h'‖ ≤ C ∧ LinearIndependent ℝ ![h, h'] ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector N.frame (F₁ z) h ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z I = tangentVector N.frame (F₁ z) h') ∧
          (∀ y : ℂ, ‖k z y‖ ≤ C * ‖y‖ ∧ ‖k' z y‖ ≤ C * ‖y‖) ∧
          -- behind the page, and in the page
          (z.re ≤ 0 → (F₁ z).2 ∈ (N.handle j).target ∪
            N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2}) ∧
          (0 < z.re → let z' : ℂ := z + μ / (1 - 2 * ε + 2 * μ : ℝ)
            let G₁ (y : ℂ) : ℝ × M := F.pageMap
              (narrowPoint ε μ (⟨1 / 2 + zeroSign j * (1 / 2 - z'.re), z'.im⟩, P j y))
            F₁ z = G₁ (X j z') ∧ (√(2 * μ) ≤ z.re → ‖g₁ z‖ ≤ C ∧ (m z' = 0 → g₁ z = 0) ∧ ∀ h : ℍ[ℝ],
              mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (X j z') (m z') =
                tangentVector N.frame (F₁ z) h → k z (g₁ z) = derivMap N.frame σ (F₁ z) h)) := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hXK' (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) :
      |(X j z).im| ≤ δ / 2 ∧ ‖fderiv ℝ (X j) z‖ ≤ max K K₁ :=
    ⟨(hXK z hz).1, ((hXK z hz).2.trans (mul_le_of_le_one_right (by linarith)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ.le)
        (abs_nonneg _))))).trans (le_max_left _ _)⟩
  -- the motion in the frame of the charts
  have hν₁ : ContDiffOn ℝ ∞ (fun x : ℂ => ν j (x, 0)) {x | |x.im| < δ} := hν.contDiffOn.comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx => ⟨hx, mem_univ _⟩
  obtain ⟨hG₁, C₀, hG₁C⟩ := exists_forall_norm_comp_le hδ (by linarith [le_max_left K K₁]) hℓ
    (Γ := fun p => frameCoordinate (ν j (p.1, 0)) p.2)
    (c := fun x => √(ν j (x, 0)).im / (ν j (x, 0)).im) (contDiffOn_frameCoordinate.comp
      ((hν₁.comp contDiff_fst.contDiffOn fun p hp => hp.1).prodMk contDiff_snd.contDiffOn)
        fun p hp => hν.im_pos _ _ hp.1) (fun x => by simp [frameCoordinate])
    (by
      have h1 := continuous_im.comp_continuousOn hν₁.continuousOn
      exact (Real.continuous_sqrt.comp_continuousOn h1).div h1 fun x hx => (hν.im_pos _ _ hx).ne')
    (fun x m => by
      simp [frameCoordinate]
      ring) hT hX hXK' hm fun z hz => ⟨(hmK z hz).1.trans (le_max_right _ _),
        (hmK z hz).2.1.trans (le_max_right _ _), (hmK z hz).2.2.1.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.1.le), fun h =>
            ((hmK z hz).2.2.2 h).2⟩
  have hG₀ (z : ℂ) (h : m z = 0) : frameCoordinate (ν j (X j z, 0)) (m z) = 0 := by
    simp [frameCoordinate, h]
  obtain ⟨K', α₀, hK', μ₁, hμ₁, main⟩ := exists_edgeSurface (o := o) (ι := ι) (a := a) (b := b)
    (T := T) (L := L) hw hd hK hκ hℓ hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1 hP hν hX hXK hXq
  obtain ⟨C₁, μ₂, hμ₂, hext⟩ := exists_edgeExtension (K := K') (κ := K') (by linarith)
    (by linarith) hℓ hT hG₁ fun z hz => ⟨hG₁C z hz, fun h => (hmK z hz).2.2.2 fun h' =>
      h (hG₀ z h')⟩
  -- the constants
  set K₂ := max K' (max C₀ C₁) with hK₂
  have h1 : K' ≤ K₂ := le_max_left _ _
  have h2 : 1 ≤ K₂ := hK'.trans h1
  have h3 : K₂ ≤ K₂ ^ 6 := le_self_pow₀ h2 (by norm_num)
  have h4 : K₂ ^ 2 ≤ K₂ ^ 6 := pow_le_pow_right₀ h2 (by norm_num)
  refine ⟨K₂ ^ 6, α₀, min μ₁ μ₂, lt_min hμ₁.1 hμ₂.1, ?_⟩
  intro thin F A H' ε μ B η N G ξ V v τ Ω σ P₁ B₁ d₁ foot R hμ hμ₀ hμε hε hη hHr hα hB hF hN hΩ
  obtain ⟨F₁, E, B₂, m', c', A₁, A₁', Q, x₀, x₁, hF₁, hwall, hbar, hz⟩ := main hμ
    (hμ₀.trans (min_le_left _ _)) hμε hε hHr hα hB (fun x hx ht => (hF x hx ht).2) hN hΩ
  clear main
  have ht : μ / (1 - 2 * ε + 2 * μ) ∈ Icc 0 (2 * μ) :=
    ⟨div_nonneg hμ.le (by linarith), (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩
  obtain ⟨g₁, hg₁, hg₁T, hg₁G, hg₁i, hg₁C⟩ :=
    hext hμ (hμ₀.trans (min_le_right _ _)) ht hwall hbar
  obtain ⟨k', hk', hkn⟩ := exists_isCurveChart_of_setting (hF₁.mono hF₁.isOpen subset_rfl h1)
    hN.isCurveSetting h2 fun z hzU => ⟨(hz z hzU).1, (hz z hzU).2.1⟩
  refine ⟨x₁ - 8 * μ, F₁, _, k', A₁, A₁', Q, g₁, by linarith [hbar.le.trans hbar.nonpos], hk',
    hF₁.injOn, hF₁.contMDiffOn, hg₁, hg₁i, hg₁C.trans (mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans h3) (Real.sqrt_nonneg _)),
    fun z hzU => ?_⟩
  obtain ⟨-, -, hz1, hz2, hz3, ⟨h, h', h5, h6, h7⟩, hz4, hz5⟩ := hz z hzU
  refine ⟨hz1, hz2, hz3, hg₁T z, ⟨h, h', (h5.trans h1).trans h3, (h6.trans h1).trans h3, h7⟩,
    fun y => ⟨(hkn z hzU y).1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg y)),
      (hkn z hzU y).2.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg y))⟩, hz4, fun h5 => ?_⟩
  obtain ⟨h7, h8, h9⟩ := hz5 h5
  refine ⟨h8, fun h6 => ?_⟩
  have h10 := hg₁G z h6 hzU.2
  rw [ofReal_div] at h10
  refine ⟨h10 ▸ ((hG₁C _ h7).1.trans ((le_max_left _ _).trans (le_max_right _ _))).trans h3,
    fun h => h10.trans (hG₀ _ h), fun h hh => ?_⟩
  refine congrArg (derivMap N.frame σ (F₁ z)) (injective_tangentVector N.isFrame (p := F₁ z) ?_)
  have h11 := smul_frameCoordinate (hν.im_pos _ 0 ((hXK' _ h7).1.trans_lt (half_lt_self hδ)))
  refine (h9 (g₁ z)).symm.trans (Eq.trans ?_ hh)
  rw [h10, h11]

end SeibergWitten.HeegaardPlug
