/-
The clock of a sheet of a disc, on the motions of the disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscOverPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FreeClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetClock

/-!
# The clock of a sheet and the motions of the disc

The motions of the tuples of a holomorphic disc are normal fields along its surface. Their products
with the clock of a sheet are integrals over the strip: the clock sees how one point of the tuples
moves in a small rectangle.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.curveIntegral_clockNormal`: the product with
  the clock.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.curveIntegral_clockNormal_frame`: the same for
  motions in a frame, in another coordinate on the strip.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer MeasureTheory
open Metric SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion RealInnerProductSpace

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

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- The zeros that the clock of a disc sees lie over its rectangle. -/
theorem DiscSetting.exists_eq_of_clockNormal_ne_zero {q : ℂ → SymmetricProductSpace S g}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q f)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t)
    (C : StripClock q (c.symm '' closedBall 0 1)) {θ : PageFunction c}
    (hθ : ∀ s t, θ.1 (s, t) = -((1 - 2 * ε + 2 * D.μ)⁻¹ ^ 2) *
      C.re ((2 - t - ε + D.μ) / (1 - 2 * ε + 2 * D.μ)) * C.weight s)
    (hθ' : tsupport θ.1 ⊆ univ ×ˢ Ioo (1 + ε) (2 - ε)) {s : ℝ} {y : M}
    (hs : (s, y) ∈ D.region) (h0 : D.σ s y = 0)
    (h : clockNormal D.field.isFrame D.u D.v D.σ (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ)))
      (F.pageField θ) s y ≠ 0) : ∃ ζ ∈ tsupport C.re ×ℂ tsupport C.im, ∃ p ∈ points (q ζ),
        F.pageMap (narrowPoint ε D.μ (ζ, p)) = (s, y) := by
  obtain ⟨h1, h2⟩ := mem_tsupport_of_clockNormal_ne_zero h
  obtain ⟨x, hx, rfl⟩ := F.tsupport_indicator_subset θ (tsupport_smul_subset_left _ _ h2)
  have hl : 1 - 2 * ε + 2 * D.μ ≠ 0 :=
    (by linarith [D.pos, hP.mem_Ioc.2] : 0 < 1 - 2 * ε + 2 * D.μ).ne'
  have hx1 := (θ.2.2.2 hx).1
  have hx2 := (hθ' hx).2
  have hxs : x ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo
    (fun h => hx1 ⟨0, by simp, h.symm⟩) (θ.2.2.2 hx).2
  have hre : (2 - x.2 - ε + D.μ) / (1 - 2 * ε + 2 * D.μ) ∈ tsupport C.re := by
    refine closure_minimal (t := {x : S × ℝ | (2 - x.2 - ε + D.μ) / (1 - 2 * ε + 2 * D.μ) ∈
      tsupport C.re}) (fun x hx => ?_) ((isClosed_tsupport _).preimage (by fun_prop)) hx
    refine subset_tsupport _ fun h0 => hx ?_
    change θ.1 (x.1, x.2) = 0
    rw [hθ, h0, mul_zero, zero_mul]
  obtain ⟨ζ, h3, h4⟩ := D.exists_narrowPoint_eq hP hxs hx2 hs h0
  have h5 : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re = 2 - x.2 := by
    simpa [narrowPoint] using congrArg (fun x : ℂ × S => x.1.re) h4
  have h6 : (1 - 2 * ε + 2 * D.μ) * ζ.im = s := by
    simpa [narrowPoint, F.height_eq_zero _ hx1] using congrArg (fun x : ℂ × S => x.1.im) h4
  refine ⟨ζ, ⟨?_, ?_⟩, x.1, h3, ?_⟩
  · rwa [← h5, sub_add, add_sub_cancel_left, mul_div_cancel_left₀ _ hl] at hre
  · have h7 := subset_tsupport _ h1
    rwa [← h6, mul_div_cancel_left₀ _ hl] at h7
  · rw [h4]
    exact Prod.ext (add_sub_cancel_right _ _) (congrArg F.page (Prod.ext rfl (sub_sub_cancel _ _)))

/-- **The clock of a motion of the disc** is a product with a function on the strip. -/
theorem DiscSetting.IsMotionMap.curveIntegral_clockNormal (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
    (hCE : tsupport C.re ×ℂ tsupport C.im ⊆ E) {θ : PageFunction c}
    (hθ : ∀ s t, θ.1 (s, t) = -((1 - 2 * ε + 2 * D.μ)⁻¹ ^ 2) *
      C.re ((2 - t - ε + D.μ) / (1 - 2 * ε + 2 * D.μ)) * C.weight s)
    (hθ' : tsupport θ.1 ⊆ univ ×ˢ Ioo (1 + ε) (2 - ε))
    (hs : D.IsDualField (fun x => (x.1, C.chart.symm (C.center +
        coordinate C.chart C.center C.radius (stripForm u (x.1.re, x.1.im)) + x.2)))
      (fun ζ => (C.re ζ.re * C.im ζ.im) • C.direction) 0 (clockNormal D.field.isFrame D.u D.v D.σ
        (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (F.pageField θ)))
    {X : ℝ × ℝ → Fin g → ℂ} (hX : ContDiffOn ℝ ∞ X {q | (⟨q.1, q.2⟩ : ℂ) ∈ E})
    {φ : ℝ → M → ℍ[ℝ]} (hφ : ∀ t y, D.σ t y = 0 → π (t, y) ∈ tsupport C.re ×ℂ tsupport C.im →
      φ t y = N (t, y) (X ((π (t, y)).re, (π (t, y)).im))) :
    curveIntegral D.field.frame D.σ D.foot (fun t y => ⟪clockNormal D.field.isFrame D.u D.v D.σ
        (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (F.pageField θ) t y, φ t y⟫) =
      ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
        pointVelocity Φ C.chart C.center C.radius ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
          (X (ζ.re, ζ.im))⟫ := by
  have hS := D.isDiscSection.isCurveSetting
  have hC := C.isStripClock
  have hε := hP.mem_Ioc
  set Q : Set ℂ := tsupport C.re ×ℂ tsupport C.im with hQ
  have hQc : IsCompact Q := (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (hC.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm hC.hasCompactSupport
  have hf : tsupport (fun ζ : ℂ => (C.re ζ.re * C.im ζ.im) • C.direction) ⊆ Q :=
    closure_minimal (fun ζ hζ => by
      have h1 := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hζ).1
      exact ⟨subset_tsupport _ h1.1, subset_tsupport _ h1.2⟩) hQc.isClosed
  -- a motion with compact support
  obtain ⟨Q', hQ', hQQ', hQE⟩ := exists_compact_between hQc hE.isOpen hCE
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞))
    hQc.isClosed hQQ'
  let X' (q : ℝ × ℝ) : Fin g → ℂ := χ ⟨q.1, q.2⟩ • X q
  have he : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) := equivRealProdCLM.symm.continuous
  have h0 (q : ℝ × ℝ) (hq : (⟨q.1, q.2⟩ : ℂ) ∉ Q') : X' q = 0 := by
    simp only [X', hχ0 _ hq, zero_smul]
  have hX' : ContDiff ℝ ∞ X' := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : (⟨q.1, q.2⟩ : ℂ) ∈ E
    · exact (χ.contMDiff.contDiff.comp equivRealProdCLM.symm.contDiff).contDiffAt.smul
        (hX.contDiffAt ((hE.isOpen.preimage he).mem_nhds hq))
    · exact contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) (by
        filter_upwards [(hQ'.isClosed.preimage he).isOpen_compl.mem_nhds fun h => hq (hQE h)]
          with q' hq' using h0 q' hq')
  have hXs' : tsupport X' ⊆ (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) ⁻¹' Q' :=
    closure_minimal (fun q hq => by_contra fun h => hq (h0 q h)) (hQ'.isClosed.preimage he)
  have hXc : HasCompactSupport X' :=
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 hQ').of_isClosed_subset
      (isClosed_tsupport _) hXs'
  have hXs (ζ : ℂ) (hζ : (ζ.re, ζ.im) ∈ tsupport X') : ζ ∈ E := hQE (hXs' hζ)
  have hXX (ζ : ℂ) (hζ : ζ ∈ Q) : X' (ζ.re, ζ.im) = X (ζ.re, ζ.im) := by
    simp only [X', Complex.eta, hχ1.self_of_nhdsSet ζ hζ, one_smul]
  obtain ⟨η, w', h1, -, -, h2, h3⟩ := hm.exists_field hD hu h hhol hξ hP hE hX' hXc hXs
  have h4 := hs.abs_sub_le η (fun ζ => pointVelocity Φ C.chart C.center C.radius
    ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X' (ζ.re, ζ.im))) h1 (h3 _ fun q hq hπ => ?_)
    fun ζ hζ h' => ?_
  · rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h4
    rw [hS.curveIntegral_congr (g := fun t y => ⟪clockNormal D.field.isFrame D.u D.v D.σ
      (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (F.pageField θ) t y, η t y⟫) fun t y h0 => ?_, h4]
    · refine integral_congr_ae (.of_forall fun ζ => ?_)
      by_cases hζ : ζ ∈ Q
      · simp only [hXX ζ hζ]
      · simp only [image_eq_zero_of_notMem_tsupport (f := fun ζ : ℂ =>
          (C.re ζ.re * C.im ζ.im) • C.direction) fun h => hζ (hf h), inner_zero_left]
    · by_cases h5 : clockNormal D.field.isFrame D.u D.v D.σ
          (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (F.pageField θ) t y = 0
      · rw [h5, inner_zero_left, inner_zero_left]
      · obtain ⟨ζ, hζ, s, hs', h6⟩ := D.exists_eq_of_clockNormal_ne_zero hP C hθ hθ'
          (hs.mem_region t y h0 h5) h0 h5
        have h7 : π (t, y) = ζ := h6 ▸ hm.place_eq hE (hCE hζ) hs'
        rw [hφ t y h0 (h7 ▸ hζ), (h2 t y h0).1, h7, hXX ζ hζ]
  · intro _
    obtain ⟨h5, s, hs', h6⟩ | h5 := hm.exists_eq (D.foot q)
    · exact h6 ▸ (hE.mem_region _ h5 s hs').2.1
    · exact (h5.1 (hXs _ hπ)).elim
  · intro G₁ hh'
    have hζQ := hf hζ
    have hζE := hCE hζQ
    have h5 := hC.mem_onePoint ζ hζQ.1 hζQ.2
    obtain ⟨t', h6, -⟩ := exists_points_eq_cons_coordinate h5 rfl
    have h7 := h6 ▸ Multiset.mem_cons_self _ _
    obtain ⟨h8, h9, -⟩ := hE.mem_region ζ hζE _ h7
    obtain ⟨h10, h11, -⟩ := hm.eq_pageMotion ζ hζE C.chart hC.mem_maximalAtlas C.center C.radius
      hC.closedBall_subset h5
    have h12 := (hE.isPageSection ζ (hE.mem_Ioo ζ hζE) _ h7 h8 (D.region_subset h9)).1
    refine Eq.trans ?_ (derivMap_eq_pageMotion_sheet F hε (fun x hx hx' => (hP.isProductAt x hx
      hx').1) hhol hS.isNormalSection.contMDiff (hE.mem_Ioo ζ hζE) hC.mem_maximalAtlas
        hC.closedBall_subset (hE.mem_strip hε ζ hζE) h5 h8 hh').symm
    simp only [G₁, add_zero]
    rw [(h2 _ _ h12).1, Prod.mk.eta, h10, h11]

/-- **The clock of a motion in the frame `G`**, in the coordinate `m + k ζ` on the strip. -/
theorem DiscSetting.IsMotionMap.curveIntegral_clockNormal_frame (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
    (hCE : tsupport C.re ×ℂ tsupport C.im ⊆ E) {θ : PageFunction c}
    (hθ : ∀ s t, θ.1 (s, t) = -((1 - 2 * ε + 2 * D.μ)⁻¹ ^ 2) *
      C.re ((2 - t - ε + D.μ) / (1 - 2 * ε + 2 * D.μ)) * C.weight s)
    (hθ' : tsupport θ.1 ⊆ univ ×ˢ Ioo (1 + ε) (2 - ε))
    (hs : D.IsDualField (fun x => (x.1, C.chart.symm (C.center +
        coordinate C.chart C.center C.radius (stripForm u (x.1.re, x.1.im)) + x.2)))
      (fun ζ => (C.re ζ.re * C.im ζ.im) • C.direction) 0 (clockNormal D.field.isFrame D.u D.v D.σ
        (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (F.pageField θ)))
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContDiffOn ℝ ∞ G strip)
    {v : ℂ → EuclideanSpace ℂ (Fin g)} (hv : ContDiff ℝ ∞ v) {m k : ℝ} {φ : ℝ → M → ℍ[ℝ]}
    (hφ : ∀ t y, D.σ t y = 0 → π (t, y) ∈ tsupport C.re ×ℂ tsupport C.im →
      φ t y = N (t, y) (G ((π (t, y)).re, (π (t, y)).im) (v (m + k * π (t, y))).ofLp)) :
    curveIntegral D.field.frame D.σ D.foot (fun t y => ⟪clockNormal D.field.isFrame D.u D.v D.σ
        (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (F.pageField θ) t y, φ t y⟫) =
      ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
        pointVelocity Φ C.chart C.center C.radius ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
          (G (ζ.re, ζ.im) (v (m + k * ζ)).ofLp)⟫ := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (v (m + k * ⟨q.1, q.2⟩)).ofLp :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).contDiff.comp (hv.comp
      (contDiff_const.add (contDiff_const.mul equivRealProdCLM.symm.contDiff)))
  have h2 : {q : ℝ × ℝ | (⟨q.1, q.2⟩ : ℂ) ∈ E} ⊆ strip := fun q hq =>
    ⟨Ioo_subset_Icc_self (hE.mem_strip hP.mem_Ioc _ hq), mem_univ _⟩
  have h3 := hm.curveIntegral_clockNormal hD hu h hhol hξ hP hE C hCE hθ hθ' hs
    ((hG.mono h2).clm_apply h1.contDiffOn) (φ := φ)
  simp only [Complex.eta] at h3
  exact h3 hφ

end SeibergWitten.HeegaardPlug
