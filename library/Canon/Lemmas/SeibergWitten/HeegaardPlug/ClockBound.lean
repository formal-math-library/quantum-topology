/-
Normal fields of the surface of a disc with given products are bounded.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvablePages

/-!
# Clocks are bounded

A clock of a holomorphic disc is a normal field of its surface whose products with normal fields are
given in a sheet of the disc. Its norm has a bound that does not depend on the scale of the handles.

## Main results

* `SeibergWitten.VortexSurface.IsDualChart.exists_integral_inner_le`: products in coordinates.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_curveIntegral_le_of_isDualField`: clocks.
-/

open Complex FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory Metric Set
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- The product of a normal field with a function in coordinates is bounded by their norms. -/
theorem VortexSurface.IsDualChart.exists_integral_inner_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × Y → ℝ × Y} {Ω : Set (ℝ × Y)} {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y}
    {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {a : ℂ → ℝ} (hF : IsDualChart he u v σ d foot Ω K U F k k' a)
    (hK : 0 < K) {s : ℝ → Y → ℍ[ℝ]} (hs : IsTestField univ s)
    (hsv : ∀ t y, imQ (v t y) * s t y = s t y * imQ (direction he u y)) {Z : Set (ℝ × Y)}
    (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω) (hsZ : ∀ t y, σ t y = 0 → s t y ≠ 0 → (t, y) ∈ Z) {f : ℂ → ℂ}
    (hf : IsPlaneTest U f) : ∃ h : ℂ → ℂ, (∀ z ∈ tsupport f, s (F z).1 (F z).2 = k z (h z)) ∧
      ∫ z, ⟪f z, h z⟫ ≤ K / 2 * (∫ z, ‖f z‖ ^ 2) +
        1 / 2 * curveIntegral e σ foot fun t y => ‖s t y‖ ^ 2 := by
  obtain ⟨h, hh, h3, h4⟩ := hF.exists_coordinates s hs hsv
    ((closure_minimal (fun p hp => hsZ p.1 p.2 hp.1 hp.2) hZ).trans hZΩ)
  refine ⟨h, fun z hz => h3 z (hf.tsupport_subset hz), ?_⟩
  have hfc := hf.hasCompactSupport.isCompact
  have hhc := hh.continuousOn.mono hf.tsupport_subset
  have hfc' := hf.contDiff.continuous.continuousOn (s := tsupport f)
  have h7 : 1 / (2 * K) * (∫ z in tsupport f, ‖h z‖ ^ 2) ≤
      1 / 2 * curveIntegral e σ foot fun t y => ‖s t y‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (h4 _ hf.tsupport_subset hfc) (by positivity)).trans_eq ?_
    field_simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f) fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f) (f := fun z => ‖f z‖ ^ 2)
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]]
  refine le_trans (setIntegral_mono_on (g := fun z => K / 2 * ‖f z‖ ^ 2 +
    1 / (2 * K) * ‖h z‖ ^ 2) ((hfc'.inner hhc).integrableOn_compact hfc)
      (ContinuousOn.integrableOn_compact hfc (by fun_prop)) (isClosed_tsupport f).measurableSet
        fun z _ => ?_) ?_
  · refine (real_inner_le_norm _ _).trans ?_
    rw [← sub_nonneg]
    have h9 : K / 2 * ‖f z‖ ^ 2 + 1 / (2 * K) * ‖h z‖ ^ 2 - ‖f z‖ * ‖h z‖ =
        1 / (2 * K) * (K * ‖f z‖ - ‖h z‖) ^ 2 := by
      field_simp
      ring
    rw [h9]
    positivity
  · rw [integral_add (ContinuousOn.integrableOn_compact hfc (by fun_prop))
      (ContinuousOn.integrableOn_compact hfc (by fun_prop)), integral_const_mul,
      integral_const_mul]
    exact add_le_add_right h7 _

namespace HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **Clocks are bounded**, for all surfaces of a disc. -/
theorem IsDiscPlan.exists_curveIntegral_le_of_isDualField
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {N₀ : Set (ℂ × ℂ)} {G₀ : ℂ × ℂ → ℂ × S}
    {J₀ : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hG : IsSheetChart q N₀ G₀ J₀) {f : ℂ → ℂ}
    (hf : IsPlaneTest {z | (z, 0) ∈ N₀} f)
    (hfG : ∀ z ∈ tsupport f, (G₀ (z, 0)).1 ∈ verticalStrip 0 1 ∧ (G₀ (z, 0)).2 ≠ c.symm 0) :
    ∃ K' : ℝ, ∃ t > 0, ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
      (s : ℝ → M → ℍ[ℝ]), D.IsDualField G₀ f t s →
        curveIntegral D.field.frame D.σ D.foot (fun t y => ‖s t y‖ ^ 2) ≤ K' ^ 2 := by
  -- a compact neighbourhood of the support
  have hGc (z : ℂ) (hz : (z, (0 : ℂ)) ∈ N₀) : ContinuousAt (fun z => G₀ (z, 0)) z :=
    ContinuousAt.comp (f := fun z : ℂ => (z, (0 : ℂ))) (hG.contMDiffOn.contMDiffAt
      (hG.isOpen.mem_nhds hz)).continuousAt (by fun_prop)
  have hU : IsOpen ({z : ℂ | (z, (0 : ℂ)) ∈ N₀} ∩ (fun z => G₀ (z, 0)) ⁻¹'
      {x | x.1 ∈ verticalStrip 0 1 ∧ x.2 ≠ c.symm 0}) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (hGc z hz).continuousWithinAt)
      (hG.isOpen.preimage (by fun_prop)) (((isOpen_Ioo.preimage continuous_re).preimage
        continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd))
  obtain ⟨Q, hQ, hfQ, hQU⟩ := exists_compact_between hf.hasCompactSupport.isCompact hU
    fun z hz => ⟨hf.tsupport_subset hz, hfG z hz⟩
  obtain ⟨K₁, hK₁, t₁, ht₁, h1⟩ := h.exists_isSurfaceChart_sheet hG hQ fun z hz => hQU hz
  set A := ∫ z, ‖f z‖ ^ 2
  have hK : 0 < K₁ ^ 6 := by positivity
  have hA : 0 ≤ A := integral_nonneg fun z => sq_nonneg _
  refine ⟨√(2 * K₁ ^ 6 * A + 4), min t₁ 1, by positivity, fun D s hs => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  obtain ⟨h2, E, hE, hE1⟩ := h1 D (min_le_left _ _)
  have hS := D.isDiscSection.isCurveSetting
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  have hZ : D.region ⊆ D.domain := D.region_subset.trans interior_subset
  set F₁ : ℂ → ℝ × M := fun z => F.pageMap (narrowPoint ε D.μ (G₀ (z, 0)))
  have h0 (z : ℂ) (hz : z ∈ interior Q) : F₁ z ∈ interior D.domain ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 :=
    (h2 z (interior_subset hz)).imp_left fun h => D.region_subset h
  obtain ⟨k', -, hk'⟩ := hE.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK₁ h0
  obtain ⟨a', hα⟩ := hE.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK₁ h0 hk'
  -- the product of the field with itself
  obtain ⟨h, h3, h6⟩ := hα.exists_integral_inner_le hK hs.isTestField hs.isNormal D.isClosed_region
    hZ hs.mem_region ⟨hf.contDiff, hf.hasCompactSupport, hfQ⟩
  have h5 := hs.abs_sub_le s h hs.isTestField (isTestField_spread_of_mem hn hn1 hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le D.isClosed_region hZ
    hs.isTestField hs.mem_region) fun z hz h' hh' => by
      have h6 := interior_subset (hfQ hz)
      rw [← injective_tangentVector D.field.isFrame ((hE1 z h6 _).symm.trans hh')]
      exact h3 z hz
  have h7 : min t₁ 1 * √(curveIntegral D.field.frame D.σ D.foot fun t y => ‖s t y‖ ^ 2) ≤
      1 + 1 / 4 * curveIntegral D.field.frame D.σ D.foot fun t y => ‖s t y‖ ^ 2 := by
    have h7 := hs.isTestField.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hS.contMDiff
      hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
      hS.exists_norm_le D.isClosed_region hZ hs.mem_region
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (min_le_right _ _)).trans ?_
    nlinarith [sq_nonneg (√(curveIntegral D.field.frame D.σ D.foot fun t y => ‖s t y‖ ^ 2) / 2 - 1),
      Real.sq_sqrt h7]
  simp only [real_inner_self_eq_norm_sq] at h5
  linarith [(abs_le.1 h5).2]

end HeegaardPlug

end SeibergWitten
