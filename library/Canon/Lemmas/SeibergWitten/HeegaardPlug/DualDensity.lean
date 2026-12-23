/-
The adjoint of the linearised equation of the surface of a holomorphic disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DualDensity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DualSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageAdjoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetForm
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableWith
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# The adjoint equation at a holomorphic disc

The values of the adjoint of the linearised equation of a holomorphic disc, and finitely many forms
that see the kernel of this equation, span a dense space. The same holds for the surface of the
disc, if it is long enough behind the edges of the pages.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.hasDenseDuals`: normal fields in the pages are nearly values
  of the adjoint of the linearised equation of the surface, up to clocks.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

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

/-- The form of a clock: the product of the velocity of one point with the function `f`. -/
private def clockForm (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g)
    (ξ : StripSections g p) (φ : OpenPartialHomeomorph S ℂ) (c' : ℂ) (r : ℝ) (f : ℂ → ℂ)
    (q : ℝ × ℝ) : (Fin g → ℂ) →L[ℝ] ℝ :=
  (innerSL ℝ (f ⟨q.1, q.2⟩)).comp (pointVelocity Φ φ c' r (q, CR.rep ξ q))

omit [CompactSpace S] in
/-- The form of a clock is continuous. -/
private theorem continuous_clockForm
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    {f : ℂ → ℂ} {U : Set ℂ} (hf : IsPlaneTest U f) (hU : ∀ ζ ∈ U, ζ ∈ verticalStrip 0 1 ∧
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    Continuous (clockForm Φ ξ φ c' r f) ∧ HasCompactSupport (clockForm Φ ξ φ c' r f) ∧
      ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport (clockForm Φ ξ φ c' r f) → ζ ∈ tsupport f := by
  have h0 : Function.support (clockForm Φ ξ φ c' r f) ⊆ equivRealProd '' tsupport f := fun q hq =>
    ⟨⟨q.1, q.2⟩, subset_tsupport _ fun h0 => hq (by ext; simp [clockForm, h0]), rfl⟩
  have h1 : IsCompact (equivRealProd '' tsupport f) :=
    hf.hasCompactSupport.isCompact.image equivRealProdCLM.continuous
  have h2 : tsupport (clockForm Φ ξ φ c' r f) ⊆ equivRealProd '' tsupport f :=
    closure_minimal h0 h1.isClosed
  refine ⟨?_, h1.of_isClosed_subset (isClosed_tsupport _) h2, fun ζ hζ => ?_⟩
  · refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q ∈ equivRealProd '' tsupport f
    · obtain ⟨ζ, hζ, rfl⟩ := hq
      obtain ⟨h3, h4⟩ := hU ζ (hf.tsupport_subset hζ)
      have h5 : equivRealProd ζ ∈ openStrip := ⟨h3, mem_univ _⟩
      have h6 := openStrip_subset_strip h5
      have h7 : (equivRealProd ζ, CR.rep ξ (equivRealProd ζ)) ∈ V ∩ Φ ⁻¹' onePoint φ c' r g :=
        ⟨h.subset_source ⟨h6, hξ.mem_ball _⟩, by
          rw [mem_preimage, ← hξ.2 _ h6]
          exact h4⟩
      have h8 := ((contDiffOn_pointVelocity h hφ hc).continuousOn.continuousAt
        ((h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source
          (isOpen_onePoint hc)).mem_nhds h7)).comp (f := fun q => (q, CR.rep ξ q))
            (continuousAt_id.prodMk ((CR.continuousOn_rep ξ).continuousAt
              (mem_of_superset (isOpen_openStrip.mem_nhds h5) openStrip_subset_strip)))
      have h9 : Continuous fun q : ℝ × ℝ => innerSL ℝ (f ⟨q.1, q.2⟩) :=
        (innerSL ℝ).continuous.comp (hf.contDiff.continuous.comp equivRealProdCLM.symm.continuous)
      exact h9.continuousAt.clm_comp h8
    · refine continuousAt_const.congr (f := fun _ => (0 : (Fin g → ℂ) →L[ℝ] ℝ)) ?_
      filter_upwards [h1.isClosed.isOpen_compl.mem_nhds hq] with q' hq'
      exact (not_imp_comm.1 (fun h3 => h0 h3) hq').symm
  · obtain ⟨z, hz, h3⟩ := h2 hζ
    obtain rfl : z = ζ := equivRealProd.injective h3
    exact hz

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The integral of the form of a clock. -/
private theorem integral_clockForm {φ : OpenPartialHomeomorph S ℂ} {c' : ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : ∀ ζ ∉ verticalStrip 0 1, f ζ = 0) (X : ℝ × ℝ → Fin g → ℂ) :
    ∫ q in strip, clockForm Φ ξ φ c' r f q (X q) = ∫ ζ : ℂ, ⟪f ζ,
      pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))⟫ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_]
  · exact (volume_preserving_equiv_real_prod.integral_comp'
      fun q => clockForm Φ ξ φ c' r f q (X q)).symm
  · have h1 : f ⟨q.1, q.2⟩ = 0 := hf _ fun h => hq ⟨⟨h.1.le, h.2.le⟩, mem_univ _⟩
    simp [clockForm, h1]

/-- The integral of a form with compact support, over the strip in the plane. -/
private theorem integral_form_le {Θ : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} (hΘ : ContinuousOn Θ strip)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hΘK : ∀ q ∉ K, Θ q = 0) {ε : ℝ}
    (hle : ∫ q in strip, ‖Θ q‖ ^ 2 ≤ ε) :
    IntegrableOn (fun ζ : ℂ => ‖Θ (ζ.re, ζ.im)‖ ^ 2) (verticalStrip 0 1) ∧
      ∫ ζ in verticalStrip 0 1, ‖Θ (ζ.re, ζ.im)‖ ^ 2 ≤ ε := by
  have h1 := volume_preserving_equiv_real_prod
  have h2 : measurableEquivRealProd ⁻¹' openStrip = verticalStrip 0 1 := by
    ext z
    simp [openStrip, Complex.HadamardThreeLines.verticalStrip]
  have h3 : IsClosed strip := isClosed_Icc.prod isClosed_univ
  have h4 : IntegrableOn (fun q => ‖Θ q‖ ^ 2) strip :=
    (((hΘ.norm.pow 2).mono inter_subset_left).integrableOn_compact
      (hK.inter_left h3)).of_forall_sdiff_eq_zero h3.measurableSet
        fun q hq => by simp [hΘK q fun h => hq.2 ⟨hq.1, h⟩]
  rw [← h2]
  refine ⟨(h1.integrableOn_comp_preimage measurableEquivRealProd.measurableEmbedding).2
    (h4.mono_set openStrip_subset_strip), ((h1.setIntegral_preimage_emb
      measurableEquivRealProd.measurableEmbedding (fun q => ‖Θ q‖ ^ 2) openStrip).trans
        ?_).trans_le hle⟩
  rw [restrict_openStrip]

/-- **Sums of conormal spinors.** -/
private theorem sum_spinors {J : Type*} [Fintype J] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R') {Z : Set (ℝ × M)} (hZ : IsClosed Z)
    (hZΩ : Z ⊆ Ω) {W' : J → ℝ → M → ℍ[ℝ]} {C : J → ℝ} (h1 : ∀ j, IsTestField univ (W' j))
    (h2 : ∀ j, IsConormal he τ v σ (W' j))
    (h3 : ∀ j t y, σ t y = 0 → W' j t y ≠ 0 → (t, y) ∈ Z)
    (h4 : ∀ j, curveIntegral e σ foot (fun t y => ‖W' j t y‖ ^ 2) ≤ C j ^ 2) :
    let w (t : ℝ) (y : M) : ℍ[ℝ] := ∑ j, W' j t y
    IsTestField univ w ∧ IsTestField (curveRegion σ d foot Z) (spread σ d foot w) ∧
      IsConormal he τ v σ w ∧
      curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ (∑ j, |C j|) ^ 2 := by
  have hn := contMDiff_direction he τ hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self he τ (hS.field_ne_zero y)
  refine ⟨.sum h1, isTestField_spread_of_mem hn hn1 hS.contMDiff hS.dotProduct_self
    hS.isNormalSection hS.isRetraction hS.exists_norm_le hZ hZΩ (.sum h1) fun t y h0 hy => ?_,
    fun t y h0 a b ha hb => (sum_inner _ _ _).trans (Finset.sum_eq_zero fun j _ =>
      h2 j t y h0 a b ha hb), (Real.sqrt_le_left (Finset.sum_nonneg fun j _ => abs_nonneg _)).1 ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact h3 j t y h0 hj
  · exact (sqrt_curveIntegral_le_sum hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
      hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hZ hZΩ
      (fun j => (h1 j).isCompactPath) (IsTestField.sum h1).isCompactPath h3
      fun t y _ => norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (Real.sqrt_le_left (abs_nonneg _)).2 ((h4 j).trans_eq (sq_abs _).symm))

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The conormal spinors at the edges and in the pages add up. -/
private theorem isTupleForm_sum {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {τ : (y : M) → TangentSpace (𝓡 3) y}
    {v : ℝ → M → Fin 3 → ℝ} {Ω Z : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {ℓ : ℝ} {C : Fin g ⊕ Fin g → ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
    {k : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} {θ : ℝ → ℝ} {W' s : Fin g ⊕ Fin g → ℝ → M → ℍ[ℝ]}
    (hW : ∀ j, N.IsEdgeSpinor τ v Ω Z σ P' B' d foot Ψ u ℓ (C j) f k θ j (W' j) (s j))
    (hθ : ∀ t ≥ ℓ, θ t = 0) (hfq : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i z)) {ζ : ℂ} (hμ : 0 < μ) (hε : ε ≤ 1 / 4)
    (h1 : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤ ζ.re)
    (h2 : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤ 1 - ζ.re)
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hn : (points (stripForm u (ζ.re, ζ.im))).Nodup) (hΩ : ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
      F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) {W₁ : ℝ → M → ℍ[ℝ]}
    (hW₁ : F.IsTupleForm ε μ N.frame σ Ψ u ζ ((1 - θ ζ.re - θ (1 - ζ.re)) • k (ζ.re, ζ.im))
      fun p h => h * W₁ p.1 p.2) :
    F.IsTupleForm ε μ N.frame σ Ψ u ζ (k (ζ.re, ζ.im))
      fun p h => h * (W₁ p.1 p.2 + ∑ j, W' j p.1 p.2) := by
  classical
  intro φ hφ c' r hc hq s' G p h0 b h w hh hw
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith
  have hx : 0 < μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) := by positivity
  have hsign (j : Fin g ⊕ Fin g) : zeroSign j * zeroSign j = 1 := by
    cases j <;> norm_num [zeroSign]
  have h3 (j : Fin g ⊕ Fin g) : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤
      1 / 2 - zeroSign j * (ζ.re - 1 / 2) := by
    cases j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;> linarith
  obtain ⟨t, k1, -⟩ := exists_points_eq_cons_coordinate hq rfl
  have k2 := k1 ▸ Multiset.mem_cons_self _ t
  have h4 := sum_edges hn k2
    (e := fun j => P j (f j ⟨1 / 2 - zeroSign j * (ζ.re - 1 / 2), ζ.im⟩)) (t := ζ.re) hθ
    fun j hj p => by
      have h5 := hfq j ⟨1 / 2 - zeroSign j * (ζ.re - 1 / 2), ζ.im⟩ ⟨hx.trans_le (h3 j), hj⟩ p
      rw [show 1 / 2 + zeroSign j * (1 / 2 - (1 / 2 - zeroSign j * (ζ.re - 1 / 2))) = ζ.re by
        linear_combination (ζ.re - 1 / 2) * hsign j] at h5
      refine h5.trans (exists_congr fun i => and_congr_right fun hi => ?_)
      rw [hi]
  have h5 (j : Fin g ⊕ Fin g) : ⟪h * W' j (p ζ).1 (p ζ).2, derivMap N.frame σ (p ζ) w⟫ =
      (if φ.symm (s' ζ) = P j (f j ⟨1 / 2 - zeroSign j * (ζ.re - 1 / 2), ζ.im⟩) then
        θ (1 / 2 - zeroSign j * (ζ.re - 1 / 2)) else 0) *
          k (ζ.re, ζ.im) (pointMotion Ψ u φ c' r (ζ.re, ζ.im) b) := by
    obtain ⟨h6, h7⟩ := (hW j).value ζ (h3 j) hζ φ hφ c' r hc hq h0 (hΩ _ k2)
    split_ifs with hs
    · exact h7 hs b h w hh hw
    · rw [zero_mul, h6 hs, mul_zero, inner_zero_left]
  have h6 := hW₁ φ hφ c' r hc hq h0 b h w hh hw
  dsimp only at h6 ⊢
  rw [mul_add, Finset.mul_sum, inner_add_left, sum_inner, Finset.sum_congr rfl fun j _ => h5 j,
    ← Finset.sum_mul, h4, h6, smul_apply, smul_eq_mul]
  ring

/-- The error in the value of the adjoint. -/
private theorem error_le {m : ℕ} {c₀ : Fin m → ℝ} {K I t μ μ₀ δ : ℝ} {C : Fin g ⊕ Fin g → ℝ}
    (hδ : 0 < δ) (ht : t ≤ δ / (2 * (∑ i, |c₀ i| + 1)))
    (hI : I ≤ δ ^ 2 / (8 * (g + 1) * (K ^ 2 + 1))) (hμ : μ ≤ μ₀)
    (hC : (∑ j, |C j|) * √μ₀ ≤ δ ^ 2 / 8) :
    (∑ i, |c₀ i|) * t + √(g * (K ^ 2 * I) + ∑ j, C j * √μ) ≤ δ := by
  have h1 : (∑ i, |c₀ i|) * t ≤ δ / 2 := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h2 : g * (K ^ 2 * I) ≤ δ ^ 2 / 8 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (by positivity))
      (by positivity)).trans ?_
    rw [show g * (K ^ 2 * (δ ^ 2 / (8 * (g + 1) * (K ^ 2 + 1)))) =
      δ ^ 2 / 8 * (g / (g + 1) * (K ^ 2 / (K ^ 2 + 1))) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (div_le_one_of_le₀ (by linarith)
      (by positivity)) (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)))
  have h3 : ∑ j, C j * √μ ≤ (∑ j, |C j|) * √μ₀ := by
    rw [Finset.sum_mul]
    gcongr with j
    exact le_abs_self _
  have h4 : √(g * (K ^ 2 * I) + ∑ j, C j * √μ) ≤ δ / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

section Setting

variable {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The normal field `N` along the surface belongs to the form `ψ` on the motions of the tuples. Its
products with normal fields are given in the sheet with the coordinates `G₀` by the function `f`. It
is zero except over the part `S₀` of the strip. -/
private structure DiscSetting.IsFormField
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ) (G₀ : ℂ × ℂ → ℂ × S) (f : ℂ → ℂ)
    (S₀ : Set ℂ) (ψ : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ) (N : ℝ → M → ℍ[ℝ]) : Prop where
  isTestField : IsTestField univ N
  imQ_mul (t : ℝ) (y : M) :
    imQ (D.v t y) * N t y = N t y * imQ (direction D.field.isFrame D.u y)
  exists_eq (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hN : N t y ≠ 0) : ∃ ζ ∈ S₀,
    ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y)
  isTupleForm (ζ : ℂ) (hζ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hs : ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
      s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ interior D.domain) :
    F.IsTupleForm ε D.μ D.field.frame D.σ Ψ u ζ (ψ (ζ.re, ζ.im)) fun p h => ‖h‖ ^ 2 • N p.1 p.2
  exists_integral_eq (η : ℝ → M → ℍ[ℝ]) (hη : IsTestField univ η)
    (hv : ∀ t y, imQ (D.v t y) * η t y = η t y * imQ (direction D.field.isFrame D.u y)) :
    ∃ h : ℂ → ℂ, (∀ z ∈ tsupport f, ∀ h' : ℍ[ℝ],
      let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (G₀ x))
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁ (z, 0) ((0 : ℂ), h z) =
        tangentVector D.field.frame (G₁ (z, 0)) h' →
          η (G₁ (z, 0)).1 (G₁ (z, 0)).2 = derivMap D.field.frame D.σ (G₁ (z, 0)) h') ∧
      curveIntegral D.field.frame D.σ D.foot (fun t y => ⟪N t y, η t y⟫) = ∫ z, ⟪f z, h z⟫

variable {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- The surface of the disc in the pages. -/
private theorem DiscSetting.page_props (hd : 0 < d) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) (haB : a₀ < D.size) :
    IsPageSection F ε D.μ u D.field.frame D.v D.domain D.σ ∧
      ∀ ζ : ℂ, ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
          let p := F.pageMap (narrowPoint ε D.μ (ζ, s))
          t ≤ ‖F.winding p.2‖ → p ∈ D.region := by
  have h1 {ζ : ℂ} (hζ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε)) {s : S}
      (hs : s ∈ points (stripForm u (ζ.re, ζ.im))) (h0 : s ≠ c.symm 0) :=
    D.isDiscSection.page_props haB (D.isRaised.radius_eq ▸ D.radius_le) hd hε D.pos
      (fun x hx hx' => ⟨D.page_notMem x hx hx', (hF x hx hx').2⟩) hζ hs h0
  exact ⟨fun ζ hζ s hs h0 hp => ⟨(h1 hζ hs h0).2.2.2.1 hp, (h1 hζ hs h0).2.2.2.2⟩,
    fun ζ hζ s hs h0 => D.mem_region _ (h1 hζ hs h0).1 (h1 hζ hs h0).2.1⟩

omit [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- Normal fields with the same products. -/
private theorem DiscSetting.IsFormField.isDualValue_sub {G₀ : ℂ × ℂ → ℂ × S} {f : ℂ → ℂ}
    {S₀ : Set ℂ} {ψ : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} {N s : ℝ → M → ℍ[ℝ]} {κ' : ℝ}
    (hN : D.IsFormField Ψ G₀ f S₀ ψ N) (hs : D.IsDualField G₀ f κ' s)
    (hNZ : ∀ t y, D.σ t y = 0 → N t y ≠ 0 → (t, y) ∈ D.region) (r : ℝ) :
    IsDualValue D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot
      (curveRegion D.σ D.radius D.foot D.region) (fun _ _ => 0) (fun t y => r • (s t y - N t y))
        (|r| * κ') := by
  have hS := D.isDiscSection.isCurveSetting
  have hZ : D.region ⊆ D.domain := D.region_subset.trans interior_subset
  intro η w' e1 e2 e3 e4 e5
  obtain ⟨h, h1, h2⟩ := hN.exists_integral_eq η e1 e3
  have h3 := hs.abs_sub_le η h e1 e2 h1
  have h4 {N : ℝ → M → ℍ[ℝ]} (h4 : IsTestField univ N)
      (h5 : ∀ t y, D.σ t y = 0 → N t y ≠ 0 → (t, y) ∈ D.region) :
      IsCurveFunction D.σ D.domain fun t y => ⟪N t y, η t y⟫ :=
    isCurveFunction_inner D.isClosed_region hZ h4.1.continuous e1.isCompactPath
      fun t y h0 h => .inl (not_imp_comm.1 (h5 t y h0) h)
  rw [curveIntegral_add (contMDiff_direction _ _ hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self _ _ (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le (h4 hs.isTestField hs.mem_region) (h4 hN.isTestField hNZ) r (-r)
    fun t y _ => by rw [inner_zero_left, sub_zero, real_inner_smul_left, inner_sub_left]; ring]
  rw [h2, neg_mul, ← sub_eq_add_neg, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg r)

/-- **The value of the adjoint** of the linearised equation of the surface, at the spinor of a form
`k` on the motions of the tuples. It is given by the value `l` of the adjoint of the linearised
equation of the disc, up to an error behind the edges. -/
private theorem exists_isDualValue_sum (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) (hd : 0 < d) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    -- the edges
    (hPc : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), |z.im| < δ → P j z ≠ c.symm 0)
    (hX : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → |(X j z).im| < δ) (hℓ1 : ℓ ≤ 1)
    (hXq : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (X i z)) :
    ∃ K₁ : ℝ, ∀ {ℓ₀ : ℝ} {E S₀ : Set ℂ} {k l : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} {θ : ℝ → ℝ} {J : Type}
      [Fintype J] {ψ : J → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} {r : J → ℝ} {t : ℝ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t}
      {C : Fin g ⊕ Fin g → ℝ} {W' N : Option (Fin g ⊕ Fin g) → ℝ → M → ℍ[ℝ]}
      {G' : J → ℂ × ℂ → ℂ × S} {f' : J → ℂ → ℂ} {N' s : J → ℝ → M → ℍ[ℝ]} {κ' : J → ℝ},
      let c₁ := 1 - 2 * ε + 2 * D.μ
      let S₁ := S₀ ∩ {ζ | ζ.re ∈ Icc (ℓ₀ / 8) (1 - ℓ₀ / 8)}
      let Θ (ζ : ℂ) := l (ζ.re, ζ.im) - ∑ i, r i • ψ i (ζ.re, ζ.im)
      ℓ₀ ∈ Ioc 0 ℓ → (∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ₀ →
        (points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im))).Nodup) →
      (∀ t ≥ ℓ, θ t = 0) → D.μ ≤ ε / 2 → √(2 * D.μ) + 2 * (D.μ / c₁) < ℓ₀ / 8 → a₀ < D.size →
      -- the pages
      IsCompact S₀ → S₀ ⊆ interior E → (∀ ζ ∈ E, ε - D.μ + c₁ * ζ.re ∈ Ioo ε (1 - ε) →
        (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
          s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ D.region) →
      -- the form
      Transverse.IsAdjointTest (linearExpr Φ (complexStructurePath _) (CR.rep ξ)) k l →
      (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport k → ζ ∈ S₀) →
      IntegrableOn (fun ζ => ‖Θ ζ‖ ^ 2) (verticalStrip 0 1) →
      -- the spinors
      (∀ j, D.field.IsEdgeSpinor D.u D.v D.domain D.region D.σ D.form D.spinor D.radius D.foot Ψ u ℓ
        (C j) X k θ j (W' (some j)) (N (some j))) →
      IsTestField univ (W' none) → IsTestField univ (N none) →
      (∀ t y, imQ (D.v t y) * N none t y = N none t y * imQ (direction D.field.isFrame D.u y)) →
      (∀ t y, D.σ t y = 0 → W' none t y ≠ 0 ∨ N none t y ≠ 0 → ∃ ζ ∈ S₁,
        ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y)) →
      (∀ Z : Set (ℝ × M), IsClosed Z → Z ⊆ D.domain → IsDualValue D.field.isFrame D.u D.v D.σ D.form
        D.spinor D.radius D.foot (curveRegion D.σ D.radius D.foot Z) (W' none) (N none) 0) →
      (∀ ζ : ℂ, ε - D.μ + c₁ * ζ.re ∈ Ioo ε (1 - ε) → (∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ interior D.domain) →
        F.IsTupleForm ε D.μ D.field.frame D.σ Ψ u ζ ((1 - θ ζ.re - θ (1 - ζ.re)) • k (ζ.re, ζ.im))
          fun p h => h * W' none p.1 p.2) →
      -- the normal fields
      (∀ i, D.IsFormField Ψ (G' i) (f' i) S₁ (ψ i) (N' i)) →
      (∀ i, D.IsDualField (G' i) (f' i) (κ' i) (s i)) →
      (∀ j t y, D.σ t y = 0 → W' j t y ≠ 0 → (t, y) ∈ D.region) ∧
        IsDualValue D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot
          (curveRegion D.σ D.radius D.foot D.region) (fun t y => ∑ j, W' j t y)
          (fun t y => ∑ i, r i • s i t y) (∑ i, |r i| * κ' i +
            √(g * (K₁ ^ 2 * ∫ ζ in verticalStrip 0 1, ‖Θ ζ‖ ^ 2) + ∑ j, C j * √D.μ)) := by
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  obtain ⟨K₁, hK₁⟩ := F.exists_norm_le_of_isTupleForm hD hε hF h hhol hξ
  refine ⟨|K₁|, ?_⟩
  intro ℓ₀ E S₀ k l θ J _ ψ r t D C W' N G' f' N' s κ' c₁ S₁ Θ hℓ₀ hn hθ hμε hμℓ haB hS₀ hSE hE hk
    hkS hint hW₂ hW₁ hN₁ hNv₁ hS₁ hWN₁ hWk hN' hs
  have hS := D.isDiscSection.isCurveSetting
  have hμ' : D.μ ∈ Ioc 0 (ε / 2) := ⟨D.pos, hμε⟩
  have hc₁ : 0 < c₁ := by linarith [hε.2, D.pos]
  have hμ₁ : 0 < D.μ / c₁ := div_pos D.pos hc₁
  have hμ₂ : 0 < √(2 * D.μ) := Real.sqrt_pos.2 (by linarith [D.pos])
  have hμc : c₁ * (D.μ / c₁) = D.μ := mul_div_cancel₀ _ hc₁.ne'
  have hℓ₀1 : ℓ₀ ≤ 1 := hℓ₀.2.trans hℓ1
  have hZ : D.region ⊆ D.domain := D.region_subset.trans interior_subset
  have hσ := (D.page_props hd hε hF haB).1
  have hE' (ζ : ℂ) (hζE : ζ ∈ E) (hζ : ε - D.μ + c₁ * ζ.re ∈ Ioo ε (1 - ε)) :=
    (hE ζ hζE hζ).imp_right fun h s hs => (h s hs).imp_right fun h => D.region_subset h
  have hS₁' (t : ℝ) (y : M) (ht : ∃ ζ ∈ S₁, ∃ s ∈ points (stripForm u (ζ.re, ζ.im)),
      F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y)) : (t, y) ∈ D.region := by
    obtain ⟨ζ, hζ, s, hs, h1⟩ := ht
    exact h1 ▸ ((hE ζ (interior_subset (hSE hζ.1)) (by
      constructor <;> nlinarith [hζ.2.1, hζ.2.2])).2 s hs).2
  -- the sum of the spinors
  have hW (j : Option (Fin g ⊕ Fin g)) : IsTestField univ (W' j) := by
    cases j with
    | none => exact hW₁
    | some j => exact (hW₂ j).isTestField
  have hN (j : Option (Fin g ⊕ Fin g)) : IsTestField univ (N j) := by
    cases j with
    | none => exact hN₁
    | some j => exact (hW₂ j).isTestField_value
  have hNv (j : Option (Fin g ⊕ Fin g)) (t : ℝ) (y : M) :
      imQ (D.v t y) * N j t y = N j t y * imQ (direction D.field.isFrame D.u y) := by
    cases j with
    | none => exact hNv₁ t y
    | some j => exact (hW₂ j).imQ_mul t y
  have h0 (j : Option (Fin g ⊕ Fin g)) (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hy : (t, y) ∉ D.region) :
      W' j t y = 0 ∧ N j t y = 0 := by
    cases j with
    | none =>
      by_contra h
      exact hy (hS₁' t y (hS₁ t y h0 (not_and_or.1 h)))
    | some j => exact (hW₂ j).eq_zero t y h0 hy
  have hWN : ∀ Z : Set (ℝ × M), IsClosed Z → Z ⊆ D.domain → IsDualValue D.field.isFrame D.u D.v D.σ
      D.form D.spinor D.radius D.foot (curveRegion D.σ D.radius D.foot Z) (fun t y => ∑ j, W' j t y)
        (fun t y => ∑ j, N j t y) 0 := by
    intro Z hZc hZΩ
    have h1 := hS.isDualValue_sum (Z := fun _ => D.region) (fun _ => ⟨D.isClosed_region, hZ⟩) hW hN
      h0 (δ := fun _ => 0) (Ω₀ := curveRegion D.σ D.radius D.foot Z)
      (fun | none => hWN₁ Z hZc hZΩ | some j => (hW₂ j).isDualValue Z hZc hZΩ)
    rwa [Finset.sum_const_zero] at h1
  set x₁ := D.μ / c₁ + √(2 * D.μ) with hx₁
  let O : Set ℂ := interior E ∩ {ζ | ζ.re ∈ Ioo x₁ (1 - x₁)}
  have hO (ζ : ℂ) (hζ : ζ ∈ O) : ε - D.μ + c₁ * ζ.re ∈ Ioo ε (1 - ε) := by
    constructor <;> nlinarith [hζ.2.1, hζ.2.2]
  have hNl := F.isTupleForm_of_isDualValue hε hF ha hb hu h hsm hhol hξ hca hz hμ' hS hσ hk
    (.sum hW) (.sum hN) hWN (O := O) (isOpen_interior.inter (isOpen_Ioo.preimage continuous_re))
    (fun ζ hζ => ⟨hO ζ hζ, hE' ζ (interior_subset hζ.1) (hO ζ hζ)⟩) fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hE' ζ (interior_subset hζ.1) (hO ζ hζ)
      simpa only [Fintype.sum_option] using isTupleForm_sum hW₂ hθ hXq D.pos hε.2 hζ.2.1.le
        (by linarith [hζ.2.2]) (hO ζ hζ) h1 (fun s hs => (h2 s hs).2) (hWk ζ (hO ζ hζ) h2)
  -- the difference of the normal fields
  let E' (t : ℝ) (y : M) : ℍ[ℝ] := ∑ j, N j t y - ∑ i, r i • N' i t y
  have hE'l (ζ : ℂ) (hζ : ζ ∈ O) :
      F.IsTupleForm ε D.μ D.field.frame D.σ Ψ u ζ (Θ ζ) fun p h => ‖h‖ ^ 2 • E' p.1 p.2 := by
    intro φ hφ c' r' hc hq s' G p h0 b h' w' hh hw
    have h1 := hNl ζ hζ φ hφ c' r' hc hq h0 b h' w' hh hw
    have h2 (i : J) := (hN' i).isTupleForm ζ (hO ζ hζ)
      (hE' ζ (interior_subset hζ.1) (hO ζ hζ)).2 φ hφ c' r' hc hq h0 b h' w' hh hw
    simp only [real_inner_smul_left] at h1 h2 ⊢
    simp only [E', Θ, inner_sub_left, sum_inner, real_inner_smul_left, mul_sub, Finset.mul_sum,
      mul_left_comm (‖h'‖ ^ 2) (r _), sub_apply, sum_apply, smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← sum_inner, h1]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ (h2 i))
  have hN's : IsTestField univ fun t y => ∑ i, r i • N' i t y :=
    .sum fun i => (hN' i).isTestField.smul (r i)
  have hE't : IsTestField univ E' := (IsTestField.sum hN).sub hN's
  have hle : curveIntegral D.field.frame D.σ D.foot (fun t y => ‖E' t y‖ ^ 2) ≤
      g * (|K₁| ^ 2 * ∫ ζ in verticalStrip 0 1, ‖Θ ζ‖ ^ 2) + ∑ j, C j * √D.μ := by
    refine (curveIntegral_edges_le F hε hF ha hb hu h hhol hξ hca hz hμ' hS hσ D.page_notMem hPc hX
      hℓ1 hℓ₀ hμℓ hXq hn hS₀ hSE hE' (D := tsupport k) hkS (fun j => (hW₂ j).isEdgePart)
      (w₁ := fun t y => N none t y - ∑ i, r i • N' i t y) (fun t y h0 hy => ?_) hE't (fun t y => ?_)
      (f₀ := fun ζ => |K₁| * ‖Θ ζ‖) ?_ fun ζ hζE hζ φ hφ c' r' hc hq h' hh' => ?_).trans_eq ?_
    · by_cases h1 : N none t y = 0
      · obtain ⟨i, hi⟩ : ∃ i, N' i t y ≠ 0 := by
          by_contra! h
          exact hy (by simp [h1, h])
        obtain ⟨ζ, hζ, h2⟩ := (hN' i).exists_eq t y h0 hi
        exact ⟨ζ, hζ.1, hζ.2, h2⟩
      · obtain ⟨ζ, hζ, h2⟩ := hS₁ t y h0 (.inr h1)
        exact ⟨ζ, hζ.1, hζ.2, h2⟩
    · simp only [E', Fintype.sum_option]
      abel
    · simp only [mul_pow]
      exact hint.const_mul _
    · have hζO : ζ ∈ O := ⟨hζE, hζ⟩
      obtain ⟨t', k1, -⟩ := exists_points_eq_cons_coordinate hq rfl
      obtain ⟨k2, k3⟩ := (hE' ζ (interior_subset hζE) (hO ζ hζO)).2 _
        (k1 ▸ Multiset.mem_cons_self _ _)
      have k4 := hK₁ hμ' hS ζ (hO ζ hζO) _ _ (hE'l ζ hζO) φ hφ c' r' hc hq k2 k3 
        ((eventually_page F hε hF' D.pos (hO ζ hζO) hφ hc hq isOpen_interior k2 k3).2.mono
          fun ζ' ⟨l1, _, l2, l3, l4⟩ => (hσ ζ' l1 _ l2 l3 l4).1)
        (hσ ζ (hO ζ hζO) _ (k1 ▸ Multiset.mem_cons_self _ _) k2 k3).2 h' hh' ?_
      · obtain h0 | h0 := (norm_nonneg h').eq_or_lt
        · rw [← h0, mul_zero]
          positivity
        · rw [norm_smul, norm_pow, norm_norm] at k4
          refine le_of_mul_le_mul_left ?_ h0
          nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K₁)
            (mul_nonneg h0.le (norm_nonneg (Θ ζ)))]
      · simp only [E', mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, Finset.mul_sum,
          Finset.sum_mul, hNv, (hN' _).imQ_mul]
    · simp only [mul_pow, integral_const_mul]
  have hN'0 (i : J) (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hy : N' i t y ≠ 0) : (t, y) ∈ D.region :=
    hS₁' t y ((hN' i).exists_eq t y h0 hy)
  have hE'0 (t : ℝ) (y : M) (h1 : D.σ t y = 0) (hy : (t, y) ∉ D.region) : E' t y = 0 := by
    simp [E', (h0 _ t y h1 hy).2, not_imp_comm.1 (hN'0 _ t y h1) hy]
  have hE'd : IsDualValue D.field.isFrame D.u D.v D.σ D.form D.spinor D.radius D.foot
      (curveRegion D.σ D.radius D.foot D.region) (fun _ _ => 0) (fun t y => (-1 : ℝ) • E' t y)
        √(g * (|K₁| ^ 2 * ∫ ζ in verticalStrip 0 1, ‖Θ ζ‖ ^ 2) + ∑ j, C j * √D.μ) := by
    intro η w' e1 e2 e3 e4 e5
    simp only [inner_zero_left, sub_zero]
    refine ((hE't.smul (-1)).isCompactPath.abs_curveIntegral_inner_le
      (contMDiff_direction _ _ hS.contMDiff_field hS.field_ne_zero)
      (fun y => dotProduct_direction_self _ _ (hS.field_ne_zero y)) hS.contMDiff
      hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
      hS.exists_norm_le D.isClosed_region hZ e1.isCompactPath
      (fun t y h0 hy => not_imp_comm.1 (hE'0 t y h0) (right_ne_zero_of_smul hy))
      fun t y h0 hy => mem_of_isTestField_spread hS.isRetraction e2 h0 hy).trans ?_
    simp only [norm_smul, norm_neg, norm_one, one_mul]
    gcongr
  have h1 := hS.isDualValue_sum (ι := Option (Option J)) (Z := fun _ => D.region)
    (fun _ => ⟨D.isClosed_region, hZ⟩)
    (w := fun j => j.elim (fun t y => ∑ j, W' j t y) fun _ _ _ => 0)
    (s := fun j => j.elim (fun t y => ∑ j, N j t y) fun j =>
      j.elim (fun t y => (-1 : ℝ) • E' t y) fun i t y => r i • (s i t y - N' i t y))
    (δ := fun j => j.elim 0 fun j => j.elim
      √(g * (|K₁| ^ 2 * ∫ ζ in verticalStrip 0 1, ‖Θ ζ‖ ^ 2) + ∑ j, C j * √D.μ)
        fun i => |r i| * κ' i) (Ω₀ := curveRegion D.σ D.radius D.foot D.region)
    (fun
      | none => .sum hW
      | some _ => ⟨contMDiff_const, HasCompactSupport.zero, subset_univ _⟩)
    (fun
      | none => .sum hN
      | some none => hE't.smul (-1)
      | some (some i) => ((hs i).isTestField.sub (hN' i).isTestField).smul (r i))
    (fun
      | none => fun t y h1 hy => ⟨Finset.sum_eq_zero fun j _ => (h0 j t y h1 hy).1,
        Finset.sum_eq_zero fun j _ => (h0 j t y h1 hy).2⟩
      | some none => fun t y h1 hy => ⟨rfl, by simp [hE'0 t y h1 hy]⟩
      | some (some i) => fun t y h1 hy => ⟨rfl, by
        simp [not_imp_comm.1 (hN'0 i t y h1) hy, not_imp_comm.1 ((hs i).mem_region t y h1) hy]⟩)
    (fun
      | none => hWN D.region D.isClosed_region hZ
      | some none => hE'd
      | some (some i) => (hN' i).isDualValue_sub (hs i) (hN'0 i) (r i))
  refine ⟨fun j t y h2 hy => not_imp_comm.1 (fun h => (h0 j t y h2 h).1) hy, ?_⟩
  convert h1 using 1
  · funext t y
    simp [Fintype.sum_option (α := Option J), Fintype.sum_option (α := J)]
  · funext t y
    simp only [Fintype.sum_option (α := Option J), Fintype.sum_option (α := J), Option.elim_none,
      Option.elim_some, E', neg_one_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  · simp [Fintype.sum_option (α := Option J), Fintype.sum_option (α := J), add_comm]

end Setting

set_option maxHeartbeats 400000 in
/-- **Density for the adjoint**: normal fields in the pages are nearly values of the adjoint of the
linearised equation of the surface of a disc, up to clocks that see the kernel of the linearised
equation of the disc. -/
theorem PlugField.hasDenseDuals (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    -- the disc
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    -- its edges
    {w d K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d) (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁)
    (hb₁ : b₁ + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1)
    (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {C : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(f j (z.im, z.re)).im| ≤ δ / 2 ∧
        ‖fderiv ℝ (fun z : ℂ => f j (z.im, z.re)) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)))
    -- the clocks
    {m : ℕ} {φ : Fin m → OpenPartialHomeomorph S ℂ} {c' : Fin m → ℂ} {r : Fin m → ℝ}
    (hφ : ∀ i, φ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall (c' i) (r i) ⊆ (φ i).target)
    {f' : Fin m → ℂ → ℂ} (hf' : ∀ i, IsPlaneTest {ζ ∈ verticalStrip 0 1 |
      stripForm u (ζ.re, ζ.im) ∈ onePoint (φ i) (c' i) (r i) g ∧
        (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
        c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))} (f' i))
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ, ⟪f' i ζ, pointVelocity Φ (φ i) (c' i) (r i) ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im))
        (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0) :
    HasDenseDuals F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im))
      (fun j z => f j (z.im, z.re)) (fun i x => (x.1, (φ i).symm (c' i +
        coordinate (φ i) (c' i) (r i) (stripForm u (x.1.re, x.1.im)) + x.2))) f' := by
  classical
  intro N₀ G₀ J₀ f₀ hG hf₀ hfG δ' hδ'
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  have hca (i : Fin g) : c.symm 0 ∉ range (a i) ∪ range (b i) := by
    have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 := ⟨0, by simp, rfl⟩
    rintro (h2 | h2)
    · exact disjoint_left.1 (hD.disjoint_lower i) h2 h1
    · exact disjoint_left.1 (hD.disjoint_upper i) h2 h1
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hfδ (j : Fin g ⊕ Fin g) (s r : ℝ) (hr : r ∈ Ico 0 ℓ) : |(f j (s, r)).im| < δ := by
    obtain rfl | h0 := hr.1.eq_or_lt
    · rwa [(hf j).1.im_eq_zero, abs_zero]
    · exact ((hf j).2 ⟨r, s⟩ ⟨h0, hr.2⟩).1.trans_lt (half_lt_self hδ)
  have hPc (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ) : P j z ≠ c.symm 0 :=
    fun h => (hP j).2.2 z hz ⟨0, by simp, h.symm⟩
  obtain ⟨Z, hZ, hZq, hpages⟩ := exists_pages F ha hb hu hhol hca
  -- the forms
  obtain ⟨ψ₀, hψ₀, hψ₀c, hψ₀s, hψ₀N⟩ := hG.exists_tupleForm F hε hF h hhol hξ hf₀ hfG
  have hψ (i : Fin m) := continuous_clockForm h hξ (hφ i).1 (hφ i).2 (hf' i)
    fun ζ hζ => ⟨hζ.1, hζ.2.1⟩
  obtain ⟨K₁, hK₁⟩ := exists_isDualValue_sum (H := H) (ν := ν) (K := K) (κ := κ) (a₀ := a₀)
    (a₁ := a₁) (b₁ := b₁) (X := fun j z => f j (z.im, z.re)) F hD (by linarith) hε hF hu h hsm hhol
    hξ hca hz hPc (fun j z hz => hfδ j z.im z.re (Ioo_subset_Ico_self hz)) hℓ1
    fun j z hz => hfq j z.im z.re (Ioo_subset_Ico_self hz)
  obtain ⟨c₀, k, l, hkl, hkZ, hle⟩ := exists_isAdjointTest_sub_le hp hp'
    isAlmostComplexPath_complexStructurePath h hΦ hsm hends hξ
    (ψ := fun i => clockForm Φ ξ (φ i) (c' i) (r i) (f' i)) (fun i => ⟨(hψ i).1, (hψ i).2.1⟩)
    (fun η hη hi => hker η hη fun i => (integral_clockForm (fun ζ hζ =>
      image_eq_zero_of_notMem_tsupport fun h1 => hζ ((hf' i).tsupport_subset h1).1) _).symm.trans
        (hi i))
    hZ hψ₀ hψ₀c (ε := δ' ^ 2 / (8 * (g + 1) * (K₁ ^ 2 + 1)))
    (by positivity)
  choose ℓ' hℓ' hn hedge using fun j => exists_isEdgeSpinor F hε hF ha hb hu h hsm hξ hw hd hK hκ hℓ
    hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1 j (hP j).1 (hP j).2.1 (hP j).2.2 (hf j).1 (hf j).2
    fun s r hr => (hfq j s r hr _).2 ⟨j, rfl, rfl⟩
  -- the distance from the edges
  set S₁ : Set ℂ := {ζ | (ζ.re, ζ.im) ∈ tsupport k} with hS₁
  set S₂ : Set ℂ := (fun z => (G₀ (z, 0)).1) '' tsupport f₀ ∪ ⋃ i, tsupport (f' i) with hS₂
  have hS₁c : IsCompact S₁ := equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage
    hkl.hasCompactSupport.isCompact
  have hS₂c : IsCompact S₂ := (hf₀.hasCompactSupport.isCompact.image_of_continuousOn
    (continuous_fst.comp_continuousOn (hG.contMDiffOn.continuousOn.comp (by fun_prop)
      hf₀.tsupport_subset))).union (isCompact_iUnion fun i => (hf' i).hasCompactSupport.isCompact)
  have hS₂q : ∀ ζ ∈ S₂, ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)) := by
    rintro ζ (⟨z, hz, rfl⟩ | hζ)
    · exact hfG z hz
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hζ
      exact ((hf' i).tsupport_subset hi).imp_right And.right
  obtain ⟨ρ₀, hρ₀, hS₂ρ⟩ := hS₂c.exists_forall_le' (f := fun ζ => min ζ.re (1 - ζ.re)) (a := 0)
    (by fun_prop) fun ζ hζ => lt_min (hS₂q ζ hζ).1.1 (sub_pos.2 (hS₂q ζ hζ).1.2)
  obtain ⟨ℓ₀, ⟨hℓ₀, hℓ₀ρ⟩, hℓ₀'⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min hℓ hρ₀))).and
    (eventually_all.2 fun j => Ioc_mem_nhdsGT (hℓ' j).1)).exists
  obtain ⟨hℓ₀ℓ, hℓ₀ρ⟩ := le_min_iff.1 hℓ₀ρ
  have hℓ₀1 : ℓ₀ ≤ 1 := hℓ₀ℓ.trans hℓ1
  obtain ⟨θ, hθ, hθ1, hθ0⟩ := exists_edgeCutoff hℓ₀
  choose C₁ α₁ μ₁ hμ₁ hedge' using fun j => hedge j hkl.contDiff hkl.hasCompactSupport
    (fun t v hv => hkl.apply_eq_zero t v hv) hθ fun t ht => hθ0 t (by linarith [(hℓ₀' j).2])
  -- the pages
  obtain ⟨E, hSE, hEq, r₁, hr₁, hEw⟩ := hpages _ (hS₁c.union hS₂c) (by
    rintro ζ (hζ | hζ) h1
    · exact notMem_tsupport_iff_eventuallyEq.2 (hkZ _ h1) hζ
    · exact hZq _ h1 (hS₂q ζ hζ).2)
  obtain ⟨hk₁, hk₁c, hk₁s⟩ := cutoff_smul hℓ₀1 hθ hθ1 hθ0 hkl.contDiff hkl.hasCompactSupport
  have hg (ζ : ℂ) (hζ : ζ ∈ E ∩ {ζ | ζ.re ∈ Ioo (ℓ₀ / 16) (1 - ℓ₀ / 16)}) : ζ ∈ verticalStrip 0 1 :=
    ⟨by linarith [hζ.2.1], by linarith [hζ.2.2]⟩
  have hnarrow {μ : ℝ} (hμ : 0 ≤ μ) (h1 : μ ≤ ℓ₀ / 64) {t : ℝ}
      (ht : t ∈ Ioo (ℓ₀ / 16) (1 - ℓ₀ / 16)) : ε - μ + (1 - 2 * ε + 2 * μ) * t ∈ Ioo ε (1 - ε) := by
    have := hε.2
    constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨C₂, hpage⟩ := exists_pageConormal_le F hD hε hF hu h hsm hhol hξ hca hz hk₁ hk₁c
    (A' := E ∩ {ζ | ζ.re ∈ Ioo (ℓ₀ / 16) (1 - ℓ₀ / 16)}) (μ₂ := min (ε / 2) (ℓ₀ / 64))
    (fun μ hμ => by
      obtain ⟨h1, h2⟩ := le_min_iff.1 hμ.2
      exact ⟨⟨hμ.1, h1⟩, fun ζ hζ => hnarrow hμ.1 h2 hζ.2⟩)
    (fun ζ hζ => ⟨hg ζ hζ, hEq ζ hζ.1 (hg ζ hζ)⟩) (fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hk₁s _ hζ
      exact mem_interior_iff_mem_nhds.2 (inter_mem (mem_interior_iff_mem_nhds.1 (hSE (.inl h1)))
        ((isOpen_Ioo.preimage continuous_re).mem_nhds ⟨by linarith [h2.1], by linarith [h2.2]⟩)))
  -- the numbers
  obtain ⟨μ₀, ⟨hμ₀, hμ₀2⟩, hμ₀1, hμ₀3, hμ₀4⟩ : ∃ μ₀ : ℝ, μ₀ ∈ Ioc 0 (min (ε / 2) (ℓ₀ / 64)) ∧
      (∀ j, μ₀ ∈ Ioc 0 (μ₁ j)) ∧ √(2 * μ₀) + 4 * μ₀ < ℓ₀ / 8 ∧
        (∑ j, |C₁ j|) * √μ₀ < δ' ^ 2 / 8 := by
    have h1 : ContinuousWithinAt (fun μ : ℝ => √(2 * μ) + 4 * μ) (Ioi 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    have h2 : ContinuousWithinAt (fun μ : ℝ => (∑ j, |C₁ j|) * √μ) (Ioi 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    exact ((eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min (half_pos hε.1) (by positivity)))).and
      ((eventually_all.2 fun j => Ioc_mem_nhdsGT (hμ₁ j)).and
        ((h1.eventually_lt_const (by simpa using by positivity)).and
          (h2.eventually_lt_const (by simpa using by positivity))))).exists
  have hα : 0 < ∑ j, |α₁ j| + 1 := by positivity
  obtain ⟨t, ht, htμ, htr, ht1, htα, htδ⟩ : ∃ t > 0, t ≤ μ₀ ∧ t ≤ r₁ ∧ t ≤ 1 ∧
      t ≤ (∑ j, |α₁ j| + 1)⁻¹ ∧ t ≤ δ' / (2 * (∑ i, |c₀ i| + 1)) :=
    ⟨min (min μ₀ r₁) (min 1 (min (∑ j, |α₁ j| + 1)⁻¹ (δ' / (2 * (∑ i, |c₀ i| + 1))))),
      by positivity, by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨√(∑ i, c₀ i ^ 2 + (∑ j : Option (Fin g ⊕ Fin g), |j.elim C₂ fun j => √(|C₁ j|)|) ^ 2), t,
    ht, fun D s₀ s hs₀ hs => ?_⟩
  obtain ⟨hμε, hμℓ⟩ := le_min_iff.1 ((D.le.trans htμ).trans hμ₀2)
  have hμ' : D.μ ∈ Ioc 0 (ε / 2) := ⟨D.pos, hμε⟩
  have hc₁ : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
  have hμc : D.μ / (1 - 2 * ε + 2 * D.μ) ≤ 2 * D.μ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [D.pos]
  have hμ2 : √(2 * D.μ) + 2 * (D.μ / (1 - 2 * ε + 2 * D.μ)) < ℓ₀ / 8 := by
    have : √(2 * D.μ) ≤ √(2 * μ₀) := Real.sqrt_le_sqrt (by linarith [D.le])
    linarith [D.le]
  have hS := D.isDiscSection.isCurveSetting
  have haB : a₀ < D.size := by
    linarith [H.tubeLength_le_core, H.le_radius (d + 1) (by linarith), D.radius_le]
  obtain ⟨hσ, hregion⟩ := D.page_props (by linarith) hε hF haB
  have hE (ζ : ℂ) (hζE : ζ ∈ E) (hζ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε)) :
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ D.region := by
    have h01 : ζ ∈ verticalStrip 0 1 := by
      have h1 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith
      exact ⟨pos_of_mul_pos_right (by linarith [hζ.1, D.pos]) h1.le,
        sub_pos.1 (pos_of_mul_pos_right (by linarith [hζ.2, D.pos]) h1.le)⟩
    obtain ⟨h1, h2⟩ := hEq ζ hζE h01
    refine ⟨h1, fun s hs => ?_⟩
    have h3 : s ≠ c.symm 0 := fun h => h2 (h ▸ hs)
    exact ⟨h3, hregion ζ hζ s hs h3 (htr.trans (hEw ζ hζE h01 s hs _
      (F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hζ, h3⟩).1))⟩
  -- the spinors
  choose W₂ s₂ hW₂ using fun j => hedge' j D.pos (D.le.trans (htμ.trans (hμ₀1 j).2)) D.width_pos
    D.isRaised ((le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (α₁ i))
      (Finset.mem_univ j)).trans ((le_add_of_nonneg_right zero_le_one).trans
        (((le_inv_comm₀ ht hα).1 htα).trans D.inv_le_integral)))) D.radius_le haB D.page_notMem
          D.isDiscSection D.region_subset fun p hp hp' hw => D.mem_region p hp hp' (ht1.trans hw)
  obtain ⟨W₁, N₁, k1, k2, k3, k4, k5, k7, k8, k9⟩ := hpage (μ := D.μ)
    ⟨D.pos, (D.le.trans htμ).trans hμ₀2⟩ hS hσ
      fun ζ hζ s hs => D.region_subset ((hE ζ hζ.1 (hnarrow D.pos.le hμℓ hζ.2)).2 s hs).2
  -- the normal fields
  have hS₂ℓ (ζ : ℂ) (hζ : ζ ∈ S₂) : ζ.re ∈ Icc ℓ₀ (1 - ℓ₀) := by
    obtain ⟨h1, h2⟩ := le_min_iff.1 (hS₂ρ ζ hζ)
    exact ⟨hℓ₀ρ.trans h1, by linarith⟩
  have hS₂' (ζ : ℂ) (hζ : ζ ∈ S₂) : ζ ∈ (S₁ ∪ S₂) ∩ {ζ | ζ.re ∈ Icc (ℓ₀ / 8) (1 - ℓ₀ / 8)} :=
    ⟨.inr hζ, by linarith [(hS₂ℓ ζ hζ).1], by linarith [(hS₂ℓ ζ hζ).2]⟩
  have hS₂E (ζ : ℂ) (hζ : ζ ∈ S₂) : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) ∧
      ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ interior D.domain := by
    have h1 := hnarrow D.pos.le hμℓ (t := ζ.re)
      ⟨by linarith [(hS₂ℓ ζ hζ).1], by linarith [(hS₂ℓ ζ hζ).2]⟩
    exact ⟨h1, fun s hs => ((hE ζ (interior_subset (hSE (.inr hζ))) h1).2 s hs).imp_right
      fun h => D.region_subset h⟩
  obtain ⟨N₀, n1, n2, n3, n4, n5⟩ := hψ₀N hμ' hS hσ fun z hz => by
    obtain ⟨h1, h2⟩ := hS₂E _ (.inl ⟨z, hz, rfl⟩)
    exact ⟨h1, (h2 _ (hG.mem_points z (hf₀.tsupport_subset hz))).2⟩
  have hpt (i : Fin m) (ζ : ℂ) (hζ : ζ ∈ tsupport (f' i)) : (φ i).symm (c' i +
      coordinate (φ i) (c' i) (r i) (stripForm u (ζ.re, ζ.im))) ∈
        points (stripForm u (ζ.re, ζ.im)) := by
    obtain ⟨t', h1, -⟩ := exists_points_eq_cons_coordinate ((hf' i).tsupport_subset hζ).2.1 rfl
    exact h1 ▸ Multiset.mem_cons_self _ _
  choose N' n1' n2' n3' n4' n5' using fun i => F.exists_clockField hε hF h hhol hξ hμ' hS hσ
    (hφ i).1 (hφ i).2 (f := f' i) ⟨(hf' i).contDiff, (hf' i).hasCompactSupport, fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hS₂E ζ (.inr (mem_iUnion.2 ⟨i, hζ⟩))
      refine ⟨h1, ((hf' i).tsupport_subset hζ).2.1, ?_⟩
      simpa only [add_zero] using h2 _ (hpt i ζ hζ)⟩
  -- the value of the adjoint
  let ψ (i : Option (Fin m)) : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ :=
    i.elim ψ₀ fun i => clockForm Φ ξ (φ i) (c' i) (r i) (f' i)
  let r' (i : Option (Fin m)) : ℝ := i.elim 1 fun i => -c₀ i
  have hψ' (i : Option (Fin m)) : Continuous (ψ i) ∧ HasCompactSupport (ψ i) := by
    cases i with
    | none => exact ⟨hψ₀, hψ₀c⟩
    | some i => exact ⟨(hψ i).1, (hψ i).2.1⟩
  obtain ⟨hint, hint'⟩ := integral_form_le (Θ := fun q => l q - ∑ i, r' i • ψ i q)
    (hkl.continuousOn.sub (continuous_finsetSum _ fun i _ =>
      (hψ' i).1.const_smul (r' i)).continuousOn)
    (hkl.hasCompactSupport.isCompact.union (isCompact_iUnion fun i => (hψ' i).2.isCompact))
    (fun q hq => by
      rw [mem_union, not_or, mem_iUnion, not_exists] at hq
      simp [not_imp_comm.1 (fun h => hkl.support_subset h) hq.1,
        fun i => image_eq_zero_of_notMem_tsupport (hq.2 i)]) (hle.trans' (le_of_eq (by
          refine integral_congr_ae (.of_forall fun q => ?_)
          simp only [ψ, r', Fintype.sum_option, Option.elim_none, Option.elim_some, one_smul,
            neg_smul, Finset.sum_neg_distrib]
          congr 2
          abel)))
  have key := hK₁ (ℓ₀ := ℓ₀) (E := E) (S₀ := S₁ ∪ S₂) (k := k) (l := l) (θ := θ)
    (J := Option (Fin m)) (ψ := ψ) (r := r') (D := D) (C := C₁) (W' := fun j => j.elim W₁ W₂)
    (N := fun j => j.elim N₁ s₂) (G' := fun i => i.elim G₀ fun i x => (x.1, (φ i).symm (c' i +
      coordinate (φ i) (c' i) (r i) (stripForm u (x.1.re, x.1.im)) + x.2)))
    (f' := fun i => i.elim f₀ f') (N' := fun i => i.elim N₀ N') (s := fun i => i.elim s₀ s)
    (κ' := fun i => i.elim 0 fun _ => t) ⟨hℓ₀, hℓ₀ℓ⟩
    (fun j z hz => hn j z ⟨hz.1, hz.2.trans_le (hℓ₀' j).2⟩)
    (fun t ht => hθ0 t (by linarith)) hμε hμ2 haB (hS₁c.union hS₂c) hSE hE hkl
    (fun ζ hζ => .inl hζ) hint hW₂ k1 k3 k4 (fun t y h0 hy => by
      by_contra! h1
      obtain ⟨h2, h3⟩ := k5 t y h0 fun ζ hζ => h1 ζ ⟨.inl (hk₁s _ hζ).1, (hk₁s _ hζ).2⟩
      exact hy.elim (· h2) (· h3)) k8 k9
    (fun
      | none =>
        { isTestField := n1
          imQ_mul := n2
          exists_eq := fun t y h0 hN => by
            by_contra! h1
            exact hN (n3 t y h0 fun z hz => h1 _ (hS₂' _ (.inl ⟨z, hz, rfl⟩)) _
              (hG.mem_points z (hf₀.tsupport_subset hz)))
          isTupleForm := n4
          exists_integral_eq := n5 }
      | some i =>
        { isTestField := n1' i
          imQ_mul := n2' i
          exists_eq := fun t y h0 hN => by
            by_contra! h1
            refine hN (n3' i t y h0 fun ζ hζ => ?_)
            simpa only [add_zero] using h1 ζ (hS₂' _ (.inr (mem_iUnion.2 ⟨i, hζ⟩))) _ (hpt i ζ hζ)
          isTupleForm := n4' i
          exists_integral_eq := n5' i })
    (fun
      | none => hs₀
      | some i => hs i)
  obtain ⟨hWZ, hW⟩ := key
  obtain ⟨l1, l2, l3, l4⟩ := sum_spinors hS D.isClosed_region
    (D.region_subset.trans interior_subset) (J := Option (Fin g ⊕ Fin g))
    (W' := fun j => j.elim W₁ W₂) (C := fun j => j.elim C₂ fun j => √(|C₁ j|))
    (fun | none => k1 | some j => (hW₂ j).isTestField)
    (fun | none => k2 | some j => (hW₂ j).isConormal) hWZ
    (fun
      | none => k7
      | some j => ((hW₂ j).curveIntegral_le.trans (le_abs_self _)).trans_eq
        (Real.sq_sqrt (abs_nonneg _)).symm)
  refine ⟨_, c₀, l1, l2, l3, ?_, ?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    exact add_le_add_right l4 _
  · have h1 := error_le hδ' htδ hint' (D.le.trans htμ) hμ₀4.le
    have h2 : (fun t y => ∑ i : Option (Fin m), r' i • (i.elim s₀ s : ℝ → M → ℍ[ℝ]) t y) =
        fun t y => s₀ t y - ∑ i, c₀ i • s i t y := by
      funext t y
      simp only [r', Fintype.sum_option, Option.elim_none, Option.elim_some, one_smul, neg_smul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg]
    rw [h2] at hW
    refine fun η w' e1 e2 e3 e4 e5 => (hW η w' e1 e2 e3 e4 e5).trans
      (mul_le_mul_of_nonneg_right (h1.trans' (add_le_add_left (le_of_eq ?_) _))
        (Real.sqrt_nonneg _))
    simp only [r', Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add,
      abs_neg, Finset.sum_mul]

end SeibergWitten.HeegaardPlug
