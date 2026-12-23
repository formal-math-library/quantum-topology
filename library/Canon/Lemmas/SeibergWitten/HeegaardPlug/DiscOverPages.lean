/-
The surface of a holomorphic disc over the pages: motions of its tuples as normal fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetSpeed
import Canon.Lemmas.SeibergWitten.MovingPath.SolutionMean
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalQuotient

/-!
# The surface of a disc over the pages

Over a part of the strip where the tuples of a holomorphic disc consist of different points, off the
basepoint, the surface of the disc is in the pages. There the motions of the tuples are the normal
fields of the surface, and the linearised equation of the disc is the one of the surface. The bounds
of the norms do not depend on the time.

## Main definitions

* `SeibergWitten.HeegaardPlug.DiscSetting.IsOverPages`: parts of the strip over the pages.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap`: motions as functions on the surface.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isOverPages`: closed parts over the pages.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.exists_field`: motions are normal fields.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.exists_value`: right sides are conormal.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_curveIntegral_value_le`: norms of right sides.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_curveIntegral_motion_le`: norms of motions.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer MeasureTheory
open Metric SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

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

omit [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The time of the pages is a smooth function, away from the short orbit. -/
private theorem exists_contMDiff_time (F : PlugField o ι a b c thin T L) (hT : 6 < T) {r : ℝ}
    (hr : 0 < r) : ∃ τ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ ∧ ∀ q ∈ F.page.source,
      q.2 ∈ Ioo 1 2 → r ≤ ‖F.winding (F.page q)‖ → τ (F.page q) = q.2 := by
  let θ (w : ℂ) : ℝ := 3 / 2 + T / (2 * Real.pi) * (log w).im
  let W (x : M) : ℂ := F.winding x * exp ((-(3 * Real.pi / T) : ℝ) * I)
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ W :=
    (contDiff_id.mul contDiff_const).contMDiff.comp F.contMDiff_winding
  obtain ⟨τ, hτ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
    (t := fun x => {y | r / 2 ≤ (W x).re → y = θ (W x)}) (fun x => by
      by_cases h : r / 2 ≤ (W x).re <;> simp [h, convex_univ]) fun x => by
    by_cases h : r / 2 ≤ (W x).re
    · refine ⟨{x | 0 < (W x).re}, (isOpen_lt continuous_const (continuous_re.comp
        hW.continuous)).mem_nhds ((half_pos hr).trans_le h), fun x => θ (W x),
          fun x hx => ?_, fun _ _ _ => rfl⟩
      have h1 := (contDiffAt_log (n := ∞) (mem_slitPlane_iff.2 (.inl hx))).restrict_scalars ℝ
      exact ((contDiffAt_const.add (contDiffAt_const.mul
        (imCLM.contDiff.contDiffAt.comp _ h1))).contMDiffAt.comp x hW.contMDiffAt).contMDiffWithinAt
    · exact ⟨{x | (W x).re < r / 2}, (isOpen_lt (continuous_re.comp hW.continuous)
        continuous_const).mem_nhds (not_le.1 h), 0, contMDiffOn_const,
          fun y hy h => absurd h hy.not_ge⟩
  refine ⟨τ, τ.contMDiff, fun q hq hq' hrq => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 : |2 * Real.pi / T * (q.2 - 3 / 2)| ≤ Real.pi / 3 := by
    have h2 : |q.2 - 3 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq'.1], by linarith [hq'.2]⟩
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hT0]
    nlinarith [Real.pi_pos]
  have h2 : W (F.page q) = exp ((2 * Real.pi / T * F.height q.1 : ℝ) +
      (2 * Real.pi / T * (q.2 - 3 / 2) : ℝ) * I) := by
    simp only [W, F.winding_page q hq, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h3 : ‖F.winding (F.page q)‖ = Real.exp (2 * Real.pi / T * F.height q.1) := by
    rw [F.winding_page q hq, norm_exp_time]
  refine (hτ (F.page q) ?_).trans ?_
  · rw [h2, exp_add, ← ofReal_exp, re_ofReal_mul, exp_ofReal_mul_I_re, ← h3, ← Real.cos_abs]
    have h4 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
    rw [Real.cos_pi_div_three] at h4
    nlinarith
  · have h4 := abs_le.1 h1
    simp only [θ, h2]
    rw [log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
    simp
    field_simp
    ring

/-- The linearised equation at a product with the real coordinate of the strip. -/
private theorem linearExpr_add_smul {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (ξ : ℝ × ℝ → Fin d → ℂ) {Y : ℝ × ℝ → Fin d → ℂ}
    {q : ℝ × ℝ} (hY : DifferentiableAt ℝ Y q) (m : ℝ) :
    linearExpr Φ J ξ (fun q => (q.1 + m) • Y q) q = (q.1 + m) • linearExpr Φ J ξ Y q + Y q := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 + m) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.add_const m
  simp only [linearExpr, (h1.fun_smul hY.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', map_smul, smul_add, one_smul, zero_smul, add_zero]
  abel

omit [CompactSpace S] in
/-- The point of a disc in a chart. -/
theorem continuousAt_point
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {ζ : ℂ}
    (hζ : ζ ∈ verticalStrip 0 1) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let s (ζ : ℂ) : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
    ContinuousAt s ζ ∧ ∀ᶠ ζ' in 𝓝 ζ, s ζ' ∈ points (stripForm u (ζ'.re, ζ'.im)) := by
  intro s
  have h1 : ContinuousAt (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ :=
    (contMDiffAt_stripForm hhol hζ).continuousAt
  have h2 := (isOpen_onePoint hc).mem_nhds hq
  constructor
  · obtain ⟨t, h3, h4, h5, h6⟩ := exists_points_eq_cons_coordinate hq rfl
    refine (φ.continuousAt_symm ?_).comp (continuousAt_const.add
      (((contMDiffOn_coordinate hφ hc).contMDiffAt h2).continuousAt.comp
        (f := fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) h1))
    rw [coordinate_eq h3 h4 h5 h6, add_sub_cancel]
    exact φ.map_source h4
  · filter_upwards [h1.eventually h2] with ζ' h3
    obtain ⟨t, h4, -⟩ := exists_points_eq_cons_coordinate h3 rfl
    exact h4 ▸ Multiset.mem_cons_self _ _

/-- Over the open part `E` of the strip the surface of the disc `u` is in the pages, away from the
short orbit. -/
structure DiscSetting.IsOverPages
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t)
    (x₁ r : ℝ) (E : Set ℂ) : Prop where
  isOpen : IsOpen E
  le : D.μ ≤ x₁ / 8
  mem_Ioc : D.μ ∈ Ioc 0 (ε / 2)
  isPageSection : IsPageSection F ε D.μ u D.field.frame D.v D.domain D.σ
  mem_Ioo (ζ : ℂ) (hζ : ζ ∈ E) : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε)
  nodup (ζ : ℂ) (hζ : ζ ∈ E) : (points (stripForm u (ζ.re, ζ.im))).Nodup
  mem_region (ζ : ℂ) (hζ : ζ ∈ E) (s : S) (hs : s ∈ points (stripForm u (ζ.re, ζ.im))) :
    s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ D.region ∧
      r ≤ ‖F.winding (F.pageMap (narrowPoint ε D.μ (ζ, s))).2‖

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- The places over the pages are in the strip. -/
theorem DiscSetting.IsOverPages.mem_strip
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) (hε : ε ∈ Ioc 0 (1 / 4)) (ζ : ℂ)
    (hζ : ζ ∈ E) : ζ ∈ verticalStrip 0 1 := by
  have h1 := hE.mem_Ioo ζ hζ
  have h2 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
  exact ⟨pos_of_mul_pos_right (by linarith [h1.1, D.pos]) h2.le,
    sub_pos.1 (pos_of_mul_pos_right (by linarith [h1.2, D.pos]) h2.le)⟩

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- If the handles are small, a closed part of the strip is over the pages. -/
theorem IsDiscPlan.exists_isOverPages
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {A : Set ℂ} (hA : IsClosed A) {x₁ : ℝ} (hx₁ : 0 < x₁) (hA' : ∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))) :
    ∃ (r t : ℝ) (E : Set ℂ), 0 < r ∧ 0 < t ∧ A ⊆ E ∧ ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) f t, D.IsOverPages x₁ r E := by
  obtain ⟨r, E, hr, hE, hAE, hEq⟩ := hP.exists_goodPart hA hx₁ hA'
  have hε := hP.mem_Ioc
  refine ⟨r, min r (min (ε / 2) (x₁ / 8)), E ∩ {ζ | ζ.re ∈ Ioo (x₁ / 2) (1 - x₁ / 2)}, hr, by
    have := hε.1
    positivity, fun ζ hζ => ⟨hAE hζ, by linarith [(hA' ζ hζ).1.1], by linarith [(hA' ζ hζ).1.2]⟩,
    fun D => ?_⟩
  obtain ⟨hμr, hμε, hμx⟩ : D.μ ≤ r ∧ D.μ ≤ ε / 2 ∧ D.μ ≤ x₁ / 8 := by simpa using D.le
  have haB : a₀ < D.size := by
    linarith [H.tubeLength_le_core, H.le_radius (d + 1) (by linarith [hP.two_lt]), D.radius_le,
      hP.add_le, hP.nine_le, hP.lt, hP.add_le_tubeLength]
  obtain ⟨hσ, hregion⟩ := D.isPageSection (by linarith [hP.two_lt]) hε hP.isProductAt haB
  have hnarrow (ζ : ℂ) (hζ : ζ ∈ E ∩ {ζ | ζ.re ∈ Ioo (x₁ / 2) (1 - x₁ / 2)}) :
      ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) := by
    have hc₁ : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
    constructor <;> nlinarith [hζ.2.1, hζ.2.2, D.pos]
  refine ⟨hE.inter (isOpen_Ioo.preimage continuous_re), hμx, ⟨D.pos, hμε⟩, hσ, hnarrow,
    fun ζ hζ => (hEq ζ hζ.1).2.1, fun ζ hζ s hs => ?_⟩
  obtain ⟨h1, h2⟩ := (hEq ζ hζ.1).2.2 s hs
  have h3 := h2 _ (F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hnarrow ζ hζ, h1⟩).1
  exact ⟨h1, hregion ζ (hnarrow ζ hζ) s hs h1 ((min_le_left _ _).trans h3), h3⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace ℂ S]
  [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The only point of a tuple in a disc. -/
private theorem mem_points_of_onePoint {q : SymmetricProductSpace S g}
    {φ : OpenPartialHomeomorph S ℂ} {c' : ℂ} {r : ℝ} (hq : q ∈ onePoint φ c' r g) :
    φ.symm (c' + coordinate φ c' r q) ∈ points q := by
  obtain ⟨t, h1, -⟩ := exists_points_eq_cons_coordinate hq rfl
  exact h1 ▸ Multiset.mem_cons_self _ _

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- The basepoint is not on the curves. -/
theorem IsPlugDiagram.notMem_curves (hD : IsPlugDiagram a b c T) (i : Fin g) :
    c.symm 0 ∉ range (a i) ∪ range (b i) := by
  have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 := ⟨0, by simp, rfl⟩
  rintro (h2 | h2)
  · exact disjoint_left.1 (hD.disjoint_lower i) h2 h1
  · exact disjoint_left.1 (hD.disjoint_upper i) h2 h1

/-- Norms of fields over the pages. Their products with the velocities of the surface are bounded by
a field on the strip. -/
private theorem DiscSetting.IsOverPages.curveIntegral_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {Z : ℝ × ℝ → Fin g → ℂ} (hZ : Continuous Z)
    (hZc : HasCompactSupport Z) (hZs : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Z → ζ ∈ E)
    {s : ℝ → M → ℍ[ℝ]} (hs : IsTestField univ s)
    (hs0 : ∀ t y, D.σ t y = 0 → s t y ≠ 0 → ∃ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Z ∧
      ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y))
    {k : ℝ} (hk : ∀ ζ ∈ E, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ),
      closedBall c' r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ
        (ζ, φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))))
      ∀ h : ℍ[ℝ], mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) =
        tangentVector D.field.frame (p ζ) h →
          ‖s (p ζ).1 (p ζ).2‖ * ‖h‖ ≤ k * ‖Z (ζ.re, ζ.im)‖) :
    curveIntegral D.field.frame D.σ D.foot (fun t y => ‖s t y‖ ^ 2) ≤
      g * k ^ 2 * ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 := by
  have hε := hP.mem_Ioc
  have hc₁ : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
  have hA := equivRealProdCLM.toHomeomorph.isCompact_preimage.2 hZc
  obtain ⟨x₂, hx₂, hA'⟩ := hA.exists_forall_le' (f := fun ζ : ℂ => min ζ.re (1 - ζ.re))
    (a := D.μ / (1 - 2 * ε + 2 * D.μ)) (by fun_prop) fun ζ hζ => by
      have h1 := hE.mem_Ioo ζ (hZs ζ hζ)
      rw [div_lt_iff₀ hc₁, min_mul_of_nonneg _ _ hc₁.le]
      exact lt_min (by linarith [h1.1]) (by linarith [h1.2])
  have hZi : Integrable fun ζ : ℂ => (k * ‖Z (ζ.re, ζ.im)‖) ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (μ := volume) (by fun_prop)
      ((hZc.comp_homeomorph equivRealProdCLM.toHomeomorph).comp_left
        (g := fun v => (k * ‖v‖) ^ 2) (by simp))
  refine (curveIntegral_norm_sq_le F hε hP.isProductAt hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu h hhol hξ hD.notMem_curves hP.isCleanAt hE.mem_Ioc
    D.isDiscSection.isCurveSetting hE.isPageSection hA
    (fun ζ hζ => hE.isOpen.interior_eq.symm ▸ hZs ζ hζ) (E := E)
    (fun ζ hζ _ => ⟨hE.nodup ζ hζ, fun s hs => (hE.mem_region ζ hζ s hs).imp_right
      fun h => D.region_subset h.1⟩) hx₂ hs (f := fun ζ => k * ‖Z (ζ.re, ζ.im)‖) hZi.integrableOn
    (fun ζ hζ _ => hk ζ (interior_subset hζ)) (J := Empty) (U := fun j => j.elim)
    (K := fun j => j.elim) (F' := fun j => j.elim) (h' := fun j => j.elim)
    (h'' := fun j => j.elim) (fun j => j.elim) fun t y h0 hy => .inr ?_).trans ?_
  · obtain ⟨ζ, h1, h2⟩ := hs0 t y h0 hy
    obtain ⟨h3, h4⟩ := le_min_iff.1 (hA' ζ h1)
    exact ⟨ζ, h1, ⟨h3, by linarith⟩, h2⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ g.cast_nonneg
    rw [← integral_const_mul]
    simp only [← mul_pow]
    exact setIntegral_le_integral hZi (.of_forall fun ζ => sq_nonneg _)

/-- **Motions are normal fields** over the pages. -/
theorem DiscSetting.IsOverPages.exists_field (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {X : ℝ × ℝ → Fin g → ℂ}
    (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hXs : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X → ζ ∈ E) : ∃ η w : ℝ → M → ℍ[ℝ],
      IsTestField univ η ∧
      (∀ t y, imQ (D.v t y) * η t y = η t y * imQ (direction D.field.isFrame D.u y)) ∧
      (∀ t y, D.σ t y = 0 → w t y = curveOperator D.field.isFrame D.u D.form D.spinor D.σ
        (normalField D.field.isFrame D.u D.v D.σ D.radius D.foot η) t y) ∧
      (∀ t y, D.σ t y = 0 → η t y ≠ 0 ∨ w t y ≠ 0 → ∃ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X ∧
        ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y)) ∧
      (∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖D.σ p.1 p.2‖ < D.radius →
        (∃ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X ∧ ∃ s ∈ points (stripForm u (ζ.re, ζ.im)),
          F.pageMap (narrowPoint ε D.μ (ζ, s)) = D.foot p) → p ∈ Ω') →
            IsTestField Ω' (spread D.σ D.radius D.foot η)) ∧
      (∀ ζ : ℂ, ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
        let p := F.pageMap (narrowPoint ε D.μ (ζ, s))
        s ≠ c.symm 0 → p ∈ interior D.domain →
          η p.1 p.2 = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im))) ∧
      D.IsValueField Φ ξ E (linearExpr Φ (complexStructurePath _) (CR.rep ξ) X) w := by
  have hε := hP.mem_Ioc
  have hF := hP.isProductAt
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  have hS := D.isDiscSection.isCurveSetting
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  obtain ⟨η, w, k1, k2, k3, k4, k5, k6, k7⟩ := F.exists_pageField hε hF ha hb hu h hhol hξ
    hD.notMem_curves hP.isCleanAt hE.mem_Ioc hS hE.isPageSection hX hXc fun ζ hζ =>
      ⟨hE.mem_Ioo ζ (hXs ζ hζ), hE.nodup ζ (hXs ζ hζ), fun s hs =>
        (hE.mem_region ζ (hXs ζ hζ) s hs).imp_right fun h => D.region_subset h.1⟩
  have k8 (ζ : ℂ) (hζ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε))
      (φ : OpenPartialHomeomorph S ℂ) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (c' : ℂ)
      (r : ℝ) (hc : closedBall c' r ⊆ φ.target)
      (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
      let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
      let p := F.pageMap (narrowPoint ε D.μ (ζ, s))
      s ≠ c.symm 0 → p ∈ interior D.domain →
        η p.1 p.2 = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im)) := by
    intro s p h0 hp
    obtain ⟨v, hv⟩ := surjective_tangentVector (he := D.field.isFrame) (p := p)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun y => F.pageMap (narrowPoint ε D.μ (ζ, φ.symm y)))
          (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
            (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))))
    exact (k7 ζ hζ φ hφ c' r hc hq h0 hp v hv.symm).trans (derivMap_eq_pageMotion_chart F hε hF'
      hS.isNormalSection.contMDiff hζ hφ hq h0 (.inr hv.symm))
  have k9 (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hy : η t y ≠ 0 ∨ w t y ≠ 0) :
      ∃ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X ∧ ∃ s ∈ points (stripForm u (ζ.re, ζ.im)),
        F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y) := by
    by_contra! h1
    obtain ⟨h2, h3⟩ := k5 t y h0 h1
    exact hy.elim (· h2) (· h3)
  refine ⟨η, w, k1, k3, k4, k9, k6, k8, k2, fun t y h0 hy => (k9 t y h0 (.inr hy)).imp fun ζ =>
    And.imp_left (hXs ζ), fun ζ hζ φ hφ c' r hc hq h0 hp h₁ hh₁ => ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hF ha hb hu h hhol hξ hD.notMem_curves
    hP.isCleanAt
  obtain ⟨h1, h₂, h2, h3, -⟩ := hK₀ hE.mem_Ioc hS hE.isPageSection hζ φ hφ c' r hc hq h0 hp
  obtain rfl : h₂ = h₁ := injective_tangentVector D.field.isFrame (h3.symm.trans hh₁)
  have h4 := norm_mul_norm_sub_le F hε hF ha hb hu h hhol hξ hD.notMem_curves hP.isCleanAt
    hE.mem_Ioc hS hE.isPageSection hζ hφ hc hq hX
    (Y := linearExpr Φ (complexStructurePath _) (CR.rep ξ) X)
    (w' := fun _ _ => h₂⁻¹ * pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ
      (linearExpr Φ (complexStructurePath _) (CR.rep ξ) X (ζ.re, ζ.im)))
    k1 (k6 univ fun _ _ _ => mem_univ _) k3 k4 h1 h0 hp (by
      filter_upwards [(eventually_page F hε hF' D.pos hζ hφ hc hq isOpen_interior h0 hp).2]
        with ζ' h4
      exact k8 ζ' h4.1 φ hφ c' r hc h4.2.1 h4.2.2.2.1 h4.2.2.2.2) h₂ h3
        (mul_inv_cancel_left₀ h2 _)
  rw [sub_self, norm_zero, mul_zero] at h4
  have h5 := (mul_eq_zero.1 (h4.antisymm (by positivity))).resolve_right (norm_ne_zero_iff.2 h2)
  rw [sub_eq_zero.1 (norm_eq_zero.1 h5), mul_inv_cancel_left₀ h2]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] [Nonempty S] in
/-- A simple point of a tuple is its only point in a disc. -/
theorem exists_onePoint_chart {q : SymmetricProductSpace S g} (hq : (points q).Nodup) {s : S}
    (hs : s ∈ points q) : ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∃ (c' : ℂ) (r : ℝ),
      closedBall c' r ⊆ φ.target ∧ q ∈ onePoint φ c' r g ∧
        φ.symm (c' + coordinate φ c' r q) = s := by
  obtain ⟨r, hr, h1, h2⟩ := exists_mem_onePoint hq hs (mem_chart_source ℂ s)
  refine ⟨chartAt ℂ s, IsManifold.chart_mem_maximalAtlas s, _, r, h1, h2, ?_⟩
  rw [coordinate_eq_of_mem h2 hs (mem_chart_source ℂ s) (by simpa), sub_self, add_zero,
    (chartAt ℂ s).left_inv (mem_chart_source ℂ s)]

/-- A field on the strip with a given value and small support. -/
private theorem exists_test {E : Set ℂ} (hE : IsOpen E) {ζ : ℂ} (hζ : ζ ∈ E) (v : Fin g → ℂ) :
    ∃ X : ℝ × ℝ → Fin g → ℂ, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X → ζ ∈ E) ∧ X (ζ.re, ζ.im) = v := by
  have h0 (ζ : ℂ) : equivRealProdCLM.symm (ζ.re, ζ.im) = ζ := equivRealProdCLM.symm_apply_apply ζ
  obtain ⟨χ, h1, h2, h3, -, h4⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((hE.preimage equivRealProdCLM.symm.continuous).mem_nhds ((h0 ζ).symm ▸ hζ))
  refine ⟨fun q => χ q • v, h3.smul contDiff_const, h2.smul_right, fun ζ hζ => ?_, ?_⟩
  · exact h0 ζ ▸ h1 (tsupport_smul_subset_left χ _ hζ)
  · simp only [h4, one_smul]

/-- **The motion of a point** over the pages does not depend on the chart. -/
theorem DiscSetting.IsOverPages.pageMotion_eq (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {ζ : ℂ} (hζ : ζ ∈ E)
    {φ φ' : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hc₁ : closedBall c₁ r₁ ⊆ φ.target) (hc₂ : closedBall c₂ r₂ ⊆ φ'.target)
    (hq₁ : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c₁ r₁ g)
    (hq₂ : stripForm u (ζ.re, ζ.im) ∈ onePoint φ' c₂ r₂ g)
    (hs : φ.symm (c₁ + coordinate φ c₁ r₁ (stripForm u (ζ.re, ζ.im))) =
      φ'.symm (c₂ + coordinate φ' c₂ r₂ (stripForm u (ζ.re, ζ.im)))) :
    pageMotion F ε D.μ D.σ Φ u ξ φ c₁ r₁ ζ = pageMotion F ε D.μ D.σ Φ u ξ φ' c₂ r₂ ζ := by
  ext1 v
  obtain ⟨X, h1, h2, h3, h4⟩ := exists_test hE.isOpen hζ v
  obtain ⟨η, w, -, -, -, -, -, h5, -⟩ := hE.exists_field hD hu h hhol hξ hP h1 h2 h3
  obtain ⟨h6, h7, -⟩ := hE.mem_region ζ hζ _ (mem_points_of_onePoint hq₁)
  have h8 := h5 ζ (hE.mem_Ioo ζ hζ) φ hφ c₁ r₁ hc₁ hq₁ h6 (D.region_subset h7)
  rw [hs] at h6 h7 h8
  have h9 := h5 ζ (hE.mem_Ioo ζ hζ) φ' hφ' c₂ r₂ hc₂ hq₂ h6 (D.region_subset h7)
  rw [h4] at h8 h9
  exact h8.symm.trans h9

/-- **Right sides over the pages**: a field along the disc belongs to a conormal spinor along its
surface. -/
theorem DiscSetting.IsOverPages.exists_value (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) (hr : 0 < r) {Y : ℝ × ℝ → Fin g → ℂ}
    (hY : ContDiff ℝ ∞ Y) (hYc : HasCompactSupport Y)
    (hYs : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Y → ζ ∈ E) :
    ∃ s : ℝ → M → ℍ[ℝ], D.IsValueField Φ ξ E Y s := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_contMDiff_time F hD.lt hr
  have hε := hP.mem_Ioc
  set k := 1 - 2 * ε + 2 * D.μ
  have hk : 1 / 2 ≤ k := by linarith [hε.2, D.pos]
  obtain ⟨m, hm⟩ : ∃ m, k * m = ε - D.μ - 2 := ⟨_, mul_div_cancel₀ _ (by linarith)⟩
  obtain ⟨-, w₀, -, -, -, -, -, -, h₀⟩ := hE.exists_field hD hu h hhol hξ hP hY hYc hYs
  have hX₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 + m) • Y q := by fun_prop
  obtain ⟨-, w₁, -, -, -, -, -, -, h₁⟩ := hE.exists_field hD hu h hhol hξ hP hX₁
    (hYc.smul_left (f := fun q : ℝ × ℝ => q.1 + m)) fun ζ hζ =>
      hYs ζ (tsupport_smul_subset_right (fun q : ℝ × ℝ => q.1 + m) Y hζ)
  have hτk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => -(k⁻¹ * τ p.2) :=
    (contDiff_const.mul contDiff_id).neg.contMDiff.comp (hτ.comp contMDiff_snd)
  have h₂ : IsTestField univ fun t y => -(k⁻¹ * τ y) • w₀ t y := ⟨hτk.smul h₀.isTestField.1,
    h₀.isTestField.2.1.smul_left (f := fun p : ℝ × M => -(k⁻¹ * τ p.2)), subset_univ _⟩
  refine ⟨fun t y => w₁ t y - -(k⁻¹ * τ y) • w₀ t y, h₁.isTestField.sub h₂,
    fun t y h0 hy => ?_, fun ζ hζ φ hφ c' r' hc hq h0 hp h' hh' => ?_⟩
  · by_cases hw : w₁ t y = 0
    · exact h₀.exists_eq t y h0 fun h => hy (by rw [hw, h, smul_zero, sub_zero])
    · exact h₁.exists_eq t y h0 hw
  · rw [mul_sub, mul_smul_comm, h₁.mul_eq ζ hζ φ hφ c' r' hc hq h0 hp h' hh',
      h₀.mul_eq ζ hζ φ hφ c' r' hc hq h0 hp h' hh',
      linearExpr_add_smul _ _ _ (hY.differentiable (by simp) _), map_add, map_smul,
      add_sub_right_comm, ← sub_smul, add_eq_right, smul_eq_zero]
    by_cases hζE : ζ ∈ E
    · left
      obtain ⟨-, -, h2⟩ := hE.mem_region ζ hζE _ (mem_points_of_onePoint hq)
      obtain ⟨h3, h4⟩ := F.mem_source_narrowPoint hε (μ := D.μ)
        (x := (ζ, φ.symm (c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im))))) ⟨hζ, h0⟩
      have h5 := hτ' _ h3 ⟨by linarith [h4.1, hε.1], by linarith [h4.2, hε.1]⟩ h2
      have h6 : (narrowPoint ε D.μ (ζ, φ.symm (c' + coordinate φ c' r'
          (stripForm u (ζ.re, ζ.im))))).1.re = ε - D.μ + k * ζ.re := by
        simp [narrowPoint, k]
      refine (congrArg (fun t => ζ.re + m - -(k⁻¹ * t)) h5).trans ?_
      rw [h6]
      field_simp
      linear_combination hm
    · right
      have h1 := notMem_tsupport_iff_eventuallyEq.1 fun h => hζE (hYs ζ h)
      have h2 : fderiv ℝ Y (ζ.re, ζ.im) = 0 := by simpa using h1.fderiv_eq
      simp [linearExpr, h2, h1.eq_of_nhds]

/-- Right sides over the pages are conormal. -/
theorem DiscSetting.IsOverPages.isConormal (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {Y : ℝ × ℝ → Fin g → ℂ} {s : ℝ → M → ℍ[ℝ]}
    (hs : D.IsValueField Φ ξ E Y s) : IsConormal D.field.isFrame D.u D.v D.σ s := by
  intro t y h0 a' b' ha' hb'
  by_cases hy : s t y = 0
  · rw [hy, inner_zero_left]
  obtain ⟨ζ, hζ, s', hs', h1⟩ := hs.exists_eq t y h0 hy
  have hε := hP.mem_Ioc
  have hF := hP.isProductAt
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  have hS := D.isDiscSection.isCurveSetting
  obtain ⟨φ, hφ, c', r', hc, hq, rfl⟩ := exists_onePoint_chart (hE.nodup ζ hζ) hs'
  obtain ⟨h2, h3, -⟩ := hE.mem_region ζ hζ _ hs'
  have h4 := D.region_subset h3
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hF hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu h hhol hξ hD.notMem_curves hP.isCleanAt
  obtain ⟨-, h₁, h5, h6, h7⟩ := hK₀ hE.mem_Ioc hS hE.isPageSection (hE.mem_Ioo ζ hζ) φ hφ c' r' hc
    hq h2 h4
  have h8 := hs.mul_eq ζ (hE.mem_Ioo ζ hζ) φ hφ c' r' hc hq h2 h4 h₁ h6
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  obtain ⟨v, hv⟩ := surjective_tangentVector (he := D.field.isFrame)
    (p := F.pageMap (narrowPoint ε D.μ
      (ζ, φ.symm (c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im))))))
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => F.pageMap (narrowPoint ε D.μ (ζ, φ.symm y)))
      (c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im)))
        (pointVelocity Φ φ c' r' ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (Y (ζ.re, ζ.im))))
  have h9 := derivMap_eq_pageMotion_chart F hε hF' hS.isNormalSection.contMDiff
    (hE.mem_Ioo ζ hζ) hφ hq h2 (.inr hv.symm)
  simp only [h1] at h4 h7 h8 h9
  refine inner_star_normalVector_mul_eq_zero hn (fun y => dotProduct_direction_self D.field.isFrame
    D.u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self hS.isNormalSection (p := (t, y)) h0
      (interior_subset h4) h5 h7 ?_ hb' a'
  rw [h8, ← h9]
  exact hS.isNormalSection.imQ_mul_derivMap hn hS.contMDiff (p := (t, y)) h0 v

/-- The motions over the part `E` of the strip as functions on the surface of the disc: the point
`p` lies over the place `π p`, the motion `X` of the tuples has the normal component `N p X` at `p`,
and the field `Y` along the disc belongs to the spinor `N' p Y`. Other points have the place `2`,
which is not in the strip. -/
structure DiscSetting.IsMotionMap
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t)
    (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g) (ξ : StripSections g p) (E : Set ℂ)
    (π : ℝ × M → ℂ) (N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]) : Prop where
  exists_eq (p : ℝ × M) : (π p ∈ E ∧ ∃ s ∈ points (stripForm u ((π p).re, (π p).im)),
    F.pageMap (narrowPoint ε D.μ (π p, s)) = p) ∨ π p ∉ E ∧ N p = 0 ∧ N' p = 0
  eq_two (p : ℝ × M) (hp : π p ∉ E) : π p = 2
  eq_pageMotion (ζ : ℂ) (hζ : ζ ∈ E) (φ : OpenPartialHomeomorph S ℂ)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (c' : ℂ) (r : ℝ) (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ
      (ζ, φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))))
    π (p ζ) = ζ ∧ N (p ζ) = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ ∧ ∃ h : ℍ[ℝ], h ≠ 0 ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector D.field.frame (p ζ) h ∧
      ∀ Y, h * N' (p ζ) Y = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ Y

/-- **The motions over the pages are functions on the surface.** -/
theorem DiscSetting.IsOverPages.exists_isMotionMap (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) (hr : 0 < r) :
    ∃ (π : ℝ × M → ℂ) (N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]), D.IsMotionMap Φ ξ E π N N' := by
  have hε := hP.mem_Ioc
  have hS := D.isDiscSection.isCurveSetting
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hP.isProductAt hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu h hhol hξ hD.notMem_curves hP.isCleanAt
  have key (p : ℝ × M) : ∃ (z : ℂ) (N N' : (Fin g → ℂ) →L[ℝ] ℍ[ℝ]),
      ((z ∈ E ∧ ∃ s ∈ points (stripForm u (z.re, z.im)),
        F.pageMap (narrowPoint ε D.μ (z, s)) = p) ∨ z ∉ E ∧ N = 0 ∧ N' = 0) ∧ (z ∉ E → z = 2) ∧
      ∀ ζ ∈ E, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ),
        closedBall c' r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let p' (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ
          (ζ, φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))))
        p' ζ = p → z = ζ ∧ N = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ ∧ ∃ h : ℍ[ℝ], h ≠ 0 ∧
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p' ζ (1 : ℂ) =
            tangentVector D.field.frame (p' ζ) h ∧
          ∀ Y, h * N' Y = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ Y := by
    by_cases hp : ∃ ζ ∈ E, ∃ s ∈ points (stripForm u (ζ.re, ζ.im)),
        F.pageMap (narrowPoint ε D.μ (ζ, s)) = p
    · obtain ⟨ζ₀, hζ₀, s₀, hs₀, rfl⟩ := hp
      obtain ⟨φ₀, hφ₀, c₀, r₀, hc₀, hq₀, rfl⟩ := exists_onePoint_chart (hE.nodup ζ₀ hζ₀) hs₀
      obtain ⟨h1, h2, -⟩ := hE.mem_region ζ₀ hζ₀ _ hs₀
      obtain ⟨-, h₀, h3, h4, -⟩ := hK₀ hE.mem_Ioc hS hE.isPageSection (hE.mem_Ioo ζ₀ hζ₀) φ₀ hφ₀ c₀
        r₀ hc₀ hq₀ h1 (D.region_subset h2)
      refine ⟨ζ₀, pageMotion F ε D.μ D.σ Φ u ξ φ₀ c₀ r₀ ζ₀,
        (ContinuousLinearMap.mul ℝ ℍ[ℝ] h₀⁻¹).comp (pageMotion F ε D.μ D.σ Φ u ξ φ₀ c₀ r₀ ζ₀),
          .inl ⟨hζ₀, _, hs₀, rfl⟩, fun h => absurd hζ₀ h, fun ζ hζ φ hφ c' r' hc hq hp' => ?_⟩
      obtain ⟨h5, h6, -⟩ := hE.mem_region ζ hζ _ (mem_points_of_onePoint hq)
      have h7 := F.pageMap_narrowPoint_inj (x := (ζ, _)) (y := (ζ₀, _)) hε ⟨hE.mem_Ioo ζ hζ, h5⟩
        hE.mem_Ioc.1 ⟨hE.mem_Ioo ζ₀ hζ₀, h1⟩ hp'
      obtain rfl : ζ = ζ₀ := congrArg Prod.fst h7
      obtain ⟨-, h', h8, h9, -⟩ := hK₀ hE.mem_Ioc hS hE.isPageSection (hE.mem_Ioo ζ hζ) φ hφ c'
        r' hc hq h5 (D.region_subset h6)
      refine ⟨rfl, hE.pageMotion_eq hD hu h hhol hξ hP hζ hφ₀ hφ hc₀ hc hq₀ hq
        (congrArg Prod.snd h7).symm, h', h8, h9, fun Y => ?_⟩
      obtain ⟨X, k1, k2, k3, k4⟩ := exists_test hE.isOpen hζ Y
      obtain ⟨s, hs⟩ := hE.exists_value hD hu h hhol hξ hP hr k1 k2 k3
      have k5 := hs.mul_eq ζ (hE.mem_Ioo ζ hζ) φ hφ c' r' hc hq h5 (D.region_subset h6) h' h9
      have k6 := hs.mul_eq ζ (hE.mem_Ioo ζ hζ) φ₀ hφ₀ c₀ r₀ hc₀ hq₀ h1 (D.region_subset h2) h₀ h4
      rw [k4] at k5 k6
      rw [← k5]
      refine congrArg (h' * ·) ?_
      change h₀⁻¹ * pageMotion F ε D.μ D.σ Φ u ξ φ₀ c₀ r₀ ζ Y = _
      rw [← k6, inv_mul_cancel_left₀ h3]
      exact congrArg (fun p : ℝ × M => s p.1 p.2) hp'.symm
    · refine ⟨2, 0, 0, .inr ⟨fun h2 => ?_, rfl, rfl⟩, fun _ => rfl,
        fun ζ hζ φ hφ c' r hc hq hp' => ?_⟩
      · have := (hE.mem_strip hε 2 h2).2
        norm_num at this
      · exact absurd ⟨ζ, hζ, _, mem_points_of_onePoint hq, hp'⟩ hp
  choose π N N' h1 h2 h3 using key
  exact ⟨π, N, N', h1, h2, fun ζ hζ φ hφ c' r hc hq => h3 _ ζ hζ φ hφ c' r hc hq rfl⟩

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [Nonempty S] in
/-- The place of a point over the pages. -/
theorem DiscSetting.IsMotionMap.place_eq
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}
    (hm : D.IsMotionMap Φ ξ E π N N') (hE : D.IsOverPages x₁ r E) {ζ : ℂ} (hζ : ζ ∈ E) {s : S}
    (hs : s ∈ points (stripForm u (ζ.re, ζ.im))) :
    π (F.pageMap (narrowPoint ε D.μ (ζ, s))) = ζ := by
  obtain ⟨φ, hφ, c', r', hc, hq, rfl⟩ := exists_onePoint_chart (hE.nodup ζ hζ) hs
  exact (hm.eq_pageMotion ζ hζ φ hφ c' r' hc hq).1

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [Nonempty S] in
/-- The normal field of a motion over the pages. -/
theorem DiscSetting.IsMotionMap.motion_eq
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}
    (hm : D.IsMotionMap Φ ξ E π N N') (hE : D.IsOverPages x₁ r E) {X : ℝ × ℝ → Fin g → ℂ}
    {η : ℝ → M → ℍ[ℝ]} {t : ℝ} {y : M} (hη : η t y ≠ 0 → ∃ ζ ∈ E,
      ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y))
    (hη' : ∀ ζ : ℂ, ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
        let p := F.pageMap (narrowPoint ε D.μ (ζ, s))
        s ≠ c.symm 0 → p ∈ interior D.domain →
          η p.1 p.2 = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im))) :
    η t y = N (t, y) (X ((π (t, y)).re, (π (t, y)).im)) := by
  obtain ⟨hπ, s, hs, hp⟩ | ⟨hπ, hN, -⟩ := hm.exists_eq (t, y)
  · obtain ⟨φ, hφ, c', r', hc, hq, rfl⟩ := exists_onePoint_chart (hE.nodup _ hπ) hs
    obtain ⟨h1, h2, -⟩ := hE.mem_region _ hπ _ hs
    have h3 := (hm.eq_pageMotion _ hπ φ hφ c' r' hc hq).2.1
    have h4 := hη' _ (hE.mem_Ioo _ hπ) φ hφ c' r' hc hq h1 (D.region_subset h2)
    simp only [hp] at h3 h4
    rw [h4, h3]
  · rw [hN]
    by_contra h0
    obtain ⟨ζ, hζ, s, hs, hp⟩ := hη h0
    exact hπ (hp ▸ (hm.place_eq hE hζ hs).symm ▸ hζ)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [Nonempty S] in
/-- The spinor of a right side over the pages. -/
theorem DiscSetting.IsMotionMap.value_eq
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}
    (hm : D.IsMotionMap Φ ξ E π N N') (hE : D.IsOverPages x₁ r E) {Y : ℝ × ℝ → Fin g → ℂ}
    {s : ℝ → M → ℍ[ℝ]} (hs : D.IsValueField Φ ξ E Y s) {t : ℝ} {y : M} (h0 : D.σ t y = 0) :
    s t y = N' (t, y) (Y ((π (t, y)).re, (π (t, y)).im)) := by
  obtain ⟨hπ, s', hs', hp⟩ | ⟨hπ, -, hN⟩ := hm.exists_eq (t, y)
  · obtain ⟨φ, hφ, c', r', hc, hq, rfl⟩ := exists_onePoint_chart (hE.nodup _ hπ) hs'
    obtain ⟨h1, h2, -⟩ := hE.mem_region _ hπ _ hs'
    obtain ⟨-, -, h', h3, h4, h5⟩ := hm.eq_pageMotion _ hπ φ hφ c' r' hc hq
    have h6 := hs.mul_eq _ (hE.mem_Ioo _ hπ) φ hφ c' r' hc hq h1 (D.region_subset h2) h' h4
    rw [← h5] at h6
    simp only [hp] at h6
    exact mul_left_cancel₀ h3 h6
  · rw [hN]
    by_contra h1
    obtain ⟨ζ, hζ, s', hs', hp⟩ := hs.exists_eq t y h0 h1
    exact hπ (hp ▸ (hm.place_eq hE hζ hs').symm ▸ hζ)

/-- **Motions over the pages are normal fields**, and the linearised equation of the surface at
these fields is the one of the disc. -/
theorem DiscSetting.IsMotionMap.exists_field (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    {X : ℝ × ℝ → Fin g → ℂ} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hXs : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X → ζ ∈ E) : ∃ η w : ℝ → M → ℍ[ℝ],
      IsTestField univ η ∧ IsTestField univ w ∧
      (∀ t y, imQ (D.v t y) * η t y = η t y * imQ (direction D.field.isFrame D.u y)) ∧
      (∀ t y, D.σ t y = 0 → η t y = N (t, y) (X ((π (t, y)).re, (π (t, y)).im)) ∧
        w t y = N' (t, y) (linearExpr Φ (complexStructurePath _) (CR.rep ξ) X
          ((π (t, y)).re, (π (t, y)).im)) ∧
        w t y = curveOperator D.field.isFrame D.u D.form D.spinor D.σ
          (normalField D.field.isFrame D.u D.v D.σ D.radius D.foot η) t y) ∧
      ∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖D.σ p.1 p.2‖ < D.radius →
        ((π (D.foot p)).re, (π (D.foot p)).im) ∈ tsupport X → p ∈ Ω') →
          IsTestField Ω' (spread D.σ D.radius D.foot η) := by
  obtain ⟨η, w, k1, k2, k3, k4, k5, k6, k7⟩ := hE.exists_field hD hu h hhol hξ hP hX hXc hXs
  refine ⟨η, w, k1, k7.isTestField, k2, fun t y h0 => ⟨hm.motion_eq hE (fun h1 =>
    (k4 t y h0 (.inl h1)).imp fun ζ => And.imp_left (hXs ζ)) k6, hm.value_eq hE k7 h0, k3 t y h0⟩,
      fun Ω' hΩ => k5 Ω' fun p hp hp' => hΩ p hp ?_⟩
  obtain ⟨ζ, hζ, s, hs, hps⟩ := hp'
  rwa [← hps, hm.place_eq hE (hXs ζ hζ) hs]

/-- **Right sides over the pages** are conormal spinors along the surface. -/
theorem DiscSetting.IsMotionMap.exists_value (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) (hr : 0 < r) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N N')
    {Y : ℝ × ℝ → Fin g → ℂ} (hY : ContDiff ℝ ∞ Y) (hYc : HasCompactSupport Y)
    (hYs : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Y → ζ ∈ E) : ∃ s : ℝ → M → ℍ[ℝ],
      IsTestField univ s ∧ IsConormal D.field.isFrame D.u D.v D.σ s ∧
      (∀ t y, D.σ t y = 0 → s t y = N' (t, y) (Y ((π (t, y)).re, (π (t, y)).im))) ∧
      ∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖D.σ p.1 p.2‖ < D.radius →
        ((π (D.foot p)).re, (π (D.foot p)).im) ∈ tsupport Y → p ∈ Ω') →
          IsTestField Ω' (spread D.σ D.radius D.foot s) := by
  obtain ⟨s, hs⟩ := hE.exists_value hD hu h hhol hξ hP hr hY hYc hYs
  obtain ⟨η, w, -, -, -, k4, k5⟩ := hm.exists_field hD hu h hhol hξ hP hE hY hYc hYs
  have hS := D.isDiscSection.isCurveSetting
  have hσ := hS.isNormalSection
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  obtain ⟨C₀, hC0, hC⟩ := exists_norm_le_discMap hS.exists_norm_le
  refine ⟨s, hs.isTestField, hE.isConormal hD hu h hhol hξ hP hs, fun t y => hm.value_eq hE hs,
    fun Ω' hΩ => ?_⟩
  have h1 := k5 {p | ‖D.σ p.1 p.2‖ < D.radius → ((π (D.foot p)).re, (π (D.foot p)).im) ∈ tsupport Y}
    fun p _ hp _ => hp
  have h2 (p : ℝ × M) (h0 : D.σ p.1 p.2 = 0)
      (hp : p ∈ tsupport fun p : ℝ × M => spread D.σ D.radius D.foot η p.1 p.2) :
      ((π p).re, (π p).im) ∈ tsupport Y := by
    have h2 := h1.2.2 hp (by rw [h0, norm_zero]; exact hS.isRetraction.pos)
    rwa [hS.isRetraction.eq_self p h0] at h2
  refine isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self
    hS.isRetraction hC0 hC hs.isTestField.1
    (K := {p | D.σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × M => spread D.σ D.radius D.foot η p.1 p.2)
    (h1.2.1.isCompact.inter_left (isClosed_eq hσ.contMDiff.continuous continuous_const))
    (fun p hp => ?_) (fun t y h0 hy => ⟨h0, subset_tsupport _ ?_⟩) fun p hp hp' => hΩ p hp
      (h2 _ hp'.1 hp'.2)
  · obtain ⟨hπ, s', hs', h3⟩ | ⟨hπ, -⟩ := hm.exists_eq p
    · exact hσ.mem_regularSet hn1 hS.dotProduct_self
        (interior_subset (h3 ▸ D.region_subset (hE.mem_region _ hπ s' hs').2.1)) hp.1
    · exact absurd (hYs _ (h2 p hp.1 hp.2)) hπ
  · rw [Function.mem_support, spread_of_eq_zero hS.isRetraction h0, (k4 t y h0).1]
    rw [hm.value_eq hE hs h0] at hy
    obtain ⟨hπ, s', hs', h3⟩ | ⟨-, -, hN⟩ := hm.exists_eq (t, y)
    · obtain ⟨φ, hφ, c', r', hc, hq, rfl⟩ := exists_onePoint_chart (hE.nodup _ hπ) hs'
      obtain ⟨-, h4, h', h5, -, h6⟩ := hm.eq_pageMotion _ hπ φ hφ c' r' hc hq
      simp only [h3] at h4 h6
      rw [h4, ← h6]
      exact mul_ne_zero h5 hy
    · rw [hN] at hy
      exact absurd rfl hy

/-- **Norms of right sides over the pages**, for all times. The bound does not depend on the
distance from the places where points of the tuples come together. -/
theorem IsDiscPlan.exists_curveIntegral_value_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {t x₁ r : ℝ} {E : Set ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) f t}, D.IsOverPages x₁ r E →
      ∀ {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}, D.IsMotionMap Φ ξ E π N N' →
      ∀ {Z : ℝ × ℝ → Fin g → ℂ} {φ : ℝ → M → ℍ[ℝ]}, Continuous Z → HasCompactSupport Z →
        (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Z → ζ ∈ E) → IsTestField univ φ →
        (∀ t y, D.σ t y = 0 → φ t y = N' (t, y) (Z ((π (t, y)).re, (π (t, y)).im))) →
        curveIntegral D.field.frame D.σ D.foot (fun t y => ‖φ t y‖ ^ 2) ≤
          K₀ * ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 := by
  have hε := hP.mem_Ioc
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hP.isProductAt hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu h hhol hξ hD.notMem_curves hP.isCleanAt
  refine ⟨g * K₀ ^ 2, by positivity, fun {t x₁ r E D} hE {π N N'} hm {Z φ} hZ hZc hZs hφ hφZ =>
    hE.curveIntegral_le hD hu h hhol hξ hP hZ hZc hZs hφ (fun t y h0 hy => ?_)
      fun ζ hζ κ hκ c' r hc hq => ?_⟩
  · rw [hφZ t y h0] at hy
    obtain ⟨-, s', hs', hp⟩ | ⟨-, -, hN⟩ := hm.exists_eq (t, y)
    · exact ⟨π (t, y), subset_tsupport Z fun h1 => hy (by rw [h1, map_zero]), s', hs', hp⟩
    · exact absurd (by rw [hN]; rfl) hy
  · intro p h₁ hh₁
    have h1 := hE.mem_region ζ hζ _ (mem_points_of_onePoint hq)
    have h2 := D.region_subset h1.2.1
    have h3 := (hE.isPageSection ζ (hE.mem_Ioo ζ hζ) _ (mem_points_of_onePoint hq) h1.1 h2).1
    obtain ⟨h4, -, h₂, -, h5, h6⟩ := hm.eq_pageMotion ζ hζ κ hκ c' r hc hq
    obtain rfl : h₂ = h₁ := injective_tangentVector D.field.isFrame (h5.symm.trans hh₁)
    refine (congrArg (‖·‖ * ‖h₂‖) (hφZ _ _ h3)).trans_le ?_
    rw [mul_comm, ← norm_mul]
    refine (congrArg norm (h6 _)).trans_le ?_
    have h7 := (hK₀ hE.mem_Ioc D.isDiscSection.isCurveSetting hE.isPageSection (hE.mem_Ioo ζ hζ) κ
      hκ c' r hc hq h1.1 h2).1 (Z (ζ.re, ζ.im))
    simpa only [p, Prod.mk.eta, h4] using h7

/-- **Norms of motions and right sides over the pages**, for all times. -/
theorem IsDiscPlan.exists_curveIntegral_motion_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {A : Set ℂ} (hA : IsClosed A) {x₁ : ℝ} (hx₁ : 0 < x₁) (hA' : ∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))) :
    ∃ K' : ℝ, ∀ {t r : ℝ} {E : Set ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) f t}, D.IsOverPages x₁ r E → 0 < r → A ⊆ E →
      ∀ {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}, D.IsMotionMap Φ ξ E π N N' →
      ∀ {Z : ℝ × ℝ → Fin g → ℂ} {φ : ℝ → M → ℍ[ℝ]}, ContDiff ℝ ∞ Z → HasCompactSupport Z →
        (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Z → ζ ∈ A) →
        ((∀ t y, D.σ t y = 0 → φ t y = N (t, y) (Z ((π (t, y)).re, (π (t, y)).im))) ∨
          ∀ t y, D.σ t y = 0 → φ t y = N' (t, y) (Z ((π (t, y)).re, (π (t, y)).im))) →
        curveIntegral D.field.frame D.σ D.foot (fun t y => ‖φ t y‖ ^ 2) ≤
          K' * ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 := by
  have hε := hP.mem_Ioc
  obtain ⟨K₂, -, hK₂⟩ := hP.exists_curveIntegral_value_le hD hu h hhol hξ
  obtain ⟨K₁, hK₁⟩ := hP.exists_norm_tangent_le hA hx₁ hA'
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hP.isProductAt hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu h hhol hξ hD.notMem_curves hP.isCleanAt
  refine ⟨max (g * (|K₀| * |K₁|) ^ 2) K₂, fun {t r E D} hE hr hAE {π N N'} hm {Z φ} hZ hZc hZs hφ =>
    ?_⟩
  have hS := D.isDiscSection.isCurveSetting
  have hZE (ζ : ℂ) (hζ : (ζ.re, ζ.im) ∈ tsupport Z) : ζ ∈ E := hAE (hZs ζ hζ)
  have hmax {r q : ℝ} (hr : r ≤ q * ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2)
      (hq : q ≤ max (g * (|K₀| * |K₁|) ^ 2) K₂) :
      r ≤ max (g * (|K₀| * |K₁|) ^ 2) K₂ * ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 :=
    hr.trans (mul_le_mul_of_nonneg_right hq (integral_nonneg fun ζ => sq_nonneg _))
  obtain hφ | hφ := hφ
  · obtain ⟨η, w, k1, -, -, k4, -, k6, -⟩ := hE.exists_field hD hu h hhol hξ hP hZ hZc hZE
    rw [hS.curveIntegral_congr (g := fun t y => ‖η t y‖ ^ 2) fun t y h0 => by
      rw [hφ t y h0, hm.motion_eq hE (fun h1 => (k4 t y h0 (.inl h1)).imp fun ζ =>
        And.imp_left (hZE ζ)) k6]]
    refine hmax (hE.curveIntegral_le hD hu h hhol hξ hP hZ.continuous hZc hZE k1
      (fun t y h0 hy => k4 t y h0 (.inl hy)) fun ζ hζ φ hφ c' r hc hq => ?_) (le_max_left _ _)
    intro p h' hh'
    have h1 := hE.mem_region ζ hζ _ (mem_points_of_onePoint hq)
    have h2 := D.region_subset h1.2.1
    have h3 := (hE.isPageSection ζ (hE.mem_Ioo ζ hζ) _ (mem_points_of_onePoint hq) h1.1 h2).2
    have h4 : η (p ζ).1 (p ζ).2 = _ := k6 ζ (hE.mem_Ioo ζ hζ) φ hφ c' r hc hq h1.1 h2
    by_cases hζA : ζ ∈ A
    · obtain ⟨h5, h6⟩ := continuousAt_point hhol (hE.mem_strip hε ζ hζ) hφ hc hq
      have h7 : ‖h'‖ ≤ K₁ := hK₁ ζ hζA D.μ ⟨D.pos.le, by linarith [hE.le]⟩ h5 h6 h' (hh'.trans (by
        simp only [tangentVector, p, h3.self_of_nhds.2]
        rfl))
      have h8 := (hK₀ hE.mem_Ioc hS hE.isPageSection (hE.mem_Ioo ζ hζ) φ hφ c' r hc hq h1.1 h2).1
        (Z (ζ.re, ζ.im))
      rw [h4, mul_right_comm]
      exact mul_le_mul (h8.trans (mul_le_mul_of_nonneg_right (le_abs_self K₀) (norm_nonneg _)))
        (h7.trans (le_abs_self K₁)) (norm_nonneg _) (by positivity)
    · rw [h4, image_eq_zero_of_notMem_tsupport fun h => hζA (hZs ζ h), map_zero, norm_zero,
        zero_mul, norm_zero, mul_zero]
  · obtain ⟨s, hs⟩ := hE.exists_value hD hu h hhol hξ hP hr hZ hZc hZE
    rw [hS.curveIntegral_congr (g := fun t y => ‖s t y‖ ^ 2) fun t y h0 => by
      rw [hφ t y h0, hm.value_eq hE hs h0]]
    exact hmax (hK₂ hE hm hZ.continuous hZc hZE hs.isTestField fun t y => hm.value_eq hE hs)
      (le_max_right _ _)

end SeibergWitten.HeegaardPlug
