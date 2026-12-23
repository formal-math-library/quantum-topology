/-
The coupled equations of a holomorphic curve with a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CutOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledPair
import Canon.Lemmas.SeibergWitten.VortexSurface.Coupling
import Canon.Lemmas.SeibergWitten.VortexSurface.WideLayer
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModeMaps

/-!
# The coupled equations of a curve

The linearised Seiberg-Witten equations near a holomorphic curve and the equation for functions on
the wide strip of the curve are coupled by the modes of these functions. We show that they satisfy
the conditions of `IsCoupledPair`.

## Main definitions

* `SeibergWitten.VortexSurface.borderedGraph`: the values of the first equation.
* `SeibergWitten.VortexSurface.WideCurve.restGraph`: the values of the second one.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isCoupledPair`
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K₁ κ A r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η η₂ : Fin g → ℝ → ℝ} {τ τ₂ : ℂ → ℝ}
  {Z₀ : Set (ℝ × Y)} {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

/-- The values of the formal adjoint of the linearised equations at `(A, φ)`, with the multiples of
the further fields `G i`, in a space `H` of fields. -/
def borderedGraph (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (A φ : ℝ → Y → ℍ[ℝ]) (G : Fin n → ℝ → Y → SpinorPair)
    {H : Type*} (ι : (ℝ → Y → SpinorPair) → H) : Set (H × EuclideanSpace ℝ (Fin n) × H) :=
  {p | ∃ (V : ℝ → Y → SpinorPair) (c : EuclideanSpace ℝ (Fin n)), IsTestField univ V ∧
     p = (ι V, c, ι (borderedHessian he u A φ G V c))}

/-- The values of the operator on the wide strip `[α, β] × ℝ` at smooth functions, with the rest
terms, as paths. -/
def WideCurve.restGraph (X : WideCurve Y g) (α β : ℝ) (p : Fin g → Bool → ℝ) :
    Set (SquarePaths (IntervalFunctions g α β) × SquarePaths (IntervalFunctions g α β) ×
      SquarePaths (IntervalFunctions g α β)) :=
  {x | ∃ a, IsStripTest α β a ∧ IsPlanePath a x.1 ∧
    IsPlanePath (wideOperator X.S X.m X.c a) x.2.1 ∧ IsPlanePath (X.rest p a) x.2.2}

omit [T2Space Y] in
include he in
/-- The norms of sums of test fields, if `ι` preserves their inner products. -/
private theorem norm_add_eq_pathMean {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → H} (hι : ∀ V W, IsTestField univ V → IsTestField univ W →
      ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {U V : ℝ → Y → SpinorPair} (hU : IsTestField univ U) (hV : IsTestField univ V) :
    ‖ι U + ι V‖ = pathMean e fun t y => U t y + V t y := by
  have h1 := hU.isCompactPath.integrable_inner he hU.isCompactPath
  have h2 := hU.isCompactPath.integrable_inner he hV.isCompactPath
  have h3 := hV.isCompactPath.integrable_inner he hV.isCompactPath
  refine (sq_eq_sq₀ (norm_nonneg _) (pathMean_nonneg _)).1 ?_
  rw [pathMean_sq, norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hι _ _ hU hU, hι _ _ hU hV, hι _ _ hV hV]
  have h4 : (∫ p : ℝ × Y, ‖U p.1 p.2 + V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))) =
      ∫ p : ℝ × Y, (⟪U p.1 p.2, U p.1 p.2⟫ + 2 * ⟪U p.1 p.2, V p.1 p.2⟫ +
        ⟪V p.1 p.2, V p.1 p.2⟫) ∂(volume.prod (frameVolume e)) := by
    congr 1
    funext p
    rw [norm_add_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h5 : Integrable (fun p : ℝ × Y => ⟪U p.1 p.2, U p.1 p.2⟫ + 2 * ⟪U p.1 p.2, V p.1 p.2⟫)
    (volume.prod (frameVolume e)) := h1.add (h2.const_mul 2)
  rw [h4, integral_add h5 h3, integral_add h1 (h2.const_mul 2), integral_const_mul]

/-- The norms of further unknowns in mean square and as the supremum. -/
private theorem norm_le_mul_norm (c : EuclideanSpace ℝ (Fin n)) :
    ‖c‖ ≤ (1 + n) * ‖(c : Fin n → ℝ)‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_pi_norm (c : Fin n → ℝ) i) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- A bound for a sum, if one of the numbers is replaced. -/
private theorem add_le_of_add_le {v c c' k l x m N : ℝ} (hN : 1 ≤ N) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hm : 0 ≤ m) (h : v + c' ≤ k * x + (l + 1) * m) (hc : c ≤ N * c') :
    v + c ≤ N * |k| * x + N * (|l| + 1) * m := by
  have h1 := mul_le_mul_of_nonneg_left (h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_abs_self k) hx)
    (mul_le_mul_of_nonneg_right (add_le_add_left (le_abs_self l) 1) hm))) (zero_le_one.trans hN)
  linarith [mul_le_mul_of_nonneg_right hN hv]

/-- A vector `y` is shorter than `x` if its product with `x` is at least its own square. -/
private theorem norm_le_of_sq_le_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (h : ‖y‖ ^ 2 ≤ ⟪y, x⟫) : ‖y‖ ≤ ‖x‖ := by
  rcases (norm_nonneg y).eq_or_lt with h1 | h1
  · rw [← h1]
    exact norm_nonneg x
  · refine le_of_mul_le_mul_left ?_ h1
    rw [← sq]
    exact h.trans (real_inner_le_norm _ _)

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The norms of a function that is cut off, and of what is left. -/
private theorem norm_sq_le_integral {a : ℂ → EuclideanSpace ℂ (Fin g)} {ε : ℝ}
    {x y x' : SquarePaths (IntervalFunctions g α β)} (ha : IsStripTest α β a) (hx : IsPlanePath a x)
    (hy : IsPlanePath (wideOperator X.S X.m X.c a) y) (hx' : IsPlanePath (cutStrip η τ a) x')
    (hc : Continuous (cutStrip η τ a)) (hε : 0 ≤ ε)
    (h : ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z - cutStrip η τ a z‖ ^ 2 ≤ ε ^ 2 *
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator X.S X.m X.c a z‖ ^ 2 + ‖a z‖ ^ 2)) :
    ‖x'‖ ^ 2 ≤ ∫ z, ‖cutStrip η τ a z‖ ^ 2 ∧ ‖x‖ ≤ ‖x'‖ + ε * (‖x‖ + ‖y‖) := by
  constructor
  · have h1 : Integrable fun z => ‖cutStrip η τ a z‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport (hc.norm.pow 2)
        (ha.hasCompactSupport.mono fun z hz h1 => hz (by
          simp [show cutStrip η τ a z = 0 from PiLp.ext fun j => by simp [cutStrip, h1]]))
    rw [hx'.norm_sq_eq hc.aestronglyMeasurable]
    exact setIntegral_le_integral h1 (.of_forall fun z => sq_nonneg _)
  · have h1 : IsPlanePath (fun z => a z - cutStrip η τ a z) (x - x') := by
      have h1 := hx.add (hx'.smul (-1))
      simp only [Pi.smul_apply, neg_smul, one_smul, ← sub_eq_add_neg] at h1
      exact h1
    have h2 : ‖x - x'‖ ≤ ε * (‖x‖ + ‖y‖) := by
      refine le_of_sq_le_sq ?_ (mul_nonneg hε (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [h1.norm_sq_eq (ha.contDiff.continuous.sub hc).aestronglyMeasurable, mul_pow]
      exact h.trans (mul_le_mul_of_nonneg_left (ha.integral_norm_sq_add_le hx hy) (sq_nonneg _))
    have h3 := norm_add_le x' (x - x')
    rw [add_sub_cancel] at h3
    linarith

/-- An error that gets small for large `ρ`. -/
private theorem div_le_of_div_le {C ε ρ : ℝ} (hε : 0 < ε) (hρ : 1 ≤ ρ) (h : C / ε ≤ ρ) :
    C / ρ ≤ ε := by
  rw [div_le_iff₀ (one_pos.trans_le hρ)]
  rwa [div_le_iff₀ hε, mul_comm] at h

/-- A bound for `x`, if a number `x'` near it is bounded in mean square. -/
private theorem norm_le_of_sq_le {x x' y m k c ε : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : 0 ≤ m) (hε : 0 ≤ ε) (hc : c ≤ (ε / 2) ^ 2) (h : x' ^ 2 ≤ k * m ^ 2 + c * x ^ 2)
    (h' : x ≤ x' + ε / 2 * (x + y)) : x ≤ √k * m + ε * (x + y) := by
  have h1 : x' ≤ √k * m + ε / 2 * x := by
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    rw [add_sq, mul_pow, Real.sq_sqrt hk, mul_pow]
    have h2 : 0 ≤ 2 * (√k * m) * (ε / 2 * x) := by positivity
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg x)]
  linarith [mul_nonneg hε hy]

namespace WideCurve

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The rest terms are not cut off. -/
private theorem cutStrip_rest (hη : IsEdgeCutoff p q η) (hτ : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ z = 1)
    (a : ℂ → EuclideanSpace ℂ (Fin g)) : cutStrip η τ (X.rest p a) = X.rest p a := by
  ext z j
  by_cases hz : z.re ∈ Icc (p j false) (p j true) \ Icc 0 1
  · simp [cutStrip, hη.eq_one hz.1, hτ z fun h1 => hz.2 (Ioo_subset_Icc_self h1)]
  · have h0 : z ∉ {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1} := hz
    have h1 : X.rest p a z j = 0 := indicator_of_notMem h0 fun z =>
      X.operator a z j - wideOperator X.S X.m X.c a z j
    simp [cutStrip, h1]

omit [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The rest terms are zero on the strip `[0, 1] × ℝ`. -/
private theorem compLpL_rest {a : ℂ → EuclideanSpace ℂ (Fin g)}
    {b : SquarePaths (IntervalFunctions g α β)} (hb : IsPlanePath (X.rest p a) b) :
    (changeInterval α β 0 1).compLpL 2 volume b = 0 := by
  refine Lp.ext ?_
  filter_upwards [hb, (changeInterval α β 0 1).coeFn_compLpL (p := 2) b,
    Lp.coeFn_zero (IntervalFunctions g 0 1) 2 volume] with t h1 h2 h3
  rw [h2, h3]
  refine Lp.ext ?_
  filter_upwards [coeFn_changeInterval (α := 0) (β := 1) (b t),
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).1 h1),
    ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin g)) 2 (volume.restrict (Icc 0 1))] with s h4 h5 h6 h7
  rw [h4, Pi.zero_apply, h7, Pi.zero_apply]
  by_cases hs : s ∈ Icc α β
  · rw [indicator_of_mem hs, h5 hs]
    ext j
    have h0 : (⟨s, t⟩ : ℂ) ∉ {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1} :=
      fun h => h.2 h6
    exact indicator_of_notMem h0 fun z => X.operator a z j - wideOperator X.S X.m X.c a z j
  · exact indicator_of_notMem hs _

/-- **Fields and further unknowns are bounded** by the first equation and the mode of a function. -/
theorem IsWide.exists_norm_add_le_mode (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start)
    (hη : IsEdgeCutoff p q η) (hτ : ContDiff ℝ ∞ τ) (hτZ : Disjoint (tsupport τ) X.Z) :
    ∃ K' δ ρ₀ : ℝ, 0 ≤ K' ∧ 0 < δ ∧
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → H}
      {ρ : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {c : EuclideanSpace ℝ (Fin n)}
      {a : ℂ → EuclideanSpace ℂ (Fin g)}, ρ₀ ≤ ρ → Start δ ρ A' φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsTestField univ V → IsStripTest α β a →
      let m := ι (X.mode he u κ₀ f ρ (cutStrip η τ a))
      ‖ι V‖ + ‖c‖ ≤ K' * ‖ι (borderedHessian he u A' φ (fun i => G i ρ) V c) + m‖ +
        (1 + n) * (|K₁| + 1) * ‖m‖ := by
  obtain ⟨C, -, h0⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  obtain ⟨_, δ₁, ρ₁, -, hδ₁, h1⟩ := hX.exists_pathMean_pathHessian_le hS
  obtain ⟨K', δ₂, ρ₂, hδ₂, h2⟩ := hX.exists_pathMean_le_mode hf hκ₀ hS
  refine ⟨(1 + n) * |K'|, min δ₁ δ₂, max (max ρ₁ ρ₂) 1, by positivity, lt_min hδ₁ hδ₂,
    fun {H _ _ ι ρ A' φ V c a} hρ hSt hι hV ha => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨r1, r2⟩, r3⟩ := hρ
  intro m
  have hηs (j : Fin g) (s : ℝ) (hs : s ∉ Icc (q' j false - r / 2) (q' j true + r / 2)) :
      η j s = 0 := hη.eq_zero fun h1 => by
    have h2 := hX.hasBarriers.left j
    have h3 := hX.hasBarriers.right j
    exact hs ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hc := isPlaneTest_cutStrip (a := a) hr hη.contDiff hηs hτ hτZ ha.contDiff
    ha.hasCompactSupport
  obtain ⟨im, -⟩ := h0 ρ _ _ r3 hc hc
  obtain ⟨-, hL, -⟩ := h1 ρ A' φ V c r1 (hS.mono hSt (min_le_left _ _)) hV
  have hpm {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : pathMean e W = ‖ι W‖ := by
    rw [pathMean, ← Real.sqrt_sq (norm_nonneg (ι W)), ← real_inner_self_eq_norm_sq, hι _ _ hW hW]
    simp only [real_inner_self_eq_norm_sq]
  have h3 := h2 ρ A' φ V c _ r2 (hS.mono hSt (min_le_right _ _)) hV hc fun j z hz => by
    simp [cutStrip, hη.eq_zero hz]
  rw [← norm_add_eq_pathMean (he := he) hι hL im, hpm hV, hpm im] at h3
  exact add_le_of_add_le (le_add_of_nonneg_right n.cast_nonneg) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) h3 (norm_le_mul_norm c)

/-- **The coupled equations of a wide curve.** -/
theorem IsWide.exists_isCoupledPair (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hK : 0 < K)
    (hr : 0 < r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start)
    (hη : IsEdgeCutoff p q η) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (hτ0 : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ z = 1) (hη₂ : X.IsWideCutoff r q' η₂ τ₂)
    (hττ₂ : ∀ z, τ z ≠ 0 → τ₂ z = 1) {B ε ε₀ ε₁ ε₂ C : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hε₀ : 0 ≤ ε₀) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hεs : 50 * (1 + √K + B) * ε₂ ≤ min (min ε ε₀) (min ε₁ 1))
    (hcut : ∀ a : ℂ → EuclideanSpace ℂ (Fin g), IsStripTest α β a →
      let E := ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator X.S X.m X.c a z‖ ^ 2 + ‖a z‖ ^ 2)
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, deriv (η₂ j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤
        ε₂ ^ 2 * E + C * ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
          ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ∧
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ τ₂ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ ε₂ ^ 2 * E)
    (hsub : ∀ a : ℂ → EuclideanSpace ℂ (Fin g), IsStripTest α β a →
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖a z - cutStrip η τ a z‖ ^ 2 ≤ (ε₁ / 2) ^ 2 *
        ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator X.S X.m X.c a z‖ ^ 2 + ‖a z‖ ^ 2))
    (hrest : ∀ a (x y : SquarePaths (IntervalFunctions g α β)), IsStripTest α β a →
      IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
        ∃ b : SquarePaths (IntervalFunctions g α β), IsPlanePath (X.rest p a) b ∧
          ‖b‖ ≤ ‖y‖ / 4 + B * ‖x‖)
    (hlayer : ∀ h : SquarePaths (IntervalFunctions g α β),
      (changeInterval α β 0 1).compLpL 2 volume h = 0 → ∀ t > 0,
        ∃ (a₀ a : ℂ → EuclideanSpace ℂ (Fin g)) (y₀ x y : SquarePaths (IntervalFunctions g α β)),
          IsStripTest α β a₀ ∧ IsPlanePath (wideOperator X.S X.m X.c a₀) y₀ ∧ ‖y₀ - h‖ ≤ t ∧
          IsStripTest α β a ∧ IsPlanePath a x ∧ IsPlanePath (wideOperator X.S X.m X.c a) y ∧
          ‖x‖ ≤ ε₂ * ‖h‖ + t ∧ ‖y - h‖ ≤ ε₂ * ‖h‖ + t ∧
          (∀ z : ℂ, z.re ∈ Icc ℓ (1 - ℓ) → a z = 0) ∧ ∀ z : ℂ, z.re ∉ Ioo 0 1 →
            wideOperator X.S X.m X.c a z = wideOperator X.S X.m X.c a₀ z) :
    ∃ C' δ ρ₀ : ℝ, 0 < δ ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → H} {ρ : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]}, ρ₀ ≤ ρ →
      Start δ ρ A' φ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∃ (F F' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H)
        (χ P Q : SquarePaths (IntervalFunctions g α β) →L[ℝ]
          SquarePaths (IntervalFunctions g α β)),
        IsCoupledPair (√K) B ε₁ ((1 + n) * (|K₁| + 1)) ε₀ ε C'
          (borderedGraph he u A' φ (fun i => G i ρ) ι) (X.restGraph α β p) F F' χ P Q ∧
        ∀ a x, IsStripTest α β a → IsPlanePath a x →
          (F x = ι (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a)) ∧
            F' x = ι (X.comode he u κ₀ f ρ (cutStrip η₂ τ₂ a))) ∧
          F (χ x) = ι (X.mode he u κ₀ f ρ (cutStrip η τ a)) ∧
            F' (χ x) = ι (X.comode he u κ₀ f ρ (cutStrip η τ a)) := by
  have hq (j : Fin g) : (q' j false ≤ q j false ∧ q j false < 0) ∧ 1 < q j true ∧
      q j true ≤ q' j true ∧ α ≤ q' j false - r ∧ q' j true + r ≤ β := by
    have h1 := hX.hasBarriers.left j
    have h2 := hX.hasBarriers.right j
    exact ⟨⟨h1.2.1, h1.2.2.1.trans_le h1.2.2.2⟩, h2.1.trans_lt h2.2.1, h2.2.2.1, h1.1, h2.2.2.2⟩
  have hηη₂ (j : Fin g) (s : ℝ) (hs : η j s ≠ 0) : η₂ j s = 1 := by
    have h1 : s ∈ Ioo (q j false) (q j true) := by
      by_contra h
      exact hs (hη.eq_zero h)
    exact (hη₂.edge j).2.2.1 s ⟨(hq j).1.1.trans h1.1.le, h1.2.le.trans (hq j).2.2.1⟩
  have hηs (j : Fin g) (s : ℝ) (hs : s ∉ Icc (q' j false - r / 2) (q' j true + r / 2)) :
      η j s = 0 := hη.eq_zero fun h1 => hs ⟨by linarith [h1.1, hq j], by linarith [h1.2, hq j]⟩
  have hτZ : Disjoint (tsupport τ) X.Z := hη₂.disjoint.mono_left (closure_mono fun z hz => by
    rw [Function.mem_support, hττ₂ z hz]
    exact one_ne_zero)
  -- the operators of the cut-off functions, and the projections
  obtain ⟨χ, hχ, hχ2, hχ1⟩ := exists_cutOperator_of_continuous (α := α) (β := β)
    (fun j => (hη.contDiff j).continuous) hη.mem_Icc hτ.continuous hτ1
  obtain ⟨χ₂, -, hχ₂2, hχ₂⟩ := exists_cutOperator_of_continuous (α := α) (β := β)
    (fun j => (hη₂.edge j).1.continuous) (fun j => (hη₂.edge j).2.1) hη₂.contDiff.continuous
    hη₂.mem_Icc
  obtain ⟨P, Q, hPχ, hP1, hP, hQ, hQ2, hχQ, hQR, hQT⟩ := exists_projections (χ := χ)
    (R := {b | ∃ a, IsStripTest α β a ∧ IsPlanePath (X.rest p a) b}) fun b ⟨a, ha, hb⟩ =>
      (hχ1 _ _ hb).unique ((cutStrip_rest (X := X) hη hτ0 a).symm ▸ hb)
  have hχ₂1 (x : SquarePaths (IntervalFunctions g α β)) : ‖χ₂ x‖ ≤ ‖x‖ :=
    norm_le_of_sq_le_inner (hχ₂2 x)
  have hQ0 {h : SquarePaths (IntervalFunctions g α β)} (hh : Q h = h) :
      (changeInterval α β 0 1).compLpL 2 volume h = 0 ∧ P h = 0 := by
    rw [← hh]
    exact ⟨hQT _ (fun b ⟨a, _, hb⟩ => compLpL_rest hb) h, by rw [← hχQ, hPχ]⟩
  -- the modes
  obtain ⟨C₁, -, m1⟩ := hX.exists_norm_mode_cutStrip_le hK.le hf hκ₀
  obtain ⟨K', δ₁, ρ₂, hK', hδ₁, m4⟩ := hX.exists_norm_add_le_mode hr hf hκ₀ hS hη hτ hτZ
  obtain ⟨δ₂, ρ₃, hδ₂, m5⟩ := hX.exists_abs_inner_bordered_sub_le hK.le hr hf hκ₀ hS hη₂
    (B := 1 + B) (add_nonneg zero_le_one hB) hε₂ hcut
  obtain ⟨δ₃, ρ₄, hδ₃, m6⟩ := hX.exists_layer hK hr hf hκ₀ hS hη hη₂ hχ hχ1 hχ₂1 hχ₂ hP hP1 hB hε₂
    (ε₀ := ε₀) (ε₁ := ε₁) (hεs.trans (le_min (min_le_left _ _ |>.trans (min_le_right _ _))
      (min_le_right _ _))) hcut hrest hlayer
  obtain ⟨C₃, ρ₅, hC₃, m7⟩ := hX.exists_modeMaps hr hf hκ₀
    (fun j => ⟨(hη₂.edge j).1, (hη₂.edge j).2.1, (hη₂.edge j).2.2.2⟩) hη₂.contDiff
    hη₂.mem_Icc hη₂.disjoint
  obtain ⟨ρ₆, m8⟩ := hX.exists_comodeMap hf hκ₀
  obtain ⟨C', c1, c2, c3, c4⟩ : ∃ C', C₃ ≤ C' ∧ √(2 * K) ≤ C' ∧ 5 * √K * √|C| ≤ C' ∧ K' ≤ C' :=
    ⟨max (max C₃ (√(2 * K))) (max (5 * √K * √|C|) K'), by simp, by simp, by simp, by simp⟩
  refine ⟨C', min δ₁ (min δ₂ δ₃),
    max (max ρ₂ (max ρ₃ ρ₄)) (max (max ρ₅ ρ₆) (max 1 (max (C₁ / ε) (C₁ / (ε₁ / 2) ^ 2)))),
    lt_min hδ₁ (lt_min hδ₂ hδ₃), fun {H _ _ _ ι ρ A' φ} hρ hSt hι => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨r2, r3, r4⟩, ⟨r5, r6⟩, r7, r8, r9⟩ := hρ
  have hSt1 := hS.mono hSt (min_le_left _ _)
  have hSt2 := hS.mono hSt ((min_le_right _ _).trans (min_le_left _ _))
  have hSt3 := hS.mono hSt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨F, F₀, hF, hFa, -⟩ := m7 r5 hι
  obtain ⟨T, hTn, hTa, hTc⟩ := m8 r6 hι
  have hT : X.IsComodeMap he u κ₀ f K r ρ q' ι T := ⟨hι, hTn, hTc⟩
  have h01 (j : Fin g) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : η j s = 1 := hη.eq_one
    ⟨(hX.hasBarriers.left j).2.2.2.trans hs.1, hs.2.trans (hX.hasBarriers.right j).1⟩
  have hε4 : 0 ≤ (1 + 10 * √K) * ε₂ := by positivity
  have hC₄ : 0 ≤ 5 * √K * √|C| := by positivity
  have hε3 : (1 + 10 * √K) * ε₂ ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hε₂.le)
      (hεs.trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith [Real.sqrt_nonneg K]
  have hη₂0 (j : Fin g) (s : ℝ) (hs : s ∉ Icc α β) : η₂ j s = 0 :=
    (hη₂.edge j).2.2.2 s fun h1 => hs ⟨by linarith [h1.1, hq j], by linarith [h1.2, hq j]⟩
  have hc (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) :=
    isPlaneTest_cutStrip (a := a) hr hη.contDiff hηs hτ hτZ ha.contDiff ha.hasCompactSupport
  have hc₂ (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) :=
    isPlaneTest_cutStrip (a := a) hr (fun j => (hη₂.edge j).1) (fun j => (hη₂.edge j).2.2.2)
      hη₂.contDiff hη₂.disjoint ha.contDiff ha.hasCompactSupport
  -- the values of the maps at functions that are cut off
  have hcut2 (b : ℂ → EuclideanSpace ℂ (Fin g)) :
      cutStrip η₂ τ₂ (cutStrip η τ b) = cutStrip η τ b := cutStrip_cutStrip hηη₂ hττ₂ b
  have hFχ {a : ℂ → EuclideanSpace ℂ (Fin g)} {x} (ha : IsStripTest α β a) (hx : IsPlanePath a x) :
      F (χ x) = ι (X.mode he u κ₀ f ρ (cutStrip η τ a)) := by
    have h1 := hFa _ _ (isStripTest_cutStrip (fun j => hη.contDiff j)
      (fun j => ⟨hη.eq_zero fun h1 => by linarith [h1.1, hq j],
        hη.eq_zero fun h1 => by linarith [h1.2, hq j]⟩)
      hτ ha.contDiff ha.hasCompactSupport) (hχ1 _ _ hx)
    rwa [hcut2] at h1
  have hrest' {a : ℂ → EuclideanSpace ℂ (Fin g)} {x y b : SquarePaths (IntervalFunctions g α β)}
      (ha : IsStripTest α β a) (hx : IsPlanePath a x)
      (hy : IsPlanePath (wideOperator X.S X.m X.c a) y) (hb : IsPlanePath (X.rest p a) b) :
      ‖b‖ ≤ ‖y‖ / 4 + B * ‖x‖ := by
    obtain ⟨b', hb', h1⟩ := hrest a x y ha hx hy
    rwa [hb'.unique hb] at h1
  have hle (V : H) (c : EuclideanSpace ℝ (Fin n)) (L : H) : ‖V‖ + ‖L‖ ≤ ‖V‖ + ‖c‖ + ‖L‖ :=
    add_le_add_left (le_add_of_nonneg_right (norm_nonneg c)) _
  obtain ⟨F', hF'⟩ : ∃ F' : SquarePaths (IntervalFunctions g α β) →L[ℝ] H, ∀ x, F' x = T (χ₂ x) :=
    ⟨T ∘L χ₂, fun _ => rfl⟩
  have hcc (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsStripTest α β a) :=
    (contDiff_of_isPlaneTest (hc a ha)).continuous
  refine ⟨F, F', χ, P, Q, ?_, fun a x ha hx => ⟨⟨hFa a x ha hx, ?_⟩, hFχ ha hx, ?_⟩⟩
  · exact {
      inner_cut := hχ
      norm_cut_sq_le := hχ2
      rest_cut := hPχ
      norm_rest_le := hP1
      inner_layer := hQ
      layer_layer := hQ2
      cut_layer := hχQ
      norm_apply_le := fun x => ⟨(hF x).1.trans (mul_le_mul_of_nonneg_right c1 (norm_nonneg x)),
        by rw [hF']; exact (hTn _).trans (mul_le_mul c2 (hχ₂1 x) (norm_nonneg _) (hC₃.trans c1))⟩
      norm_sq_le := by
        rintro x y b ⟨a, ha, hx, hy, hb⟩
        rw [hFχ ha hx, hFa a x ha hx]
        refine (m1 r7 hι hη.mem_Icc h01 hηη₂ hτ1 hττ₂ (fun j => (hη₂.edge j).2.1) hη₂0 hη₂.mem_Icc
          (hc a ha) (hc₂ a ha) hx).1.trans (add_le_add_right ?_ _)
        exact mul_le_mul (div_le_of_div_le hε r7 r8) (pow_le_pow_left₀ (norm_nonneg x)
          (le_add_of_nonneg_right (norm_nonneg y)) 2) (sq_nonneg _) hε.le
      norm_le := by
        rintro x y b ⟨a, ha, hx, hy, hb⟩
        rw [hFχ ha hx]
        obtain ⟨k1, k2⟩ := norm_sq_le_integral ha hx hy (hχ1 _ _ hx) (hcc a ha) (half_pos hε₁).le
          (hsub a ha)
        exact norm_le_of_sq_le hK.le (norm_nonneg x) (norm_nonneg y) (norm_nonneg _) hε₁.le
          (div_le_of_div_le (pow_pos (half_pos hε₁) 2) r7 r9) (k1.trans (m1 r7 hι hη.mem_Icc h01
            hηη₂ hτ1 hττ₂ (fun j => (hη₂.edge j).2.1) hη₂0 hη₂.mem_Icc (hc a ha) (hc₂ a ha)
              hx).2) k2
      norm_term_le := by
        rintro x y b ⟨a, ha, hx, hy, hb⟩
        exact ⟨hrest' ha hx hy hb, hQR b ⟨a, ha, hb⟩⟩
      exists_layer := by
        intro h hh t ht
        obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := m6 r4 hSt3 hT (hQ0 hh).1 (hQ0 hh).2 t ht
        refine ⟨_, b, hQR b ⟨a, ha, hb⟩, h1, h2, ?_⟩
        rintro _ c _ ⟨V, _, hV, ⟨⟩⟩
        rw [hF']
        exact (h3 V c hV).trans (mul_le_mul_of_nonneg_right (hle _ c _)
          (add_nonneg (mul_nonneg hε₀ (norm_nonneg h)) ht.le))
      abs_sub_le := by
        rintro _ c _ x y b ⟨V, _, hV, ⟨⟩⟩ ⟨a, ha, hx, hy, hb⟩
        rw [hF', hFa a x ha hx]
        have h1 := m5 r3 hSt2 hT (v := c) hV ha hx hy hb ?_ (hχ₂ _ _ (hy.add hb))
          (norm_nonneg (P y)) (hP1 y) (sum_integral_le_of_isEdgeCutoff hη hχ hχ1 hP
            (aestronglyMeasurable_wideOperator _ _ _ ha.contDiff) hy)
        · have h2 := add_nonneg (norm_nonneg x) (norm_nonneg y)
          refine h1.trans (mul_le_mul (hle _ c _) (add_le_add (mul_le_mul_of_nonneg_right hε3 h2)
            (mul_le_mul_of_nonneg_right c3 (norm_nonneg _))) (add_nonneg (mul_nonneg hε4 h2)
              (mul_nonneg hC₄ (norm_nonneg _))) (add_nonneg (add_nonneg (norm_nonneg _)
                (norm_nonneg c)) (norm_nonneg _)))
        · have h2 := mul_nonneg hB (norm_nonneg y)
          have h3 := hrest' ha hx hy hb
          have h4 := norm_nonneg x
          have h5 := norm_nonneg y
          dsimp only at h2 h3 h4 h5
          linarith
      norm_add_le := by
        rintro _ c _ x y b ⟨V, _, hV, ⟨⟩⟩ ⟨a, ha, hx, hy, hb⟩ κ hκ
        have h1 := m4 r2 hSt1 hι (c := c) hV (ha.smul κ)
        have h2 := hFχ (ha.smul κ) (hx.smul κ)
        rw [map_smul, map_smul] at h2
        dsimp only at h1
        rw [← h2, norm_smul, Real.norm_of_nonneg hκ.le] at h1
        exact h1.trans (add_le_add_left (mul_le_mul_of_nonneg_right c4 (norm_nonneg _)) _) }
  · rw [hF']
    exact hTa _ _ (hc₂ a ha) (hχ₂ _ _ hx)
  · have h1 := hχ₂ _ _ (hχ1 _ _ hx)
    rw [hcut2] at h1
    rw [hF', h1.unique (hχ1 _ _ hx)]
    exact hTa _ _ (hc a ha) (hχ1 _ _ hx)

end WideCurve

end SeibergWitten.VortexSurface
