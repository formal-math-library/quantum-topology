/-
Couplings along a curve that are near exact ones, and the exchange with a second copy.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedHessians

/-!
# Near couplings of exchanged curves

A holomorphic curve with a wide strip is coupled to the fields near it. Couplings that are the modes
of both types up to small errors are near exact ones: the difference is small on smooth functions
and test fields, compared with the linearised equations for them. We show the same for the functions
and fields that are exchanged with those over a second copy.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsNearCoupling.norm_sub_le_of_exact`,
  `WideCurve.IsNearCoupling.norm_adjoint_sub_le_of_exact`: near couplings and exact ones.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_norm_pathCoupling_sub_le`: **near
  couplings and exact ones, with the exchange.**
-/

open ContinuousLinearMap Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set Topology
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace
open private IsPlanePath.norm_le_add from Canon.Lemmas.FloerAnalysis.SquareStrip.StripExchange

noncomputable section

set_option maxSynthPendingDepth 3

/-! ### Couplings beside each other -/

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ H₃ H₄ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
  [CompleteSpace H₄]

/-- Two couplings that differ in one copy. -/
theorem norm_pathCoupling_sub_le (N N' N₀ N₀' : SquarePaths H₁ →L[ℝ] SquarePaths H₂)
    (n n' : SquarePaths H₃ →L[ℝ] SquarePaths H₄)
    (q : SquarePaths (WithLp 2 (WithLp 2 (H₁ × H₂) × WithLp 2 (H₃ × H₄)))) :
    ‖greenSum (pathCoupling N N') (pathCoupling n n') q -
      greenSum (pathCoupling N₀ N₀') (pathCoupling n n') q‖ ≤
        ‖(N - N₀) (lpPairs H₁ H₂ H₃ H₄ q).1.1‖ +
          ‖adjoint (N' - N₀') (lpPairs H₁ H₂ H₃ H₄ q).1.2‖ := by
  refine (norm_le_lpPairs _).trans_eq ?_
  rw [map_sub, lpPairs_pathCoupling, lpPairs_pathCoupling]
  generalize lpPairs H₁ H₂ H₃ H₄ q = p
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, Prod.fst_zero, Prod.snd_zero, norm_zero,
    add_zero]
  rw [map_sub, sub_apply, sub_apply, neg_sub_neg, norm_sub_rev, add_comm]

end FurtherProofs.InstantonKnot

namespace SeibergWitten.VortexSurface

section Near

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {τ : ℂ → ℝ} {ε ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {N N' N₀ N₀' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H} {X : WideCurve Y g}

/-- **Near couplings and exact ones**, on functions. -/
theorem WideCurve.IsNearCoupling.norm_sub_le_of_exact
    (h : X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N')
    (h₀ : X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N₀ N₀') {a : ℂ → EuclideanSpace ℂ (Fin g)}
    {x y : SquarePaths (IntervalFunctions g Z.α Z.β)} (ha : IsStripTest Z.α Z.β a)
    (hx : IsPlanePath a x) (hy : IsPlanePath (wideOperator X.S X.m X.c a) y) :
    ‖(N - N₀) (dilatedPath Z.c_pos x)‖ ≤ ε * (‖x‖ + ‖y‖) := by
  have h1 := h₀.norm_sub_le ha hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  rw [sub_apply, h1]
  exact h.norm_sub_le ha hx hy

variable [CompleteSpace H]

/-- **Near couplings and exact ones**, on fields. -/
theorem WideCurve.IsNearCoupling.norm_adjoint_sub_le_of_exact
    (h : X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N')
    (h₀ : X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N₀ N₀')
    (hη : ∀ j, Continuous (η j)) (hτ : Continuous τ) {V : ℝ → Y → SpinorPair}
    (hV : IsTestField univ V) {χ : ℝ → Y → ℝ} (hχ : HasBoundedDerivs e χ)
    (hχI : ∀ t y, χ t y ∈ Icc 0 1) (hχ1 : ∀ t y, 1 ≤ X.w t y → χ t y = 1) (hε : 0 ≤ ε) :
    ‖adjoint (N' - N₀') (ι V)‖ ≤
      ε * (‖ι V‖ + ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖) := by
  have h1 (x : SquarePaths (IntervalFunctions g Z.α Z.β)) :
      |⟪adjoint (N' - N₀') (ι V), dilatedPath Z.c_pos x⟫| ≤
        ε * (‖ι V‖ + ‖ι fun t y => χ t y • pathHessian he u (-1) A φ V t y‖) * ‖x‖ := by
    refine dense_stripPath.induction
      (P := fun x => |⟪adjoint (N' - N₀') (ι V), dilatedPath Z.c_pos x⟫| ≤ _ * ‖x‖) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) x
    rintro x ⟨a, ha, hx⟩
    have hb : Continuous (cutStrip η τ a) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
      (((hη j).comp Complex.continuous_re).mul hτ).smul
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp ha.contDiff.continuous)))
    have hbc : HasCompactSupport (cutStrip η τ a) := ha.hasCompactSupport.mono' fun z hz => by
      refine subset_tsupport _ fun h0 => hz ?_
      ext j
      simp [cutStrip, h0]
    have h2 := h.abs_inner_sub_le hx hb hbc hV hχ hχI hχ1
    have h3 := h₀.abs_inner_sub_le hx hb hbc hV hχ hχI hχ1
    rw [zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h3
    rw [adjoint_inner_left, sub_apply, inner_sub_right, h3]
    exact h2.trans_eq (by ring)
  obtain ⟨x, hx⟩ := (dilatedPath Z.c_pos).surjective (adjoint (N' - N₀') (ι V))
  have h2 := h1 x
  rw [hx, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq,
    ← (dilatedPath Z.c_pos).norm_map x, hx] at h2
  rcases (norm_nonneg (adjoint (N' - N₀') (ι V))).eq_or_lt with h3 | h3
  · rw [← h3]
    positivity
  · exact le_of_mul_le_mul_right h2 h3

end Near

section Strip

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g m m' : ℕ} {Z : StripSize g}
  {f : ℂ → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}
  {P P' : CurveCopy Y g} {B : Bool → Matrix (Fin g) (Fin g) ℝ} {ρ : ℝ} {H H' : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H} {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'}
  {R' : PathOperator H'} {b' : ℝ →ᵇ H' →L[ℝ] H'}
  {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))}

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The components of paths. -/
theorem lpPairs_paths (x x' : SquarePaths (IntervalFunctions g Z.α Z.β)) (v : SquarePaths H)
    (v' : SquarePaths H') : lpPairs _ H _ H' (Z.paths x v x' v') =
      ((dilatedPath Z.c_pos x, v), dilatedPath Z.c_pos x', v') :=
  ContinuousLinearEquiv.apply_symm_apply _ _

omit [CompleteSpace H] [CompleteSpace H'] in
/-- The components of paths are smaller. -/
private theorem norm_paths {x x' : SquarePaths (IntervalFunctions g Z.α Z.β)} {v : SquarePaths H}
    {v' : SquarePaths H'} {q} (hq : q = Z.paths x v x' v') :
    ‖x‖ ≤ ‖q‖ ∧ ‖v‖ ≤ ‖q‖ ∧ ‖x'‖ ≤ ‖q‖ ∧ ‖v'‖ ≤ ‖q‖ := by
  have h1 := norm_lpPairs_le q
  rw [hq, lpPairs_paths, ← hq] at h1
  simpa only [LinearIsometryEquiv.norm_map] using h1

omit [CompleteSpace H] in
/-- Isometries act on paths. -/
private theorem norm_compLpL_apply_le {J : H →L[ℝ] H} (hJ : ∀ x, ‖J x‖ = ‖x‖) (q : SquarePaths H) :
    ‖J.compLpL 2 volume q‖ ≤ ‖q‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [J.coeFn_compLpL (p := 2) q] with t ht
  rw [ht, hJ]

/-- The exchange of functions on the strips. -/
private theorem norm_le_strip (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) {a a' : ℂ → EuclideanSpace ℂ (Fin g)}
    {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)} (hx : IsPlanePath a x)
    (hx' : IsPlanePath a' x') (hy : IsPlanePath (P.turnStrip B a a') y)
    (hy' : IsPlanePath (P'.turnStrip (fun s => (B s)ᵀ) a' a) y') :
    ‖x‖ ≤ ‖y‖ + ‖y'‖ ∧ ‖y‖ ≤ ‖x‖ + ‖x'‖ := by
  have h0 : IsTestField (univ : Set (ℝ × Y)) (0 : ℝ → Y → SpinorPair) :=
    ⟨contMDiff_const, .zero, subset_univ _⟩
  have h1 (v n : Fin 3 → ℝ) : turnPair v n 0 = 0 := by
    rw [turnPair]
    exact congrArg _ (Prod.ext (zero_mul _) (zero_mul _))
  have h2 : ι 0 = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hρ.inner_eq _ _ h0 h0]
    simp
  have h3 : ι' 0 = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), hρ.inner_eq' _ _ h0 h0]
    simp
  have h4 := hρ.apply_eq h0 h0 (U := 0) (U' := 0) (fun t => ⟨0, by simp, by simp [h1]⟩)
    (fun t => ⟨0, by simp, by simp [h1]⟩) hx hx' hy hy'
  rw [h2, h3] at h4
  have h5 (x x' : SquarePaths (IntervalFunctions g Z.α Z.β)) :
      ‖Z.paths x (0 : SquarePaths H) x' (0 : SquarePaths H')‖ ≤ ‖x‖ + ‖x'‖ := by
    have h5 := norm_le_lpPairs (Z.paths x (0 : SquarePaths H) x' (0 : SquarePaths H'))
    rw [lpPairs_paths] at h5
    simpa only [LinearIsometryEquiv.norm_map, norm_zero, add_zero] using h5
  have h6 := norm_compLpL_apply_le hJ (Z.paths x (0 : SquarePaths H) x' (0 : SquarePaths H'))
  have h7 := norm_compLpL_apply_le hJ
    (J.compLpL 2 volume (Z.paths x (0 : SquarePaths H) x' (0 : SquarePaths H')))
  rw [hρ.isComplexFor.apply_apply, norm_neg] at h7
  rw [h4] at h6 h7
  exact ⟨(norm_paths rfl).1.trans (h7.trans (h5 y y')),
    (norm_paths rfl).1.trans (h6.trans (h5 x x'))⟩

/-- The size of what the exchange adds to the equation on the strip. -/
private theorem norm_le_of_cutStrip
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) {c : ℝ} (hc : 0 ≤ c)
    {b a a' : ℂ → EuclideanSpace ℂ (Fin g)}
    {z x x' : SquarePaths (IntervalFunctions g Z.α Z.β)} (ha : IsStripTest Z.α Z.β a)
    (ha' : IsStripTest Z.α Z.β a') (hz : IsPlanePath b z) (hx : IsPlanePath a x)
    (hx' : IsPlanePath a' x') (h : ∀ z, ‖b z‖ ≤ c * (‖cutStrip η 1 a z‖ + ‖cutStrip η 1 a' z‖)) :
    ‖z‖ ≤ c * (‖x‖ + ‖x'‖) := by
  have hη0 (j : Fin g) (t : ℝ) (ht : t ∉ Icc Z.α Z.β) : η j t = 0 := by
    refine hη.eq_zero fun h1 => ht ?_
    have h2 := hX.hasBarriers.left j
    have h3 := hX.hasBarriers.right j
    have h4 := Z.r_pos
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h1 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsStripTest Z.α Z.β a) :
      Continuous (cutStrip η 1 a) ∧ HasCompactSupport (cutStrip η 1 a) := by
    refine ⟨(PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_),
      ha.hasCompactSupport.mono fun z hz h => hz (PiLp.ext fun j => ?_)⟩
    · exact (((hη.contDiff j).continuous.comp Complex.continuous_re).mul continuous_const).smul
        ((PiLp.continuous_apply 2 _ j).comp ha.contDiff.continuous)
    · change (η j z.re * 1) • a z j = 0
      rw [h]
      exact smul_zero _
  have h2 {a : ℂ → EuclideanSpace ℂ (Fin g)} {x : SquarePaths (IntervalFunctions g Z.α Z.β)}
      (ha : IsStripTest Z.α Z.β a) (hx : IsPlanePath a x) :
      √(∫ z, ‖cutStrip η 1 a z‖ ^ 2) ≤ ‖x‖ :=
    Real.sqrt_le_iff.2 ⟨norm_nonneg _, hx.integral_norm_cutStrip_sq_le hη.mem_Icc hη0
      (fun _ => ⟨zero_le_one, le_rfl⟩) (h1 ha).1 (h1 ha).2⟩
  refine (IsPlanePath.norm_le_add hz hc (h1 ha).1 (h1 ha).2 (h1 ha').1 (h1 ha').2 h).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (h2 ha hx) (h2 ha' hx')) hc

/-- **Exchanged functions on the strips**, and the values of the equations there. -/
private theorem exists_isPlanePath_turnStrip (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hρ : P.HasOperators Z P' B ρ ι R b ι' R' b' J C) (hJ : ∀ x, ‖J x‖ = ‖x‖)
    {a a' : ℂ → EuclideanSpace ℂ (Fin g)} {V V' : ℝ → Y → SpinorPair}
    {x y x' y' : SquarePaths (IntervalFunctions g Z.α Z.β)} (ha : P.curve.IsTest Z a V x y)
    (ha' : P'.curve.IsTest Z a' V' x' y') :
    ∃ x₁ y₁ x₁' : SquarePaths (IntervalFunctions g Z.α Z.β),
      IsStripTest Z.α Z.β (P.turnStrip B a a') ∧ IsPlanePath (P.turnStrip B a a') x₁ ∧
      IsPlanePath (wideOperator P.curve.S P.curve.m P.curve.c (P.turnStrip B a a')) y₁ ∧
      IsPlanePath (P'.turnStrip (fun s => (B s)ᵀ) a' a) x₁' ∧
        ‖x₁‖ + ‖y₁‖ ≤ (1 + 2 * (Z.exchange / Z.r)) * (‖x‖ + ‖y‖ + (‖x'‖ + ‖y'‖)) := by
  have hB := hρ.mixes
  have hB' := h.mixes_transpose hB
  have hBB : (fun s => ((B s)ᵀ)ᵀ) = B := funext fun s => Matrix.transpose_transpose _
  have h1 := h.cutStrip_turnStrip hP hX hη hB ha.isStripTest ha'.isStripTest
  have h2 := h.symm.cutStrip_turnStrip hP' hX' hη hB' ha'.isStripTest ha.isStripTest
  have hs := hP.isStripExchange hB
  have hs' := hP'.isStripExchange hB'
  have hc : 0 ≤ Z.exchange / Z.r := by
    have h3 : 0 ≤ Z.exchange / (8 * Z.r) := (abs_nonneg _).trans (hP.abs_deriv_le 0).1
    have h4 : Z.exchange / Z.r = 8 * (Z.exchange / (8 * Z.r)) := by
      have := Z.r_pos
      field_simp
    rw [h4]
    positivity
  obtain ⟨x₁, y₁, hx₁, hy₁⟩ := exists_isPlanePath_wideOperator hα hβ P.curve h1.1
  obtain ⟨x₁', y₁', hx₁', hy₁'⟩ := exists_isPlanePath_wideOperator hα hβ P'.curve h2.1
  refine ⟨x₁, y₁, x₁', h1.1, hx₁, hy₁, hx₁', ?_⟩
  have h3 := hs.isPlanePath_fst hy₁ hy₁'
  have h4 := hs'.isPlanePath_fst hy₁' hy₁
  rw [← ExchangeSide.turnStrip_eq] at h3 h4
  have h5 := norm_le_of_cutStrip hX hη hc ha.isStripTest ha'.isStripTest
    (ha.isPlanePath_wideOperator.add h3) ha.isPlanePath ha'.isPlanePath h1.2.2
  have h6 := norm_le_of_cutStrip hX' hη hc ha'.isStripTest ha.isStripTest
    (ha'.isPlanePath_wideOperator.add h4) ha'.isPlanePath ha.isPlanePath fun z => by
      have h6 := h2.2.2 z
      simp only [hBB] at h6
      exact h6
  have h7 := (norm_le_strip hρ hJ ha.isPlanePath ha'.isPlanePath hx₁ hx₁').2
  have h8 := (norm_le_strip hρ hJ hy₁ hy₁' h3 h4).1
  generalize (hs.turnTerm Z.α Z.β).compLpL 2 volume y₁ -
    (adjoint (hs.mixTerm Z.α Z.β)).compLpL 2 volume y₁' = p at h3 h5 h8
  generalize (hs'.turnTerm Z.α Z.β).compLpL 2 volume y₁' -
    (adjoint (hs'.mixTerm Z.α Z.β)).compLpL 2 volume y₁ = p' at h4 h6 h8
  have h12 := norm_sub_le (y + p) y
  have h13 := norm_sub_le (y' + p') y'
  rw [add_sub_cancel_left] at h12 h13
  have h14 := mul_nonneg hc (add_nonneg (norm_nonneg y) (norm_nonneg y'))
  linarith

/-- **Near couplings and exact ones, with the exchange**: the difference is small on smooth
functions and test fields over both copies, and on those with which they are exchanged. -/
theorem CurveCopy.AreExchanged.exists_norm_pathCoupling_sub_le [T2Space Y] [CompactSpace Y]
    (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) {τ : ℂ → ℝ}
    (hτ : Continuous τ) : ∃ M, 0 ≤ M ∧ ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {B ι R b ι' R' b'}
      {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
        WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
          WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
            WithLp 2 (IntervalFunctions g Z.α Z.β × H'))} {ε : ℝ}
      {N N' N₀ N₀' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {n n' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H'},
      P.HasOperators Z P' B ρ ι R b ι' R' b' J C → (∀ x, ‖J x‖ = ‖x‖) → 0 ≤ ε →
      P.curve.IsNearCoupling P.isFrame P.field Z f η τ ε ρ (P.form ρ) (P.spinor ρ) ι N N' →
      P.curve.IsNearCoupling P.isFrame P.field Z f η τ 0 ρ (P.form ρ) (P.spinor ρ) ι N₀ N₀' →
      ∀ {a a' V V' x x' y y'}, P.curve.IsTest Z a V x y → P'.curve.IsTest Z a' V' x' y' →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ {E E₀ J' : PathOperator (WithLp 2 (WithLp 2
        (IntervalFunctions g Z.α Z.β × H) × WithLp 2 (IntervalFunctions g Z.α Z.β × H')))} {q w},
        E = greenSum (pathCoupling N N') (pathCoupling n n') →
        E₀ = greenSum (pathCoupling N₀ N₀') (pathCoupling n n') → J' = J.compLpL 2 volume →
        q = Z.paths x (ι V) x' (ι' V') →
        w = Z.paths y (ι (P.hessian (-1) r ρ V)) y' (ι' (P'.hessian (-1) r ρ V')) →
          ‖E q - E₀ q‖ ≤ ε * (M * (‖q‖ + ‖w‖)) ∧
            ‖E (J' q) - E₀ (J' q)‖ ≤ ε * (M * (‖q‖ + ‖w‖)) := by
  let χ : ℝ → Y → ℝ := fun t y => Real.smoothTransition (P.curve.w t y)
  have hχ : HasBoundedDerivs P.frame χ :=
    hX.weight.comp P.isFrame Real.smoothTransition.contDiff
  have hχI (t : ℝ) (y : Y) : χ t y ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨K, hK, h1⟩ := h.exists_pathMean_turns_le hP hP' hX hX' hχ.contMDiff hχI fun t y hy =>
    Real.smoothTransition.zero_of_nonpos (not_lt.1 fun h => hy (hX.mem_of_weight_pos t y h))
  refine ⟨9 + 4 * |Z.exchange / Z.r| + 2 * K, by positivity, ?_⟩
  filter_upwards [h1] with ρ h1
  intro H H' _ _ _ _ _ _ B ι R b ι' R' b' J C ε N N' N₀ N₀' n n' hρ hJ hε hN hN₀ a a' V V' x x' y y'
    ha ha' r hr E E₀ J' q w hE hE₀ hJ' hq hw
  have hV := ha.isTestField
  have hV' := ha'.isTestField
  obtain ⟨U, hU, ht⟩ := h.exists_turns hP hP' hX hX' hρ.mixes hV hV'
  obtain ⟨U', -, ht'⟩ := h.symm.exists_turns hP' hP hX' hX (h.mixes_transpose hρ.mixes) hV' hV
  obtain ⟨h2, h3⟩ := h1 r hr B hρ.mixes V V' U hV hV' ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have i1 {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
      IsTestField univ fun t y => χ t y • P.hessian (-1) 0 ρ U t y :=
    (hρ.isTestField h0 (-1) hU).of_eq_zero
      (hχ.contMDiff.smul (hρ.isTestField h0 (-1) hU).1) fun t y h => by rw [h, smul_zero]
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq (i1 hV),
    ← norm_eq_pathMean_of_inner hρ.inner_eq (hρ.isTestField hr (-1) hV),
    ← norm_eq_pathMean_of_inner hρ.inner_eq hV] at h2
  rw [← norm_eq_pathMean_of_inner hρ.inner_eq (i1 hU),
    ← norm_eq_pathMean_of_inner hρ.inner_eq (hρ.isTestField hr (-1) hV),
    ← norm_eq_pathMean_of_inner hρ.inner_eq' (hρ.isTestField' hr (-1) hV'),
    ← norm_eq_pathMean_of_inner hρ.inner_eq hV, ← norm_eq_pathMean_of_inner hρ.inner_eq' hV'] at h3
  -- the components
  obtain ⟨q1, q2, q3, q4⟩ := norm_paths hq
  obtain ⟨u1, u2, u3, u4⟩ := norm_paths hw
  obtain ⟨x₁, y₁, x₁', k1, k2, k3, k4, k5⟩ := exists_isPlanePath_turnStrip h hP hP' hX hX' hα hβ hη
    hρ hJ ha ha'
  have h4 : J' q = Z.paths x₁ (ι U) x₁' (ι' U') := by
    rw [hJ', hq]
    exact hρ.apply_eq hV hV' ht ht' ha.isPlanePath ha'.isPlanePath k2 k4
  have h5 : ‖ι U‖ ≤ ‖q‖ := (norm_paths h4).2.1.trans (hJ' ▸ norm_compLpL_apply_le hJ q)
  have hη' (j : Fin g) : Continuous (η j) := (hη.contDiff j).continuous
  have n1 := hN.norm_sub_le_of_exact hN₀ ha.isStripTest ha.isPlanePath ha.isPlanePath_wideOperator
  have n2 := hN.norm_sub_le_of_exact hN₀ k1 k2 k3
  have n3 := hN.norm_adjoint_sub_le_of_exact hN₀ hη' hτ hV hχ hχI
    (fun t y => Real.smoothTransition.one_of_one_le) hε
  have n4 := hN.norm_adjoint_sub_le_of_exact hN₀ hη' hτ hU hχ hχI
    (fun t y => Real.smoothTransition.one_of_one_le) hε
  rw [← P.hessian_zero] at n3 n4
  have m1 : ‖E q - E₀ q‖ ≤ ‖(N - N₀) (dilatedPath Z.c_pos x)‖ + ‖adjoint (N' - N₀') (ι V)‖ := by
    rw [hE, hE₀]
    exact (norm_pathCoupling_sub_le N N' N₀ N₀' n n' q).trans_eq (by rw [hq, lpPairs_paths])
  have m2 : ‖E (J' q) - E₀ (J' q)‖ ≤
      ‖(N - N₀) (dilatedPath Z.c_pos x₁)‖ + ‖adjoint (N' - N₀') (ι U)‖ := by
    rw [hE, hE₀]
    exact (norm_pathCoupling_sub_le N N' N₀ N₀' n n' (J' q)).trans_eq (by rw [h4, lpPairs_paths])
  clear hE hE₀ hJ' hq hw h4
  have v0 := norm_nonneg q
  have v1 := norm_nonneg w
  have w1 := mul_nonneg (abs_nonneg (Z.exchange / Z.r)) (add_nonneg v0 v1)
  have w2 := mul_nonneg hK (add_nonneg v0 v1)
  constructor
  · refine m1.trans ((add_le_add n1 n3).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε
    linarith only [v0, v1, w1, w2, q1, q2, u1, u2, h2]
  · refine m2.trans ((add_le_add n2 n4).trans ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hε
    have w3 : (1 + 2 * (Z.exchange / Z.r)) * (‖x‖ + ‖y‖ + (‖x'‖ + ‖y'‖)) ≤
        (1 + 2 * |Z.exchange / Z.r|) * (2 * (‖q‖ + ‖w‖)) :=
      mul_le_mul (by linarith only [le_abs_self (Z.exchange / Z.r)])
        (by linarith only [q1, q3, u1, u3]) (by positivity) (by positivity)
    have w4 : K * (‖ι V‖ + ‖ι' V'‖) ≤ K * (2 * (‖q‖ + ‖w‖)) :=
      mul_le_mul_of_nonneg_left (by linarith only [q2, q4, v0, v1]) hK
    linarith only [v0, v1, w1, w2, w3, w4, u2, u4, h3, h5, k5]

end Strip

end SeibergWitten.VortexSurface
