/-
The equations over two exchanged copies, on the way to their complex linear part, are bounded below.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedEquations
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangeSizes
import Canon.Lemmas.SeibergWitten.VortexSurface.NearCouplings

/-!
# Exchanged copies of curves are bounded below

Two copies of a three-manifold with holomorphic curves are exchanged by a complex structure. The
linearised equations of both copies, coupled with those on their wide strips, become complex linear
along a path. On the way they are bounded below, since the terms that are added are small, or they
are as small as the exchange is slow: the latter are nearly given by functions on the strips, whose
equations are bounded below by a larger constant.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_le_copies`: **the equations of both copies** are bounded
  below on the way to their complex linear part.
-/

open ContinuousLinearMap Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set Topology
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace Topology
open private map_add_sum from Canon.Lemmas.SeibergWitten.VortexSurface.PairCouplings

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe v

/-- Functions on the strip are cut off between the edges only. -/
private theorem holdsForStrips_eq_one {g : ℕ} (B : StripBounds) : HoldsForStrips (g := g) B
    fun _ _ τ _ => ContDiff ℝ ∞ τ ∧ ∀ z : ℂ, z.re ∉ Icc 0 1 → τ z = 1 := by
  refine ⟨0, fun _ _ _ => ⟨1, 0, 1, one_pos, one_pos, ?_⟩⟩
  intro Z _ _ _ _ _ _ _ Z₁ _ hre η _
  refine ⟨Z.ℓ, Z.ℓ_pos, fun τ hτ => ⟨1, one_pos, fun C _ => ⟨hτ.contDiff, fun z hz =>
    hτ.eq_one fun h => hz ?_⟩⟩⟩
  obtain ⟨w, hw, h1⟩ := Metric.mem_thickening_iff.1 h
  have h2 := (Complex.abs_re_le_norm (z - w)).trans_lt ((dist_eq_norm z w).symm.trans_lt h1)
  rw [Complex.sub_re, abs_lt] at h2
  exact ⟨by linarith [(hre w hw).1], by linarith [(hre w hw).2]⟩

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g m : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {P P' : CurveCopy Y g}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ}

/-- Fields of order zero are given near the curve only. -/
private theorem exists_isConcentratedField_smul {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {σ : ℝ → Y → ℍ[ℝ]} {Z : Set (ℝ × Y)} {D : (ℝ → Y → ℝ) → ℝ} {ρ M M' W W' c c' w ε ε' r : ℝ}
    {θ : ℝ → Y → ℝ} {T : ℝ → Y → SpinorPair}
    (h : (∃ T₀, IsConcentratedField e σ Z D ρ (M * W) T₀ ∧ ∀ t y, θ t y • T₀ t y = θ t y • T t y) ∧
      pathMean e (fun t y => θ t y • T t y) ≤ c * w + ε * W) (hr : |r| ≤ 1) (hM : M * W ≤ M' * W')
    (hc : c ≤ c') (hw : 0 ≤ w) (hε : ε * W ≤ ε' * W') : ∃ T₀ : ℝ → Y → SpinorPair,
      (IsConcentratedField e σ Z (fun χ => |D χ|) ρ (M' * W') T₀ ∧
        pathMean e (fun t y => θ t y • T₀ t y) ≤ c' * w + ε' * W') ∧
      (fun t y => θ t y • T₀ t y) = fun t y => r • θ t y • T t y := by
  obtain ⟨⟨T₀, h1, h2⟩, h3⟩ := h
  have h0 : 0 ≤ M * W := (pathMean_nonneg _).trans h1.pathMean_le
  have h4 : (fun t y => θ t y • r • T₀ t y) = fun t y => r • θ t y • T t y :=
    funext₂ fun t y => by rw [smul_comm, h2]
  refine ⟨fun t y => r • T₀ t y, ⟨⟨h1.isTestField.smul r, ?_, fun χ hχ h5 => ?_⟩, ?_⟩, h4⟩
  · rw [pathMean_const_smul]
    exact (mul_le_of_le_one_left (pathMean_nonneg _) hr).trans (h1.pathMean_le.trans hM)
  · simp only [smul_comm (χ _ _) r]
    rw [pathMean_const_smul, mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (h1.mul_pathMean_smul_le χ hχ h5) (abs_nonneg r)).trans ?_
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_abs_self _) h0).trans
      (mul_le_mul_of_nonneg_left hM (abs_nonneg (D χ)))) (abs_nonneg r)).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (h0.trans hM)) hr
  · rw [h4, pathMean_const_smul]
    refine (mul_le_of_le_one_left (pathMean_nonneg _) hr).trans (h3.trans (add_le_add ?_ hε))
    exact mul_le_mul_of_nonneg_right hc hw

/-- The linearised equations with further columns. -/
private theorem norm_pathHessian_le_add [CompactSpace Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    {G : Fin m → ℝ → Y → SpinorPair} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hV : IsTestField univ (pathHessian he u (-1) A φ V)) (hG : ∀ i, IsTestField univ (G i)) {S : ℝ}
    (hS : ∑ i, pathMean e (G i) ≤ S) (v : Fin m → ℝ) :
    ι (borderedHessian he u A φ G V v) = ι (pathHessian he u (-1) A φ V) + ∑ i, v i • ι (G i) ∧
      ‖ι (pathHessian he u (-1) A φ V)‖ ≤ ‖ι (borderedHessian he u A φ G V v)‖ + S * ‖v‖ := by
  have h1 : ι (borderedHessian he u A φ G V v) =
      ι (pathHessian he u (-1) A φ V) + ∑ i, v i • ι (G i) := map_add_sum he hι hV hG v
  refine ⟨h1, ?_⟩
  have h2 : ‖∑ i, v i • ι (G i)‖ ≤ S * ‖v‖ := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans
      ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hS (norm_nonneg v)))
    rw [norm_smul, mul_comm, norm_eq_pathMean_of_inner hι (hG i)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (pathMean_nonneg _)
  rw [eq_sub_of_add_eq h1.symm]
  exact (norm_sub_le _ _).trans (by linarith)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- Multiples of functions where nothing is cut off. -/
private theorem cutStrip_smul_eq {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
    {s : ℂ → EuclideanSpace ℂ (Fin g)} (h : cutStrip η τ s = s) (c : ℝ) :
    cutStrip η τ (c • s) = c • s := funext fun z => PiLp.ext fun j => by
  change (η j z.re * τ z) • c • s z j = c • s z j
  rw [smul_comm]
  exact congrArg (c • ·) (congrArg (· j) (congrFun h z))

/-- What the exchange adds to the equations on the strip, as paths. -/
private theorem CurveCopy.AreExchanged.exists_stripTerms_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) {τ τ' : ℂ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ContDiff ℝ ∞ τ') (hτ1 : ∀ z : ℂ, z.re ∉ Icc 0 1 → τ z = 1 ∧ τ' z = 1) (hB : P.Mixes B)
    {a a' : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsStripTest Z.α Z.β a)
    (ha' : IsStripTest Z.α Z.β a') {x : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (hx : IsPlanePath (P.stripRest P' B a a') x) {r : ℝ} (hr : |r| ≤ 1) :
    ∃ s, IsPlanePath s (r • x) ∧ cutStrip η τ s = s ∧ ‖r • x‖ ≤ |Z.exchange| / Z.r *
      (√(∫ z, ‖cutStrip η τ a z‖ ^ 2) + √(∫ z, ‖cutStrip η τ' a' z‖ ^ 2)) := by
  have h0 := hP.isStripExchange hB
  have h1 : P'.turnStrip (fun s => (B s)ᵀ) a' a =
      fun z => -exchangeStrip (fun s => (B s)ᵀᵀ) P.unit P.cosine₁ P.sine₁ a' a z := by
    rw [ExchangeSide.turnStrip_eq]
    ext1 z
    rw [exchangeStrip, exchangeStrip, h.unit_eq, (h.strip_eq _).1, (h.strip_eq _).2]
    push_cast
    module
  have h2 : P.stripRest P' B a a' = exchangeTerms (fun s => (B s)ᵀ) P.unit P.cosine₁ P.sine₁
      (wideOperator P.curve.S P.curve.m P.curve.c)
      (wideOperator P'.curve.S P'.curve.m P'.curve.c) a a' := by
    ext1 z
    rw [CurveCopy.stripRest, h1, ExchangeSide.turnStrip_eq, ExchangeSide.turnStrip_eq]
    rfl
  have h3 := h0.norm_exchangeTerms_le hη hη hτ hτ' hτ1 (S := P.curve.S)
    (S' := P'.curve.S) (m := P.curve.m) (k := P.curve.c) (m' := P'.curve.m) (k' := P'.curve.c)
    (fun q hq v => hP.potential_smul hq q.2 v) (fun j q hq => ?_) (fun j q _ hq => ?_)
    (fun i j q hq hij => h.wall_eq hq (hB.mixed hij) q.2) ha ha'
  · rw [← h2] at h3
    refine ⟨_, hx.smul r, cutStrip_smul_eq h3.1 r, ?_⟩
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hr).trans ((h3.2 x hx).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    have h5 := div_nonneg (abs_nonneg Z.exchange) Z.r_pos.le
    have h6 := div_le_div_of_nonneg_right (le_abs_self Z.exchange) Z.r_pos.le
    have h7 : Z.exchange / (8 * Z.r) = Z.exchange / Z.r / 8 := by rw [mul_comm, div_div]
    rw [h7]
    linarith
  · obtain ⟨D, m', c', hD⟩ := hX.exists_isSlowWall
    exact ((hD j).1.isThinWall q.2).page hq
  · have h3 := hP.wall_le (j := j) hq q.2
    linarith

/-- What the exchange adds to the equations for fields near the curve. -/
private theorem CurveCopy.AreExchanged.exists_fieldTerms [T2Space Y] [CompactSpace Y]
    (hf : IsProfile (1 / 2) f) (h : P.AreExchanged Z P') (hP : P.IsExchangeable Z f G) {m' : ℕ}
    {G' : Fin m' → ℝ → ℝ → Y → SpinorPair} (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {E E' : Fin g → Set ℂ} {K : ℝ} (hθ : P.curve.IsInner P.isFrame P.field K E P.weight)
    (hθ' : P'.curve.IsInner P'.isFrame P'.field K E' P'.weight) :
    ∃ (M : ℝ) (D : (ℝ → Y → ℝ) → ℝ), ∀ {S M' ε : ℝ}, 0 ≤ S → |M| * (1 + S) ≤ M' → 0 < ε →
      ∀ᶠ ρ in atTop, ∀ B, P.Mixes B → ∀ {V V' U U' F : ℝ → Y → SpinorPair}, IsTestField univ V →
      IsTestField univ V' → (∀ t, P.Turns P' B t (V t) (V' t) (U t)) →
      (∀ t, P'.Turns P (fun s => (B s)ᵀ) t (V' t) (V t) (U' t)) →
      (∀ t, P.Turns P' B t (P.hessian (-1) 0 ρ U t) (P'.hessian (-1) 0 ρ U' t) (F t)) →
      IsTestField univ (P.rest ρ V F) ∧ ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ W : ℝ,
        pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
          pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V') ≤ (1 + S) * W →
        ∃ T : ℝ → Y → SpinorPair, (IsConcentratedField P.frame P.curve.σ univ (fun χ => |D χ|) ρ
          (M' * W) T ∧ pathMean P.frame (fun t y => P.weight t y • T t y) ≤ |Z.exchange| / Z.r *
            (pathMean P.frame (fun t y => P.weight t y • V t y) +
              pathMean P'.frame fun t y => P'.weight t y • V' t y) + ε * W) ∧
          (fun t y => P.weight t y • T t y) =
            fun t y => (-r) • P.weight t y • P.rest ρ V F t y := by
  obtain ⟨M, D, h1⟩ := h.exists_rest_le hP hP' hX hX' hf hθ hθ'
  refine ⟨M, D, fun {S M' ε} hS hM hε => ?_⟩
  have hS1 : 0 < 1 + S := by linarith
  refine (h1 (ε / (1 + S)) (div_pos hε hS1)).mono ?_
  intro ρ h1 B hB V V' U U' F hV hV' hU hU' hF
  obtain ⟨h2, -, h3⟩ := h1 B hB V V' U U' F hV hV' hU hU' hF
  refine ⟨h2, fun r hr W hW => ?_⟩
  obtain ⟨h4, h5, -⟩ := h3 r hr
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
      pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V') := ⟨_, rfl⟩
  have n1 := pathMean_nonneg (e := P.frame) V
  have n2 := pathMean_nonneg (e := P.frame) (P.hessian (-1) r ρ V)
  have n3 := pathMean_nonneg (e := P'.frame) V'
  have n4 := pathMean_nonneg (e := P'.frame) (P'.hessian (-1) r ρ V')
  rw [← hW₁] at h4 h5 hW
  have h6 : 0 ≤ W₁ := by linarith
  have h7 : 0 ≤ W := nonneg_of_mul_nonneg_right (h6.trans hW) hS1
  refine exists_isConcentratedField_smul ⟨h4, h5⟩ ?_ ?_ ?_ ?_ ?_
  · rw [abs_neg, abs_of_nonneg hr.1]
    linarith [hr.2]
  · exact (mul_le_mul_of_nonneg_right (le_abs_self M) h6).trans ((mul_le_mul_of_nonneg_left hW
      (abs_nonneg M)).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hM h7)))
  · exact div_le_div_of_nonneg_right (le_abs_self _) Z.r_pos.le
  · exact add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  · refine (mul_le_mul_of_nonneg_left hW (by positivity)).trans_eq ?_
    rw [← mul_assoc, div_mul_cancel₀ _ hS1.ne']

end

/-- Multiples of test fields, as paths. -/
private theorem map_smul_of_inner {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) (c : ℝ) :
    ι (fun t y => c • V t y) = c • ι V := by
  have h := map_add_smul_of_inner he hι hV hV (c - 1)
  rw [show (fun t y => c • V t y) = fun t y => V t y + (c - 1) • V t y from
    funext₂ fun t y => by module, h]
  module

/-- Bounds for the components of the equations over both copies. -/
private theorem norm_le_of_components {K H H' : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {m : ℕ}
    {N N' : SquarePaths K →L[ℝ] SquarePaths H} {n n' : SquarePaths K →L[ℝ] SquarePaths H'}
    {x y w x' y' w' : SquarePaths K} {p q d : SquarePaths H} {p' q' d' : SquarePaths H'}
    {c : Fin m → SquarePaths H} {v : Fin m → ℝ} {C k r : ℝ}
    (h : ‖x‖ + ‖p‖ + (‖x'‖ + ‖p'‖) + ‖v‖ ≤
      C * (‖q - r • d + k • N x + ∑ i, v i • c i‖ + ‖y - r • w - k • adjoint N' p‖ +
        (‖q' - r • d' + k • n x'‖ + ‖y' - r • w' - k • adjoint n' p'‖))) :
    ‖(lpPairs K H K H').symm ((x, p), x', p')‖ + ‖v‖ ≤
      4 * |C| * ‖(lpPairs K H K H').symm ((y, q), y', q') -
        r • (lpPairs K H K H').symm ((w, d), w', d') +
        k • greenSum (pathCoupling N N') (pathCoupling n n')
          ((lpPairs K H K H').symm ((x, p), x', p')) +
        ∑ i, v i • (lpPairs K H K H').symm ((0, c i), 0, 0)‖ := by
  set P := (lpPairs K H K H').symm ((y, q), y', q') - r • (lpPairs K H K H').symm ((w, d), w', d') +
    k • greenSum (pathCoupling N N') (pathCoupling n n')
      ((lpPairs K H K H').symm ((x, p), x', p')) +
    ∑ i, v i • (lpPairs K H K H').symm ((0, c i), 0, 0) with hP
  have h1 : lpPairs K H K H' P = ((y - r • w - k • adjoint N' p,
      q - r • d + k • N x + ∑ i, v i • c i), y' - r • w' - k • adjoint n' p',
        q' - r • d' + k • n x') := by
    rw [hP, map_add, map_add, map_sub, map_smul, map_smul, map_sum, lpPairs_pathCoupling]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_smul]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [Prod.fst_sum, Prod.snd_sum, sub_eq_add_neg]
  obtain ⟨h2, h3, h4, h5⟩ := norm_lpPairs_le P
  rw [h1] at h2 h3 h4 h5
  have h6 := norm_le_lpPairs ((lpPairs K H K H').symm ((x, p), x', p'))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h6
  have h7 := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h8 := h7.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h3 h2) (add_le_add h5 h4)) (abs_nonneg C))
  linarith

/-- **Both copies of the linearised equations, coupled with their wide strips, are bounded below**
while they become complex linear for the exchange of the copies. -/
theorem exists_norm_le_copies {g : ℕ} (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : HoldsForStrips (g := g) B fun Z η τ C =>
    ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G W A φ z →
      X.HasPartner he u w Z f θ G A φ Q → let P := Q.firstCopy he u w θ A φ X
      let P' := Q.toCurveCopy
      ∃ K, 0 ≤ K ∧ ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'} {b' : ℝ →ᵇ H' →L[ℝ] H'}
      {n n' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H'} {B' J C'},
      P.HasOperators Z P' B' ρ ι R b ι' R' b' J C' →
      X.IsNearCoupling he u Z f η τ ε ρ (A ρ) (φ ρ) ι N N' →
      Q.curve.IsNearCoupling Q.isFrame Q.field Z f η 1 0 ρ (Q.form ρ) (Q.spinor ρ) ι' n n' →
      ∀ a : Fin m → SquarePaths H, (∀ i, ‖a i - ι (G i ρ)‖ ≤ ε) →
      ∀ {a₁ a₂ V V' U U' F F' x x' y y' z z'},
      P.IsTestPair Z P' B' ρ a₁ a₂ V V' U U' F F' x x' y y' z z' →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ v : Fin m → ℝ,
        ‖Z.paths x (ι V) x' (ι' V')‖ + ‖v‖ ≤
          K * ‖Z.paths y (ι (P.hessian (-1) r ρ V)) y' (ι' (P'.hessian (-1) r ρ V')) -
            r • Z.paths z (ι fun t y => P.weight t y • P.rest ρ V F t y) z'
              (ι' fun t y => P'.weight t y • P'.rest ρ V' F' t y) +
            (Z.M / Z.r) • greenSum (pathCoupling N N') (pathCoupling n n')
              (Z.paths x (ι V) x' (ι' V')) + ∑ i, v i • Z.paths (H' := H') 0 (a i) 0 0‖ := by
  refine ((exists_norm_le_exchanged.{v, 0} g m B hf).and (holdsForStrips_eq_one B)).mono ?_
  intro Z η τ C hη _ ⟨h1, hτ, hτ1⟩ Y _ _ _ _ _ _ _ e he u w n θ G W A φ z X Q hXC hX hQ P P'
  have hP : P.IsExchangeable Z f G := hQ.isExchangeable
  have hP' := hQ.isExchangeable'
  have hPP : P.AreExchanged Z P' := hQ.areExchanged
  have hX' := hQ.exists_hasLine
  obtain ⟨Z₀, b, Start, C₀, hS, hb, h0, -, hst⟩ := hP.exists_start
  obtain ⟨Z₀', b', Start', C₀', hS', hb', h0', -, hst'⟩ := hP'.exists_start
  obtain ⟨M, D, hF⟩ := hPP.exists_fieldTerms hf hP hP' hX.isWide hX'.isWide hX.isInner hX'.isInner
  obtain ⟨M', D', hF'⟩ := hPP.symm.exists_fieldTerms hf hP' hP hX'.isWide hX.isWide hX'.isInner
    hX.isInner
  choose C₃ hC₃ using hS.exists_pathMean_column_le
  obtain ⟨S, hSC⟩ : ∃ S, S = ∑ i, |C₃ i| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hSC ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨ε, C₁, ρ₀, hε, h1⟩ := h1 ((|M| + |M'|) * (1 + S)) (fun χ => |D χ|) (fun χ => |D' χ|) hXC
    hQ.eq_empty ⟨hX.isWide, hX.isInner, Z₀, b, hS, hb, h0⟩
    ⟨hX'.isWide, hX'.isInner, Z₀', b', hS', hb', h0'⟩
  refine ⟨4 * |C₁|, by positivity, ε / (m + 1), by positivity, ?_⟩
  have hlim (C : ℝ) : ∀ᶠ ρ : ℝ in atTop, C / ρ ≤ ε :=
    (tendsto_const_nhds.div_atTop tendsto_id).eventually_le_const hε
  filter_upwards [hF hS0 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg M'))
    (by positivity)) hε, hF' hS0 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg M))
    (by positivity)) hε, hst, hst', hlim C₀, hlim C₀', eventually_ge_atTop ρ₀,
    eventually_ge_atTop 1] with ρ hF hF' hst hst' l1 l2 hρ hρ1
  intro H H' _ _ _ _ _ _ ι R b₁ N N' ι' R' b₁' n n' B₀ J C' ho hN hN' c hc a a' V V' U U' F F'
    x x' y y' w w' ht r hr v
  have hι := ho.inner_eq
  have hι' := ho.inner_eq'
  have hV := ht.isTest.isTestField
  have hV' := ht.isTest'.isTestField
  have hr0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
  have k1 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
      Start ε ρ (P.mixedForm r ρ) (P.mixedSpinor r ρ) := hS.mono (hst r hr) l1
  have k2 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
      Start' ε ρ (P'.mixedForm r ρ) (P'.mixedSpinor r ρ) := hS'.mono (hst' r hr) l2
  have hm (P : CurveCopy Y g) : P.mixedForm 0 ρ = P.form ρ ∧ P.mixedSpinor 0 ρ = P.spinor ρ := by
    constructor <;> ext t y : 2 <;> simp [CurveCopy.mixedForm, CurveCopy.mixedSpinor]
  have k3 := k1 hr0
  have k4 := k2 hr0
  rw [(hm P).1, (hm P).2] at k3
  rw [(hm P').1, (hm P').2] at k4
  have hess := ho.isTestField hr (-1) hV
  have hess' := ho.isTestField' hr (-1) hV'
  -- the fields
  obtain ⟨hT0, hT⟩ := hF B₀ ho.mixes hV hV' ht.turns ht.turns' ht.turns_hessian
  obtain ⟨hT0', hT'⟩ := hF' (fun s => (B₀ s)ᵀ) (hPP.mixes_transpose ho.mixes) hV' hV ht.turns'
    ht.turns ht.turns_hessian'
  obtain ⟨hL, hL'⟩ := norm_pathHessian_le_add (he := he) (u := u) (A := P.mixedForm r ρ)
    (φ := P.mixedSpinor r ρ) (G := fun i => G i ρ) hι hess (fun i => hS.isTestField i ρ)
    (hSC ▸ Finset.sum_le_sum fun i _ => (hC₃ i ρ hρ1).trans (le_abs_self _)) v
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = ‖ι V‖ + ‖v‖ +
      ‖ι (borderedHessian he u (P.mixedForm r ρ) (P.mixedSpinor r ρ) (fun i => G i ρ) V v)‖ + ‖x‖ +
        ‖y‖ + (‖ι' V'‖ + ‖ι' (P'.hessian (-1) r ρ V')‖ + ‖x'‖ + ‖y'‖) := ⟨_, rfl⟩
  have n1 := norm_nonneg (ι V)
  have n2 := norm_nonneg v
  have n3 := norm_nonneg
    (ι (borderedHessian he u (P.mixedForm r ρ) (P.mixedSpinor r ρ) (fun i => G i ρ) V v))
  have n4 := norm_nonneg (ι' V')
  have n5 := norm_nonneg (ι' (P'.hessian (-1) r ρ V'))
  have n6 := norm_nonneg x
  have n7 := norm_nonneg y
  have n8 := norm_nonneg x'
  have n9 := norm_nonneg y'
  have hW : pathMean P.frame V + pathMean P.frame (P.hessian (-1) r ρ V) +
      pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r ρ V') ≤ (1 + S) * W₀ := by
    rw [← norm_eq_pathMean_of_inner hι hV, ← norm_eq_pathMean_of_inner hι hess,
      ← norm_eq_pathMean_of_inner hι' hV', ← norm_eq_pathMean_of_inner hι' hess']
    have h6 : S * ‖v‖ ≤ S * W₀ := mul_le_mul_of_nonneg_left (by linarith) hS0
    change ‖ι (P.hessian (-1) r ρ V)‖ ≤ _ at hL'
    linarith
  obtain ⟨T, hT, hT1⟩ := hT r hr W₀ hW
  obtain ⟨T', hT', hT1'⟩ := hT' r hr W₀ (by linarith)
  -- the functions on the strips
  have hr1 : |-r| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg hr.1]
    linarith [hr.2]
  have hs := hPP.exists_stripTerms_le hP hX.isWide hη hτ (contDiff_const (c := 1))
    (fun z hz => ⟨hτ1 z hz, rfl⟩) ho.mixes ht.isTest.isStripTest ht.isTest'.isStripTest
    ht.isPlanePath hr1
  have hs' := hPP.symm.exists_stripTerms_le hP' hX'.isWide hη (contDiff_const (c := 1)) hτ
    (fun z hz => ⟨rfl, hτ1 z hz⟩) (hPP.mixes_transpose ho.mixes) ht.isTest'.isStripTest
    ht.isTest.isStripTest ht.isPlanePath' hr1
  obtain ⟨s, hs⟩ := hs
  obtain ⟨s', hs'⟩ := hs'
  rw [add_comm (pathMean _ _)] at hT'
  rw [add_comm (√_)] at hs'
  have hc' : ‖∑ i, v i • (c i - ι (G i ρ))‖ ≤ ε * W₀ := by
    refine (norm_sum_le_of_le (n := fun _ => ‖v‖ * (ε / (m + 1))) _ fun i _ => ?_).trans ?_
    · rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (hc i) (norm_nonneg _) n2
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (m : ℝ) * (‖v‖ * (ε / (m + 1))) ≤ ε * ‖v‖ := by
        rw [mul_left_comm, mul_comm ε, ← mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 ?_) n2
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hε.le)
  have h0W : 0 ≤ ε * W₀ := (norm_nonneg _).trans hc'
  have key := h1 hρ k3 (k1 hr) k4 (k2 hr) hι hι' (hN.mono (div_le_self hε.le (by simp)))
    (hN'.mono hε.le) (V := V) (T := T) (V' := V') (T' := T') (v := v) (e₁ := 0) (e₂ := 0)
    (e₁' := 0) (e₀' := 0) (e₂' := 0) (e₀ := ∑ i, v i • (c i - ι (G i ρ)))
    ⟨hV, ht.isTest.isStripTest, ht.isTest.isPlanePath, ht.isTest.isPlanePath_wideOperator⟩
    ⟨hV', ht.isTest'.isStripTest, ht.isTest'.isPlanePath, ht.isTest'.isPlanePath_wideOperator⟩
    (hW₀ ▸ hT) (hW₀ ▸ hT') hs hs' (hW₀ ▸ ⟨hc', by simpa using h0W, by simpa using h0W⟩)
    (hW₀ ▸ ⟨by simpa using h0W, by simpa using h0W, by simpa using h0W⟩)
  have l3 : ι (fun t y => P.weight t y • T t y) =
      (-r) • ι fun t y => P.weight t y • P.rest ρ V F t y := by
    rw [hT1]
    exact map_smul_of_inner P.isFrame hι
      (hT0.smul_of_tsupport hX.isInner.hasBoundedDerivs.contMDiff (subset_univ _)) _
  have l4 : ι' (fun t y => P'.weight t y • T' t y) =
      (-r) • ι' fun t y => P'.weight t y • P'.rest ρ V' F' t y := by
    rw [hT1']
    exact map_smul_of_inner P'.isFrame hι'
      (hT0'.smul_of_tsupport hX'.isInner.hasBoundedDerivs.contMDiff (subset_univ _)) _
  have l5 : ι (borderedHessian he u (P.mixedForm r ρ) (P.mixedSpinor r ρ) (fun i => G i ρ) V v) +
      ∑ i, v i • (c i - ι (G i ρ)) = ι (P.hessian (-1) r ρ V) + ∑ i, v i • c i := by
    rw [hL]
    simp only [smul_sub, Finset.sum_sub_distrib]
    change ι (P.hessian (-1) r ρ V) + _ + _ = _
    abel
  simp only [StripSize.paths, map_zero]
  refine norm_le_of_components ?_
  simp only [LinearIsometryEquiv.norm_map]
  refine le_trans (b := W₀) ?_ ((hW₀.trans_le key).trans_eq (congrArg (C₁ * ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg norm ?_) (congrArg norm ?_))
    (congrArg₂ (· + ·) (congrArg norm ?_) (congrArg norm ?_)))))
  · rw [hW₀]
    linarith
  · change _ + ι (fun t y => P.weight t y • T t y) = _
    rw [l5, l3]
    module
  · rw [map_smul]
    module
  · rw [l4]
    change ι' (P'.hessian (-1) r ρ V') + _ + _ + _ = _
    module
  · rw [map_smul]
    module

end SeibergWitten.VortexSurface
