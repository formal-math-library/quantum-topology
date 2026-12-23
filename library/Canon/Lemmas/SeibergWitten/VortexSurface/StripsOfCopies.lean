/-
Functions on the strips of two curves that are exchanged.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange

/-!
# Functions on the strips of exchanged curves

Two copies of a manifold with holomorphic curves have a complex structure which exchanges them in
the cores. We read off what it adds to the equations for the functions on the wide strips.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.IsExchangeable.isStripExchange`: the angle on the strip.
* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.cutStrip_turnStrip`: **the equations.**
-/

open FloerAnalysis Manifold FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Exchanged functions on the strip. -/
theorem ExchangeSide.turnStrip_eq {Y : Type*} [TopologicalSpace Y] {g : ℕ} (E : ExchangeSide Y g)
    (B : Bool → Matrix (Fin g) (Fin g) ℝ) (a a' : ℂ → EuclideanSpace ℂ (Fin g)) :
    E.turnStrip B a a' = exchangeStrip (fun s => (B s)ᵀ) E.unit E.cosine₁ E.sine₁ a a' := by
  ext z i
  simp [turnStrip, exchangeStrip, realMatrix_apply]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {g m : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {P P' : CurveCopy Y g}
  {B : Bool → Matrix (Fin g) (Fin g) ℝ}

/-- The angle of an exchange on the strip. -/
theorem CurveCopy.IsExchangeable.isStripExchange (hP : P.IsExchangeable Z f G) (hB : P.Mixes B) :
    IsStripExchange (3 * (Z.exchange / (8 * Z.r))) Z.p₁ (fun s => (B s)ᵀ) P.unit P.cosine₁
      P.sine₁ where
  contDiff_cos := hP.contDiff_cosine₁
  contDiff_sin := hP.contDiff_sine₁
  sq_add_sq := hP.sq_add_sq₁
  abs_le x := by
    have h1 := hP.abs_deriv_le x
    have h2 : |P.cosine₁ x| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by
      nlinarith [hP.sq_add_sq₁ x, sq_nonneg (P.sine₁ x)])
    have h3 : |P.sine₁ x| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by
      nlinarith [hP.sq_add_sq₁ x, sq_nonneg (P.cosine₁ x)])
    have h4 := mul_le_of_le_one_left (abs_nonneg (deriv P.sine₁ x)) h2
    have h5 := mul_le_of_le_one_left (abs_nonneg (deriv P.cosine₁ x)) h3
    have h6 := abs_sub (P.cosine₁ x * deriv P.sine₁ x) (P.sine₁ x * deriv P.cosine₁ x)
    rw [abs_mul, abs_mul] at h6
    linarith [abs_nonneg (deriv P.cosine₁ x)]
  cos_eq_zero := hP.cosine₁_eq_zero
  sin_eq_zero hx := hP.sine₁_eq_zero fun h => hx (Ioo_subset_Icc_self h)
  mem_orthogonalGroup s := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 (hB.mem_orthogonalGroup s)
  sq_eq := (sq _).trans hP.unit_mul_self

/-- **The equations on the strip.** What the complex structure adds to them is bounded. There is
nothing between the edges, and behind the numbers `p₁`. -/
theorem CurveCopy.AreExchanged.cutStrip_turnStrip (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G)
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {η : Fin g → ℝ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) (hB : P.Mixes B)
    {a a' : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsStripTest Z.α Z.β a)
    (ha' : IsStripTest Z.α Z.β a') :
    IsStripTest Z.α Z.β (P.turnStrip B a a') ∧
    let B' s := (B s)ᵀ
    let D := wideOperator P.curve.S P.curve.m P.curve.c
    let D' := wideOperator P'.curve.S P'.curve.m P'.curve.c
    let s := fun z => D a z + P.turnStrip B (D (P.turnStrip B a a')) (D' (P'.turnStrip B' a' a)) z
    (∀ z j, s z j ≠ 0 → z.re ∈ Icc (Z.p₁ j false) (Z.p₁ j true) \ Icc 0 1) ∧
    ∀ z, ‖s z‖ ≤ Z.exchange / Z.r * (‖cutStrip η 1 a z‖ + ‖cutStrip η 1 a' z‖) := by
  have h0 := hP.isStripExchange hB
  have h1 : P'.turnStrip (fun s => (B s)ᵀ) a' a =
      fun z => -exchangeStrip (fun s => (B s)ᵀᵀ) P.unit P.cosine₁ P.sine₁ a' a z := by
    rw [ExchangeSide.turnStrip_eq]
    ext1 z
    rw [exchangeStrip, exchangeStrip, h.unit_eq, (h.strip_eq _).1, (h.strip_eq _).2]
    push_cast
    module
  have h2 (z : ℂ) := h0.exchangeTerms_eq_zero_or (z := z) (a := a) (a' := a') (S := P.curve.S)
    (S' := P'.curve.S) (m := P.curve.m) (k := P.curve.c) (m' := P'.curve.m) (k' := P'.curve.c)
    (fun q hq v => hP.potential_smul hq q.2 v) (fun j q hq => ?_) (fun j q _ hq => ?_)
    (fun i j q hq hij => h.wall_eq hq (hB.mixed hij) q.2)
    (ha.contDiff.differentiable (by simp) z) (ha'.contDiff.differentiable (by simp) z)
  · refine ⟨?_, ?_⟩
    · rw [ExchangeSide.turnStrip_eq]
      rcases isEmpty_or_nonempty (Fin g) with hg | ⟨⟨j⟩⟩
      · convert ha using 1
        exact funext fun z => PiLp.ext fun j => hg.elim j
      · have h3 := hX.hasBarriers.left j
        have h4 := hX.hasBarriers.right j
        have h5 {x : ℝ} (hx : x ∈ Icc (Z.p₁ j false) (Z.p₁ j true)) :
            x ∈ Ioo (Z.q j false) (Z.q j true) := by
          by_contra h5
          exact zero_ne_one ((hη.eq_zero h5).symm.trans (hη.eq_one hx))
        have h6 := Z.le j
        have h7 := h5 (left_mem_Icc.2 (by linarith))
        have h8 := h5 (right_mem_Icc.2 (by linarith))
        have h9 := Z.r_pos
        exact h0.isStripTest (hP.sine₁_eq_zero (j := j) fun h => by linarith [h.1, h7.1])
          (hP.sine₁_eq_zero (j := j) fun h => by linarith [h.2, h8.2]) ha ha'
    · intro B' D D' s
      have h3 : s = exchangeTerms (fun s => (B s)ᵀ) P.unit P.cosine₁ P.sine₁ D D' a a' := by
        ext1 z
        simp only [s, B', h1, ExchangeSide.turnStrip_eq]
        rfl
      rw [h3]
      have h4 : 0 ≤ Z.exchange / (8 * Z.r) := (abs_nonneg _).trans (hP.abs_deriv_le 0).1
      have h5 : Z.exchange / Z.r = 8 * (Z.exchange / (8 * Z.r)) := by
        have := Z.r_pos
        field_simp
      refine ⟨fun z j hj => ?_, fun z => ?_⟩
      · obtain h6 | ⟨h6, h7, -⟩ := h2 z
        · exact absurd (congrArg (· j) h6) hj
        · exact ⟨h7 j, h6⟩
      · obtain h6 | ⟨-, h7, h8⟩ := h2 z
        · rw [h6, norm_zero, h5]
          positivity
        · have h9 (b : ℂ → EuclideanSpace ℂ (Fin g)) : cutStrip η 1 b z = b z := by
            ext j
            change (η j z.re * 1) • b z j = b z j
            rw [hη.eq_one (h7 j), one_mul, one_smul]
          rw [h9, h9, h5]
          nlinarith [norm_nonneg (a z), norm_nonneg (a' z)]
  · obtain ⟨D, m', c', hD⟩ := hX.exists_isSlowWall
    exact ((hD j).1.isThinWall q.2).page hq
  · have h3 := hP.wall_le (j := j) hq q.2
    linarith

end SeibergWitten.VortexSurface
