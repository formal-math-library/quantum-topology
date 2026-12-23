/-
Fields of a second three-manifold in the transition of an exchange.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedNorms
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTests

/-!
# Exchanged fields in the transition

Two copies of a three-manifold with holomorphic curves are exchanged in their cores. In the
transition both factors of the exchange are not zero, and the pairs of both copies are close to each
other. So we can cut off the fields of the second copy there and estimate their linearised equations
over the first copy.

## Main results

* `SeibergWitten.VortexSurface.CurveCopy.AreExchanged.exists_pathMean_smul_le`: **exchanged fields
  in the transition**.
-/

open Filter Manifold Matrix FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface.CurveCopy

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {g : ℕ}
  {P P' : CurveCopy Y g} {Z : StripSize g} {f : ℂ → ℝ} {m m' : ℕ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {G' : Fin m' → ℝ → ℝ → Y → SpinorPair}

/-- **Exchanged fields in the transition.** The function `χ` vanishes where one of the factors is
zero. The products of `χ` with the fields `V'` of the second copy are test fields, and they are
bounded by `V'` together with the linearised equations. -/
theorem AreExchanged.exists_pathMean_smul_le (h : P.AreExchanged Z P')
    (hP : P.IsExchangeable Z f G) (hP' : P'.IsExchangeable Z f G')
    (hX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hX' : P'.curve.IsWide P'.isFrame P'.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (h0 : ∀ y, P.cosine y * P.sine y = 0 → χ y = 0) :
    ∃ C, ∀ᶠ ρ in atTop, ∀ B, P.Mixes B → ∀ V', IsTestField univ V' →
      let W := fun t y => χ y • P.exchangedField P' B V' t y
      IsTestField univ W ∧ ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ r' ∈ Icc (0 : ℝ) (1 / 2),
        pathMean P.frame W + pathMean P.frame (P.hessian (-1) r ρ W) ≤
          C * (pathMean P'.frame V' + pathMean P'.frame (P'.hessian (-1) r' ρ V')) := by
  have hb := hasBoundedDerivs_const P.isFrame hχ
  obtain ⟨K, hK⟩ := hb.exists_norm_le []
  obtain ⟨L, hL⟩ := hb.exists_norm_pathGradient_le
  replace hK (y : Y) : |χ y| ≤ max K 0 := (hK 0 y).trans (le_max_left _ _)
  replace hL (t : ℝ) (y : Y) : ‖pathGradient P.frame (fun _ => χ) t y‖ ≤ max L 0 :=
    (hL t y).trans (le_max_left _ _)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hL0 : 0 ≤ max L 0 := le_max_right _ _
  generalize max K 0 = K at hK hK0
  generalize max L 0 = L at hL hL0
  have hs : tsupport χ ⊆ tsupport P.cosine := closure_mono fun y hy h1 => hy (h0 y (by simp [h1]))
  refine ⟨3 * K + L, ?_⟩
  filter_upwards [hP.eventually_isTestField_hessian hX, hP'.eventually_isTestField_hessian hX',
    hP.eventually_norm_sub_le one_pos] with ρ h1 h2 h3 B hB V' hV' W
  have hc := h.hasCommonCores hP hP' hX hX' hB
  have hW (V' : ℝ → Y → SpinorPair) (hV' : IsTestField univ V') :
      IsTestField univ fun t y => χ y • P.exchangedField P' B V' t y :=
    hc.isTestField_smul_mixedField hV' hχ (hs.trans hc.tsupport_subset)
  refine ⟨hW V' hV', fun r hr r' hr' => ?_⟩
  have hU := h2 r' hr' (-1) V' hV'
  generalize hU' : P'.hessian (-1) r' ρ V' = U' at hU
  have h4 (t : ℝ) (y : Y) : ‖P.hessian (-1) r ρ W t y - χ y • P.exchangedField P' B U' t y‖ ≤
      (2 * K + L) * ‖P.exchangedField P' B V' t y‖ := by
    by_cases hy : y ∈ tsupport P.cosine
    · obtain ⟨a, ha⟩ := mem_iUnion.1 (hc.tsupport_subset hy)
      have h4 : P.hessian (-1) r ρ W t y = χ y • P.hessian (-1) r ρ (P.exchangedField P' B V') t y +
          pathSymbol (-1) (pathGradient P.frame (fun _ => χ) t y) (P.exchangedField P' B V' t y) :=
        pathHessian_smul (f := fun _ => χ)
          ((hχ.comp contMDiff_snd).mdifferentiable (by simp) (t, y))
          ((hc.contMDiffAt_mixedField hV'.1 t ha).mdifferentiableAt (by simp))
      rw [h4, add_sub_right_comm, ← smul_sub, add_mul]
      refine norm_add_le_of_le ?_ ((norm_pathSymbol (.inr rfl) _ _).trans_le
        (mul_le_mul_of_nonneg_right (hL t y) (norm_nonneg _)))
      rw [norm_smul]
      by_cases hy0 : P.cosine y * P.sine y = 0
      · rw [h0 y hy0, norm_zero, zero_mul]
        positivity
      obtain ⟨h5, h6⟩ := h3 t y (left_ne_zero_of_mul hy0) (right_ne_zero_of_mul hy0)
      let A (t : ℝ) (y : Y) := P.form' ρ t y +
        (r' * P.cosine y ^ 2) • (P.form ρ t y - P.form' ρ t y)
      let φ (t : ℝ) (y : Y) := P.spinor' ρ t y +
        (r' * P.cosine y ^ 2) • (P.spinor ρ t y - P.spinor' ρ t y)
      have hab {a b : Fin g × Bool} (h1 : blockDiagonal B a b ≠ 0) (t : ℝ)
          (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ (P.handle a.1 a.2).source)
          (h0 : P.cosine (P.handle a.1 a.2 x) ≠ 0) :
          P'.mixedForm r' ρ t (P'.handle b.1 b.2 x) = A t (P.handle a.1 a.2 x) ∧
            P'.mixedSpinor r' ρ t (P'.handle b.1 b.2 x) = φ t (P.handle a.1 a.2 x) := by
        obtain ⟨i, s⟩ := a
        obtain ⟨j, s'⟩ := b
        rw [blockDiagonal_apply'] at h1
        split_ifs at h1 with h2
        · subst h2
          obtain ⟨-, h2, -, -, h3⟩ := h.eq (hB.mixed h1) hx
          obtain ⟨h3, h4, h5, h6⟩ := h3 h0 ρ t
          simp only [mixedForm, mixedSpinor, A, φ, h2, h3, h4, h5, h6, neg_sq, and_self]
        · exact absurd rfl h1
      have h7 : P.hessian (-1) r ρ (P.exchangedField P' B V') t y = P.exchangedField P' B U' t y +
          fieldTerm (-1) (direction P.isFrame P.field y) (P.mixedForm r ρ t y - A t y)
            (P.mixedSpinor r ρ t y - φ t y) (P.exchangedField P' B V' t y) := by
        rw [← hU']
        exact (pathHessian_eq_add A φ _ _).trans
          (congrArg (· + _) (hc.pathHessian_mixedField hab (-1) t
            (fun _ z _ => hV'.1.mdifferentiable (by simp) (t, z)) ha (left_ne_zero_of_mul hy0)))
      have h8 {a b : ℍ[ℝ]} (hab : ‖b - a‖ ≤ 1) : ‖a + (r * P.cosine y ^ 2) • (b - a) -
          (b + (r' * P.cosine y ^ 2) • (a - b))‖ ≤ 1 := by
        have h8 : a + (r * P.cosine y ^ 2) • (b - a) - (b + (r' * P.cosine y ^ 2) • (a - b)) =
            ((r + r') * P.cosine y ^ 2 - 1) • (b - a) := by module
        rw [h8, norm_smul]
        refine mul_le_one₀ (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _) hab
        · linarith [mul_nonneg (add_nonneg hr.1 hr'.1) (sq_nonneg (P.cosine y))]
        · nlinarith [hP.sq_add_sq y, sq_nonneg (P.cosine y), sq_nonneg (P.sine y), hr.2, hr'.2]
      rw [h7, add_sub_cancel_left, mul_comm 2, mul_assoc]
      refine mul_le_mul (hK y) ((norm_fieldTerm_le (.inr rfl)
        (dotProduct_direction_self P.isFrame P.field (hc.field_ne_zero y)) _ _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (norm_nonneg _) hK0
      exact (add_le_add (h8 h6) (h8 h5)).trans_eq one_add_one_eq_two
    · have h4 : ∀ᶠ z in 𝓝 y, χ z = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h1 => hy (hs h1)
      have h5 := (hW V' hV').1.mdifferentiable (by simp) (t, y)
      have h6 : P.hessian (-1) r ρ W t y = 0 := by
        refine (pathHessian_congr ?_).trans
          ((pathHessian_sub (V := W) (W := W) h5 h5).trans (sub_self _))
        filter_upwards [continuous_snd.continuousAt.eventually h4] with p hp
        simp only [W, hp, zero_smul, sub_zero]
      rw [h6, h4.self_of_nhds, zero_smul, sub_zero, norm_zero]
      positivity
  have h5 : pathMean P.frame W ≤ K * pathMean P'.frame V' :=
    hc.pathMean_le_mul hV'.isCompactPath hK0 fun t y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)
  have h6 : pathMean P.frame (fun t y => χ y • P.exchangedField P' B U' t y) ≤
      K * pathMean P'.frame U' :=
    hc.pathMean_le_mul hU.isCompactPath hK0 fun t y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hK y) (norm_nonneg _)
  have h7 := hc.pathMean_le_mul hV'.isCompactPath (by positivity) h4
  have h8 := (hW U' hU).isCompactPath.pathMean_add_le P.isFrame
    ((h1 r hr (-1) W (hW V' hV')).isCompactPath.sub (hW U' hU).isCompactPath)
  simp only [add_sub_cancel] at h8
  have h9 : 0 ≤ pathMean P'.frame U' := Real.sqrt_nonneg _
  nlinarith [mul_nonneg hK0 h9, mul_nonneg hL0 h9]

end SeibergWitten.VortexSurface.CurveCopy
