/-
Rules for the slow parts of fields near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Rules for slow parts

The slow part of a variation, and that of a value of the linearised Seiberg-Witten equations, are
linear projections. They depend smoothly on the tangent planes `m` of the curve.

## Main results

* `SeibergWitten.VortexSurface.isLinearMap_slowPart`,
  `SeibergWitten.VortexSurface.isLinearMap_slowValue`: the slow parts are linear.
* `SeibergWitten.VortexSurface.inner_slowValue`: the slow part of values is symmetric.
* `SeibergWitten.VortexSurface.norm_slowHalf_le`: slow parts are not larger than the whole.
* `SeibergWitten.VortexSurface.slowValue_fieldTerm`: the slow part of a term of the equations.
* `SeibergWitten.VortexSurface.IsTestField.slowHalf`: slow parts are smooth.
* `SeibergWitten.VortexSurface.norm_slowPart_sub_le`,
  `SeibergWitten.VortexSurface.norm_slowValue_sub_le`: other tangent planes.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable (v m n : Fin 3 → ℝ)

theorem isLinearMap_slowPart : IsLinearMap ℝ (slowPart v m n) where
  map_add V W := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change alphaPart m v (V.fst + W.fst) = alphaPart m v V.fst + alphaPart m v W.fst
      simp only [alphaPart, mul_add, add_mul]
      module
    · change alphaPart v n (V.snd + W.snd) = alphaPart v n V.snd + alphaPart v n W.snd
      simp only [alphaPart, mul_add, add_mul]
      module
  map_smul c V := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change alphaPart m v (c • V.fst) = c • alphaPart m v V.fst
      simp only [alphaPart, mul_smul_comm, smul_mul_assoc]
      module
    · change alphaPart v n (c • V.snd) = c • alphaPart v n V.snd
      simp only [alphaPart, mul_smul_comm, smul_mul_assoc]
      module

theorem isLinearMap_slowValue : IsLinearMap ℝ (slowValue v m n) where
  map_add V W := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change betaPart v v (V.fst + W.fst) = betaPart v v V.fst + betaPart v v W.fst
      simp only [betaPart, mul_add, add_mul]
      module
    · change betaPart m n (V.snd + W.snd) = betaPart m n V.snd + betaPart m n W.snd
      simp only [betaPart, mul_add, add_mul]
      module
  map_smul c V := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change betaPart v v (c • V.fst) = c • betaPart v v V.fst
      simp only [betaPart, mul_smul_comm, smul_mul_assoc]
      module
    · change betaPart m n (c • V.snd) = c • betaPart m n V.snd
      simp only [betaPart, mul_smul_comm, smul_mul_assoc]
      module

/-- The slow part of values is symmetric. -/
theorem inner_slowValue (V W : SpinorPair) :
    ⟪slowValue v m n V, W⟫ = ⟪V, slowValue v m n W⟫ := by
  have h (a b : Fin 3 → ℝ) (p q : ℍ[ℝ]) : ⟪betaPart a b p, q⟫ = ⟪p, betaPart a b q⟫ := by
    simp [betaPart, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (h _ _ _ _) (h _ _ _ _)

variable {v m n}

/-- The term with the tangent planes, for other planes. -/
private theorem norm_half_smul_le (hn : n ⬝ᵥ n = 1) (m' : Fin 3 → ℝ) (q : ℍ[ℝ]) :
    ‖(1 / 2 : ℝ) • (imQ m' * q * imQ n) - (1 / 2 : ℝ) • (imQ m * q * imQ n)‖ ≤ ‖m' - m‖ * ‖q‖ := by
  have h : imQ m' - imQ m = imQ (m' - m) := (map_sub imQCLM m' m).symm
  rw [← smul_sub, ← sub_mul, ← sub_mul, h, norm_smul, norm_mul, norm_mul, norm_imQ hn, mul_one,
    Real.norm_of_nonneg (by norm_num), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [VortexLine.norm_imQ_le (a := m' - m)])
    (norm_nonneg q)

/-- The slow part for other tangent planes. -/
theorem norm_slowPart_sub_le (hv : v ⬝ᵥ v = 1) (m' : Fin 3 → ℝ) (V : SpinorPair) :
    ‖slowPart v m' n V - slowPart v m n V‖ ≤ ‖m' - m‖ * ‖V‖ := by
  have h : slowPart v m' n V - slowPart v m n V = WithLp.toLp 2
      ((1 / 2 : ℝ) • (imQ m * V.fst * imQ v) - (1 / 2 : ℝ) • (imQ m' * V.fst * imQ v), 0) := by
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ (sub_self _))
    change alphaPart m' v V.fst - alphaPart m v V.fst = _
    simp only [alphaPart, smul_sub]
    abel
  rw [h, WithLp.norm_toLp_fst, norm_sub_rev]
  exact (norm_half_smul_le hv m' V.fst).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ V) (norm_nonneg _))

/-- The slow part of values for other tangent planes. -/
theorem norm_slowValue_sub_le (hn : n ⬝ᵥ n = 1) (m' : Fin 3 → ℝ) (V : SpinorPair) :
    ‖slowValue v m' n V - slowValue v m n V‖ ≤ ‖m' - m‖ * ‖V‖ := by
  have h : slowValue v m' n V - slowValue v m n V = WithLp.toLp 2
      (0, (1 / 2 : ℝ) • (imQ m' * V.snd * imQ n) - (1 / 2 : ℝ) • (imQ m * V.snd * imQ n)) := by
    refine (WithLp.ofLp_injective 2) (Prod.ext (sub_self _) ?_)
    change betaPart m' n V.snd - betaPart m n V.snd = _
    simp only [betaPart, smul_add]
    abel
  rw [h, WithLp.norm_toLp_snd]
  exact (norm_half_smul_le hn m' V.snd).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ V) (norm_nonneg _))

/-- The part `α` is a projection. -/
private theorem alphaPart_alphaPart (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (q : ℍ[ℝ]) :
    alphaPart v n (alphaPart v n q) = alphaPart v n q := by
  nth_rw 1 [alphaPart]
  rw [imQ_mul_alphaPart hv hn, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one,
    sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- The part `β` is a projection. -/
private theorem betaPart_betaPart (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (q : ℍ[ℝ]) :
    betaPart v n (betaPart v n q) = betaPart v n q := by
  nth_rw 1 [betaPart]
  rw [imQ_mul_betaPart hv hn, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one,
    neg_neg, ← two_smul ℝ, smul_smul]
  norm_num

/-- Both parts are not larger than the whole. -/
private theorem norm_part_le (hv : v ⬝ᵥ v ≤ 1) (hn : n ⬝ᵥ n ≤ 1) (q : ℍ[ℝ]) :
    ‖alphaPart v n q‖ ≤ ‖q‖ ∧ ‖betaPart v n q‖ ≤ ‖q‖ := by
  have h0 {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w ≤ 1) : ‖imQ w‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self]
    rw [dotProduct, Fin.sum_univ_three] at hw
    simp only [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linarith
  have h1 : ‖imQ v * q * imQ n‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (h0 hn)).trans
      (mul_le_of_le_one_left (norm_nonneg q) (h0 hv))
  rw [alphaPart, betaPart, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  constructor <;> linarith [norm_sub_le q (imQ v * q * imQ n), norm_add_le q (imQ v * q * imQ n)]

/-- Slow parts are not larger than the whole. -/
theorem norm_slowHalf_le (hv : v ⬝ᵥ v ≤ 1) (hm : m ⬝ᵥ m ≤ 1) (hn : n ⬝ᵥ n ≤ 1) (s : ℝ)
    (V : SpinorPair) : ‖slowHalf s v m n V‖ ≤ ‖V‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
    WithLp.prod_norm_sq_eq_of_L2 V, slowHalf]
  split_ifs
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_part_le hm hv V.fst).1 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_part_le hv hn V.snd).1 2)
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_part_le hv hv V.fst).2 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_part_le hm hn V.snd).2 2)

/-- Slow parts are projections. -/
theorem slowHalf_slowHalf (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) (s : ℝ)
    (V : SpinorPair) : slowHalf s v m n (slowHalf s v m n V) = slowHalf s v m n V := by
  unfold slowHalf
  split_ifs
  · exact (WithLp.ofLp_injective 2)
      (Prod.ext (alphaPart_alphaPart hm hv _) (alphaPart_alphaPart hv hn _))
  · exact (WithLp.ofLp_injective 2)
      (Prod.ext (betaPart_betaPart hv hv _) (betaPart_betaPart hm hn _))

/-- **The fields in the linearised equations**, on a slow variation: only the part `β` of the spinor
and the part of the connection along the planes contribute to the slow part of the value. -/
theorem slowValue_fieldTerm (hn : n ⬝ᵥ n = 1) {V : SpinorPair}
    (hV : imQ m * V.fst = V.fst * imQ v ∧ imQ v * V.snd = V.snd * imQ n) (a φ : ℍ[ℝ]) :
    slowValue v m n (fieldTerm 1 n a φ V) =
      fieldTerm 1 n (betaPart v m a) (betaPart v n φ) V := by
  have h0 (w : Fin 3 → ℝ) : star (imQ w) = -imQ w := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h1 (b : ℍ[ℝ]) : b.im - (1 * b.re : ℝ) = -star b := by
    ext <;> simp
  have h2 (q : ℍ[ℝ]) : imQ n * (imQ n * q) = -q := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hn, neg_one_mul]
  have h3 (q : ℍ[ℝ]) : imQ m * (V.fst * q) = V.fst * (imQ v * q) := by
    rw [← mul_assoc, hV.1, mul_assoc]
  have h4 (q : ℍ[ℝ]) : imQ v * (V.snd * q) = V.snd * (imQ n * q) := by
    rw [← mul_assoc, hV.2, mul_assoc]
  have h5 : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hn
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change betaPart v v (V.snd * star (φ * imQ n) + 0) =
      V.snd * star (betaPart v n φ * imQ n) + 0
    simp only [betaPart, add_zero, star_mul, star_add, Quaternion.star_smul, h0, h2, h4, mul_assoc,
      neg_mul, mul_neg, mul_add, mul_smul_comm, neg_neg]
  · change betaPart m n (V.fst * (φ * imQ n) +
        (1 / 2 : ℝ) • ((a.im - (1 * a.re : ℝ)) * V.snd * imQ n)) =
      V.fst * (betaPart v n φ * imQ n) + (1 / 2 : ℝ) • (((betaPart v m a).im -
        (1 * (betaPart v m a).re : ℝ)) * V.snd * imQ n)
    simp only [h1, betaPart, star_mul, star_add, Quaternion.star_smul, h0, h3, h4, h5, mul_assoc,
      neg_mul, mul_neg, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, neg_neg, smul_neg,
      smul_add, mul_one]
    module

theorem contDiff_slowPart : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
    SpinorPair => slowPart x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h1 := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contDiff (n := ∞)
  have h2 := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contDiff (n := ∞)
  have h3 := imQCLM.contDiff (n := ∞)
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp
    (ContDiff.prodMk (ContDiff.const_smul (1 / 2 : ℝ) ?_) (ContDiff.const_smul (1 / 2 : ℝ) ?_))
  · exact (h1.comp (by fun_prop)).sub
      (((h3.comp (by fun_prop)).mul (h1.comp (by fun_prop))).mul (h3.comp (by fun_prop)))
  · exact (h2.comp (by fun_prop)).sub
      (((h3.comp (by fun_prop)).mul (h2.comp (by fun_prop))).mul (h3.comp (by fun_prop)))

theorem contDiff_slowValue : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) ×
    SpinorPair => slowValue x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h1 := (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contDiff (n := ∞)
  have h2 := (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contDiff (n := ∞)
  have h3 := imQCLM.contDiff (n := ∞)
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp
    (ContDiff.prodMk (ContDiff.const_smul (1 / 2 : ℝ) ?_) (ContDiff.const_smul (1 / 2 : ℝ) ?_))
  · exact (h1.comp (by fun_prop)).add
      (((h3.comp (by fun_prop)).mul (h1.comp (by fun_prop))).mul (h3.comp (by fun_prop)))
  · exact (h2.comp (by fun_prop)).add
      (((h3.comp (by fun_prop)).mul (h2.comp (by fun_prop))).mul (h3.comp (by fun_prop)))

section Continuous

variable {X : Type*} [TopologicalSpace X] {v m n : X → Fin 3 → ℝ} {V : X → SpinorPair}

theorem continuous_slowPart (hv : Continuous v) (hm : Continuous m) (hn : Continuous n)
    (hV : Continuous V) : Continuous fun x => slowPart (v x) (m x) (n x) (V x) :=
  contDiff_slowPart.continuous.comp (hv.prodMk (hm.prodMk (hn.prodMk hV)))

theorem continuous_slowValue (hv : Continuous v) (hm : Continuous m) (hn : Continuous n)
    (hV : Continuous V) : Continuous fun x => slowValue (v x) (m x) (n x) (V x) :=
  contDiff_slowValue.continuous.comp (hv.prodMk (hm.prodMk (hn.prodMk hV)))

end Continuous

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {v m : ℝ → Y → Fin 3 → ℝ} {n : Y → Fin 3 → ℝ} {V : ℝ → Y → SpinorPair} {Ω : Set (ℝ × Y)}

/-- The slow part of a test field is a test field. -/
theorem IsTestField.slowHalf (hV : IsTestField Ω V)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (s : ℝ) :
    IsTestField Ω fun t y => slowHalf s (v t y) (m t y) (n y) (V t y) := by
  have h1 := hv.prodMk_space (hm.prodMk_space ((hn.comp contMDiff_snd).prodMk_space hV.1))
  have h2 : Function.support (fun p : ℝ × Y => VortexSurface.slowHalf s (v p.1 p.2) (m p.1 p.2)
      (n p.2) (V p.1 p.2)) ⊆ Function.support fun p : ℝ × Y => V p.1 p.2 := fun p hp h => hp <| by
    simp only [VortexSurface.slowHalf, show V p.1 p.2 = 0 from h]
    split_ifs
    exacts [(isLinearMap_slowPart _ _ _).map_zero, (isLinearMap_slowValue _ _ _).map_zero]
  refine ⟨?_, hV.2.1.mono h2, (closure_mono h2).trans hV.2.2⟩
  unfold VortexSurface.slowHalf
  split_ifs
  exacts [contDiff_slowPart.contMDiff.comp h1, contDiff_slowValue.contMDiff.comp h1]

/-- The part of the connection along the planes is bounded. -/
theorem IsSlowAlong.norm_betaPart_form_le [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {K ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsSlowAlong he u v m Ω K ρ A φ) (hK : 0 ≤ K) {t : ℝ} {y : Y} (hv : v t y ⬝ᵥ v t y = 1)
    (hp : (t, y) ∈ Ω) : ‖betaPart (v t y) (m t y) (A t y)‖ ≤ K := by
  have hm := h.dotProduct_plane t y hp
  have h1 := (h.along_le t y _ hp (imQ_mul_betaPart (φ := A t y) hv hm)).1
  nth_rw 1 [← alphaPart_add_betaPart (v t y) (m t y) (A t y)] at h1
  rw [inner_add_left, inner_alphaPart_betaPart hv hm, zero_add,
    real_inner_self_eq_norm_mul_norm, abs_of_nonneg (by positivity)] at h1
  by_contra! h2
  exact h1.not_gt (mul_lt_mul_of_pos_right h2 (hK.trans_lt h2))

end SeibergWitten.VortexSurface
