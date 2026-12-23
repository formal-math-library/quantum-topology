/-
The linearised operator and its gauge part at configurations of class `L²_1` near a monopole.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.WeakPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Finite
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection

/-!
# The operator at a perturbed configuration

Let the triples of class `L²_1` lie in `L⁶` with one constant.  At `c + B`, with `B` of class
`L²_1`, the linearised operator is `T_c + Q (B, ·)`.  The product is of lower order: by
interpolation it is absorbed, so the elliptic estimate holds with a constant which only sees the
norm of `B` in `L⁴`.  The product with a fixed `B` is compact, so on functions, where the
operator is injective on a connected manifold of infinite volume, it is bounded below with one
constant near every `B`.

## Main definitions

* `SeibergWitten.Cylinder.tripleCross`: the bilinear part, on triples.

## Main results

* `SeibergWitten.Cylinder.exists_valueFour`: the values in `L⁴`, with interpolation.
* `SeibergWitten.Cylinder.exists_norm_le_perturbed`: the estimate.
* `SeibergWitten.Cylinder.exists_norm_le_gaugeImage_near`: the gauge part is bounded below.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

section Abstract

variable {X Y Z W R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A bilinear perturbation which is bounded in a norm that interpolates is absorbed. -/
theorem exists_norm_le_of_absorb {T : X →L[ℝ] Y} {ι : X →L[ℝ] Z} {T₄ : X →L[ℝ] W}
    {Q : X →L[ℝ] X →L[ℝ] Y} {C₀ k : ℝ} (hk : 0 ≤ k)
    (hest : ∀ x, ‖x‖ ≤ C₀ * (‖T x‖ + k * ‖ι x‖))
    (hT₄ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T₄ x‖ ≤ ε * ‖x‖ + C * ‖ι x‖)
    {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ b x, ‖Q b x‖ ≤ B * ‖T₄ b‖ * ‖T₄ x‖) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖T₄ b‖ ≤ m → ∀ x, ‖x‖ ≤ C * (‖T x + Q b x‖ + ‖ι x‖) := by
  set C₁ := |C₀|
  obtain ⟨C', hC', hε⟩ := hT₄ (1 / (2 * (C₁ * B * m + 1))) (by positivity)
  refine ⟨2 * C₁ * (1 + k + B * m * C'), by positivity, fun b hb x => ?_⟩
  have h1 : ‖x‖ ≤ C₁ * (‖T x‖ + k * ‖ι x‖) :=
    (hest x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h2 : ‖T x‖ ≤ ‖T x + Q b x‖ + B * m * ‖T₄ x‖ := by
    refine (le_of_eq (congrArg norm (add_sub_cancel_right (T x) (Q b x)).symm)).trans
      ((norm_sub_le _ _).trans (add_le_add le_rfl ((hQ b x).trans ?_)))
    gcongr
  have h4 : C₁ * (B * m) * (1 / (2 * (C₁ * B * m + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h3 : C₁ * (B * m * ‖T₄ x‖) ≤ 1 / 2 * ‖x‖ + C₁ * (B * m) * C' * ‖ι x‖ :=
    calc C₁ * (B * m * ‖T₄ x‖) = C₁ * (B * m) * ‖T₄ x‖ := by ring
      _ ≤ C₁ * (B * m) * (1 / (2 * (C₁ * B * m + 1)) * ‖x‖ + C' * ‖ι x‖) :=
          mul_le_mul_of_nonneg_left (hε x) (by positivity)
      _ = C₁ * (B * m) * (1 / (2 * (C₁ * B * m + 1))) * ‖x‖ + C₁ * (B * m) * C' * ‖ι x‖ := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h4 (norm_nonneg x)) le_rfl
  have hC₁ : 0 ≤ C₁ := abs_nonneg _
  have hq := norm_nonneg (T x + Q b x)
  have hi := norm_nonneg (ι x)
  have := mul_nonneg (mul_nonneg hC₁ hk) hq
  have := mul_nonneg (mul_nonneg hC₁ (mul_nonneg (mul_nonneg hB hm) hC')) hq
  have := mul_nonneg hC₁ hi
  nlinarith [mul_le_mul_of_nonneg_left h2 hC₁]

/-- A compactly perturbed operator without kernel is bounded below near the perturbation. -/
theorem exists_norm_le_near [CompleteSpace X] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : X →L[ℝ] Y} {K : X →L[ℝ] R}
    (hK : IsCompactOperator K) {Q : Z →L[ℝ] V →L[ℝ] Y} {F : X →L[ℝ] V} {z₀ : Z}
    (hL : IsCompactOperator (Q z₀ ∘L F))
    {C₀ : ℝ} (hest : ∀ x, ‖x‖ ≤ C₀ * (‖T x‖ + ‖K x‖))
    (hinj : ∀ x, (T + (Q z₀ ∘L F)) x = 0 → x = 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ z, ‖z - z₀‖ < ε → ∀ x, ‖x‖ ≤ C * ‖(T + (Q z ∘L F)) x‖ := by
  have hK' : IsCompactOperator (K.prod ((Q z₀ ∘L F))) := by
    have he' : K.prod ((Q z₀ ∘L F)) = (ContinuousLinearMap.inl ℝ R Y).comp K +
        (ContinuousLinearMap.inr ℝ R Y).comp ((Q z₀ ∘L F)) := by
      ext <;> simp
    rw [he']
    exact (hK.clm_comp (ContinuousLinearMap.inl ℝ R Y)).add
      (hL.clm_comp (ContinuousLinearMap.inr ℝ R Y))
  obtain ⟨C, hC, hle⟩ := exists_norm_le_of_forall_eq_zero (D := ⊤) (T := T + (Q z₀ ∘L F))
    (π := (0 : X →L[ℝ] ℝ)) isClosed_univ hK' (C := 2 * |C₀|) (by positivity)
    (fun x _ => by
      have e1 : ‖T x‖ ≤ ‖(T + (Q z₀ ∘L F)) x‖ + ‖(Q z₀ ∘L F) x‖ :=
        (le_of_eq (congrArg norm (add_sub_cancel_right _ _).symm)).trans (norm_sub_le _ _)
      have e2 : ‖(Q z₀ ∘L F) x‖ ≤ ‖K.prod ((Q z₀ ∘L F)) x‖ := norm_snd_le (K.prod ((Q z₀ ∘L F)) x)
      have e3 : ‖K x‖ ≤ ‖K.prod ((Q z₀ ∘L F)) x‖ := norm_fst_le (K.prod ((Q z₀ ∘L F)) x)
      refine ((hest x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))).trans ?_
      nlinarith [abs_nonneg C₀, norm_nonneg ((T + (Q z₀ ∘L F)) x)])
    fun x _ h _ => hinj x h
  refine ⟨1 / (2 * (C * (‖Q‖ * ‖F‖) + 1)), 2 * C, by positivity, by positivity, fun z hz x => ?_⟩
  have h1 : ‖x‖ ≤ C * ‖(T + (Q z₀ ∘L F)) x‖ := (hle x trivial).trans_eq (by simp)
  have h2 : ‖(T + (Q z₀ ∘L F)) x‖ ≤ ‖(T + (Q z ∘L F)) x‖ + (‖Q‖ * ‖F‖) * ‖z - z₀‖ * ‖x‖ := by
    refine (norm_le_norm_add_norm_sub' _ ((T + (Q z ∘L F)) x)).trans (add_le_add le_rfl ?_)
    simp only [_root_.add_apply, add_sub_add_left_eq_sub]
    rw [norm_sub_rev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← _root_.sub_apply, ← map_sub]
    refine (Q.le_opNorm₂ (z - z₀) (F x)).trans ?_
    calc ‖Q‖ * ‖z - z₀‖ * ‖F x‖ ≤ ‖Q‖ * ‖z - z₀‖ * (‖F‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (F.le_opNorm x) (by positivity)
      _ = _ := by ring
  have h3 : C * (‖Q‖ * ‖F‖) * ‖z - z₀‖ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hC, mul_le_mul_of_nonneg_right h3 (norm_nonneg x)]

end Abstract

/-- The bilinear part of the linearised operator, on triples. -/
def tripleCross (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M) :
    V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace :=
  ContinuousLinearMap.compL ℝ V₈ V₈ TripleSpace (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
    (linearizationCross (direction he u x) ∘L tripleToPair)

omit [FiniteDimensional ℝ E] in
/-- Its value. -/
theorem tripleCross_apply (x : M) (v w : V₈) : tripleCross he u x v w =
    tripleEquiv (linearizationCross (direction he u x) (tripleToPair v) w) := rfl

omit [FiniteDimensional ℝ E] in
/-- It is bounded on the whole manifold. -/
theorem exists_norm_tripleCross_le (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x v w, ‖tripleCross he u x v w‖ ≤ B * ‖v‖ * ‖w‖ := by
  set G : (Fin 3 → ℝ) × V₈ × V₈ → TripleSpace := fun p =>
    tripleEquiv (linearizationCrossFun p.1 (tripleToPair p.2.1) p.2.2)
  have hG : Continuous G := by
    have hi : Continuous imQ := continuous_imQ
    have hr : Continuous fun w : ℍ[ℝ] => w.re := Quaternion.continuous_re
    refine tripleEquiv.continuous.comp ?_
    simp only [linearizationCrossFun, quadraticPolar_im, spinorInner, spinorSMul, clifford,
      tripleToPair_apply]
    fun_prop
  obtain ⟨B, hB⟩ := (((isCompact_closedBall (0 : Fin 3 → ℝ) 1).prod
    ((isCompact_closedBall (0 : V₈) 1).prod (isCompact_closedBall (0 : V₈) 1))).image
      hG.norm).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun x v w => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have h1 : ‖tripleCross he u x (‖v‖⁻¹ • v) (‖w‖⁻¹ • w)‖ ≤ max B 0 := by
    refine le_trans ?_ ((hB (mem_image_of_mem (fun p => ‖G p‖)
      (x := (direction he u x, ‖v‖⁻¹ • v, ‖w‖⁻¹ • w))
      ⟨mem_closedBall_zero_iff.2 (norm_direction_le_one he u x), ?_, ?_⟩)).trans (le_max_left _ _))
    · exact le_rfl
    all_goals exact mem_closedBall_zero_iff.2 (norm_smul_inv_norm (by assumption)).le
  simp only [map_smul, _root_.smul_apply, norm_smul, norm_inv, norm_norm] at h1
  rwa [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity), mul_comm, mul_comm ‖w‖,
    ← mul_assoc] at h1

omit [FiniteDimensional ℝ E] in
/-- The operator at a configuration moved by `v` differs by the bilinear part. -/
theorem linearizationSymbol_add_cross (x : M) (p v : C₇) (J : V₈ × (Fin 3 → V₈)) :
    linearizationSymbol he u x (p + v).1 (p + v).2 J =
      linearizationSymbol he u x p.1 p.2 J + linearizationCross (direction he u x) v J.1 := by
  rw [linearizationSymbol_eq_add_cross, linearizationSymbol_eq_add_cross he u x p.1 p.2 J,
    show ((p + v).1, (p + v).2) = (p.1, p.2) + v from rfl, map_add, _root_.add_apply]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
/-- The field is measurable. -/
theorem aestronglyMeasurable_tripleCross
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    [SecondCountableTopology M] :
    AEStronglyMeasurable (tripleCross he u) (frameVolume e) :=
  (continuous_const.clm_comp
    ((continuous_linearizationCross_direction he hu.1 hu.2).clm_comp continuous_const)
      ).aestronglyMeasurable

omit [BorelSpace M] [BoundarylessManifold I M] in
/-- A bilinear map to `L²` given by a bounded field is bounded by the norms in `L⁴`. -/
theorem norm_endBilinLp_le {X V W P : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (T : P →L[ℝ] Lp V 4 ν)
    {q : X → V →L[ℝ] V →L[ℝ] W} {B : ℝ} (hB : 0 ≤ B)
    (hqB : ∀ z v w, ‖q z v w‖ ≤ B * ‖v‖ * ‖w‖) {Q : P →L[ℝ] P →L[ℝ] Lp W 2 ν}
    (hQ : ∀ x y, ⇑(Q x y) =ᵐ[ν] fun z => q z (T x z) (T y z)) (x y : P) :
    ‖Q x y‖ ≤ B * ‖T x‖ * ‖T y‖ := by
  have hC : ∀ z, ‖q z‖ ≤ B := fun z => (q z).opNorm_le_bound₂ hB (hqB z)
  rw [Lp.norm_def, eLpNorm_congr_ae (hQ x y)]
  refine (ENNReal.toReal_mono ?_
    (eLpNorm_bilin_coeff_le hC (Lp.memLp (T x)).1 (Lp.memLp (T y)).1)).trans ?_
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
      (Lp.eLpNorm_ne_top _)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hB,
      ← Lp.norm_def, ← Lp.norm_def]

/-- **The values in `L⁴`**, as small as one likes in the jet up to the square mean. -/
theorem exists_valueFour {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖) :
    ∃ T₄ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp V₈ 4 (frameVolume e),
      (∀ J, T₄ J =ᵐ[frameVolume e] fun x => (J.1 x).1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ J, ‖T₄ J‖ ≤ ε * ‖J‖ + C * ‖tripleIncl he J‖ := by
  set S' : ℝ := (S : ℝ)
  set κ : ℝ := ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖
  have h2 : ∀ J : ↥(frameSobolevJets V₈ he), eLpNorm (fun x => (J.1 x).1) 2 (frameVolume e) ≤
      ENNReal.ofReal (κ * ‖tripleIncl he J‖) := fun J => by
    have hae : (fun x => (J.1 x).1) =ᵐ[frameVolume e]
        fun x => (tripleEquiv.symm : TripleSpace →L[ℝ] V₈) (tripleIncl he J x) := by
      filter_upwards [coeFn_tripleIncl he J] with x hx
      simp [hx]
    rw [eLpNorm_congr_ae hae, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ κ), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (ae_of_all _ fun x => ((tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).le_opNorm _) 2
  have h4 : ∀ J : ↥(frameSobolevJets V₈ he), eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      ENNReal.ofReal ((κ * ‖tripleIncl he J‖) ^ (1 / 4 : ℝ) * (S' * ‖J‖) ^ (3 / 4 : ℝ)) :=
    fun J => by
    refine (eLpNorm_four_le_interpolation
      ((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)).1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num), ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    gcongr
    · exact h2 J
    · rw [ENNReal.ofReal_mul (NNReal.coe_nonneg S), ENNReal.ofReal_coe_nnreal]
      exact hsob J
  have hm : ∀ J : ↥(frameSobolevJets V₈ he), MemLp (fun x => (J.1 x).1) 4 (frameVolume e) :=
    fun J => ⟨((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)).1,
      (h4 J).trans_lt ENNReal.ofReal_lt_top⟩
  let T : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp V₈ 4 (frameVolume e) :=
    { toFun := fun J => (hm J).toLp _
      map_add' := fun J K => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add J.1 K.1] with x hx
        simp only [Submodule.coe_add, hx, Pi.add_apply, Prod.fst_add]
      map_smul' := fun a J => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a J.1] with x hx
        simp only [SetLike.val_smul, hx, Pi.smul_apply, Prod.smul_fst] }
  have hT : ∀ J, ‖T J‖ ≤ (κ * ‖tripleIncl he J‖) ^ (1 / 4 : ℝ) * (S' * ‖J‖) ^ (3 / 4 : ℝ) :=
    fun J => by
    show ‖(hm J).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h4 J)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hY : ∀ (ε : ℝ), 0 < ε → ∀ J, ‖T J‖ ≤
      3 / 4 * ε * ‖J‖ + 1 / 4 * ((S' / ε) ^ 3 * κ) * ‖tripleIncl he J‖ := fun ε hε J => by
    refine (hT J).trans ?_
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 4) (w₂ := 3 / 4)
      (p₁ := (S' / ε) ^ 3 * (κ * ‖tripleIncl he J‖)) (p₂ := ε * ‖J‖) (by norm_num) (by norm_num)
      (by positivity) (by positivity) (by norm_num)
    refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (S' / ε) ^ 3) (by positivity),
      Real.mul_rpow hε.le (norm_nonneg J), Real.mul_rpow (NNReal.coe_nonneg S) (norm_nonneg J),
      ← Real.rpow_natCast (S' / ε) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 4) = 3 / 4 by norm_num,
      Real.div_rpow (NNReal.coe_nonneg S) hε.le]
    field_simp
  refine ⟨T.mkContinuous (3 / 4 + 1 / 4 * ((S' / 1) ^ 3 * κ) * ‖tripleIncl he‖) fun J => ?_,
    fun J => (hm J).coeFn_toLp, fun ε hε => ⟨1 / 4 * ((S' / ε) ^ 3 * κ), by positivity,
      fun J => (hY ε hε J).trans ?_⟩⟩
  · refine (hY 1 one_pos J).trans ?_
    rw [add_mul, mul_one, mul_assoc (1 / 4 * ((S' / 1) ^ 3 * κ))]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((tripleIncl he).le_opNorm J)
      (by positivity))
  · have := mul_nonneg hε.le (norm_nonneg J)
    linarith

variable [T2Space M] [SigmaCompactSpace M] {τ : M → ℝ} {c : M → C₇} {s : ℝ}
  {T₄ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp V₈ 4 (frameVolume e)}
  {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

/-- **The estimate at a perturbed configuration**, uniform for perturbations bounded in `L⁴`. -/
theorem exists_norm_le_perturbed (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hT₄ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ J, ‖T₄ J‖ ≤ ε * ‖J‖ + C * ‖tripleIncl he J‖)
    {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ J K, ‖Q J K‖ ≤ B * ‖T₄ J‖ * ‖T₄ K‖) {m : ℝ} (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, ‖T₄ b‖ ≤ m → ∀ J, ‖J‖ ≤
      C * (‖boundedLinearization he u c hc J + Q b J‖ + ‖tripleIncl he J‖) := by
  obtain ⟨θ, hθ, C₀, -, hC₀⟩ := exists_norm_le_boundedLinearization hend hs hc hlim
  refine exists_norm_le_of_absorb (C₀ := |C₀|)
    (norm_nonneg (fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ))) (fun J => ?_)
    hT₄ hB hQ hm
  refine (hC₀ J).trans (mul_le_mul (le_abs_self _) (add_le_add le_rfl ?_) (by positivity)
    (abs_nonneg _))
  rw [ContinuousLinearMap.comp_apply]
  refine le_trans (le_of_eq (congrArg norm (Lp.ext ?_)))
    ((fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)).le_opNorm _)
  filter_upwards [coeFn_tripleIncl he (jetSmul he hθ J), coeFn_jetSmul he hθ J,
    coeFn_tripleIncl he J,
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (tripleIncl he J)]
    with x h1 h2 h3 h4
  rw [h1, h2, h4, h3]
  exact map_smul tripleEquiv _ _

/-- The gauge part at a perturbed configuration only vanishes at zero. -/
private theorem eq_zero_of_gaugeImage_add [PreconnectedSpace M]
    (hvol : frameVolume e univ = ⊤)
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
    (b : ↥(frameSobolevJets V₈ he)) {k : ↥(frameSobolevJets ℝ he)}
    (hk : (gaugeImage he u c hc + Q b ∘L jetCompL he functionTriple) k = 0) : k = 0 := by
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply] at hk
  have hd : ∀ᵐ x ∂frameVolume e, ∀ i, (k.1 x).2 i = 0 := by
    filter_upwards [coeFn_gaugeImage hc k, hQ b (jetCompL he functionTriple k),
      coeFn_jetCompL he functionTriple k, Lp.coeFn_add (gaugeImage he u c hc k)
        (Q b (jetCompL he functionTriple k)), Lp.coeFn_zero TripleSpace 2 (frameVolume e)]
      with x h1 h2 h3 h4 h5 i
    rw [hk] at h4
    rw [h5, Pi.add_apply, h1, h2, h3, tripleCross_apply, functionTriple_apply,
      linearizationCross_function, ← map_add] at h4
    have h6 := congrFun (congrArg (fun v : V₈ => v.2.1)
      (tripleEquiv.map_eq_zero_iff.1 h4.symm)) i
    simpa using h6
  have h0 := ae_eq_zero_of_isWeakFrameDeriv_zero hvol
    ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp k.1))
    fun i => (k.2 i).congr (ae_eq_refl _) (hd.mono fun x hx => hx i)
  exact frameSobolevJets_eq_zero_of_fst_ae_eq_zero he k h0

/-- The product with a fixed perturbation is compact on functions. -/
private theorem isCompactOperator_cross_function (hend : IsCylindricalEnd he u τ)
    (hE : finrank ℝ E = 3) (hqm : AEStronglyMeasurable (tripleCross he u) (frameVolume e))
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
    (b : ↥(frameSobolevJets V₈ he)) :
    IsCompactOperator (Q b ∘L jetCompL he functionTriple) := by
  obtain ⟨B, -, hqB⟩ := exists_norm_tripleCross_le he u
  obtain ⟨θ, C, -, hθ, hb, hθs, h1⟩ := hend.exists_exhaustion
  have hθc : ∀ n, HasCompactSupport (θ n) := fun n =>
    (hend.isCompact_le _).of_isClosed_subset (isClosed_tsupport _) (hθs n)
  refine IsCompactOperator.comp_clm ?_ _
  exact isCompactOperator_of_tendsto ((Q.continuous.tendsto b).comp (tendsto_jetSmul hθ hb h1 b))
    (Eventually.of_forall fun n =>
      (isCompactOperator_endBilin_cut hQ hE hqm hqB (hθ n) (hθc n) b).1)

/-- **The gauge part is bounded below near every perturbation**, with one constant. -/
theorem exists_norm_le_gaugeImage_near [PreconnectedSpace M] (hend : IsCylindricalEnd he u τ)
    (hs : s ≠ 0) (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hE : finrank ℝ E = 3) (hqm : AEStronglyMeasurable (tripleCross he u) (frameVolume e))
    (hvol : frameVolume e univ = ⊤)
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
    (b₀ : ↥(frameSobolevJets V₈ he)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ b, ‖b - b₀‖ < ε → ∀ k,
      ‖k‖ ≤ C * ‖(gaugeImage he u c hc + Q b ∘L jetCompL he functionTriple) k‖ := by
  have := completeSpace_frameSobolevJets (V := ℝ) he
  obtain ⟨θ, hθ, C₀, hθc, hC₀⟩ := exists_norm_le_boundedLinearization hend hs hc hlim
  have hest : ∀ k, ‖k‖ ≤ ‖jetCompL (V := V₈) he functionPart‖ * |C₀| * (‖gaugeImage he u c hc k‖ +
      ‖((tripleIncl he ∘L jetSmul he hθ) ∘L jetCompL he functionTriple) k‖) := fun k => by
    calc ‖k‖ = ‖jetCompL (V := V₈) he functionPart (jetCompL he functionTriple k)‖ := by
          rw [jetCompL_jetCompL he (fun v => by simp) k]
      _ ≤ ‖jetCompL (V := V₈) he functionPart‖ * ‖jetCompL he functionTriple k‖ :=
          (jetCompL (V := V₈) he functionPart).le_opNorm _
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((hC₀ _).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) (by positivity)
  obtain ⟨ε, C, hε, hC, h⟩ := exists_norm_le_near
    (T := gaugeImage he u c hc) (K := (tripleIncl he ∘L jetSmul he hθ) ∘L jetCompL he functionTriple)
    ((isCompactOperator_tripleIncl_jetSmul hθ hθc).comp_clm _)
    (Q := Q) (F := jetCompL he functionTriple) (z₀ := b₀)
    (isCompactOperator_cross_function hend hE hqm hQ b₀)
    (C₀ := ‖jetCompL (V := V₈) he functionPart‖ * |C₀|)
    hest (fun k hk => eq_zero_of_gaugeImage_add hc hvol hQ b₀ hk)
  exact ⟨ε, C, hε, hC, fun b hb k => h b hb k⟩

end SeibergWitten.Cylinder
