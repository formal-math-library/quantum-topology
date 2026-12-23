/-
Non-degenerate solutions on a manifold with an end are isolated.
-/
import Canon.Lemmas.SeibergWitten.Compactness.Poincare
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli
import Canon.Lemmas.SeibergWitten.MonopoleMap.Isolation

/-!
# Finiteness of the non-degenerate solutions

Let the values of jets of class `L²_1` be of class `L⁴` with a uniform bound, and let the field
`q` be bounded.  Then the quadratic part of the equation is a bilinear map to `L²`, and at a
solution `J` its derivative differs from the linear part by a compact operator: cut off it is
compact by the compactness of the multiplication, and the rest is as small as the tail of `J`.  So
with an estimate of the linear part up to a compact operator, a solution with injective derivative
is isolated, and a compact set of them is finite.

## Main results

* `SeibergWitten.Cylinder.exists_endBilin`: the quadratic part.
* `SeibergWitten.Cylinder.isCompactOperator_endBilin`: its derivative is compact.
* `SeibergWitten.Cylinder.eventually_eq_of_endEquation`: non-degenerate solutions are isolated.
* `SeibergWitten.Cylinder.finite_of_isCompact_endEquation`: a compact set of them is finite.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

section Bilin

variable {X V W : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A bounded field of bilinear maps and a bounded map to `L⁴` give a bilinear map to `L²`. -/
theorem exists_bilinLp_of_four {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (T : P →L[ℝ] Lp V 4 ν) {q : X → V →L[ℝ] V →L[ℝ] W} (hqm : AEStronglyMeasurable q ν)
    {B : ℝ} (hqB : ∀ z v w, ‖q z v w‖ ≤ B * ‖v‖ * ‖w‖) :
    ∃ Q : P →L[ℝ] P →L[ℝ] Lp W 2 ν,
      ∀ x y, ⇑(Q x y) =ᵐ[ν] fun z => q z (T x z) (T y z) := by
  set B' := max B 0
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hC : ∀ z, ‖q z‖ ≤ B' := fun z => (q z).opNorm_le_bound₂ hB0 fun v w =>
    (hqB z v w).trans (by gcongr; exact le_max_left _ _)
  have hle : ∀ x y, eLpNorm (fun z => q z (T x z) (T y z)) 2 ν ≤
      (B'.toNNReal : ℝ≥0∞) * eLpNorm (T x) 4 ν * eLpNorm (T y) 4 ν := fun x y =>
    eLpNorm_bilin_coeff_le hC (Lp.memLp (T x)).1 (Lp.memLp (T y)).1
  have hm : ∀ x y, MemLp (fun z => q z (T x z) (T y z)) 2 ν := fun x y =>
    ⟨isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hqm (Lp.memLp (T x)).1)
      (Lp.memLp (T y)).1, (hle x y).trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.memLp (T x)).eLpNorm_lt_top)
        (Lp.memLp (T y)).eLpNorm_lt_top)⟩
  let Q : P →ₗ[ℝ] P →ₗ[ℝ] Lp W 2 ν :=
    LinearMap.mk₂ ℝ (fun x y => (hm x y).toLp)
      (fun x x' y => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (T x) (T x')] with z hz
        simp only [map_add, hz, Pi.add_apply, _root_.add_apply])
      (fun a x y => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a (T x)] with z hz
        simp only [map_smul, hz, Pi.smul_apply, _root_.smul_apply])
      (fun x y y' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add (T y) (T y')] with z hz
        simp only [map_add, hz, Pi.add_apply])
      (fun a x y => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul a (T y)] with z hz
        simp only [map_smul, hz, Pi.smul_apply])
  refine ⟨Q.mkContinuous₂ (B' * ‖T‖ * ‖T‖) fun x y => ?_, fun x y => (hm x y).coeFn_toLp⟩
  show ‖(hm x y).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono ?_ (hle x y)).trans ?_
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
      (Lp.eLpNorm_ne_top _)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def,
      ENNReal.coe_toReal, Real.coe_toNNReal _ hB0]
    calc B' * ‖T x‖ * ‖T y‖ ≤ B' * (‖T‖ * ‖x‖) * (‖T‖ * ‖y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (T.le_opNorm x) hB0) (T.le_opNorm y)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Bilinear images of a sequence converging in `L⁴` and a fixed function are Cauchy in `L²`. -/
theorem cauchySeq_bilin_of_four {q : X → V →L[ℝ] V →L[ℝ] W} (hqm : AEStronglyMeasurable q ν)
    {B : ℝ} (hqB : ∀ z v w, ‖q z v w‖ ≤ B * ‖v‖ * ‖w‖) {F : X → V} (hF : MemLp F 4 ν)
    {g : ℕ → X → V} {G : X → V} (hg : ∀ n, AEStronglyMeasurable (g n) ν) (hG : MemLp G 4 ν)
    (hlim : Tendsto (fun n => eLpNorm (g n - G) 4 ν) atTop (𝓝 0)) :
    (∀ u : ℕ → Lp W 2 ν, (∀ n, u n =ᵐ[ν] fun z => q z (F z) (g n z)) → CauchySeq u) ∧
      ∀ u : ℕ → Lp W 2 ν, (∀ n, u n =ᵐ[ν] fun z => q z (g n z) (F z)) → CauchySeq u := by
  have hC : ∀ z, ‖q z‖ ≤ max B 0 := fun z =>
    (q z).opNorm_le_bound₂ (le_max_right _ _) fun v w =>
      (hqB z v w).trans (by gcongr; exact le_max_left _ _)
  have hFF : Tendsto (fun _ : ℕ => eLpNorm (F - F) 4 ν) atTop (𝓝 0) := by simp
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨hm, hl⟩ := tendsto_eLpNorm_bilin_sub hqm hC (a := fun _ => F) (b := g)
      (fun _ => hF.1) hg hF hG hFF hlim
    refine (tendsto_iff_edist_tendsto_0.2 (hl.congr fun n => ?_) :
      Tendsto u atTop (𝓝 (hm.toLp _))).cauchySeq
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hu n).symm.sub hm.coeFn_toLp.symm)
  · obtain ⟨hm, hl⟩ := tendsto_eLpNorm_bilin_sub hqm hC (a := g) (b := fun _ => F)
      hg (fun _ => hF.1) hG hF hlim hFF
    refine (tendsto_iff_edist_tendsto_0.2 (hl.congr fun n => ?_) :
      Tendsto u atTop (𝓝 (hm.toLp _))).cauchySeq
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hu n).symm.sub hm.coeFn_toLp.symm)

/-- An operator with values in a complete space is compact if every bounded sequence has a
subsequence with Cauchy image. -/
theorem isCompactOperator_of_subseq {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (T : P →L[ℝ] Z)
    (h : ∀ x : ℕ → P, (∀ n, ‖x n‖ ≤ 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq fun n => T (x (φ n))) : IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (T : P →ₗ[ℝ] Z) one_pos).2
    ((totallyBounded_of_forall_subseq_cauchySeq fun y hy => ?_).closure.isCompact_of_isClosed
      isClosed_closure)
  choose x hx hxy using hy
  obtain ⟨φ, hφ, hc⟩ := h x fun n => mem_closedBall_zero_iff.1 (hx n)
  refine ⟨φ, hφ, ?_⟩
  rwa [show y ∘ φ = fun n => T (x (φ n)) from funext fun n => (hxy _).symm]

/-- The two halves of a bilinear map at a point are compact if bounded sequences have subsequences
with Cauchy images under both. -/
theorem isCompactOperator_halves_of_subseq {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Q : P →L[ℝ] P →L[ℝ] Y) (v : P)
    (h : ∀ x : ℕ → P, (∀ n, ‖x n‖ ≤ 1) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq (fun n => Q v (x (φ n))) ∧ CauchySeq fun n => Q (x (φ n)) v) :
    IsCompactOperator (Q v) ∧ IsCompactOperator (Q.flip v) :=
  ⟨isCompactOperator_of_subseq _ fun x hx => by
      obtain ⟨φ, hφ, h1, -⟩ := h x hx
      exact ⟨φ, hφ, h1⟩,
    isCompactOperator_of_subseq _ fun x hx => by
      obtain ⟨φ, hφ, -, h2⟩ := h x hx
      exact ⟨φ, hφ, h2⟩⟩

/-- Compactness of the two halves of a bilinear map passes to limits. -/
theorem isCompactOperator_add_flip_of_tendsto {P Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (Q : P →L[ℝ] P →L[ℝ] Y) {x : ℕ → P} {x₀ : P} (hx : Tendsto x atTop (𝓝 x₀))
    (h : ∀ k, IsCompactOperator (Q (x k)) ∧ IsCompactOperator (Q.flip (x k))) :
    IsCompactOperator (Q x₀ + Q.flip x₀) :=
  isCompactOperator_of_tendsto (((Q + Q.flip).continuous.tendsto x₀).comp hx)
    (Eventually.of_forall fun k => (h k).1.add (h k).2)

/-- **Isolation from an estimate up to a compact operator**: the values of a quadratic map
determine a point near one where the derivative is injective. -/
theorem eventually_eq_of_estimate {P Y Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : P →L[ℝ] Y} (Q : P →L[ℝ] P →L[ℝ] Y) (x₀ : P)
    {K : P →L[ℝ] Z} (hK : IsCompactOperator K) (hL : IsCompactOperator (Q x₀ + Q.flip x₀))
    {C : ℝ} (hC : 0 ≤ C) (hest : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖))
    (hinj : ∀ x, T x + (Q x₀ + Q.flip x₀) x = 0 → x = 0) :
    ∀ᶠ x in 𝓝 x₀, T x + Q x x = T x₀ + Q x₀ x₀ → x = x₀ := by
  set L := Q x₀ + Q.flip x₀ with hLdef
  have hK' : IsCompactOperator (K.prod L) := by
    have he : K.prod L = (ContinuousLinearMap.inl ℝ Z Y).comp K +
        (ContinuousLinearMap.inr ℝ Z Y).comp L := by
      ext x <;> simp
    rw [he]
    exact (hK.clm_comp (ContinuousLinearMap.inl ℝ Z Y)).add
      (hL.clm_comp (ContinuousLinearMap.inr ℝ Z Y))
  obtain ⟨C', hC'0, hC'⟩ := exists_norm_le_of_forall_eq_zero (D := ⊤) (T := T + L)
    (K := K.prod L) (π := (0 : P →L[ℝ] ℝ)) isClosed_univ hK' (C := 2 * C) (by positivity)
    (fun h _ => by
      refine (hest h).trans ?_
      have e1 : ‖T h‖ ≤ ‖(T + L) h‖ + ‖L h‖ := by
        refine (le_of_eq (congrArg norm ?_)).trans (norm_sub_le _ _)
        exact (add_sub_cancel_right _ _).symm
      have e2 : ‖L h‖ ≤ ‖K.prod L h‖ := norm_snd_le (K.prod L h)
      have e3 : ‖K h‖ ≤ ‖K.prod L h‖ := norm_fst_le (K.prod L h)
      nlinarith [norm_nonneg ((T + L) h)])
    fun h _ h0 _ => hinj h h0
  filter_upwards [Metric.ball_mem_nhds x₀ (show 0 < 1 / (C' * ‖Q‖ + 1) by positivity)]
    with x hx hval
  have hh := mem_ball_iff_norm.1 hx
  set h := x - x₀ with hdef
  have heq : T h + L h + Q h h = 0 := by
    rw [← sub_eq_zero.2 hval, hdef, hLdef]
    simp only [map_sub, _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.flip_apply]
    abel
  refine sub_eq_zero.1 (eq_zero_of_norm_le_mul_sq (K := C' * ‖Q‖) ?_ ?_)
  · have h1 := hC' h trivial
    rw [zero_apply, norm_zero, add_zero, _root_.add_apply,
      eq_neg_of_add_eq_zero_left heq, norm_neg] at h1
    refine h1.trans ?_
    rw [mul_assoc C', sq, ← mul_assoc ‖Q‖]
    exact mul_le_mul_of_nonneg_left (Q.le_opNorm₂ h h) hC'0
  · calc C' * ‖Q‖ * ‖h‖ ≤ C' * ‖Q‖ * (1 / (C' * ‖Q‖ + 1)) :=
          mul_le_mul_of_nonneg_left hh.le (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith

end Bilin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c : M → C₇}
  {q : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The quadratic part**, when the values of jets are of class `L⁴` with a uniform bound. -/
theorem exists_endBilin (hqm : AEStronglyMeasurable q (frameVolume e)) {B : ℝ}
    (hqB : ∀ x v w, ‖q x v w‖ ≤ B * ‖v‖ * ‖w‖) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖) :
    ∃ Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e),
      ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => q x (J.1 x).1 (K.1 x).1 := by
  have hm : ∀ J : ↥(frameSobolevJets V₈ he), MemLp (fun x => (J.1 x).1) 4 (frameVolume e) :=
    fun J => ⟨((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)).1,
      (hsob J).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)⟩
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
  obtain ⟨Q, hQ⟩ := exists_bilinLp_of_four (T.mkContinuous S fun J => by
    show ‖(hm J).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (hsob J)).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (norm_nonneg _)]) hqm hqB
  refine ⟨Q, fun J K => ?_⟩
  filter_upwards [hQ J K, (hm J).coeFn_toLp, (hm K).coeFn_toLp] with x h1 h2 h3
  rw [h1]
  show q x ((hm J).toLp _ x) ((hm K).toLp _ x) = _
  rw [h2, h3]

variable {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => q x (J.1 x).1 (K.1 x).1)

/-- A cut-off jet is of class `L⁴`. -/
theorem memLp_four_cut (hE : finrank ℝ E = 3) {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθc : HasCompactSupport θ) (J : ↥(frameSobolevJets V₈ he)) :
    MemLp (fun x => θ x • (J.1 x).1) 4 (frameVolume e) := by
  obtain ⟨h1, h2, h3, -⟩ := exists_cut_rep (he := he) hθ J
  obtain ⟨C, hC⟩ := exists_eLpNorm_six_le_of_compact (V := V₈) hE he hθc.isCompact
  have h6 := hC _ _ h1 h2 h3 fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨h1.1, lt_of_le_of_lt (eLpNorm_four_le_interpolation h1.1) (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1.2.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (h6.trans_lt ?_).ne))⟩
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2
    ⟨h1.eLpNorm_lt_top, ENNReal.sum_lt_top.2 fun i _ => (h2 i).eLpNorm_lt_top⟩)

/-- The values of a bounded sequence cut off by a function with compact support converge in `L⁴`
along a subsequence. -/
theorem exists_subseq_tendsto_four_cut (hE : finrank ℝ E = 3) {θ' : M → ℝ}
    (hθ' : IsBoundedCutoff e θ') (hθ'c : HasCompactSupport θ')
    {x : ℕ → ↥(frameSobolevJets V₈ he)} (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (G : M → V₈), StrictMono φ ∧ MemLp G 4 (frameVolume e) ∧
      (∀ n, AEStronglyMeasurable (fun z => θ' z • ((x (φ n)).1 z).1) (frameVolume e)) ∧
      Tendsto (fun n => eLpNorm ((fun z => θ' z • ((x (φ n)).1 z).1) - G) 4 (frameVolume e))
        atTop (𝓝 0) := by
  set A : ℝ := ‖jetSmul (V := V₈) he hθ'‖
  have hrep := fun n => exists_cut_rep (he := he) hθ' (x n)
  have hbound : ∀ n, eLpNorm (fun z => θ' z • ((x n).1 z).1) 2 (frameVolume e) +
      ∑ i, eLpNorm (fun z => ((jetSmul he hθ' (x n)).1 z).2 i) 2 (frameVolume e) ≤
        ((4 * A.toNNReal : ℝ≥0) : ℝ≥0∞) := fun n => by
    refine (hrep n).2.2.2.trans ?_
    push_cast
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (((jetSmul he hθ').le_opNorm _).trans
      (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) (hx n))))
  obtain ⟨φ, G, hφ, hG, hlim⟩ := exists_subseq_tendsto_eLpNorm_four_of_compact hE he
    hθ'c.isCompact (fun n => (hrep n).1) (fun n => (hrep n).2.1) (fun n => (hrep n).2.2.1)
    (fun n z hz => by simp [image_eq_zero_of_notMem_tsupport hz]) hbound
  exact ⟨φ, G, hφ, hG, fun n => (hrep _).1.1, hlim⟩

include hQ in
/-- The quadratic part against a fixed cut-off is compact along sequences. -/
theorem exists_subseq_cauchySeq_endBilin (hE : finrank ℝ E = 3)
    (hqm : AEStronglyMeasurable q (frameVolume e)) {B : ℝ}
    (hqB : ∀ x v w, ‖q x v w‖ ≤ B * ‖v‖ * ‖w‖) {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθc : HasCompactSupport θ) (hθ' : IsBoundedCutoff e θ') (hθ'c : HasCompactSupport θ')
    (hone : ∀ z, θ z ≠ 0 → θ' z = 1) (J : ↥(frameSobolevJets V₈ he))
    {x : ℕ → ↥(frameSobolevJets V₈ he)} (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => Q (jetSmul he hθ J) (x (φ n))) ∧
      CauchySeq fun n => Q (x (φ n)) (jetSmul he hθ J) := by
  obtain ⟨φ, G, hφ, hG, hm, hlim⟩ := exists_subseq_tendsto_four_cut hE hθ' hθ'c hx
  obtain ⟨hl, hr⟩ := cauchySeq_bilin_of_four hqm hqB (memLp_four_cut hE hθ hθc J)
    (g := fun n z => θ' z • ((x (φ n)).1 z).1) hm hG hlim
  refine ⟨φ, hφ, hl _ fun n => ?_, hr _ fun n => ?_⟩
  · filter_upwards [hQ (jetSmul he hθ J) (x (φ n)), coeFn_jetSmul he hθ J] with z h1 h2
    rw [h1, h2]
    by_cases hz : θ z = 0
    · simp [hz]
    · rw [hone z hz, one_smul]
  · filter_upwards [hQ (x (φ n)) (jetSmul he hθ J), coeFn_jetSmul he hθ J] with z h1 h2
    rw [h1, h2]
    by_cases hz : θ z = 0
    · simp [hz]
    · rw [hone z hz, one_smul]

include hQ in
/-- The derivative of the quadratic part cut off is compact. -/
theorem isCompactOperator_endBilin_cut (hE : finrank ℝ E = 3) (hqm : AEStronglyMeasurable q
      (frameVolume e)) {B : ℝ} (hqB : ∀ x v w, ‖q x v w‖ ≤ B * ‖v‖ * ‖w‖) {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) (hθc : HasCompactSupport θ) (J : ↥(frameSobolevJets V₈ he)) :
    IsCompactOperator (Q (jetSmul he hθ J)) ∧ IsCompactOperator (Q.flip (jetSmul he hθ J)) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L₀, hL₀, hKL⟩ := exists_compact_superset hθc.isCompact
  obtain ⟨θ', hθ'1, hθ'0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    (n := (⊤ : ℕ∞)) (isClosed_tsupport θ) hKL
  have hθ'c : HasCompactSupport θ' := HasCompactSupport.intro hL₀ hθ'0
  refine isCompactOperator_halves_of_subseq Q (jetSmul he hθ J) fun x hx => ?_
  exact exists_subseq_cauchySeq_endBilin hQ hE hqm hqB hθ hθc
    (isBoundedCutoff_of_hasCompactSupport (he := he) θ'.contMDiff hθ'c) hθ'c
    (fun z hz => (hθ'1.filter_mono (nhds_le_nhdsSet (subset_tsupport θ hz))).self_of_nhds) J hx

include hQ in
/-- **The derivative of the quadratic part is compact.** -/
theorem isCompactOperator_endBilin (hE : finrank ℝ E = 3) (hqm : AEStronglyMeasurable q
      (frameVolume e)) {B : ℝ} (hqB : ∀ x v w, ‖q x v w‖ ≤ B * ‖v‖ * ‖w‖) {θ : ℕ → M → ℝ}
    (hθ : ∀ k, IsBoundedCutoff e (θ k)) (hθc : ∀ k, HasCompactSupport (θ k))
    {J : ↥(frameSobolevJets V₈ he)}
    (hlim : Tendsto (fun k => jetSmul he (hθ k) J) atTop (𝓝 J)) :
    IsCompactOperator (Q J + Q.flip J) := by
  exact isCompactOperator_add_flip_of_tendsto Q hlim fun k =>
    isCompactOperator_endBilin_cut hQ hE hqm hqB (hθ k) (hθc k) J

variable (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

omit [T2Space M] [SigmaCompactSpace M] in
include hc hQ in
/-- The equation in `L²`. -/
private theorem add_endBilin_eq {J : ↥(frameSobolevJets V₈ he)}
    {a : Lp TripleSpace 2 (frameVolume e)}
    (h : ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = a x) :
    boundedLinearization he u c hc J + Q J J = a := Lp.ext (by
  filter_upwards [Lp.coeFn_add (boundedLinearization he u c hc J) (Q J J), hQ J J, h]
    with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3])

include hc hQ in
/-- **A non-degenerate solution is isolated.** -/
theorem eventually_eq_of_endEquation (hE : finrank ℝ E = 3) (hqm : AEStronglyMeasurable q
      (frameVolume e)) {B : ℝ} (hqB : ∀ x v w, ‖q x v w‖ ≤ B * ‖v‖ * ‖w‖) {θ : ℕ → M → ℝ}
    (hθ : ∀ k, IsBoundedCutoff e (θ k)) (hθc : ∀ k, HasCompactSupport (θ k))
    {J₀ : ↥(frameSobolevJets V₈ he)}
    (hlim : Tendsto (fun k => jetSmul he (hθ k) J₀) atTop (𝓝 J₀))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : ↥(frameSobolevJets V₈ he) →L[ℝ] Z} (hK : IsCompactOperator K) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ J, ‖J‖ ≤ C * (‖boundedLinearization he u c hc J‖ + ‖K J‖))
    (hinj : ∀ h, boundedLinearization he u c hc h + (Q J₀ + Q.flip J₀) h = 0 → h = 0)
    {a : Lp TripleSpace 2 (frameVolume e)}
    (h₀ : ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J₀ x + q x (J₀.1 x).1 (J₀.1 x).1 = a x) :
    ∀ᶠ J in 𝓝 J₀, (∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = a x) → J = J₀ := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  filter_upwards [eventually_eq_of_estimate (T := boundedLinearization he u c hc) Q J₀ hK
    (isCompactOperator_endBilin hQ hE hqm hqB hθ hθc hlim) hC hest hinj] with J hJ heq
  refine hJ ((add_endBilin_eq hQ hc heq).trans (add_endBilin_eq hQ hc h₀).symm)

omit [T2Space M] [SigmaCompactSpace M] in
include hc in
/-- **Finiteness**: a compact set of solutions each of which is isolated among solutions is
finite. -/
theorem finite_of_isCompact_endEquation {a : Lp TripleSpace 2 (frameVolume e)}
    {s : Set ↥(frameSobolevJets V₈ he)} (hs : IsCompact s)
    (heq : ∀ J ∈ s, ∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = a x)
    (hiso : ∀ J₀ ∈ s, ∀ᶠ J in 𝓝 J₀, (∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = a x) → J = J₀) :
    s.Finite := by
  obtain ⟨t, hts, ht⟩ := hs.elim_nhds_subcover
    (fun J₀ => {J | (∀ᵐ x ∂frameVolume e,
      boundedLinearization he u c hc J x + q x (J.1 x).1 (J.1 x).1 = a x) → J = J₀}) hiso
  refine t.finite_toSet.subset fun J hJ => ?_
  obtain ⟨J₀, hJ₀, hJJ₀⟩ := mem_iUnion₂.1 (ht hJ)
  exact (hJJ₀ (heq J hJ)) ▸ hJ₀

end SeibergWitten.Cylinder
