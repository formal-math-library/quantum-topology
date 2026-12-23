/-
Solutions of class `L²_1` of the monopole equations on a manifold with a cylindrical end are
smooth.
-/
import Canon.Lemmas.Analysis.LongNeck.WeakSolution
import Canon.Lemmas.SeibergWitten.Cylinder.EndIndex
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Finite
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Regularity.Gain
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Newton

/-!
# Regularity of the monopoles of a manifold with a cylindrical end

Let `c` be a smooth configuration tending to a constant `(s, 0)` with `s ≠ 0` at the end, `J` a
triple of class `L²_1`, and let the values of jets be of class `L⁴` with a uniform bound.  For
bilinear fields `r`, `q` and a triple `B` of class `L²_1`, the operator
`T_c + r (B, ·) + 2 q (J, ·)` differs from `T_c` by a compact operator, so when symmetric it has
index zero and its square integrable weak solutions are of class `L²_1`.  So a solution of
`T_c J + r (B, J) + q (J, J) = a` with `B` and `a` smooth gains derivatives locally and is
smooth.

If `J` has no function, the function of `T_c J` vanishes and the equations hold at `c + J`, this
applies to the part of degree two of the equations, and `c + J` is a monopole.

## Main results

* `SeibergWitten.Cylinder.exists_jet_of_forall_integral`: weak solutions of the derivative are
  solutions.
* `SeibergWitten.Cylinder.exists_contMDiff_of_endEquation`: solutions are smooth.
* `SeibergWitten.Cylinder.exists_isEndMonopole_of_jet`: they give monopoles.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The part of degree two of the equations on triples, as a field of bilinear maps. -/
def endQuadratic (n : Fin 3 → ℝ) : V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace :=
  (1 / 2 : ℝ) • (pairPotentialAt n ∘L tripleToPair)

/-- Its value. -/
theorem endQuadratic_apply (n : Fin 3 → ℝ) (v w : V₈) :
    endQuadratic n v w = (1 / 2 : ℝ) • pairPotentialAt n (tripleToPair v) w := rfl

/-- It is the part of degree two on the pairs. -/
theorem endQuadratic_eq (n : Fin 3 → ℝ) (v w : V₈) :
    endQuadratic n v w =
      pairToTripleSpace (monopoleQuadratic n (tripleToPair v) (tripleToPair w)) := by
  rw [endQuadratic_apply, pairPotentialAt_apply, monopoleQuadratic_apply, map_smul]
  rfl

/-- It is symmetric in the two triples. -/
theorem endQuadratic_comm (n : Fin 3 → ℝ) (v w : V₈) :
    endQuadratic n v w = endQuadratic n w v := by
  have h : ∀ (p : C₇) (x : V₈),
      pairPotentialAt n p x = pairPotentialAt n p (pairToTriple (tripleToPair x)) := fun p x => by
    simp [pairPotentialAt_apply]
  rw [endQuadratic_apply, endQuadratic_apply, h, pairPotentialAt_comm, ← h]

/-- It has one bound for all unit directions. -/
theorem exists_norm_endQuadratic_le :
    ∃ B : ℝ, ∀ n : Fin 3 → ℝ, ‖n‖ ≤ 1 → ∀ v w : V₈,
      ‖endQuadratic n v w‖ ≤ B * ‖v‖ * ‖w‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_monopoleQuadratic_le
  refine ⟨‖pairToTripleSpace‖ * (K * ‖tripleToPair‖ ^ 2), fun n hn v w => ?_⟩
  rw [endQuadratic_eq]
  refine (pairToTripleSpace.le_opNorm_of_le ((hK n hn _ _).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (tripleToPair.le_opNorm v) (tripleToPair.le_opNorm w)
      (norm_nonneg _) (by positivity)) hK0))).trans (le_of_eq (by ring))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}

/-- The operator is that of the trivial configuration plus the term linear in the configuration. -/
theorem coeFn_boundedLinearization_zero
    (h : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (J : ↥(frameSobolevJets V₈ he)) :
    boundedLinearization he u c h J =ᵐ[frameVolume e] fun x =>
      operatorZeroAt he u x (J.1 x) + potentialAt (direction he u x) (c x) (J.1 x).1 := by
  filter_upwards [coeFn_boundedLinearization_eq h J] with x hx
  rw [hx, linearizationField, operatorZeroAt]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
  abel

variable [T2Space M] [SigmaCompactSpace M]
  (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
    eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)

section Quadratic

variable {r q : M → V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace}
  (hrc : Continuous r) (hra : ∀ x h p p', ⟪r x h p, tripleEquiv p'⟫ = ⟪tripleEquiv p, r x h p'⟫)
  {Br : ℝ} (hrB : ∀ x v w, ‖r x v w‖ ≤ Br * ‖v‖ * ‖w‖)
  (hqc : Continuous q) (hqs : ∀ x p p', q x p p' = q x p' p)
  (hqa : ∀ x h p p', ⟪q x h p, tripleEquiv p'⟫ = ⟪tripleEquiv p, q x h p'⟫)
  {B : ℝ} (hqB : ∀ x v w, ‖q x v w‖ ≤ B * ‖v‖ * ‖w‖)

omit [T2Space M] [SigmaCompactSpace M] in
include hqs in
/-- The value of the derivative of the quadratic part at a jet. -/
private theorem coeFn_add_flip {Q : ↥(frameSobolevJets V₈ he) →L[ℝ]
      ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => q x (J.1 x).1 (K.1 x).1)
    (J b : ↥(frameSobolevJets V₈ he)) :
    (Q J + Q.flip J) b =ᵐ[frameVolume e] fun x => ((2 : ℝ) • q x) (J.1 x).1 (b.1 x).1 := by
  rw [_root_.add_apply, ContinuousLinearMap.flip_apply]
  filter_upwards [Lp.coeFn_add (Q J b) (Q b J), hQ J b, hQ b J] with x h h1 h2
  rw [h, Pi.add_apply, h1, h2, hqs x (b.1 x).1]
  exact (two_smul ℝ (q x (J.1 x).1 (b.1 x).1)).symm

omit [SigmaCompactSpace M] [T2Space M] in
include hra hqa in
/-- It is symmetric. -/
private theorem inner_perturbation
    {L : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    {B₀ J : ↥(frameSobolevJets V₈ he)}
    (hL : ∀ b, L b =ᵐ[frameVolume e]
      fun x => r x (B₀.1 x).1 (b.1 x).1 + ((2 : ℝ) • q x) (J.1 x).1 (b.1 x).1)
    (a b : ↥(frameSobolevJets V₈ he)) :
    ⟪L a, tripleIncl he b⟫ = ⟪tripleIncl he a, L b⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hL a, hL b, coeFn_tripleIncl he a, coeFn_tripleIncl he b] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [_root_.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hqa, hra]

include hend in
/-- The product with a fixed jet is compact. -/
private theorem isCompactOperator_endBilin_left (hE : finrank ℝ E = 3)
    {Q : ↥(frameSobolevJets V₈ he) →L[ℝ]
      ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => r x (J.1 x).1 (K.1 x).1)
    (hrm : AEStronglyMeasurable r (frameVolume e)) {Br : ℝ}
    (hrB : ∀ x v w, ‖r x v w‖ ≤ Br * ‖v‖ * ‖w‖) (B₀ : ↥(frameSobolevJets V₈ he)) :
    IsCompactOperator (Q B₀) := by
  obtain ⟨θ, C, -, hθ, hb, hθs, h1⟩ := hend.exists_exhaustion
  exact isCompactOperator_of_tendsto
    ((Q.continuous.tendsto B₀).comp (tendsto_jetSmul hθ hb h1 B₀))
    (Eventually.of_forall fun n => (isCompactOperator_endBilin_cut hQ hE hrm hrB (hθ n)
      ((hend.isCompact_le _).of_isClosed_subset (isClosed_tsupport _) (hθs n)) B₀).1)

include hend hsob hrc hra hrB hqc hqs hqa hqB in
/-- The perturbation by a fixed jet and the derivative of the quadratic part at a jet is compact
and symmetric. -/
private theorem exists_perturbation (hE : finrank ℝ E = 3)
    (B₀ J : ↥(frameSobolevJets V₈ he)) :
    ∃ L : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      IsCompactOperator L ∧
      (∀ b, L b =ᵐ[frameVolume e]
        fun x => r x (B₀.1 x).1 (b.1 x).1 + ((2 : ℝ) • q x) (J.1 x).1 (b.1 x).1) ∧
      ∀ a b, ⟪L a, tripleIncl he b⟫ = ⟪tripleIncl he a, L b⟫ := by
  have : ProperSpace (V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) := FiniteDimensional.proper ℝ _
  have hqm : AEStronglyMeasurable q (frameVolume e) := hqc.aestronglyMeasurable
  have hrm : AEStronglyMeasurable r (frameVolume e) := hrc.aestronglyMeasurable
  obtain ⟨Q, hQ⟩ := exists_endBilin (he := he) hqm hqB hsob
  obtain ⟨Qr, hQr⟩ := exists_endBilin (he := he) hrm hrB hsob
  obtain ⟨θ, C, -, hθ, hb, hθs, h1⟩ := hend.exists_exhaustion
  have hθc : ∀ n, HasCompactSupport (θ n) := fun n =>
    (hend.isCompact_le _).of_isClosed_subset (isClosed_tsupport _) (hθs n)
  have hL : ∀ b, (Qr B₀ + (Q J + Q.flip J)) b =ᵐ[frameVolume e]
      fun x => r x (B₀.1 x).1 (b.1 x).1 + ((2 : ℝ) • q x) (J.1 x).1 (b.1 x).1 := fun b => by
    filter_upwards [Lp.coeFn_add (Qr B₀ b) ((Q J + Q.flip J) b), hQr B₀ b,
      coeFn_add_flip hqs hQ J b] with x h h2 h3
    rw [_root_.add_apply, h, Pi.add_apply, h2, h3]
  exact ⟨_, (isCompactOperator_endBilin_left hend hE hQr hrm hrB B₀).add
    (isCompactOperator_endBilin hQ hE hqm hqB hθ hθc (tendsto_jetSmul hθ hb h1 J)),
    hL, inner_perturbation hra hqa hL⟩

include hend hs hu hlim hc hsob hrc hra hrB hqc hqs hqa hqB in
/-- **Weak solutions of the derivative are solutions.**  A square integrable weak solution,
tested on smooth triples with compact support, of `T_c + r (B₀, ·) + 2 q (J, ·)` is of class
`L²_1`. -/
theorem exists_jet_of_forall_integral (hE : finrank ℝ E = 3)
    (B₀ J : ↥(frameSobolevJets V₈ he))
    {w : M → V₈} {R : M → TripleSpace} (hw : MemLp w 2 (frameVolume e))
    (hR : MemLp R 2 (frameVolume e))
    (hweak : ∀ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b → HasCompactSupport b →
      ∫ x, ⟪tripleEquiv (w x), operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) +
          (potentialAt (direction he u x) (c x) (b x) +
            (r x (B₀.1 x).1 (b x) + ((2 : ℝ) • q x) (J.1 x).1 (b x)))⟫ ∂frameVolume e =
        ∫ x, ⟪R x, tripleEquiv (b x)⟫ ∂frameVolume e) :
    ∃ a : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (a.1 x).1 = w x) ∧
      ∀ᵐ x ∂frameVolume e, operatorZeroAt he u x (a.1 x) +
        (potentialAt (direction he u x) (c x) (a.1 x).1 +
          (r x (B₀.1 x).1 (a.1 x).1 + ((2 : ℝ) • q x) (J.1 x).1 (a.1 x).1)) = R x := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨L, hLc, hL, hLs⟩ :=
    exists_perturbation hend hsob hrc hra hrB hqc hqs hqa hqB hE B₀ J
  obtain ⟨hT, hi⟩ := isFredholm_boundedLinearization hend hs hu hc hlim
  set T := boundedLinearization he u c hc
  have hTL : ∀ b, (fun x => operatorZeroAt he u x (b.1 x) +
      (potentialAt (direction he u x) (c x) (b.1 x).1 +
        (r x (B₀.1 x).1 (b.1 x).1 + ((2 : ℝ) • q x) (J.1 x).1 (b.1 x).1)))
          =ᵐ[frameVolume e] ⇑(T b + L b) := fun b => by
    filter_upwards [Lp.coeFn_add (T b) (L b), coeFn_boundedLinearization_zero hc b, hL b]
      with x h h1 h2
    rw [h, Pi.add_apply, h1, h2, add_assoc]
  have hw' : MemLp (fun x => tripleEquiv (w x)) 2 (frameVolume e) :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace).comp_memLp' hw
  have hclosed : IsClosed {b : ↥(frameSobolevJets V₈ he) |
      ⟪hw'.toLp _, T b + L b⟫ = ⟪hR.toLp R, tripleIncl he b⟫} :=
    isClosed_eq (continuous_const.inner (T.continuous.add L.continuous))
      (continuous_const.inner (tripleIncl he).continuous)
  obtain ⟨a, ha, haeq⟩ := LongNeck.exists_eq_of_forall_inner (injective_tripleIncl he) hT hi hLc
    (inner_boundedLinearization hend hu hc) hLs (v := hw'.toLp _) (k := hR.toLp R)
    fun b => induction_on_smooth hend hclosed (fun b φ hφ hφc hb => by
      refine ((L2.inner_def _ _).trans ((integral_congr_ae ?_).trans ((hweak φ hφ hφc).trans
        (integral_congr_ae ?_)))).trans (L2.inner_def _ _).symm
      · filter_upwards [hw'.coeFn_toLp, hTL b, hb] with x h1 h2 h3
        rw [h1, ← h2, h3]
      · filter_upwards [hR.coeFn_toLp, coeFn_tripleIncl he b, hb] with x h1 h2 h3
        rw [h1, h2, h3]) b
  refine ⟨a, ?_, ?_⟩
  · have h := coeFn_tripleIncl he a
    rw [ha] at h
    filter_upwards [h, hw'.coeFn_toLp] with x h1 h2
    exact tripleEquiv.injective (h1.symm.trans h2)
  · have h := hTL a
    rw [haeq] at h
    exact h.trans hR.coeFn_toLp

include hend hs hu hlim hc hsob hra hrB hqs hqa hqB in
/-- **Solutions are smooth.**  A jet solving `T_c J + r (B₀, J) + q (J, J) = a` at a smooth
configuration, with smooth, bounded and symmetric `r` and `q`, with `a` smooth and with `B₀`
almost everywhere equal to the smooth `b₀`, is the jet of a smooth triple. -/
theorem exists_contMDiff_of_endEquation (hE : finrank ℝ E = 3)
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hr : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ r)
    (hq : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ q)
    (B₀ J : ↥(frameSobolevJets V₈ he)) {b₀ : M → V₈} (hb₀ : ContMDiff I 𝓘(ℝ, V₈) ∞ b₀)
    (hB₀ : ∀ᵐ x ∂frameVolume e, (B₀.1 x).1 = b₀ x) {a : M → TripleSpace}
    (ha : ContMDiff I 𝓘(ℝ, TripleSpace) ∞ a)
    (heq : ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc J x +
      r x (B₀.1 x).1 (J.1 x).1 + q x (J.1 x).1 (J.1 x).1 = a x) :
    ∃ w : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ w ∧
      ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x) := by
  set A : M → V₈ →L[ℝ] TripleSpace := fun x =>
    potentialAt (direction he u x) (c x) + r x (b₀ x) with hAdef
  have hA : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] TripleSpace) ∞ A :=
    (contMDiff_bilin (ContinuousLinearMap.id ℝ (C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace))
      (contMDiff_potentialAt he hu) hcs).add
    (contMDiff_bilin (ContinuousLinearMap.id ℝ (V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace)) hr hb₀)
  refine exists_contMDiff_ae_eq_of_quadratic he hu A (fun x => (2 : ℝ) • q x)
    (fun x => (J.1 x).1) hA (fun w R hw hR hweak => ?_)
    hE hq hqs (fun _ => rfl) (fun x h p p' => ?_) J (fun _ => rfl) ha ?_
  · obtain ⟨y, hy, hyeq⟩ := exists_jet_of_forall_integral hend hs hu hc hlim hsob hr.continuous hra
      hrB hq.continuous hqs hqa hqB hE B₀ J hw hR fun b hb hbc => by
        refine (integral_congr_ae ?_).trans (hweak b hb hbc)
        filter_upwards [hB₀] with x hx
        simp only [hAdef, _root_.add_apply, hx, add_assoc]
    refine ⟨y, hy, ?_⟩
    filter_upwards [hyeq, hB₀] with x h1 h2
    simpa only [hAdef, _root_.add_apply, ← h2, add_assoc] using h1
  · simp only [hAdef, _root_.add_apply, _root_.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_potentialAt he hu, hqa, hra]
  · filter_upwards [heq, coeFn_boundedLinearization_zero hc J, hB₀] with x h1 h2 h3
    simpa only [hAdef, _root_.add_apply, ← h3, h2, add_assoc] using h1

end Quadratic

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hu in
/-- The part of degree two of the equations is smooth. -/
theorem contMDiff_endQuadratic :
    ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞
      fun x => endQuadratic (direction he u x) :=
  ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := (1 / 2 : ℝ))).smul
    (contMDiff_bilin (ContinuousLinearMap.compL ℝ V₈ C₇ (V₈ →L[ℝ] TripleSpace))
      (contMDiff_pairPotentialAt he hu) (contMDiff_const (c := tripleToPair)))).congr fun _ => rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hu in
/-- The equations at the jet of a smooth configuration are smooth. -/
theorem contMDiff_seibergWittenAt_jet {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) :
    ContMDiff I 𝓘(ℝ, C₇) ∞
      fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) := by
  have hj : ContMDiff I 𝓘(ℝ, C₇ × (Fin 3 → C₇)) ∞ fun x => (c x, fun i => frameDeriv e i c x) :=
    hcs.prodMk_space (contMDiff_pi_space.2 fun i =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hcs)
  have hlin : ContMDiff I 𝓘(ℝ, TripleSpace) ∞
      fun x => operatorZeroAt he u x (pairJetToTriple (c x, fun i => frameDeriv e i c x)) :=
    contMDiff_bilin (ContinuousLinearMap.id ℝ (V₈ × (Fin 3 → V₈) →L[ℝ] TripleSpace))
      (contMDiff_operatorZeroAt he hu) (pairJetToTriple.contMDiff.comp hj)
  have hquad : ContMDiff I 𝓘(ℝ, TripleSpace) ∞
      fun x => pairPotentialAt (direction he u x) (c x) (pairToTriple (c x)) :=
    contMDiff_bilin (ContinuousLinearMap.id ℝ (V₈ →L[ℝ] TripleSpace))
      (contMDiff_bilin (ContinuousLinearMap.id ℝ (C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace))
        (contMDiff_pairPotentialAt he hu) hcs) (pairToTriple.contMDiff.comp hcs)
  have hP := (tripleToPair ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)).contMDiff
    (n := (⊤ : ℕ∞))
  refine ((contMDiff_seibergWittenAt_zero he hu hη).add
    ((hP.comp hlin).add ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := (1 / 2 : ℝ))).smul
      (hP.comp hquad)))).congr fun x => ?_
  rw [← seibergWittenAt_zero_add, add_assoc]
  simp [operatorZeroAt_apply, pairPotentialAt_apply]

variable {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {R : M → C₇}

omit [T2Space M] [SigmaCompactSpace M] in
include hc in
/-- The equations at `c + J` are the equation `T_c J + q (J, J) = a` on triples, for a triple with
no function and with vanishing function of its image. -/
theorem boundedLinearization_add_quadratic (J : ↥(frameSobolevJets V₈ he))
    (hfun : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0 ∧ ∀ i, ((J.1 x).2 i).2.2 = 0)
    (hgauge : ∀ᵐ x ∂frameVolume e,
      (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)).2.2 = 0)
    (heq : ∀ᵐ x ∂frameVolume e, seibergWittenAt he u η x (c x + tripleToPair (J.1 x).1,
      fun i => frameDeriv e i c x + tripleToPair ((J.1 x).2 i)) = 0) :
    ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc J x +
        pairToTripleSpace (monopoleQuadratic (direction he u x) (tripleToPair (J.1 x).1)
          (tripleToPair (J.1 x).1)) =
      pairToTripleSpace
        (-seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) := by
  filter_upwards [coeFn_boundedLinearization hc J, hfun, hgauge, heq] with x hT h hg hx
  have hJ : pairJetToTriple (tripleToPair (J.1 x).1, fun i => tripleToPair ((J.1 x).2 i)) =
      J.1 x := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (funext fun i => Prod.ext rfl
      (Prod.ext rfl ?_)) <;> simp [h.1, h.2]
  rw [show ((c x + tripleToPair (J.1 x).1,
        fun i => frameDeriv e i c x + tripleToPair ((J.1 x).2 i)) : C₇ × (Fin 3 → C₇)) =
      (c x, fun i => frameDeriv e i c x) +
        (tripleToPair (J.1 x).1, fun i => tripleToPair ((J.1 x).2 i)) from rfl,
    seibergWittenAt_add_quadratic, hJ] at hx
  have hsym : tripleEquiv (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)) =
      pairToTripleSpace
        (tripleToPair (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x))) :=
    congrArg tripleEquiv (Prod.ext rfl (Prod.ext rfl hg))
  rw [hT, hsym, ← map_add]
  exact congrArg _ (eq_neg_of_add_eq_zero_right ((add_assoc _ _ _).symm.trans hx))

include hend hs hu hlim hc hsob in
/-- A solution of class `L²_1` is smooth. -/
theorem exists_contMDiff_of_monopoleEquation (hE : finrank ℝ E = 3)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (J : ↥(frameSobolevJets V₈ he)) (hfun : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (hgauge : ∀ᵐ x ∂frameVolume e,
      (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)).2.2 = 0)
    (heq : ∀ᵐ x ∂frameVolume e, seibergWittenAt he u η x (c x + tripleToPair (J.1 x).1,
      fun i => frameDeriv e i c x + tripleToPair ((J.1 x).2 i)) = 0) :
    ∃ w : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ w ∧
      ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x) := by
  have hfun' : ∀ᵐ x ∂frameVolume e, ∀ i, ((J.1 x).2 i).2.2 = 0 := ae_all_iff.2 fun i =>
    (((J.2 i).clm_comp ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)))).congr hfun (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_zero he i)
  obtain ⟨K, hK⟩ := exists_norm_endQuadratic_le
  refine exists_contMDiff_of_endEquation hend hs hu hc hlim hsob (r := fun _ => 0)
    (fun _ _ _ _ => by simp) (Br := 0) (fun _ _ _ => by simp)
    (q := fun x => endQuadratic (direction he u x)) (fun x => endQuadratic_comm _)
    (fun x h p p' => ?_) (fun x v w => hK _ (norm_direction_le_one he u x) v w)
    hE hcs contMDiff_const (contMDiff_endQuadratic hu) 0 J (b₀ := fun _ => 0) contMDiff_const ?_
    (a := fun x => pairToTripleSpace
      (-seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)))
    (pairToTripleSpace.contMDiff.comp (contMDiff_seibergWittenAt_jet hu hη hcs).neg) ?_
  · rw [endQuadratic_apply, endQuadratic_apply, real_inner_smul_left, real_inner_smul_right,
      inner_pairPotentialAt he hu]
  · filter_upwards [Lp.coeFn_zero (V₈ × (Fin 3 → V₈)) 2 (frameVolume e)] with x hx
    rw [ZeroMemClass.coe_zero, hx]
    rfl
  · filter_upwards [boundedLinearization_add_quadratic hc J (hfun.and hfun') hgauge heq]
      with x hx
    rwa [endQuadratic_eq, _root_.zero_apply, _root_.zero_apply, add_zero]

include hend hs hu hlim hc hsob in
/-- **A solution of class `L²_1` is a monopole.**  If `J` has no function, the function of
`T_c J` vanishes and the equations hold at `c + J`, then `c + J` is the jet of a monopole. -/
theorem exists_isEndMonopole_of_jet (hE : finrank ℝ E = 3)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hcR : MemLp (fun x => c x - R x) 2 (frameVolume e))
    (hcR' : ∀ i, MemLp (fun x => frameDeriv e i c x - frameDeriv e i R x) 2 (frameVolume e))
    (J : ↥(frameSobolevJets V₈ he)) (hfun : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0)
    (hgauge : ∀ᵐ x ∂frameVolume e,
      (linearizationSymbol he u x (c x).1 (c x).2 (J.1 x)).2.2 = 0)
    (heq : ∀ᵐ x ∂frameVolume e, seibergWittenAt he u η x (c x + tripleToPair (J.1 x).1,
      fun i => frameDeriv e i c x + tripleToPair ((J.1 x).2 i)) = 0) :
    ∃ f : M → C₇, IsEndMonopole he u η R f ∧ ∀ᵐ x ∂frameVolume e,
      f x = c x + tripleToPair (J.1 x).1 ∧
        ∀ i, frameDeriv e i f x = frameDeriv e i c x + tripleToPair ((J.1 x).2 i) := by
  obtain ⟨w, hw, hJw⟩ :=
    exists_contMDiff_of_monopoleEquation hend hs hu hc hlim hsob hE hη hcs J hfun hgauge heq
  set f : M → C₇ := fun x => c x + tripleToPair (w x) with hf
  have hwP : ContMDiff I 𝓘(ℝ, C₇) ∞ fun x => tripleToPair (w x) := tripleToPair.contMDiff.comp hw
  have hfs : ContMDiff I 𝓘(ℝ, C₇) ∞ f := hcs.add hwP
  have hfd : ∀ i x, frameDeriv e i f x =
      frameDeriv e i c x + tripleToPair (frameDeriv e i w x) := fun i x => by
    rw [hf, frameDeriv_fun_add e i (hcs.mdifferentiableAt (by simp))
      (hwP.mdifferentiableAt (by simp)),
      frameDeriv_clm_apply e i tripleToPair (hw.mdifferentiableAt (by simp))]
  have hae : ∀ᵐ x ∂frameVolume e, f x = c x + tripleToPair (J.1 x).1 ∧
      ∀ i, frameDeriv e i f x = frameDeriv e i c x + tripleToPair ((J.1 x).2 i) := by
    filter_upwards [hJw] with x hx
    refine ⟨by rw [hx], fun i => ?_⟩
    rw [hfd i x, hx]
  have hJ2 := Lp.memLp J.1
  refine ⟨f, ⟨hfs, ?_, ?_, fun i => ?_⟩, hae⟩
  · have := isOpenPosMeasure_frameVolume he
    have hcont : Continuous fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) :=
      (contMDiff_seibergWittenAt_jet hu hη hfs).continuous
    have h0 : (fun x => seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x))
        =ᵐ[frameVolume e] fun _ => (0 : C₇) := by
      filter_upwards [hae, heq] with x hx h
      rw [hx.1, funext hx.2]
      exact h
    exact congrFun (Measure.eq_of_ae_eq h0 hcont continuous_const)
  · refine MemLp.ae_eq ?_ (hcR.add ((tripleToPair ∘L
      ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' hJ2))
    filter_upwards [hae] with x hx
    simp [hx.1, add_sub_right_comm]
  · refine MemLp.ae_eq ?_ ((hcR' i).add ((tripleToPair ∘L (ContinuousLinearMap.proj i ∘L
      ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' hJ2))
    filter_upwards [hae] with x hx
    simp [hx.2 i, add_sub_right_comm]

end SeibergWitten.Cylinder

end
