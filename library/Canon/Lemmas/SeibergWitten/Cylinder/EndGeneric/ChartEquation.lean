/-
The equations near a monopole in its slice, as one equation with parameters.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.Range
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Perturbed
import Canon.Lemmas.SeibergWitten.Generic.SliceMap

/-!
# The chart at a monopole of a cylindrical end

Near a monopole `c` the equations for a moved perturbation, in the slice of `c`, are one equation
`T_c h + Q (h, h) + κ = 0` on jets.  Its derivative at `h` has, on the pairs of the values, the
linearised operator at `c + h`; so a square integrable triple without function which is orthogonal
to that operator on compactly supported smooth triples is orthogonal to its range.

## Main results

* `SeibergWitten.Cylinder.exists_chartBilin`: the quadratic part `Q`.
* `SeibergWitten.Cylinder.chartEquation_eq_zero`: monopoles in the slice are solutions.
* `SeibergWitten.Cylinder.inner_chartDerivative_eq_zero`: the range of the derivative.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [T2Space M] [SigmaCompactSpace M] in
/-- **The quadratic part of the equations in the slice**, where values of jets are in `L⁴`. -/
theorem exists_chartBilin [SecondCountableTopology M]
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖) :
    ∃ Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e),
      ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x =>
        sliceFieldAt (direction he u x) (tripleToPair (J.1 x).1) (K.1 x).1 := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_potentialAt_le
  set S₀ := (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairProj ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  have hq : Continuous fun x => (sliceFieldAt (direction he u x)).comp tripleToPair :=
    (ContinuousLinearMap.precomp (V₈ →L[ℝ] TripleSpace) tripleToPair).continuous.comp
      ((ContinuousLinearMap.compL ℝ C₇ (V₈ →L[ℝ] TripleSpace) (V₈ →L[ℝ] TripleSpace) _
        ).continuous.comp (contMDiff_potentialAt he hu).continuous)
  have hbd : ∀ x (v w : V₈), ‖(sliceFieldAt (direction he u x)).comp tripleToPair v w‖ ≤
      ‖S₀‖ * (B * ‖tripleToPair‖ * ‖selectTriple‖) * ‖v‖ * ‖w‖ := fun x v w => calc
    _ = ‖S₀ (potentialAt (direction he u x) (tripleToPair v) (selectTriple w))‖ := rfl
    _ ≤ ‖S₀‖ * (B * ‖tripleToPair v‖ * ‖selectTriple w‖) :=
        S₀.le_opNorm_of_le (hB _ (norm_direction_le_one he u x) _ _)
    _ ≤ ‖S₀‖ * (B * (‖tripleToPair‖ * ‖v‖) * (‖selectTriple‖ * ‖w‖)) := by
        gcongr
        exacts [tripleToPair.le_opNorm v, selectTriple.le_opNorm w]
    _ = _ := by ring
  obtain ⟨Q, hQ⟩ := exists_endBilin (he := he)
    (q := fun x => (sliceFieldAt (direction he u x)).comp tripleToPair) hq.aestronglyMeasurable
    hbd hsob
  exact ⟨Q, hQ⟩

variable (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x =>
    sliceFieldAt (direction he u x) (tripleToPair (J.1 x).1) (K.1 x).1)

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The equations at `p + K` from those at `p`, on triples, for a triple without function. -/
theorem seibergWittenAt_slice_expansion (x : M) (p : C₇ × (Fin 3 → C₇)) (K : C₇ × (Fin 3 → C₇)) :
    pairToTriple (seibergWittenAt he u η x (p + K)) = pairToTriple (seibergWittenAt he u η x p) +
      pairProj (linearizationSymbol he u x p.1.1 p.1.2 (pairJetToTriple K)) +
      pairProj (linearizationCross (direction he u x) K.1
        (selectTriple (pairToTriple K.1))) := by
  have hs : selectTriple (pairToTriple K.1) = (1 / 2 : ℝ) • pairToTriple K.1 := by
    rw [selectTriple_apply]
    simp
  rw [seibergWittenAt_add, map_add, map_add, hs]
  simp only [map_smul, pairProj, ContinuousLinearMap.comp_apply]

include hc hQ in
/-- **Monopoles in the slice solve the equation of the chart**: `f = c + h` for the perturbation
moved by the one-form `μ`, with no function in `h` and none in its image. -/
theorem chartEquation_eq_zero (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    {μ : M → Fin 3 → ℝ} {κ : Lp TripleSpace 2 (frameVolume e)}
    (hκ : ⇑κ =ᵐ[frameVolume e] fun x => tripleEquiv ((0, -μ x, 0) : V₈))
    {f : M → C₇} (hfs : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hfeq : ∀ᵐ x ∂frameVolume e,
      seibergWittenAt he u (η + frameTwoForm he μ) x (f x, fun i => frameDeriv e i f x) = 0)
    {h : ↥(frameSobolevJets V₈ he)}
    (hval : ∀ᵐ x ∂frameVolume e, (h.1 x).1 = pairToTriple (f x - c x))
    (hgauge : ∀ᵐ x ∂frameVolume e,
      (linearizationSymbol he u x (c x).1 (c x).2 (h.1 x)).2.2 = 0) :
    boundedLinearization he u c hc h + Q h h + κ = 0 := by
  have hw : ContMDiff I 𝓘(ℝ, V₈) ∞ fun x => pairToTriple (f x - c x) :=
    pairToTriple.contMDiff.comp (hfs.sub hcs)
  have hder : ∀ᵐ x ∂frameVolume e, ∀ i, (h.1 x).2 i =
      pairToTriple (frameDeriv e i f x - frameDeriv e i c x) := ae_all_iff.2 fun i => by
    refine (((h.2 i).congr hval (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv he i (hw.of_le (by simp)))).trans (ae_of_all _ fun x => ?_)
    rw [frameDeriv_clm_apply e i pairToTriple ((hfs.sub hcs).mdifferentiableAt (by simp))]
    refine congrArg pairToTriple (eq_sub_of_add_eq ?_)
    rw [← frameDeriv_fun_add e i ((hfs.sub hcs).mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))]
    simp only [sub_add_cancel]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (boundedLinearization he u c hc h + Q h h) κ,
    Lp.coeFn_add (boundedLinearization he u c hc h) (Q h h), coeFn_boundedLinearization hc h,
    hQ h h, hκ, hval, hder, hgauge, hfeq, Lp.coeFn_zero TripleSpace 2 (frameVolume e)]
    with x h1 h2 hT hq hk hv hd hg hf h0
  set K : C₇ × (Fin 3 → C₇) :=
    (f x - c x, fun i => frameDeriv e i f x - frameDeriv e i c x) with hK
  have hJ : h.1 x = pairJetToTriple K := Prod.ext (by rw [hv]; simp [hK]) (funext fun i => by
    rw [hd i]; simp [hK])
  have hexp := seibergWittenAt_slice_expansion (he := he) (u := u) (η := η) x
    (c x, fun i => frameDeriv e i c x) K
  rw [show ((c x, fun i => frameDeriv e i c x) + K : C₇ × (Fin 3 → C₇)) =
      (f x, fun i => frameDeriv e i f x) from Prod.ext (by simp [hK]) (funext fun i => by simp [hK]),
    heq x, map_zero, zero_add] at hexp
  have hmove : seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = (0, μ x) := by
    have hfst := congrArg Prod.fst hf
    have hsnd := fun k => congrFun (congrArg Prod.snd hf) k
    refine Prod.ext ?_ (funext fun k => ?_)
    · exact hfst
    · have hk' := hsnd k
      simp only [seibergWittenAt, Pi.add_apply, ContinuousAlternatingMap.add_apply,
        frameTwoForm_apply_succ, Prod.snd_zero, Pi.zero_apply] at hk' ⊢
      linarith
  rw [h1, Pi.add_apply, h2, Pi.add_apply, hT, hq, hk, h0, Pi.zero_apply, sliceFieldAt_apply,
    hJ, ← map_add, ← map_add]
  refine (congrArg tripleEquiv ?_).trans tripleEquiv.map_zero
  have hsplit : linearizationSymbol he u x (c x).1 (c x).2 (pairJetToTriple K) =
      pairProj (linearizationSymbol he u x (c x).1 (c x).2 (pairJetToTriple K)) :=
    Prod.ext rfl (Prod.ext rfl (by rw [← hJ]; exact hg))
  rw [hsplit]
  simp only [pairJetToTriple_apply, pairToTriple_apply, tripleToPair_apply] at hexp ⊢
  rw [← hexp, hmove]
  simp [Prod.ext_iff]

variable {f : M → C₇} {h : ↥(frameSobolevJets V₈ he)}

include hc hQ in
/-- **The range of the derivative**: what has no function and is orthogonal to the operator at
`c + h` on compactly supported smooth triples is orthogonal to the range of the derivative. -/
theorem inner_chartDerivative_eq_zero (hend : IsCylindricalEnd he u τ)
    (hval : ∀ᵐ x ∂frameVolume e, (h.1 x).1 = pairToTriple (f x - c x))
    {w : Lp TripleSpace 2 (frameVolume e)}
    (hw : ∀ᵐ x ∂frameVolume e, (tripleEquiv.symm (w x) : V₈).2.2 = 0)
    (horth : ∀ q : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ q → HasCompactSupport q →
      ∫ x, ⟪w x, tripleEquiv (linearizedValue he u f q x)⟫ ∂frameVolume e = 0)
    (J : ↥(frameSobolevJets V₈ he)) :
    ⟪w, (boundedLinearization he u c hc + Q h + Q.flip h) J⟫ = 0 := by
  refine induction_on_smooth (P := fun J =>
      ⟪w, (boundedLinearization he u c hc + Q h + Q.flip h) J⟫ = 0) hend
    (isClosed_eq (continuous_const.inner (ContinuousLinearMap.continuous _)) continuous_const)
    (fun K q hq hqc hK => ?_) J
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (horth q hq hqc)
  simp only [_root_.add_apply, ContinuousLinearMap.flip_apply]
  filter_upwards [Lp.coeFn_add (boundedLinearization he u c hc K + Q h K) (Q K h),
    Lp.coeFn_add (boundedLinearization he u c hc K) (Q h K), coeFn_boundedLinearization hc K,
    hQ h K, hQ K h, hw, hval, hK] with x h1 h2 hT hq1 hq2 hwx hv hKx
  have h0 : (h.1 x).1.2.2 = 0 := by rw [hv]; simp
  rw [h1, Pi.add_apply, h2, Pi.add_apply, hT, hq1, hq2, sliceFieldAt_apply, sliceFieldAt_apply,
    add_assoc, ← map_add tripleEquiv (pairProj _), pairProj_cross_selectTriple _ h0, ← map_add,
    hKx, hv, linearizedValue]
  obtain ⟨v, hv'⟩ := tripleEquiv.surjective (w x)
  rw [← hv', ContinuousLinearEquiv.symm_apply_apply] at hwx
  have hadd := linearizationSymbol_add_cross (he := he) (u := u) x (c x) (f x - c x)
    (q x, fun i => frameDeriv e i q x)
  rw [add_sub_cancel] at hadd
  have hpair : tripleToPair (pairToTriple (f x - c x)) = f x - c x := rfl
  rw [← hv', hadd, hpair, inner_tripleEquiv 0, inner_tripleEquiv 0, hwx]
  generalize linearizationCross (direction he u x) (f x - c x) (q x) = z
  simp [spinorInner, pairProj_apply, mul_add]

end SeibergWitten.Cylinder

end
