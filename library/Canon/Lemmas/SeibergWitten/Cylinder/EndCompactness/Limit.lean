/-
Configurations of small residual which converge in `L²_1` tend to a smooth monopole up to phases.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ExactSlice
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeFixedPoint
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeInjective
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Screen
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.SliceMonopole

/-!
# The limit monopole

On a manifold with an end let smooth configurations `f n` converge in `L²_1` relative to a
configuration `c` with bounded defect, their residuals tending to zero in square mean.  At a smooth
`b`, equal to `c` off a compact set and near the limit, small phases move them into the slice at
`b`; there their differences from `b` solve the equations up to the residuals, are bounded and
converge in square mean, so by interpolation and the estimate of the operator they converge in
`L²_1`.  The limit solves the equations in the slice exactly, so it is a smooth monopole, and
phases with compact support carry the configurations to it in square mean.

## Main results

* `SeibergWitten.Cylinder.exists_limit_monopole`: the limit monopole.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

section Abstract

variable {X L W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Bounded solutions of equations of degree two with right-hand sides tending to zero form a
Cauchy sequence if their images in the weaker norm do. -/
private theorem cauchySeq_of_equation {T ι : X →L[ℝ] L} {T₄ : X →L[ℝ] W}
    {Q : X →L[ℝ] X →L[ℝ] L} {b : X} {A : L} {R : ℕ → L} {J : ℕ → X} {C A₀ N : ℝ}
    (hC : 0 ≤ C) (hA₀ : 0 ≤ A₀) (hN : 0 ≤ N)
    (hest : ∀ x, ‖x‖ ≤ C * (‖T x + Q b x‖ + ‖ι x‖))
    (hQ : ∀ x y, ‖Q x y‖ ≤ A₀ * ‖T₄ x‖ * ‖T₄ y‖)
    (hT₄ : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T₄ x‖ ≤ ε * ‖x‖ + C * ‖ι x‖)
    (hJ : ∀ n, ‖J n‖ ≤ N) (heq : ∀ n, T (J n) + Q b (J n) + (1 / 2 : ℝ) • Q (J n) (J n) + A = R n)
    (hR : Tendsto R atTop (𝓝 0)) (hι : CauchySeq fun n => ι (J n)) : CauchySeq J := by
  obtain ⟨a, ha, ha'⟩ : ∃ a, 0 ≤ a ∧ a = A₀ * (‖T₄‖ * N) :=
    ⟨_, mul_nonneg hA₀ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg T₄) hN), rfl⟩
  obtain ⟨C₄, hC₄, hfour⟩ := hT₄ (1 / (2 * (C * a) + 1)) (by positivity)
  have key : ∀ n m, ‖J n - J m‖ ≤
      2 * C * (‖R n - R m‖ + (a * C₄ + 1) * ‖ι (J n) - ι (J m)‖) := fun n m => by
    set x := J n - J m with hx
    have h1 : T x + Q b x = R n - R m - (1 / 2 : ℝ) • (Q (J n) x + Q x (J m)) := by
      simp only [hx, ← heq, map_sub, _root_.sub_apply, smul_add, smul_sub]
      abel
    have h2 : ∀ i, ‖T₄ (J i)‖ ≤ ‖T₄‖ * N := fun i => T₄.le_opNorm_of_le (hJ i)
    have h3 : ‖(1 / 2 : ℝ) • (Q (J n) x + Q x (J m))‖ ≤ a * ‖T₄ x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have e1 := (hQ (J n) x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2 n) hA₀) (norm_nonneg _))
      have e2 : ‖Q x (J m)‖ ≤ A₀ * ‖T₄ x‖ * (‖T₄‖ * N) :=
        (hQ x (J m)).trans (mul_le_mul_of_nonneg_left (h2 m) (mul_nonneg hA₀ (norm_nonneg _)))
      rw [ha']
      linarith [norm_add_le (Q (J n) x) (Q x (J m))]
    have h4 : C * (a * (1 / (2 * (C * a) + 1))) ≤ 1 / 2 := by
      rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h5 : ‖x‖ ≤ C * (‖R n - R m‖ + a * ‖T₄ x‖ + ‖ι x‖) := by
      refine (hest x).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl h3)
    have h6 := mul_le_mul_of_nonneg_left (hfour x) (mul_nonneg hC ha)
    have h7 := mul_le_mul_of_nonneg_right h4 (norm_nonneg x)
    have h8 : ι x = ι (J n) - ι (J m) := map_sub ι _ _
    rw [← h8]
    linarith
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hR.cauchySeq (ε / (4 * C + 1)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hι (ε / ((4 * C + 1) * (a * C₄ + 1))) (by positivity)
  refine ⟨max N₁ N₂, fun n hn m hm => ?_⟩
  have e1 := hN₁ n ((le_max_left _ _).trans hn) m ((le_max_left _ _).trans hm)
  have e2 := hN₂ n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)
  rw [dist_eq_norm] at e1 e2 ⊢
  rw [lt_div_iff₀ (by positivity)] at e1 e2
  refine (key n m).trans_lt ?_
  nlinarith [norm_nonneg (R n - R m), norm_nonneg (ι (J n) - ι (J m)),
    mul_nonneg (add_nonneg (mul_nonneg ha hC₄) zero_le_one) (norm_nonneg (ι (J n) - ι (J m)))]

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c b f : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- A jet of triples without function is near the jet of a smooth pair with compact support. -/
private theorem exists_pair_near (hend : IsCylindricalEnd he u τ)
    (D : ↥(frameSobolevJets V₈ he))
    (hD : jetCompL he (pairToTriple ∘L tripleToPair) D = D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : M → C₇) (B : ↥(frameSobolevJets V₈ he)), ContMDiff I 𝓘(ℝ, C₇) ∞ w ∧
      HasCompactSupport w ∧
      (∀ᵐ x ∂frameVolume e,
        B.1 x = (pairToTriple (w x), fun i => frameDeriv e i (fun y => pairToTriple (w y)) x)) ∧
      ‖B - D‖ < δ := by
  set P₀ := jetCompL (V := V₈) (W := V₈) he (pairToTriple ∘L tripleToPair)
  set S : Set ↥(frameSobolevJets V₈ he) := {J | ∃ w : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ w ∧
    HasCompactSupport w ∧ ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)}
  have hcl : D ∈ closure S := induction_on_smooth hend (P := fun J => J ∈ closure S) isClosed_closure
    (fun J w hw hwc hJ => subset_closure ⟨w, hw, hwc, hJ⟩) D
  obtain ⟨J, ⟨w, hw, hwc, hJ⟩, hJD⟩ :=
    Metric.mem_closure_iff.1 hcl (δ / (‖P₀‖ + 1)) (div_pos hδ (by positivity))
  refine ⟨fun x => tripleToPair (w x), P₀ J, tripleToPair.contMDiff.comp hw,
    hwc.comp_left (map_zero _), jet_ae_eq_of_value _ (pairToTriple.contMDiff.comp
      (tripleToPair.contMDiff.comp hw)) ?_, ?_⟩
  · filter_upwards [coeFn_jetCompL he (pairToTriple ∘L tripleToPair) J, hJ] with x e1 e2
    rw [e1, e2]
    rfl
  · rw [dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at hJD
    calc ‖P₀ J - D‖ = ‖P₀ (J - D)‖ := by rw [map_sub, hD]
      _ ≤ ‖P₀‖ * ‖J - D‖ := P₀.le_opNorm _
      _ < δ := by nlinarith [norm_nonneg (J - D)]

/-- A function of class `L²_1` is near a smooth one with compact support. -/
private theorem exists_function_near (hend : IsCylindricalEnd he u τ)
    (k : ↥(frameSobolevJets ℝ he)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : M → ℝ) (κ : ↥(frameSobolevJets ℝ he)), ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      (∀ᵐ x ∂frameVolume e, κ.1 x = (φ x, fun i => frameDeriv e i φ x)) ∧ ‖κ - k‖ < δ := by
  set S : Set ↥(frameSobolevJets ℝ he) := {J | ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
    HasCompactSupport φ ∧ ∀ᵐ x ∂frameVolume e, J.1 x = (φ x, fun i => frameDeriv e i φ x)}
  have hcl : k ∈ closure S := induction_on_smooth_function hend (P := fun J => J ∈ closure S)
    isClosed_closure (fun J w hw hwc hJ => subset_closure ⟨w, hw, hwc, hJ⟩) k
  obtain ⟨κ, ⟨φ, hφ, hφc, hκ⟩, hd⟩ := Metric.mem_closure_iff.1 hcl δ hδ
  exact ⟨φ, κ, hφ, hφc, hκ, by rwa [dist_comm, dist_eq_norm] at hd⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The increment at `b = c + v` by `f - b` is the difference from `b` of the moved `f`. -/
private theorem increment_eq_phaseShift (x : M) {v w : V₈} (hv : v = pairToTriple (b x - c x))
    (hw : w = pairToTriple (f x - b x)) (j : ℝ × (Fin 3 → ℝ)) :
    pairToTriple (gaugeIncrement (direction he u x) (c x + tripleToPair v) (tripleToPair w)
      j.1 j.2) = phaseShift he u f b x j := by
  subst hv hw
  simp only [pairToTriple_apply, tripleToPair_apply, gaugeIncrement, phaseShift, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_add, add_sub_cancel]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The moved pair depends on the phase in a Lipschitz way. -/
private theorem norm_phaseShift_sub_le_of_spinor {x : M}
    (hn : direction he u x ⬝ᵥ direction he u x = 1) {K : ℝ} (hK : ‖(f x).1‖ ≤ K)
    (j j' : ℝ × (Fin 3 → ℝ)) :
    ‖phaseShift he u f b x j - phaseShift he u f b x j'‖ ≤ (K + 2) * ‖j - j'‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have h1 : ‖phaseQuat (direction he u x) j.1 - phaseQuat (direction he u x) j'.1‖ ≤ ‖j - j'‖ := by
    rw [show j.1 = j'.1 + (j.1 - j'.1) by ring, phaseQuat_add hn,
      ← mul_sub_one, norm_mul, norm_phaseQuat hn, one_mul]
    exact (norm_phaseQuat_sub_one_le hn _).trans
      ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le (j - j')))
  simp only [phaseShift, Prod.mk_sub_mk, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub,
    sub_zero, ← mul_sub, ← smul_sub, norm_prod_le_iff, norm_mul, norm_smul]
  refine ⟨?_, ?_, by rw [norm_zero]; positivity⟩
  · exact (mul_le_mul hK h1 (norm_nonneg _) hK0).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · rw [Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul (by linarith) (norm_snd_le (j - j')) (norm_nonneg _) (by linarith)

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
include hu in
/-- The equations at a configuration which agrees with `c` off a compact set are square
integrable if they are at `c`. -/
private theorem exists_residualLp (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c) (hbs : ContMDiff I 𝓘(ℝ, C₇) ∞ b) {K : Set M}
    (hK : IsCompact K) (hbc : ∀ x ∉ K, b x = c x)
    (hres : MemLp (fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) 2
      (frameVolume e)) :
    ∃ A : Lp TripleSpace 2 (frameVolume e), A =ᵐ[frameVolume e] fun x => tripleEquiv
      (pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x))) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set Fb := fun x => seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x)
  set Fc := fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)
  have hdiff : MemLp (fun x => Fb x - Fc x) 2 (frameVolume e) := by
    refine ((contMDiff_seibergWittenAt_jet hu hη hbs).continuous.sub
      (contMDiff_seibergWittenAt_jet hu hη hcs).continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => ?_)
    have hev : b =ᶠ[𝓝 x] c := eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hbc
    have hd : (fun i => frameDeriv e i b x) = fun i => frameDeriv e i c x := funext fun i =>
      congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e i x)) hev.mfderiv_eq
    show seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x) -
      seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0
    rw [hd, hbc x hx, sub_self]
  have h := (tripleEquiv : V₈ →L[ℝ] TripleSpace).comp pairToTriple |>.comp_memLp'
    (hdiff.add hres)
  refine ⟨h.toLp, h.coeFn_toLp.trans (ae_of_all _ fun x => ?_)⟩
  simp [Fb, Fc]

variable {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
  {B : ↥(frameSobolevJets V₈ he)}
  (hB : ∀ᵐ x ∂frameVolume e, B.1 x =
    (pairToTriple (b x - c x), fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x))

omit [T2Space M] [SigmaCompactSpace M] in
include hc hQ hB in
/-- The equation expanded at `b` is the gauge condition and the equations at `b` plus the jet. -/
private theorem ae_slice_equation {A : Lp TripleSpace 2 (frameVolume e)}
    (hA : A =ᵐ[frameVolume e] fun x => tripleEquiv
      (pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x))))
    {J : ↥(frameSobolevJets V₈ he)}
    (hfun : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0 ∧ ∀ i, ((J.1 x).2 i).2.2 = 0)
    (heq : boundedLinearization he u c hc J + Q B J + (1 / 2 : ℝ) • Q J J + A = 0) :
    ∀ᵐ x ∂frameVolume e, (linearizationSymbol he u x (b x).1 (b x).2 (J.1 x)).2.2 = 0 ∧
      seibergWittenAt he u η x (b x + tripleToPair (J.1 x).1,
        fun i => frameDeriv e i b x + tripleToPair ((J.1 x).2 i)) = 0 := by
  have h0 : ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc J x + Q B J x +
      (1 / 2 : ℝ) • Q J J x + A x = 0 := by
    have h : (boundedLinearization he u c hc J + Q B J + (1 / 2 : ℝ) • Q J J + A :
        Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e] fun _ => (0 : TripleSpace) := by
      rw [heq]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [h, Lp.coeFn_add (boundedLinearization he u c hc J + Q B J +
        (1 / 2 : ℝ) • Q J J) A,
      Lp.coeFn_add (boundedLinearization he u c hc J + Q B J) ((1 / 2 : ℝ) • Q J J),
      Lp.coeFn_add (boundedLinearization he u c hc J) (Q B J),
      Lp.coeFn_smul (1 / 2 : ℝ) (Q J J)] with x e0 e1 e2 e3 e4
    rwa [e1, Pi.add_apply, e2, Pi.add_apply, e3, Pi.add_apply, e4, Pi.smul_apply] at e0
  filter_upwards [h0, hfun, hB, hA, coeFn_boundedLinearization hc J, hQ B J, hQ J J]
    with x h hf hBx hAx e1 e2 e3
  have hbc : c x + (b x - c x) = b x := add_sub_cancel _ _
  have hsym := linearizationSymbol_add_cross (he := he) (u := u) x (c x) (b x - c x) (J.1 x)
  rw [hbc] at hsym
  rw [e1, e2, e3, hAx, hBx, half_smul_tripleCross_self he u x hf.1, endQuadratic_eq,
    tripleCross_apply] at h
  have h' : linearizationSymbol he u x (b x).1 (b x).2 (J.1 x) +
      pairToTriple (monopoleQuadratic (direction he u x) (tripleToPair (J.1 x).1)
        (tripleToPair (J.1 x).1)) +
      pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x)) = 0 := by
    refine tripleEquiv.map_eq_zero_iff.1 ?_
    rw [hsym, show b x - c x = tripleToPair (pairToTriple (b x - c x)) from rfl, map_add, map_add,
      map_add]
    exact h
  refine ⟨by simpa using congrArg (fun v : V₈ => v.2.2) h', ?_⟩
  have hJ : pairJetToTriple (tripleToPair (J.1 x).1, fun i => tripleToPair ((J.1 x).2 i)) =
      J.1 x := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (funext fun i => Prod.ext rfl
      (Prod.ext rfl ?_)) <;> simp [hf.1, hf.2]
  rw [show ((b x + tripleToPair (J.1 x).1,
        fun i => frameDeriv e i b x + tripleToPair ((J.1 x).2 i)) : C₇ × (Fin 3 → C₇)) =
      (b x, fun i => frameDeriv e i b x) +
        (tripleToPair (J.1 x).1, fun i => tripleToPair ((J.1 x).2 i)) from rfl,
    seibergWittenAt_add_quadratic, hJ]
  have h'' := congrArg tripleToPair h'
  rw [map_add, map_add, map_zero] at h''
  refine Eq.trans ?_ h''
  simp only [show ∀ p : C₇, tripleToPair (pairToTriple p) = p from fun p => rfl]
  abel

variable (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
  (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
  (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)

include hu hc hQ hB hend hs hlim hcs in
/-- An exact solution in the slice at `b` is a monopole. -/
private theorem exists_monopole_of_slice (hE : finrank ℝ E = 3)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x]) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    (hbs : ContMDiff I 𝓘(ℝ, C₇) ∞ b) {K : Set M} (hK : IsCompact K)
    (hbc : ∀ x ∉ K, b x = c x) {A : Lp TripleSpace 2 (frameVolume e)}
    (hA : A =ᵐ[frameVolume e] fun x => tripleEquiv
      (pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x))))
    {J : ↥(frameSobolevJets V₈ he)} (hJ : jetCompL he functionPart J = 0)
    (heq : boundedLinearization he u c hc J + Q B J + (1 / 2 : ℝ) • Q J J + A = 0) :
    ∃ g : M → C₇, IsEndMonopole he u η c g ∧
      ∀ᵐ x ∂frameVolume e, g x = b x + tripleToPair (J.1 x).1 := by
  have hfun : ∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0 ∧ ∀ i, ((J.1 x).2 i).2.2 = 0 := by
    have h0 : (jetCompL he functionPart J).1 =ᵐ[frameVolume e] fun _ => 0 := by
      rw [hJ]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [h0, coeFn_jetCompL he functionPart J] with x e1 e2
    rw [e2] at e1
    exact ⟨congrArg Prod.fst e1, congrFun (congrArg Prod.snd e1)⟩
  have hlimb : Tendsto b (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)) := by
    obtain ⟨R, hR⟩ := (hK.image hend.contMDiff.continuous).bddAbove
    refine hlim.congr' ?_
    filter_upwards [(eventually_gt_atTop R).comap τ] with x hx
    exact (hbc x fun h => absurd (hR (mem_image_of_mem _ h)) (not_le.2 hx)).symm
  have hB2 := Lp.memLp B.1
  have h := ae_slice_equation hc hQ hB hA hfun heq
  obtain ⟨g, hg, hgJ⟩ := exists_isEndMonopole_of_jet (R := c) hend hs hu
    (memLp_top_linearizationField hend hu hbs.continuous hlimb) hlimb hsob hE hη hbs
    (MemLp.ae_eq (by
      filter_upwards [hB] with x hx
      show tripleToPair (B.1 x).1 = b x - c x
      rw [hx]
      rfl)
      ((tripleToPair ∘L ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' hB2))
    (fun i => MemLp.ae_eq (by
      filter_upwards [hB] with x hx
      have hd : frameDeriv e i b x - frameDeriv e i c x =
          frameDeriv e i (fun y => b y - c y) x := by
        refine sub_eq_of_eq_add ?_
        rw [← frameDeriv_fun_add e i ((hbs.sub hcs).mdifferentiableAt (by simp))
          (hcs.mdifferentiableAt (by simp))]
        simp only [sub_add_cancel]
      show tripleToPair ((B.1 x).2 i) = _
      rw [hx]
      show tripleToPair (frameDeriv e i (fun y => pairToTriple (b y - c y)) x) = _
      rw [frameDeriv_clm_apply e i pairToTriple ((hbs.sub hcs).mdifferentiableAt (by simp))]
      exact hd.symm)
      ((tripleToPair ∘L (ContinuousLinearMap.proj i ∘L
        ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' hB2))
    J (hfun.mono fun x hx => hx.1) (h.mono fun x hx => hx.1) (h.mono fun x hx => hx.2)
  exact ⟨g, hg, hgJ.mono fun x hx => hx.1⟩

omit [T2Space M] [SigmaCompactSpace M] in
include hu in
/-- A configuration moved by a phase near `k` is as near to `g` as the jets are. -/
private theorem eLpNorm_phaseGauge_sub_le {φ : M → ℝ} {κ k : ↥(frameSobolevJets ℝ he)}
    (hκ : ∀ᵐ x ∂frameVolume e, κ.1 x = (φ x, fun i => frameDeriv e i φ x))
    {K : ℝ} (hK : ∀ x, ‖(f x).1‖ ≤ K) {J' J : ↥(frameSobolevJets V₈ he)}
    (hJ' : ∀ᵐ x ∂frameVolume e, (J'.1 x).1 = phaseShift he u f b x (k.1 x)) {g : M → C₇}
    (hg : ∀ᵐ x ∂frameVolume e, g x = b x + tripleToPair (J.1 x).1) :
    eLpNorm (fun x => phaseGauge he u φ f x - g x) 2 (frameVolume e) ≤
      ‖tripleToPair‖ₑ * (ENNReal.ofReal ((|K| + 2) * ‖κ - k‖) + ENNReal.ofReal ‖J' - J‖) := by
  set F₁ : M → ℝ := fun x => (|K| + 2) * ‖(κ - k).1 x‖
  set F₂ : M → ℝ := fun x => ‖((J' - J).1 x)‖
  have hm₁ : AEStronglyMeasurable F₁ (frameVolume e) :=
    (Lp.aestronglyMeasurable _).norm.const_mul _
  have hm₂ : AEStronglyMeasurable F₂ (frameVolume e) := (Lp.aestronglyMeasurable _).norm
  have hle : ∀ᵐ x ∂frameVolume e,
      ‖phaseGauge he u φ f x - g x‖ ≤ ‖tripleToPair‖ * ‖F₁ x + F₂ x‖ := by
    filter_upwards [hκ, hJ', hg, Lp.coeFn_sub κ.1 k.1, Lp.coeFn_sub J'.1 J.1]
      with x e1 e2 e3 e4 e5
    rw [e3, show phaseGauge he u φ f x - (b x + tripleToPair (J.1 x).1) =
        tripleToPair ((phaseShift he u f b x (κ.1 x) - phaseShift he u f b x (k.1 x)) +
          ((J'.1 x).1 - (J.1 x).1)) by
      rw [e2, e1]
      simp [phaseGauge, phaseShift, Prod.ext_iff]
      constructor <;> abel]
    refine (tripleToPair.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine le_trans ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (Real.le_norm_self _)
    · refine (norm_phaseShift_sub_le_of_spinor (dotProduct_direction_self he u (hu.2 x))
        ((hK x).trans (le_abs_self K)) _ _).trans_eq ?_
      simp only [F₁, Submodule.coe_sub, e4, Pi.sub_apply]
    · simp only [F₂, Submodule.coe_sub, e5, Pi.sub_apply]
      exact norm_fst_le (J'.1 x - J.1 x)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hle 2).trans ?_
  rw [← ofReal_norm]
  refine mul_le_mul' le_rfl ((eLpNorm_add_le hm₁ hm₂ one_le_two).trans (add_le_add ?_ ?_))
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := |K| + 2) (g := (κ - k).1)
      (ae_of_all _ fun x => ?_) 2).trans_eq ?_
    · simp only [F₁, Real.norm_eq_abs, abs_mul, abs_norm,
        abs_of_nonneg (show (0 : ℝ) ≤ |K| + 2 by positivity), le_refl]
    · rw [← Lp.enorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      rfl
  · simp only [F₂, eLpNorm_norm]
    rw [← Lp.enorm_def, ← ofReal_norm]
    rfl

/-- A sequence tending to zero has bounded positive part. -/
private theorem exists_bound_of_tendsto {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ n, max (ε n) 0 ≤ E₀ := by
  obtain ⟨E₀, hE₀⟩ := hε.bddAbove_range
  exact ⟨max E₀ 0, le_max_right _ _, fun n => max_le_max (hE₀ (mem_range_self n)) le_rfl⟩

-- the statement quantifies over jets of two bundles: elaborating it is expensive
set_option maxHeartbeats 800000 in
include hu hc hend hs hlim hcs in
/-- Configurations of small residual near the limit have slices at a smooth base which converge. -/
private theorem exists_tendsto_slices [PreconnectedSpace M] (hE : finrank ℝ E = 3)
    (hvol : frameVolume e univ = ⊤) (hqm : AEStronglyMeasurable (tripleCross he u) (frameVolume e))
    (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)
    {T₄ : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp V₈ 4 (frameVolume e)}
    (hT₄ : ∀ J, T₄ J =ᵐ[frameVolume e] fun x => (J.1 x).1)
    (hint : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ J, ‖T₄ J‖ ≤ ε * ‖J‖ + C * ‖tripleIncl he J‖)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hres₀ : MemLp (fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) 2
      (frameVolume e))
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e)) {S : ℝ≥0}
    (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {f : ℕ → M → C₇} (hf : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f n))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ n, eLpNorm (fun x => seibergWittenAt he u η x
      (f n x, fun i => frameDeriv e i (f n) x)) 2 (frameVolume e) ≤ ENNReal.ofReal (ε n))
    {D : ℕ → ↥(frameSobolevJets V₈ he)} {D₀ : ↥(frameSobolevJets V₈ he)}
    (hD : ∀ n, ((D n).1 : M → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e]
      fun x => (pairToTriple (f n x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (f n y - c y)) x))
    (hD₀ : Tendsto D atTop (𝓝 D₀)) :
    ∃ (N : ℕ) (b : M → C₇) (B : ↥(frameSobolevJets V₈ he)) (L : Set M)
      (A : Lp TripleSpace 2 (frameVolume e)) (k : ℕ → ↥(frameSobolevJets ℝ he))
      (J : ℕ → ↥(frameSobolevJets V₈ he)) (J₀ : ↥(frameSobolevJets V₈ he)),
      ContMDiff I 𝓘(ℝ, C₇) ∞ b ∧ IsCompact L ∧ (∀ x ∉ L, b x = c x) ∧
      (∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x)) ∧
      (A =ᵐ[frameVolume e] fun x => tripleEquiv
        (pairToTriple (seibergWittenAt he u η x (b x, fun i => frameDeriv e i b x)))) ∧
      (∀ n, ∀ᵐ x ∂frameVolume e,
        ((J n).1 x).1 = phaseShift he u (f (n + N)) b x ((k n).1 x)) ∧
      Tendsto J atTop (𝓝 J₀) ∧ jetCompL he functionPart J₀ = 0 ∧
      boundedLinearization he u c hc J₀ + Q B J₀ + (1 / 2 : ℝ) • Q J₀ J₀ + A = 0 := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨A₀, hA₀, hA₀b⟩ := exists_norm_tripleCross_le he u
  have hQn : ∀ J K, ‖Q J K‖ ≤ A₀ * ‖T₄ J‖ * ‖T₄ K‖ :=
    norm_endBilinLp_le T₄ hA₀ hA₀b fun a b => (hQ a b).trans (by
      filter_upwards [hT₄ a, hT₄ b] with x h1 h2
      rw [h1, h2])
  obtain ⟨Kc, -, hKc⟩ := exists_norm_le_of_tendsto_end hend.isCompact_le hcs.continuous hlim
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_gaugeImage hc hend hs hlim
    (fun _ => eq_zero_of_gaugeImage_eq_zero hvol)
  obtain ⟨ε₁, C₁, hε₁, hC₁, hnear⟩ :=
    exists_norm_le_gaugeImage_near hc hend hs hlim hE hqm hvol hQ D₀
  obtain ⟨εg, Lg, ρ, hεg, hLg, hρ, hphase⟩ := exists_gaugePhase hu hc hQ hcs.continuous
    (fun x => (norm_fst_le _).trans (hKc x)) hsob hC₁ (m := ‖D₀‖ + 1) (by positivity)
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = max (‖D₀‖ + 1) (max (max εg ρ) (Lg * εg)) := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂, hslice⟩ := exists_approxSlice hend hs hu hc hlim hcs hqm hQ hZ hsob hC hCb m₁
  obtain ⟨C₂, hC₂, hest⟩ := exists_norm_le_perturbed hc hend hs hlim hint hA₀ hQn
    (m := ‖T₄‖ * (‖D₀‖ + 1))
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
  -- the smooth base
  have hP₀ : jetCompL he (pairToTriple ∘L tripleToPair) D₀ = D₀ := by
    refine tendsto_nhds_unique (((jetCompL he (pairToTriple ∘L tripleToPair)).continuous.tendsto
      D₀).comp hD₀) (hD₀.congr fun n => Subtype.ext (Lp.ext ?_))
    filter_upwards [coeFn_jetCompL he (pairToTriple ∘L tripleToPair) (D n), hD n] with x e1 e2
    rw [Function.comp_apply, e1, e2]
    exact Prod.ext rfl (funext fun i => by
      show frameDeriv e i (fun y => pairToTriple (f n y - c y)) x = (pairToTriple ∘L tripleToPair)
        (frameDeriv e i (fun y => pairToTriple (f n y - c y)) x)
      rw [frameDeriv_clm_apply e i pairToTriple (((hf n).sub hcs).mdifferentiableAt (by simp))]
      rfl)
  obtain ⟨w, B, hw, hwc, hBw, hBD⟩ := exists_pair_near hend D₀ hP₀
    (δ := min (min ε₁ 1) (εg / 2)) (lt_min (lt_min hε₁ one_pos) (half_pos hεg))
  simp only [lt_min_iff] at hBD
  obtain ⟨⟨hB₁, hB1⟩, hBg⟩ := hBD
  obtain ⟨b, hb⟩ : ∃ b : M → C₇, ∀ x, b x = c x + w x := ⟨_, fun x => rfl⟩
  have hbs : ContMDiff I 𝓘(ℝ, C₇) ∞ b := (hcs.add hw).congr hb
  have hBb : ∀ᵐ x ∂frameVolume e, B.1 x = (pairToTriple (b x - c x),
      fun i => frameDeriv e i (fun y => pairToTriple (b y - c y)) x) := by
    simpa only [hb, add_sub_cancel_left] using hBw
  have hBn : ‖B‖ ≤ ‖D₀‖ + 1 := by linarith [norm_le_norm_add_norm_sub' B D₀]
  have hbc : ∀ x ∉ tsupport w, b x = c x := fun x hx => by
    simp [hb, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨A, hA⟩ := exists_residualLp hu hη hcs hbs hwc.isCompact hbc hres₀
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hD₀ (εg / 2) (half_pos hεg)
  have hDs : ∀ n, ‖D (n + N) - B‖ < εg := fun n => by
    have h1 := hN (n + N) (Nat.le_add_left N n)
    rw [dist_eq_norm] at h1
    calc ‖D (n + N) - B‖ = ‖(D (n + N) - D₀) + (D₀ - B)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖D (n + N) - D₀‖ + ‖D₀ - B‖ := norm_add_le _ _
      _ < εg := by linarith [norm_sub_rev D₀ B]
  have hDb : ∀ n, ∀ᵐ x ∂frameVolume e, (D n - B).1 x = (pairToTriple (f n x - b x),
      fun i => frameDeriv e i (fun y => pairToTriple (f n y - b y)) x) := fun n =>
    jet_ae_eq_of_value _ (pairToTriple.contMDiff.comp ((hf n).sub hbs)) (by
      filter_upwards [Lp.coeFn_sub (D n).1 B.1, hD n, hBb] with x e1 e2 e3
      rw [Submodule.coe_sub, e1, Pi.sub_apply, e2, e3, Prod.fst_sub]
      rw [← map_sub, sub_sub_sub_cancel_right])
  -- the phases
  obtain ⟨hex, hlip⟩ := hphase B hBn (hnear B hB₁)
  choose k Y hkρ hkL hYL hYinc horth using fun n => hex _ (hDs n)
  have hY : ∀ n, Y n =ᵐ[frameVolume e]
      fun x => tripleEquiv (phaseShift he u (f (n + N)) b x ((k n).1 x)) := fun n => by
    filter_upwards [hYinc n, hBb, hDb (n + N)] with x e1 e2 e3
    rw [e1]
    exact congrArg tripleEquiv
      (increment_eq_phaseShift x (congrArg Prod.fst e2) (congrArg Prod.fst e3) _)
  have hεN : Tendsto (fun n => max (ε (n + N)) 0) atTop (𝓝 0) := by
    simpa using ((hε.comp (tendsto_add_atTop_nat N))).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hm : ‖D₀‖ + 1 ≤ m₁ ∧ εg ≤ m₁ ∧ ρ ≤ m₁ ∧ Lg * εg ≤ m₁ := by
    simp [hm₁]
  choose J R hJY hJeq hRn hJn using fun n => hslice η (f (n + N)) b (hf _) hbs
    (max (ε (n + N)) 0) (le_max_right _ _)
    ((hres _).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) B (D (n + N) - B) (k n) (Y n) A
    hBb (hDb _) (hY n) (horth n) hA (hBn.trans hm.1) ((hDs n).le.trans hm.2.1)
    ((hkρ n).trans hm.2.2.1)
    ((hYL n).trans ((mul_le_mul_of_nonneg_left (hDs n).le hLg.le).trans hm.2.2.2))
  obtain ⟨E₀, hE₀, hεb⟩ := exists_bound_of_tendsto (ε := fun n => ε (n + N))
    (hε.comp (tendsto_add_atTop_nat N))
  have hYc : CauchySeq Y := by
    refine Metric.cauchySeq_iff.2 fun δ hδ => ?_
    obtain ⟨N', hN'⟩ := Metric.cauchySeq_iff.1 (hD₀.comp (tendsto_add_atTop_nat N)).cauchySeq
      (δ / Lg) (div_pos hδ hLg)
    refine ⟨N', fun n hn m hm => ?_⟩
    have h1 := hN' n hn m hm
    simp only [Function.comp_apply, dist_eq_norm] at h1 ⊢
    refine ((hlip _ _ _ _ _ _ (hDs n) (hDs m) (hkρ n) (hkρ m) (hYinc n) (hYinc m) (horth n)
      (horth m)).2).trans_lt ?_
    rw [sub_sub_sub_cancel_right, mul_comm, ← lt_div_iff₀ hLg]
    exact h1
  have hRlim : Tendsto R atTop (𝓝 0) :=
    squeeze_zero_norm hRn (by simpa using hεN.const_mul L₂)
  have hJc : CauchySeq J := cauchySeq_of_equation hC₂ hA₀ (N := L₂ * (1 + ‖A‖ + E₀))
    (mul_nonneg hL₂ (add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) hE₀))
    (hest B (T₄.le_opNorm_of_le hBn)) hQn hint
    (fun n => (hJn n).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hεb n)) hL₂))
    hJeq hRlim (by simpa only [hJY] using hYc)
  obtain ⟨J₀, hJ₀⟩ := cauchySeq_tendsto_of_complete hJc
  have hJv : ∀ n, ∀ᵐ x ∂frameVolume e,
      ((J n).1 x).1 = phaseShift he u (f (n + N)) b x ((k n).1 x) := fun n => by
    filter_upwards [coeFn_tripleIncl he (J n), hY n] with x e1 e2
    rw [hJY n] at e1
    exact tripleEquiv.injective (e1.symm.trans e2)
  have hfun : ∀ n, jetCompL he functionPart (J n) = 0 := fun n =>
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he _ (by
      filter_upwards [coeFn_jetCompL he functionPart (J n), hJv n] with x e1 e2
      rw [e1]
      show functionPart _ = 0
      rw [e2]
      simp [phaseShift])
  refine ⟨N, b, B, tsupport w, A, k, J, J₀, hbs, hwc.isCompact, hbc, hBb, hA, hJv, hJ₀,
    tendsto_nhds_unique (((jetCompL he functionPart).continuous.tendsto J₀).comp hJ₀)
      (tendsto_const_nhds.congr fun n => (hfun n).symm), ?_⟩
  refine tendsto_nhds_unique ?_ (hRlim.congr fun n => (hJeq n).symm)
  exact (((((boundedLinearization he u c hc).continuous.tendsto J₀).comp hJ₀).add
    (((Q B).continuous.tendsto J₀).comp hJ₀)).add
      (((((Q.continuous₂).tendsto (J₀, J₀)).comp (hJ₀.prodMk_nhds hJ₀))).const_smul
        (1 / 2 : ℝ))).add tendsto_const_nhds

include hu hc hend hs hlim hcs in
/-- **The limit monopole.**  Smooth configurations with bounded spinors whose differences from a
configuration with bounded defect converge in `L²_1` and whose residuals tend to zero in square
mean are carried by phases with compact support to configurations which tend in square mean to a
smooth monopole. -/
theorem exists_limit_monopole [PreconnectedSpace M] (hE : finrank ℝ E = 3)
    (hvol : frameVolume e univ = ⊤)
    (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
    (hres₀ : MemLp (fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) 2
      (frameVolume e))
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (hsob : ∃ S : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {f : ℕ → M → C₇} (hf : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f n))
    (hfb : ∀ n, ∃ K : ℝ, ∀ x, ‖(f n x).1‖ ≤ K)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ n, eLpNorm (fun x => seibergWittenAt he u η x
      (f n x, fun i => frameDeriv e i (f n) x)) 2 (frameVolume e) ≤ ENNReal.ofReal (ε n))
    {D : ℕ → ↥(frameSobolevJets V₈ he)} {D₀ : ↥(frameSobolevJets V₈ he)}
    (hD : ∀ n, ((D n).1 : M → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e]
      fun x => (pairToTriple (f n x - c x),
        fun i => frameDeriv e i (fun y => pairToTriple (f n y - c y)) x))
    (hD₀ : Tendsto D atTop (𝓝 D₀)) :
    ∃ (g : M → C₇) (φ : ℕ → M → ℝ), IsEndMonopole he u η c g ∧
      (∀ n, ContMDiff I 𝓘(ℝ) ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => phaseGauge he u (φ n) (f n) x - g x) 2 (frameVolume e))
        atTop (𝓝 0) := by
  have : ProperSpace (V₈ →L[ℝ] V₈ →L[ℝ] TripleSpace) := FiniteDimensional.proper ℝ _
  obtain ⟨S, hS⟩ := hsob
  obtain ⟨T₄, hT₄, hint⟩ := exists_valueFour hS
  have hsob4 : ∀ J : ↥(frameSobolevJets V₈ he), eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤
      ‖T₄‖₊ * ENNReal.ofReal ‖J‖ := fun J => by
    rw [← eLpNorm_congr_ae (hT₄ J), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (T₄ J)),
      ← Lp.norm_def, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (T₄.le_opNorm J)
  have hqm : AEStronglyMeasurable (tripleCross he u) (frameVolume e) :=
    (contMDiff_tripleCross hu).continuous.aestronglyMeasurable
  obtain ⟨A₀, -, hA₀b⟩ := exists_norm_tripleCross_le he u
  obtain ⟨Q, hQ⟩ := exists_endBilin (he := he) hqm hA₀b hsob4
  obtain ⟨N, b, B, L, A, k, J, J₀, hbs, hL, hbc, hB, hA, hJ, hlimJ, hfun, heq⟩ :=
    exists_tendsto_slices hu hc hend hs hlim hcs hE hvol hqm hQ hT₄ hint hη hres₀ hZ hS hf hε hres
      hD hD₀
  obtain ⟨g, hg, hgJ⟩ := exists_monopole_of_slice hu hc hQ hB hend hs hlim hcs hE hη hsob4 hbs hL
    hbc hA hfun heq
  choose K hK using hfb
  choose φ κ hφ hφc hκ hκk using fun n => exists_function_near hend (k n)
    (δ := 1 / ((|K (n + N)| + 2) * (n + 1))) (by positivity)
  refine ⟨g, fun n => if N ≤ n then φ (n - N) else 0, hg, fun n => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨hφ _, hφc _⟩
    · exact ⟨contMDiff_const, HasCompactSupport.zero⟩
  rw [← tendsto_add_atTop_iff_nat N]
  simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
    (h := fun n : ℕ => ‖tripleToPair‖ₑ *
      (ENNReal.ofReal (1 / ((n : ℝ) + 1)) + ENNReal.ofReal ‖J n - J₀‖)) ?_
    (fun n => zero_le) fun n => ?_
  · have h1 := (ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).add
      (ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hlimJ))
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (enorm_ne_top (x := tripleToPair)))
  · refine (eLpNorm_phaseGauge_sub_le hu (hκ n) (hK _) (hJ n) hgJ).trans
      (mul_le_mul' le_rfl (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl))
    refine (mul_le_mul_of_nonneg_left (hκk n).le (by positivity)).trans_eq ?_
    field_simp

end SeibergWitten.Cylinder

end
