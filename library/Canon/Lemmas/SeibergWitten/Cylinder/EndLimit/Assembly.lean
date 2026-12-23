/-
Monopoles of long necks converge once they converge on pieces and have uniformly small tails.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration
import Canon.Lemmas.SeibergWitten.Compactness.Poincare

/-!
# The limit on a manifold with cylindrical ends

Let `j n` identify growing parts of a manifold `N` with cylindrical ends with parts of closed
manifolds with longer and longer necks, and let monopoles `c n` differ from references `R n`,
which are one field along the identifications, by configurations which are Cauchy in `L²_1` on
every bounded piece of `N` and have uniformly small tails.  Then the cut-off differences converge
in `L²_1` of `N`, the limit added to the reference is a monopole, and `c n` is as close as one
likes to the glued configuration of the limit.

## Main definitions

* `SeibergWitten.Cylinder.tailSet`: what lies beyond a bound of the exhaustion.

## Main results

* `SeibergWitten.Cylinder.exists_limit_of_pieces`: the limit.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The part of `M` which is not the image of the part `{τ ≤ m}` of the source. -/
def tailSet {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (j : OpenPartialHomeomorph N M) (τ : N → ℝ) (m : ℝ) : Set M :=
  j.targetᶜ ∪ j.target ∩ j.symm ⁻¹' {x | m < τ x}

/-- The tail is measurable. -/
theorem measurableSet_tailSet {M N : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [TopologicalSpace N] (j : OpenPartialHomeomorph N M) {τ : N → ℝ}
    (hτ : Continuous τ) (m : ℝ) : MeasurableSet (tailSet j τ m) :=
  j.open_target.measurableSet.compl.union
    (j.symm.isOpen_inter_preimage (isOpen_lt continuous_const hτ)).measurableSet

/-- Square integrable classes which are Cauchy on pieces and have uniformly small tails are
Cauchy. -/
theorem cauchySeq_of_pieces {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {f : ℕ → Lp V 2 μ} {A : ℝ → Set X} (hA : ∀ m, MeasurableSet (A m))
    (hloc : ∀ m, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ k ≥ N, ∫ x in A m, ‖f n x - f k x‖ ^ 2 ∂μ ≤ ε)
    (htail : ∀ ε > 0, ∃ m, ∀ᶠ n in atTop, ∫ x in (A m)ᶜ, ‖f n x‖ ^ 2 ∂μ ≤ ε) :
    CauchySeq f := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := htail (ε ^ 2 / 8) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hm
  obtain ⟨N₂, hN₂⟩ := hloc m (ε ^ 2 / 4) (by positivity)
  refine ⟨max N₁ N₂, fun n hn k hk => ?_⟩
  have hn₁ := hN₁ n ((le_max_left _ _).trans hn)
  have hk₁ := hN₁ k ((le_max_left _ _).trans hk)
  have hloc₂ := hN₂ n ((le_max_right _ _).trans hn) k ((le_max_right _ _).trans hk)
  have hsq : ∀ g : Lp V 2 μ, Integrable (fun x => ‖g x‖ ^ 2) μ := fun g =>
    (Lp.memLp g).norm.integrable_sq
  have hi : Integrable (fun x => ‖f n x - f k x‖ ^ 2) μ :=
    (hsq (f n - f k)).congr (by
      filter_upwards [Lp.coeFn_sub (f n) (f k)] with x hx
      rw [hx]
      rfl)
  have houter : ∫ x in (A m)ᶜ, ‖f n x - f k x‖ ^ 2 ∂μ ≤ ε ^ 2 / 2 := by
    have i1 := (hsq (f n)).integrableOn (s := (A m)ᶜ)
    have i2 := (hsq (f k)).integrableOn (s := (A m)ᶜ)
    refine (integral_mono hi.integrableOn ((i1.const_mul 2).add (i2.const_mul 2))
      fun x => ?_).trans ?_
    · have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f n x) (f k x)) 2
      simp only [Pi.add_apply]
      linarith [sq_nonneg (‖f n x‖ - ‖f k x‖), show (‖f n x‖ + ‖f k x‖) ^ 2
        + (‖f n x‖ - ‖f k x‖) ^ 2 = 2 * ‖f n x‖ ^ 2 + 2 * ‖f k x‖ ^ 2 by ring]
    · rw [integral_add' (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
      linarith
  have hsum : ‖f n - f k‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_lp, integral_congr_ae (g := fun x => ‖f n x - f k x‖ ^ 2) (by
      filter_upwards [Lp.coeFn_sub (f n) (f k)] with x hx
      rw [hx]
      rfl), ← integral_add_compl (hA m) hi]
    nlinarith
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsum

/-- The jet of a product with a cut-off has at most twice the norm. -/
theorem norm_cut_le {a : ℝ} {b : Fin 3 → ℝ} (ha : |a| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (J : C₇ × (Fin 3 → C₇)) :
    ‖((a • J.1, fun i => a • J.2 i + b i • J.1) : C₇ × (Fin 3 → C₇))‖ ≤ 2 * ‖J‖ := by
  have hJ : ‖J.1‖ ≤ ‖J‖ := norm_fst_le _
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul ha hJ (norm_nonneg _) zero_le_one).trans (by linarith [norm_nonneg J])
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, two_mul]
    exact add_le_add
      ((mul_le_mul ha ((norm_le_pi_norm _ i).trans (norm_snd_le _)) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
      ((mul_le_mul (hb i) hJ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u' : (x : N) → TangentSpace I x} {η' : (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] in
/-- The equations are continuous in the jet. -/
theorem continuous_seibergWittenAt (x : N) :
    Continuous fun J : C₇ × (Fin 3 → C₇) => seibergWittenAt he' u' η' x J := by
  have hre : Continuous fun w : ℍ[ℝ] => w.re := Quaternion.continuous_re
  simp only [seibergWittenAt, dirac, spinorDeriv, curvature, quadratic, spinorInner, spinorSMul,
    clifford]
  fun_prop

section Cut

variable [SigmaCompactSpace M] [SigmaCompactSpace N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ} {τ : N → ℝ}

omit [SigmaCompactSpace M] in
/-- **The tail of a cut-off jet** is bounded by that of the jet. -/
theorem setIntegral_cut_le (hj : IsFrameIdentification e' e j)
    (h : IsSharedCutoff e j δ χ χ') (hδ : δ ≤ 1) (hτ : Continuous τ) (m : ℝ)
    (W : Configuration he) (D : Configuration he')
    (hD : (D.1 : N → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e'] fun x =>
      (χ x • (W.1 (j x)).1,
        fun i => χ x • (W.1 (j x)).2 i + frameDeriv e' i χ x • (W.1 (j x)).1)) :
    ∫ x in {x | τ x ≤ m}ᶜ, ‖D.1 x‖ ^ 2 ∂frameVolume e' ≤
      4 * ∫ y in tailSet j τ m, ‖W.1 y‖ ^ 2 ∂frameVolume e := by
  have hT := measurableSet_tailSet j hτ m
  have hS : MeasurableSet {x : N | τ x ≤ m}ᶜ :=
    (isClosed_le hτ continuous_const).measurableSet.compl
  have iW : Integrable ((tailSet j τ m).indicator fun y => ‖W.1 y‖ ^ 2) (frameVolume e) :=
    (Lp.memLp W.1).norm.integrable_sq.indicator hT
  obtain ⟨iW', hI⟩ := hj.integral_indicator_comp iW
  rw [← integral_indicator hS, ← integral_indicator hT]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hI.le.trans (setIntegral_le_integral iW
    (ae_of_all _ fun y => indicator_nonneg (fun _ _ => sq_nonneg _) y))) (by norm_num))
  rw [← integral_const_mul]
  refine integral_mono_ae ((Lp.memLp D.1).norm.integrable_sq.indicator hS) (iW'.const_mul 4) ?_
  filter_upwards [hD] with x hx
  by_cases hxm : x ∈ {x : N | τ x ≤ m}ᶜ
  · rw [indicator_of_mem hxm, hx]
    by_cases hxs : x ∈ j.source
    · have hm : j x ∈ tailSet j τ m := Or.inr ⟨j.map_source hxs, by
        simpa [j.left_inv hxs] using hxm⟩
      rw [indicator_of_mem hxs, Function.comp_apply, indicator_of_mem hm,
        show (4 : ℝ) * ‖W.1 (j x)‖ ^ 2 = (2 * ‖W.1 (j x)‖) ^ 2 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_cut_le (h.abs_le_left x)
        (fun i => (h.abs_frameDeriv_left_le hj i x).trans hδ) _) 2
    · have hχ : ∀ i, frameDeriv e' i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' => hxs (h.tsupport_subset h')
      simp [h.eq_zero hxs, hχ, indicator_of_notMem hxs, ← Pi.zero_def]
  · rw [indicator_of_notMem hxm]
    exact mul_nonneg (by norm_num)
      (indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) _)

omit [SigmaCompactSpace N] in
/-- **What glueing back loses** lives in the tail. -/
theorem norm_sub_glue_cut_sq_le (hj : IsFrameIdentification e' e j)
    (h : IsSharedCutoff e j δ χ χ') (hδ : δ ≤ 1) (hτ : Continuous τ) {m : ℝ}
    (hone : ∀ x, τ x ≤ m → χ x = 1 ∧ ∀ i, frameDeriv e' i χ x = 0)
    (W V : Configuration he) (D : Configuration he')
    (hD : (D.1 : N → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e'] fun x =>
      (χ x • (W.1 (j x)).1,
        fun i => χ x • (W.1 (j x)).2 i + frameDeriv e' i χ x • (W.1 (j x)).1))
    (hV : (V.1 : M → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e] fun y =>
      (χ' y • (D.1 (j.symm y)).1,
        fun i => χ' y • (D.1 (j.symm y)).2 i + frameDeriv e i χ' y • (D.1 (j.symm y)).1)) :
    ‖W - V‖ ^ 2 ≤ 25 * ∫ y in tailSet j τ m, ‖W.1 y‖ ^ 2 ∂frameVolume e := by
  have hT := measurableSet_tailSet j hτ m
  rw [configuration_norm_sq, ← integral_indicator hT, ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (W - V).1).norm.integrable_sq
    (((Lp.memLp W.1).norm.integrable_sq.indicator hT).const_mul 25) ?_
  filter_upwards [Lp.coeFn_sub W.1 V.1,
    hV.trans (h.ae_glue_cutJet hj h.contMDiff' h.tsupport_subset' hD)] with y h1 h2
  rw [Submodule.coe_sub, h1, Pi.sub_apply, h2]
  have hl : ∀ i, frameDeriv e i (fun z => χ' z * χ' z) y =
      χ' y * frameDeriv e i χ' y + frameDeriv e i χ' y * χ' y := fun i =>
    frameDeriv_mul_of_contMDiff h.contMDiff' h.contMDiff' i y
  by_cases hy : y ∈ tailSet j τ m
  · rw [indicator_of_mem hy, show (25 : ℝ) * ‖W.1 y‖ ^ 2 = (5 * ‖W.1 y‖) ^ 2 by ring]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    have ha : |χ' y * χ' y| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (h.abs_le y) (abs_nonneg _) (h.abs_le y)
    have hb : ∀ i, |frameDeriv e i (fun z => χ' z * χ' z) y / 2| ≤ 1 := fun i => by
      rw [hl, show (χ' y * frameDeriv e i χ' y + frameDeriv e i χ' y * χ' y) / 2 =
        χ' y * frameDeriv e i χ' y by ring, abs_mul]
      exact mul_le_one₀ (h.abs_le y) (abs_nonneg _) ((h.abs_frameDeriv_le i y).trans hδ)
    have hsplit : ((χ' y * χ' y) • (W.1 y).1, fun i => (χ' y * χ' y) • (W.1 y).2 i +
        frameDeriv e i (fun z => χ' z * χ' z) y • (W.1 y).1) =
      ((χ' y * χ' y) • (W.1 y).1, fun i => (χ' y * χ' y) • (W.1 y).2 i +
        (frameDeriv e i (fun z => χ' z * χ' z) y / 2) • (W.1 y).1) +
      (((0 : ℝ) • (W.1 y).1, fun i => (0 : ℝ) • (W.1 y).2 i +
        (frameDeriv e i (fun z => χ' z * χ' z) y / 2) • (W.1 y).1) : C₇ × (Fin 3 → C₇)) := by
      simp only [zero_smul, Prod.mk_add_mk, add_zero, zero_add]
      refine Prod.ext rfl (funext fun i => ?_)
      simp only [Pi.add_apply]
      rw [add_assoc, ← add_smul, add_halves]
    rw [hsplit]
    refine le_trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add
      (norm_cut_le ha hb _) (norm_cut_le (by simp) hb _)))) ?_
    linarith
  · rw [indicator_of_notMem hy, mul_zero]
    simp only [tailSet, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage, mem_ofPred_eq,
      not_or, not_not, not_and, not_lt] at hy
    obtain ⟨hyt, hle⟩ := hy
    obtain ⟨hone1, hzero⟩ := hone _ (hle hyt)
    have hχ : χ' y = 1 := by rw [← h.apply_symm hyt, hone1]
    have hdχ : ∀ i, frameDeriv e i χ' y = 0 := fun i => by
      rw [← hzero i, h.frameDeriv_eq hj (j.map_target hyt), j.right_inv hyt]
    have hz : ((χ' y * χ' y) • (W.1 y).1, fun i => (χ' y * χ' y) • (W.1 y).2 i +
        frameDeriv e i (fun z => χ' z * χ' z) y • (W.1 y).1) = W.1 y := by
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [hχ]
      · simp [hl, hχ, hdχ]
    rw [hz, sub_self, norm_zero, zero_pow two_ne_zero]

end Cut

variable [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
  {e : ℕ → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
  {u : ℕ → (x : M) → TangentSpace I x}
  {η : ℕ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {j : ℕ → OpenPartialHomeomorph N M} {δ : ℕ → ℝ} {χ : ℕ → N → ℝ} {χ' : ℕ → M → ℝ}
  {S : ℕ → Set N}

omit [T2Space M] [T2Space N] [SigmaCompactSpace M] in
/-- The equation passes to a limit: where the cut-off is one the cut-off difference and the
reference make up the monopole. -/
theorem ae_seibergWittenAt_limit
    (hG : ∀ n, IsGlueing (he n) he' (u n) u' (η n) η' (j n) (δ n) (χ n) (χ' n) (S n))
    {τ : N → ℝ} (hexh : ∀ m : ℝ, ∀ᶠ n in atTop, ∀ x, τ x ≤ m →
      x ∈ (j n).source ∧ χ n x = 1 ∧ ∀ i, frameDeriv e' i (χ n) x = 0)
    {R c : ∀ n, Configuration (he n)} {R₀ : N → C₇ × (Fin 3 → C₇)}
    (hR₀ : ∀ n, ∀ᵐ x ∂frameVolume e', x ∈ (j n).source → (R n).1 (j n x) = R₀ x)
    (hc : ∀ n, IsMonopole (he n) (u n) (η n) (c n))
    {D : ℕ → Configuration he'} {d : Configuration he'}
    (hD : ∀ n, ((D n).1 : N → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e'] fun x =>
      (χ n x • ((c n - R n).1 (j n x)).1,
        fun i => χ n x • ((c n - R n).1 (j n x)).2 i
          + frameDeriv e' i (χ n) x • ((c n - R n).1 (j n x)).1))
    (hd : Tendsto D atTop (𝓝 d)) :
    ∀ᵐ x ∂frameVolume e', seibergWittenAt he' u' η' x (R₀ x + d.1 x) = 0 := by
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtype_val.tendsto d).comp hd)).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 hD, ae_all_iff.2 hR₀,
    ae_all_iff.2 fun n => (hG n).identification.ae_eq_comp (Lp.coeFn_sub (c n).1 (R n).1),
    ae_all_iff.2 fun n => (hG n).identification.ae_eq_comp
      (G := fun _ => (0 : C₇)) (hc n)] with x hx hDx hRx hsub hmon
  refine tendsto_nhds_unique (((continuous_seibergWittenAt x).tendsto _).comp
    (hx.const_add (R₀ x))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hφ.tendsto_atTop.eventually (hexh (τ x))] with k hk
  obtain ⟨hxs, h1, h0⟩ := hk x le_rfl
  simp only [Function.comp_apply]
  rw [hDx (φ k), h1]
  simp only [h0, one_smul, zero_smul, add_zero, Prod.mk.eta]
  rw [show (c (φ k) - R (φ k)).1 = (c (φ k)).1 - (R (φ k)).1 from rfl, hsub _ hxs, Pi.sub_apply,
    hRx _ hxs, add_sub_cancel, seibergWittenAt_of_identification (hG _).identification (hG _).field
      (hG _).direction_eq hxs ((hG _).perturbation_eq x hxs), hmon _ hxs]

/-- **The limit.**  Monopoles of long necks which, less their references, are Cauchy on every
piece and have uniformly small tails converge to a monopole on the manifold with ends, and are in
`L²_1` as close as one likes to its glued configurations. -/
theorem exists_limit_of_pieces
    (hG : ∀ n, IsGlueing (he n) he' (u n) u' (η n) η' (j n) (δ n) (χ n) (χ' n) (S n))
    (hδ : ∀ n, δ n ≤ 1) {τ : N → ℝ} (hτ : Continuous τ)
    (hexh : ∀ m : ℝ, ∀ᶠ n in atTop, ∀ x, τ x ≤ m →
      x ∈ (j n).source ∧ χ n x = 1 ∧ ∀ i, frameDeriv e' i (χ n) x = 0)
    {R c : ∀ n, Configuration (he n)} {R₀ : N → C₇ × (Fin 3 → C₇)}
    (hR₀ : ∀ n, ∀ᵐ x ∂frameVolume e', x ∈ (j n).source → (R n).1 (j n x) = R₀ x)
    (hc : ∀ n, IsMonopole (he n) (u n) (η n) (c n))
    (hpieces : ∀ m : ℝ, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ≥ n₀, ∫ x in {x | τ x ≤ m},
      ‖(c n - R n).1 (j n x) - (c k - R k).1 (j k x)‖ ^ 2 ∂frameVolume e' ≤ ε)
    (htail : ∀ ε > 0, ∃ m : ℝ, ∀ᶠ n in atTop,
      ∫ y in tailSet (j n) τ m, ‖(c n - R n).1 y‖ ^ 2 ∂frameVolume (e n) ≤ ε) :
    ∃ d : Configuration he', (∀ᵐ x ∂frameVolume e',
        seibergWittenAt he' u' η' x (R₀ x + d.1 x) = 0) ∧
      ∀ z : ∀ n, Configuration (he n), (∀ n, IsGlued (j n) (χ' n) (R n) d (z n)) →
        Tendsto (fun n => ‖c n - z n‖) atTop (𝓝 0) := by
  have := completeSpace_frameSobolevJets (V := C₇) he'
  have hj := fun n => (hG n).identification
  have hcut := fun n => (hG n).cutoff
  choose C hCn hC using fun n => (hj n).exists_cutJets (he := he n) (he' := he') (V := C₇)
    (hcut n).contMDiff (hcut n).tsupport_subset (hcut n).nonneg (hcut n).abs_le_left
    ((hcut n).abs_frameDeriv_left_le (hj n))
  choose G hGn hGl using fun n => (hj n).symm.exists_cutJets (he := he') (he' := he n) (V := C₇)
    (hcut n).contMDiff' (hcut n).tsupport_subset' (hcut n).nonneg (hcut n).abs_le
    (hcut n).abs_frameDeriv_le
  set W := fun n => c n - R n with hW
  set D := fun n => C n (W n)
  have hS : ∀ m : ℝ, MeasurableSet {x : N | τ x ≤ m} := fun m =>
    (isClosed_le hτ continuous_const).measurableSet
  have hCauchy : CauchySeq fun n => (D n).1 := by
    refine cauchySeq_of_pieces hS (fun m ε hε => ?_) fun ε hε => ?_
    · obtain ⟨n₀, hn₀⟩ := hpieces m ε hε
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (hexh m)
      refine ⟨max n₀ n₁, fun n hn k hk => le_of_eq_of_le (setIntegral_congr_ae (hS m) ?_)
        (hn₀ n ((le_max_left _ _).trans hn) k ((le_max_left _ _).trans hk))⟩
      filter_upwards [hC n (W n), hC k (W k)] with x h1 h2 hxm
      obtain ⟨-, a1, a2⟩ := hn₁ n ((le_max_right _ _).trans hn) x hxm
      obtain ⟨-, b1, b2⟩ := hn₁ k ((le_max_right _ _).trans hk) x hxm
      simp only [D]
      rw [h1, h2]
      simp only [a1, a2, b1, b2, one_smul, zero_smul, add_zero, Prod.mk.eta, hW]
    · obtain ⟨m, hm⟩ := htail (ε / 4) (by positivity)
      refine ⟨m, hm.mono fun n hn => ?_⟩
      linarith [setIntegral_cut_le (hj n) (hcut n) (hδ n) hτ m (W n) (D n) (hC n (W n))]
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete (u := D) (by
    rw [Metric.cauchySeq_iff] at hCauchy ⊢
    exact hCauchy)
  refine ⟨d, ae_seibergWittenAt_limit hG hexh hR₀ hc (fun n => hC n (W n)) hd, fun z hz => ?_⟩
  have hzeq : ∀ n, z n = R n + G n d := fun n => Subtype.ext (Lp.ext (by
    filter_upwards [hz n, hGl n d, Lp.coeFn_add (R n).1 (G n d).1] with y h1 h2 h3
    rw [h1, Submodule.coe_add, h3, Pi.add_apply, h2]))
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := htail ((ε / 2) ^ 2 / 50) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hm.and (hexh m)).and
    (Metric.tendsto_nhds.1 hd (ε / 4) (by positivity)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨⟨htl, hex⟩, hdist⟩ := hn₀ n hn
  have h1 := norm_sub_glue_cut_sq_le (hj n) (hcut n) (hδ n) hτ (fun x hx => (hex x hx).2)
    (W n) (G n (D n)) (D n) (hC n (W n)) (hGl n (D n))
  have h1' : ‖W n - G n (D n)‖ < ε / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_lt (by
      nlinarith [sq_pos_of_pos (half_pos hε)]))
  have h2 : ‖G n (D n - d)‖ ≤ 2 * ‖D n - d‖ :=
    ((G n).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hGn n).trans (by linarith [hδ n])) (norm_nonneg _))
  rw [dist_eq_norm] at hdist
  have e : c n - z n = (W n - G n (D n)) + G n (D n - d) := by
    rw [hzeq, map_sub, sub_add_sub_cancel, sub_add_eq_sub_sub]
  rw [dist_zero_right, norm_norm, e]
  exact (norm_add_le _ _).trans_lt (by linarith)

end SeibergWitten.Cylinder

end
