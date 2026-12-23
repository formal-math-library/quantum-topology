/-
Solutions of class `L²₅` over four-orbifolds with cylindrical ends are smooth up to gauge.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.SupBound
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.QuietLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndCut
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.EndGap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Inequality
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughSolution

/-!
# Rough solutions over an orbifold with ends

Let smooth connections over a four-orbifold with cylindrical ends be equal to critical connections
of the slices far out on the ends, and let them solve the perturbed equation of anti-self-duality up
to errors which tend to zero.  If they converge in `L²₅`, then the limit is carried by a gauge
transformation, which need not be smooth, to a smooth solution with the same limits on the ends.

## Main result

* `RefinedNotions.exists_isSolution_of_tendsto`
-/

open scoped ENNReal NNReal Quaternion Manifold Topology
open Filter Manifold MeasureTheory Set
open FurtherProofs.Orbifold
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart norm_imaginaryPart_le
  norm_tailForm_le toForm toForm_imaginaryPart valueSymbol zeroRadius zeroRadius_pos)
open FurtherProofs.PropertyP (ConvergesLocally.of_two FormSpace formBracket norm_formBracket_le
  norm_half_formBracket_self_le)

noncomputable section

namespace RefinedNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The self-dual curvature of a sum is bounded by that of the first connection and by the second
form with its derivatives. -/
private theorem exists_norm_selfDualCurvature_add_le {A : M → FormSpace} (hA : F.IsConnection A)
    {K L : ℝ} (hK : ∀ x, ‖A x‖ ≤ K) (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L) (S : ℝ≥0) :
    ∃ L' : ℝ, ∀ w, F.IsConnection w → (∀ x, F.forms.orderSize 1 w x ≤ S) →
      ∀ i x, ‖F.selfDualCurvature (A + w) i x‖ ≤ L' := by
  refine ⟨L + (4 * S + 32 * (K * S)) + 2 * S ^ 2, fun w hw hS i x => ?_⟩
  have h1 : ‖w x‖ ≤ S := enorm_le_coe.1 ((F.forms.enorm_le_orderSize 1 w x).trans (hS x))
  have h2 : ‖F.forms.gradient w x‖ₑ ≤ S := le_add_self.trans (hS x)
  have h2 (k : Fin 4) : ‖F.forms.deriv k w x‖ ≤ S :=
    (PiLp.norm_apply_le (F.forms.gradient w x) k).trans (NNReal.coe_le_coe.2 (enorm_le_coe.1 h2))
  have h3 : ‖∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k w x)‖ ≤ 4 * S := by
    refine (norm_sum_le_of_le _ fun k _ => ((LinearIsometryEquiv.norm_map _ _).le.trans
      (h2 k))).trans_eq ?_
    simp
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x)
  have h4 : ‖formBracket (A x) (w x)‖ ≤ 32 * (K * S) :=
    (norm_formBracket_le _ _).trans (by gcongr; exact hK x)
  have h5 : F.selfDualCurvature (A + w) i x = _ :=
    QuaternionBundle.selfDualCurvature_add (hA.1.isDiffAt x) (hw.1.isDiffAt x) i
  rw [h5, QuaternionBundle.deformation_eq]
  refine norm_add_le_of_le (norm_add_le_of_le (hL i x) ((PiLp.norm_apply_le _ _).trans
    (norm_add_le_of_le h3 h4))) (((PiLp.norm_apply_le ((1 / 2 : ℝ) • formBracket (w x) (w x))
      i.succ).trans (norm_half_formBracket_self_le _)).trans ?_)
  gcongr

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **The limit of connections in `L²_1`** differs from them by forms which tend to zero. -/
private theorem exists_jets_tendsto_zero {v : ℕ → M → FormSpace} (hv : ∀ n, F.IsConnection (v n))
    (hs : ∀ n m, HasCompactSupport (v n - v m))
    (hc : Tendsto (fun p : ℕ × ℕ => eLpNorm (F.forms.orderSize 1 (v p.1 - v p.2)) 2 T.volume) atTop
      (𝓝 0)) {a : M → FormSpace} (ha : ∀ᵐ x ∂T.volume, Tendsto (fun n => v n x) atTop (𝓝 (a x))) :
    ∃ J : ℕ → F.imaginaryForms.jets, Tendsto J atTop (𝓝 0) ∧ ∀ n,
      (fun x => v n x + toForm (F.imaginaryForms.jetValue (J n) x)) =ᵐ[T.volume] a := by
  have hw (n m : ℕ) : F.IsConnection (v n - v m) :=
    ⟨(hv n).1.sub (hv m).1, fun x i => by simp [(hv n).2 x i, (hv m).2 x i]⟩
  choose K hK using fun n => (hw n 0).isSmooth_imaginaryPart.exists_isJet
    ((hs n 0).comp_left (map_zero imaginaryPart))
  have h1 (n m : ℕ) : ‖K n - K m‖ₑ ≤ 2 * eLpNorm (F.forms.orderSize 1 (v n - v m)) 2 T.volume := by
    have h2 : F.imaginaryForms.IsJet (K n - K m).1 fun x => imaginaryPart ((v n - v m) x) := by
      refine (congrArg (F.imaginaryForms.IsJet _) (funext fun x => ?_)).mp ((hK n).sub (hK m))
      rw [← map_sub]
      exact congrArg _ (sub_sub_sub_cancel_right _ _ _)
    exact h2.enorm_le_orderSize.trans (mul_le_mul' le_rfl (eLpNorm_mono_enorm fun x =>
      QuaternionBundle.isParallel_imaginaryPart.orderSize_le
        norm_imaginaryPart_le 1 (hw n m).1 x))
  have h2 : CauchySeq K := EMetric.cauchySeq_iff.2 fun r hr => by
    have h3 : Tendsto (fun p : ℕ × ℕ => 2 * eLpNorm (F.forms.orderSize 1 (v p.1 - v p.2)) 2
        T.volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hc (.inr ENNReal.ofNat_ne_top)
    obtain ⟨n, hn⟩ := eventually_atTop_prod_self'.1 (h3.eventually_lt_const hr)
    exact ⟨n, fun k hk l hl => (edist_eq_enorm_sub _ _).trans_lt ((h1 k l).trans_lt (hn k hk l hl))⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨fun n => L - K n, by simpa using hL.const_sub L, fun n => ?_⟩
  obtain ⟨φ, hφ, h3⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.imaginaryForms.jetValue.continuous.tendsto L).comp hL)).exists_seq_tendsto_ae
  filter_upwards [ha, h3, ae_all_iff.2 fun n => (hK n).fst_ae_eq,
    Lp.coeFn_sub (F.imaginaryForms.jetValue L) (F.imaginaryForms.jetValue (K n))]
    with x hx h4 h5 h6
  have h7 : F.imaginaryForms.jetValue L x = imaginaryPart (a x - v 0 x) := by
    refine tendsto_nhds_unique h4 ((((imaginaryPart.continuous.tendsto _).comp
      ((hx.comp hφ.tendsto_atTop).sub_const (v 0 x)))).congr fun k => (h5 (φ k)).symm)
  have h8 (i : Fin 4) : (a x i).re = 0 := by
    have h8 : Continuous fun p : FormSpace => (p i).re :=
      Quaternion.continuous_re.comp (PiLp.continuous_apply 2 _ i)
    exact tendsto_nhds_unique ((h8.tendsto (a x)).comp hx)
      (tendsto_const_nhds.congr fun k => ((hv k).2 x i).symm)
  rw [map_sub, h6, Pi.sub_apply, h7, show F.imaginaryForms.jetValue (K n) x = _ from h5 n,
    ← map_sub, toForm_imaginaryPart fun i => ?_]
  · simp
  · simp [h8, (hv n).2 x i]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {P : Perturbation F} {R : ℝ}
  (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) {B : ∀ k, {B // (N k).term.IsCritical B}}
include hP

omit [T2Space M] in
/-- The left side of the equation vanishes far out at connections which are critical there. -/
private theorem exists_equation_eq_zero {A : M → FormSpace} (hA : F.IsConnection A) {r : ℝ}
    (h : ∀ k t y, r < ε k * t → A ((W.endAt k).map (t, y)) = liftForm ((B k).1 y)) :
    ∀ x, max (max r R) 0 < W.time x → P.equation A x = 0 := fun x hx => by
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt hx)
  obtain ⟨h1, h0⟩ := max_lt_iff.1 (hx.trans_eq (W.isEndSystem.apply_map k p hp))
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h1
  exact (QuaternionBundle.End.IsConstantAfter.equation_eq_zero (e := W.toEnd k) (x := ⟦B k⟧)
    ⟨B k, rfl, h k⟩ (hP k) hA h1 h2 h0).1

variable [Finite κ] (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hN : ∀ k, (N k).term.IsRegular) {v : ℕ → M → FormSpace} (hv : ∀ n, F.IsConnection (v n))
  (hB : ∀ n, ∃ r, ∀ k t y, r < ε k * t → v n ((W.endAt k).map (t, y)) = liftForm ((B k).1 y))
  (hc : Tendsto (fun p : ℕ × ℕ => eLpNorm (F.forms.orderSize 5 (v p.1 - v p.2)) 2 T.volume) atTop
    (𝓝 0))
include hM hN hv hB hc

/-- **Uniform constants** for all but finitely many of the connections. -/
private theorem exists_isSliceBound : ∃ K : ℝ≥0, ∀ᶠ n in atTop, P.IsSliceBound (v n) K := by
  have h := W.isEndSystem
  obtain ⟨C, hC⟩ := exists_orderSize_le_eLpNorm_univ W 1
  obtain ⟨δ, hδ, hδC⟩ := h.exists_hasGap_of_near
    (fun t U hU hne => h.exists_lt hU (hM U hU hne) t) (fun k => (W.endAt k).isIdentification)
    (𝓧 := fun k => {(B k).1}) (fun k => finite_singleton _) fun k y hy => by
      rw [mem_singleton_iff.1 hy]
      exact ⟨(B k).2.1, fun φ hφ => (hN k).eq_zero_of_covForm (B k).2 hφ⟩
  have h1 : Tendsto (fun p : ℕ × ℕ => C * eLpNorm (F.forms.orderSize 5 (v p.1 - v p.2)) 2 T.volume)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hc (.inr ENNReal.coe_ne_top)
  obtain ⟨m, hm⟩ := eventually_atTop_prod_self'.1
    (h1.eventually_le_const (ENNReal.coe_pos.2 hδ))
  have hw (n : ℕ) : F.IsConnection (v n - v m) :=
    ⟨(hv n).1.sub (hv m).1, fun x i => by simp [(hv n).2 x i, (hv m).2 x i]⟩
  have hs (n : ℕ) (hn : m ≤ n) (x : M) : F.forms.orderSize 1 (v n - v m) x ≤ δ :=
    (hC _ (hw n).1 x).trans (hm n hn m le_rfl)
  obtain ⟨r, hr⟩ := hB m
  obtain ⟨D, hD⟩ := W.exists_norm_le (hv m) (x := fun k => ⟦B k⟧) (R := r) fun k => ⟨B k, rfl, hr k⟩
  obtain ⟨L, hL⟩ := P.exists_norm_selfDualCurvature_le (hv m) h.isCompact_le
    (exists_equation_eq_zero W hP (hv m) hr)
  obtain ⟨L', hL'⟩ := exists_norm_selfDualCurvature_add_le (hv m) hD hL δ
  obtain ⟨G, hG⟩ := hδC r
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  obtain ⟨C', hC'⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨K, hK⟩ := P.exists_isSliceBound hC' (F.imaginaryForms.isEmbedded hS) (δ + D) L' G
  have h2 (n : ℕ) (hn : m ≤ n) (x : M) : ‖v n x - v m x‖ ≤ δ :=
    enorm_le_coe.1 ((F.forms.enorm_le_orderSize 1 (v n - v m) x).trans (hs n hn x))
  refine ⟨K, (eventually_ge_atTop m).mono fun n hn => hK _ (fun x => ?_) ?_ ?_⟩
  · exact (norm_le_norm_sub_add (v n x) (v m x)).trans (add_le_add (h2 n hn x) (hD x))
  · simpa using hL' (v n - v m) (hw n) (hs n hn)
  · refine hG _ (hv n) fun k s hs => ⟨_, rfl, 1, one_mem _, fun y => ?_⟩
    refine (le_of_eq (congrArg norm ((congrArg (· - (B k).1 y)
      (congrFun (QuaternionBundle.gaugeTransform_one _) y)).trans (PiLp.ext fun i => ?_)))).trans
        ((norm_tailForm_le _).trans (h2 n hn ((W.endAt k).map (s, y))))
    exact congrArg (v n _ i.succ - ·) (congrArg (fun a : FormSpace => a i.succ) (hr k s y hs)).symm

/-- **Limits in `L²₅` of approximate solutions**, which are equal to given critical connections far
out on the ends, are carried to smooth solutions with the same limits by gauge transformations. -/
theorem exists_isSolution_of_tendsto [SigmaCompactSpace M]
    (he : Tendsto (fun n => eLpNorm (P.equation (v n)) 2 T.volume) atTop (𝓝 0)) {a : M → FormSpace}
    (ha : ∀ᵐ x ∂T.volume, Tendsto (fun n => v n x) atTop (𝓝 (a x))) :
    ∃ b u, F.IsSolution P.toFun b ∧ b ∈ W.near B ∧ F.IsWeakGauge a b u := by
  have hs (n m : ℕ) : HasCompactSupport (v n - v m) := by
    obtain ⟨r, hr⟩ := hB n
    obtain ⟨r', hr'⟩ := hB m
    refine .intro (W.isEndSystem.isCompact_le (max (max r r') 0)) fun x hx => ?_
    obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt
      (not_le.1 hx))
    obtain ⟨h1, -⟩ := max_lt_iff.1 ((not_le.1 hx).trans_eq (W.isEndSystem.apply_map k p hp))
    obtain ⟨h1, h2⟩ := max_lt_iff.1 h1
    exact sub_eq_zero.2 ((hr k p.1 p.2 h1).trans (hr' k p.1 p.2 h2).symm)
  obtain ⟨J, hJ, hJa⟩ := exists_jets_tendsto_zero hv hs (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hc (fun _ => zero_le)
      fun p => eLpNorm_mono_enorm fun x => MetricBundle.orderSize_le_orderSize (by norm_num)) ha
  have h1 : ConvergesInMean 2 T.volume (fun n => F.imaginaryForms.jetValue (J n))
      (F.imaginaryForms.jetValue 0) := ⟨fun _ => Lp.memLp _, Lp.memLp _,
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      ((F.imaginaryForms.jetValue.continuous.tendsto 0).comp hJ)⟩
  have h2 (n : ℕ) : P.IsLimitSolution
      fun x => v n x + toForm (F.imaginaryForms.jetValue (J n) x) := by
    refine P.isLimitSolution_of_convergesLocally hv (fun K hK => ?_)
      (ConvergesLocally.of_two fun K hK => ⟨fun m =>
        (P.isSmooth_equation (hv m)).memLp_restrict 2 hK, .zero, ?_⟩)
    · refine ((ConvergesInMean.const (((hv n).1.memLp_restrict 2 hK).add
        ((toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp (F.imaginaryForms.jetValue
          (J n)))).restrict K))).add ((h1.clm (-toForm.toContinuousLinearMap)).convergesLocally
            K hK)).congr (fun m => ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
      · filter_upwards [hJa n, hJa m] with x hx hx'
        exact (congrArg (· + _) (hx.trans hx'.symm)).trans (add_neg_cancel_right _ _)
      · filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx
        rw [map_zero]
        exact (congrArg (_ + ·) ((congrArg _ hx).trans (map_zero _))).trans (add_zero _)
    · simp only [sub_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le)
        fun m => eLpNorm_mono_measure _ Measure.restrict_le_self
  cases isEmpty_or_nonempty M
  · obtain ⟨r, hr⟩ := hB 0
    have h3 := (QuaternionBundle.isWeakTransform_one (F := F) (A := v 0) (b₀ := 0) .zero
      fun _ _ => rfl).isWeakGauge
    exact ⟨v 0, 1, Perturbation.isSolution_iff.2 ⟨hv 0, Subsingleton.elim _ _⟩,
      ⟨v 0, r, hv 0, ⟨by simp, 0, isEmptyElim⟩, hr⟩, h3.norm_eq_one,
      h3.isLocalJet.congr .rfl (.of_forall isEmptyElim)⟩
  have h := W.isEndSystem
  obtain ⟨K, hK⟩ := exists_isSliceBound W hP hM hN hv hB hc
  have h3 := (continuous_enorm.tendsto _).comp hJ
  rw [enorm_zero] at h3
  have hK0 : (0 : ℝ≥0∞) < zeroRadius K := ENNReal.coe_pos.2 (zeroRadius_pos K)
  obtain ⟨n, hKn, hJn, hen⟩ :=
    (hK.and ((h3.eventually_le_const hK0).and (he.eventually_le_const hK0))).exists
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff
  obtain ⟨w, u, hw, hu, hwc, hws, hw4⟩ := (h2 n).exists_isSolution T.finrank_eq hχ h.isExhaustion
    (hv n) hKn.toIsSliceBound (fun A B f hA hB hf => (P.intertwinesUpTo A B f hA hB hf).trans
      (mul_le_mul' (ENNReal.coe_le_coe.2 hKn.bound_le) le_rfl)) hen hJn
  obtain ⟨r, hr⟩ := hB n
  obtain ⟨C, hC, h4⟩ := mem_cocompact.1 ((P.tendsto_cocompact h
    (fun k => (W.endAt k).isIdentification) (hv n) ⟨K, hKn.norm_le⟩
      ⟨_, exists_equation_eq_zero W hP (hv n) hr⟩ hw hw4 (Perturbation.isSolution_iff.1 hws).2
        hwc).norm.eventually_lt_const (norm_zero.trans_lt one_pos))
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn hw.1.continuous_norm.continuousOn
  refine ⟨v n + w, u, hws, ⟨v n, r, hv n, ⟨by simpa using hu.memLp, max 1 D, fun x => ?_⟩, hr⟩,
    hu.isWeakGauge.norm_eq_one, hu.isWeakGauge.isLocalJet.congr .rfl ?_⟩
  · rw [Pi.add_apply, add_sub_cancel_left]
    by_cases hx : x ∈ C
    · exact (le_abs_self _).trans ((hD x hx).trans (le_max_right _ _))
    · exact (h4 hx : ‖w x‖ < 1).le.trans (le_max_left _ _)
  · filter_upwards [hJa n] with x hx
    rw [hx]
    rfl

end RefinedNotions
