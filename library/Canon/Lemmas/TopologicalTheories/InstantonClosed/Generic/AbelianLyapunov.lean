/-
Reducible solutions of slowly switched interpolating data are trivial.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AnnihilatorUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AbelianBounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ReducibleSolution
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.ContinuationDescent

/-!
# Reducible solutions of slowly switched data

Along a solution of interpolating data, in the components of the first frame, the Chern-Simons
functional less the instantaneous perturbation decreases at the rate of the energy in the moving
metric, up to the change of the perturbation in time.  If that change is, at reducible
connections, less than the energy, the functional decreases along a reducible solution.  Its
limits at the two ends are the degrees of the two gauge transformations, which are equal, so the
energy vanishes and the solution is gauge trivial at all times.

## Main results

* `FarTopology.InstantonClosed.hasDerivAt_eval_elementPath`: a moving perturbation along a path.
* `FarTopology.InstantonClosed.eq_gaugeTrivial_of_slow`: reducible solutions are trivial.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [CompactSpace M] [T2Space M] in
/-- The value of a perturbation is linear in the element. -/
theorem eval_add_element (P : PerturbationFamily e) (ρ η : P.Element) {A : Form M}
    (hA : IsConnection A) : P.eval (ρ + η) A = P.eval ρ A + P.eval η A :=
  (tsum_congr fun _ => add_mul _ _ _).trans
    ((P.summable_eval ρ hA).tsum_add (P.summable_eval η hA))

omit [CompactSpace M] [T2Space M] in
/-- The value of a multiple of a perturbation. -/
theorem eval_smul_element (P : PerturbationFamily e) (r : ℝ) (ρ : P.Element) (A : Form M) :
    P.eval (r • ρ) A = r * P.eval ρ A :=
  (tsum_congr fun _ => mul_assoc _ _ _).trans tsum_mul_left

/-- **A moving perturbation along a path of connections.** -/
theorem hasDerivAt_eval_elementPath (P : PerturbationFamily e) {c : ℝ → P.Element} {t : ℝ}
    {c' : P.Element} (hc : HasDerivAt c c' t) {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) :
    HasDerivAt (fun s => P.eval (c s) (A s))
      (P.eval c' (A t) + l2Inner e (P.gradient (c t) (A t)) (formVelocity A t)) t := by
  obtain ⟨K, hK⟩ := P.exists_abs_eval_le
  obtain ⟨G, hG⟩ := P.exists_norm_gradient_le
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  -- the functionals of the element
  set ℓ : ℝ → P.Element →L[ℝ] ℝ := fun s => LinearMap.mkContinuous
    { toFun := fun ρ => P.eval ρ (A s)
      map_add' := fun ρ η => eval_add_element P ρ η (hA' s)
      map_smul' := fun r ρ => eval_smul_element P r ρ (A s) } K fun ρ =>
        (Real.norm_eq_abs _).trans_le (hK ρ (A s) (hA' s))
  have hℓ : ∀ s ρ, ℓ s ρ = P.eval ρ (A s) := fun s ρ => rfl
  -- their speed is bounded near the time
  obtain ⟨R, hR⟩ : ∃ R, ∀ s ∈ Icc (t - 1) (t + 1), ∀ a x, ‖formVelocity A s a x‖ ≤ R := by
    choose R hR using fun a => ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
      (isCompact_univ (X := M))).exists_bound_of_continuousOn
        (isSmoothPath_formVelocity hA a).continuous.continuousOn
    exact ⟨∑ a, |R a|, fun s hs a x => (hR a (s, x) ⟨hs, trivial⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun a _ => abs_nonneg (R a)) (Finset.mem_univ a)))⟩
  set vol := (Manifold.frameVolume e.toFun).real univ
  set L := 3 * |G| * |R| * vol
  have hlip : ∀ s ∈ Icc (t - 1) (t + 1), ‖ℓ s - ℓ t‖ ≤ L * |s - t| := fun s hs => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ => ?_
    have hn : 0 ≤ P.norm ρ := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => P.eval ρ (A r)) (C := L * P.norm ρ)
      (fun r _ => (hasDerivAt_eval P ρ hA hA' r).hasDerivWithinAt)
      (fun r hr => by
        rw [Real.norm_eq_abs]
        refine (abs_l2Inner_le (C := |G| * P.norm ρ) (R := |R|) (by positivity)
          (fun a x => (hG ρ _ (hA' r) a x).trans (mul_le_mul_of_nonneg_right (le_abs_self G) hn))
          fun a x => (hR r hr a x).trans (le_abs_self R)).trans_eq ?_
        simp only [L, vol]
        ring)
      (convex_Icc (t - 1) (t + 1)) (x := t) ⟨by linarith, by linarith⟩ hs
    rw [_root_.sub_apply, hℓ, hℓ]
    exact h.trans_eq (by rw [Real.norm_eq_abs (s - t)]; show _ = L * |s - t| * P.norm ρ; ring)
  -- the product
  have hmix : HasDerivAt (fun s => (ℓ s - ℓ t) (c s - c t)) 0 t := by
    refine .of_isLittleO ?_
    have h1 : (fun s => (ℓ s - ℓ t) (c s - c t)) =O[𝓝 t] fun s => (s - t) * ‖c s - c t‖ := by
      refine Asymptotics.IsBigO.of_bound L ?_
      filter_upwards [Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with s hs
      refine ((ℓ s - ℓ t).le_of_opNorm_le (hlip s hs) _).trans_eq ?_
      rw [norm_mul, norm_norm, Real.norm_eq_abs]
      ring
    have h2 : (fun s => (s - t) * ‖c s - c t‖) =o[𝓝 t] fun s => s - t := by
      have h0 : Tendsto (fun s => ‖c s - c t‖) (𝓝 t) (𝓝 0) := by
        simpa using ((hc.continuousAt.tendsto).sub_const (c t)).norm
      simpa using (Asymptotics.isBigO_refl (fun s => s - t) (𝓝 t)).mul_isLittleO
        ((Asymptotics.isLittleO_one_iff ℝ).2 h0)
    simpa using h1.trans_isLittleO h2
  refine ((((ℓ t).hasFDerivAt.comp_hasDerivAt t hc).fun_add
    ((hasDerivAt_eval P (c t) hA hA' t).sub_const (P.eval (c t) (A t)))).fun_add
      hmix).congr_deriv (by rw [hℓ, add_zero]) |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [Function.comp_apply, map_sub, _root_.sub_apply, hℓ]
  ring

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- **Reducible solutions of slowly switched data are gauge trivial.**  Here `κ t` bounds the
moving metric below and the change in time of the perturbation is, at reducible connections, less
than that multiple of the energy. -/
theorem eq_gaugeTrivial_of_slow [ConnectedSpace M] (hP : HasOnlyTrivialReducible P π)
    (hP' : HasOnlyTrivialReducible P' π') {c : ℝ → P.Element} (hc : Differentiable ℝ c)
    (hcoeff : ∀ t, H.coeff t = (c t).1) {κ : ℝ → ℝ} (hκ : ∀ t, 0 < κ t)
    (hmetric : ∀ t B, IsConnection B → κ t * l2Inner e (starCurvature e B + H.baseGradient t B)
      (starCurvature e B + H.baseGradient t B) ≤
        l2Inner e (starCurvature e B + H.baseGradient t B) (continuationField H t B))
    {q : ℝ} (hq : q < 1)
    (hdrift : ∀ t B, IsConnection B → ¬ IsIrreducible e B →
      |deriv Real.smoothTransition t *
          ((P'.eval π' (matForm (e.transition e') B) - P'.eval π' 0) -
            (P.eval π B - P.eval π 0)) + (P.eval (deriv c t) B - P.eval (deriv c t) 0)| ≤
        q * κ t * l2Inner e (starCurvature e B + H.baseGradient t B)
          (starCurvature e B + H.baseGradient t B))
    {α β : Form M} {A : ℝ → Form M} (hA : H.IsFlowLine α β A) (hα : α ∈ criticalSet P π)
    (hβ : β ∈ criticalSet P' π') {k : M → ℍ[ℝ]} (hk : k ∈ gaugeGroup M)
    (hk1 : ¬(k = 1 ∨ k = -1)) {t₀ : ℝ} (hfix : gaugeTransform (H.frame t₀) k (A t₀) = A t₀) :
    ∃ g ∈ gaugeGroup M, ∀ t, A t = gaugeTransform (H.frame t) g 0 := by
  obtain ⟨g₁, hg₁, g₂, hg₂, -, -, -, hαg, hβg, hdeg, -, -⟩ :=
    exists_normalForm_of_fixed H hP hP' hA hα hβ hk hk1 hfix
  obtain ⟨hall, -, -⟩ := homotopy_fixed_of_fixed H hA hα.1 hβ.1 hk hfix
  obtain ⟨hA', hAs, hflow, hAα, hAβ⟩ := hA
  have hflow' : ∀ t, formVelocity A t =
      matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) + H.gradient t (A t) :=
    fun t => funext fun a => funext fun x => hflow t a x
  set B := fixedComponents e H.frame A
  have hB : IsSmoothPath B := isSmoothPath_fixedComponents (isSmoothFramePath_homotopy H) hAs
  have hB' : ∀ t, IsConnection (B t) := isConnection_fixedComponents hA'
  have hBA : ∀ t, A t = matForm (e.transition (H.frame t)) (B t) := fun t =>
    (matForm_transition_symm (H.frame t) e (A t)).symm
  have hBred : ∀ t, ¬ IsIrreducible e (B t) := fun t hirr => hk1 (hirr k hk (by
    have h := congrArg (matForm ((H.frame t).transition e)) (hall t)
    rwa [← gaugeTransform_matForm] at h))
  have hvel : ∀ t, formVelocity B t = continuationField H t (B t) := fun t =>
    (formVelocity_fixedComponents_eq_iff H isOpen_univ (fun a => (hAs a).contMDiffOn)
      (fun s _ => hA' s) (mem_univ t)).2 (hflow' t)
  -- the functional
  set T := e.transition e'
  have hTB : IsSmoothPath fun t => matForm T (B t) :=
    isSmoothPath_matForm (fun i j => (contMDiff_transition e e' i j).comp contMDiff_snd) hB
  have hTB' : ∀ t, IsConnection (matForm T (B t)) := fun t => isConnection_matForm e e' (hB' t)
  set f : ℝ → ℝ := fun t => (1 - Real.smoothTransition t) * (P.eval π (B t) - P.eval π 0) +
    Real.smoothTransition t * (P'.eval π' (matForm T (B t)) - P'.eval π' 0) +
      (P.eval (c t) (B t) - P.eval (c t) 0)
  set Z : ℝ → Form M := fun t => starCurvature e (B t) + H.baseGradient t (B t)
  set V : ℝ → ℝ := fun t => chernSimons e (B t) - 1 / (2 * Real.pi ^ 2) * f t
  set D : ℝ → ℝ := fun t => deriv Real.smoothTransition t *
    ((P'.eval π' (matForm T (B t)) - P'.eval π' 0) - (P.eval π (B t) - P.eval π 0)) +
      (P.eval (deriv c t) (B t) - P.eval (deriv c t) 0)
  have hV : ∀ t, HasDerivAt V (-(1 / (2 * Real.pi ^ 2)) *
      (l2Inner e (Z t) (continuationField H t (B t)) + D t)) t := fun t => by
    have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt
    have h0 : HasDerivAt (fun s => P.eval (c s) 0) (P.eval (deriv c t) 0) t := by
      refine (hasDerivAt_eval_elementPath P (hc t).hasDerivAt (A := fun _ => (0 : Form M))
        (fun a => contMDiff_const) fun _ => isConnection_trivial).congr_deriv ?_
      simp [l2Inner, formVelocity]
    have hfd := (((hs.const_sub 1).fun_mul ((hasDerivAt_eval P π hB hB' t).sub_const
      (P.eval π 0))).fun_add (hs.fun_mul ((hasDerivAt_eval P' π' hTB hTB' t).sub_const
        (P'.eval π' 0)))).fun_add
          ((hasDerivAt_eval_elementPath P (hc t).hasDerivAt hB hB').fun_sub h0)
    refine ((hasDerivAt_chernSimons e hB hB' t).fun_sub (hfd.const_mul _)).congr_deriv ?_
    have hTv : formVelocity (fun s => matForm T (B s)) t = matForm T (formVelocity B t) :=
      funext fun a => funext fun x => (HasDerivAt.fun_sum fun b _ =>
        (hasDerivAt_formVelocity hB t b x).const_smul (T x a b)).deriv
    rw [hTv, ← l2Inner_matForm_inv_det_transpose e e', ← hvel]
    have hv : ∀ a, Continuous (formVelocity B t a) := fun a =>
      (isConnection_formVelocity hB hB' t a).1.continuous
    set F := starCurvature e (B t)
    set G₁ := P.gradient π (B t)
    set G₂ := matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x)ᵀ)
      (P'.gradient π' (matForm T (B t)))
    set G₃ := P.gradient (c t) (B t)
    have hF : ∀ a, Continuous (F a) := continuous_starCurvature e (hB' t)
    have h1 : ∀ a, Continuous (G₁ a) := fun a =>
      (P.isConnection_gradient π (hB' t) a).1.continuous
    have h2 : ∀ a, Continuous (G₂ a) := fun a => continuous_finsetSum _ fun b _ =>
      (contMDiff_inv_det_transpose e e' a b).continuous.smul
        (P'.isConnection_gradient π' (hTB' t) b).1.continuous
    have h3 : ∀ a, Continuous (G₃ a) := fun a =>
      (P.isConnection_gradient (c t) (hB' t) a).1.continuous
    have hc3 : (fun a x => ∑' i, H.coeff t i • P.grad i (B t) a x) = G₃ := by
      rw [hcoeff t]
      rfl
    have hsum : l2Inner e (Z t) (formVelocity B t) = l2Inner e F (formVelocity B t) +
        ((1 - Real.smoothTransition t) * l2Inner e G₁ (formVelocity B t) +
          Real.smoothTransition t * l2Inner e G₂ (formVelocity B t) +
          l2Inner e G₃ (formVelocity B t)) := by
      simp only [Z, Homotopy.baseGradient, hc3]
      have hA12 : ∀ a, Continuous (((1 - Real.smoothTransition t) • G₁ +
          Real.smoothTransition t • G₂) a) := fun a =>
        ((h1 a).const_smul (1 - Real.smoothTransition t)).add
          ((h2 a).const_smul (Real.smoothTransition t))
      have k1 := l2Inner_add_smul_left e hF (w := formVelocity B t)
        (v := (1 - Real.smoothTransition t) • G₁ + Real.smoothTransition t • G₂ + G₃)
        (fun a => (hA12 a).add (h3 a)) hv 1 1
      have k2 := l2Inner_add_smul_left e hA12 h3 hv 1 1
      have k3 := l2Inner_add_smul_left e h1 h2 hv (1 - Real.smoothTransition t)
        (Real.smoothTransition t)
      simp only [one_smul, one_mul] at k1 k2
      rw [k1, k2, k3]
    rw [hsum]
    simp only [D]
    ring
  have hdiss : ∀ t, -(1 / (2 * Real.pi ^ 2)) *
      (l2Inner e (Z t) (continuationField H t (B t)) + D t) ≤
        -(1 / (2 * Real.pi ^ 2)) * ((1 - q) * κ t * l2Inner e (Z t) (Z t)) := fun t => by
    refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 (by positivity))
    linarith [hmetric t (B t) (hB' t), abs_le.1 (hdrift t (B t) (hB' t) (hBred t))]
  have hanti : Antitone V := antitone_of_hasDerivAt_nonpos hV fun t =>
    (hdiss t).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
      (mul_nonneg (mul_nonneg (by linarith) (hκ t).le) (l2Inner_self_nonneg _)))
  -- the ends
  have hc0 : ∀ t, t ∉ Icc (0 : ℝ) 1 → c t = 0 := fun t ht =>
    Subtype.ext ((hcoeff t).symm.trans (H.coeff_support t ht))
  have he0 : ∀ X : Form M, P.eval (0 : P.Element) X = 0 := fun X => by
    have h := eval_smul_element P 0 (0 : P.Element) X
    rwa [zero_smul, zero_mul] at h
  have hcs0 : ∀ {f : OrientedFrame o}, chernSimons f (0 : Form M) = 0 := fun {f} => by
    simp [chernSimons, l2Inner]
  have hsmall : IsExpSmall e' (Ici 0) fun t => (0, A t - β) := by
    have hone := isExpSmall_turnPair (e' := e') (T := fun _ => 1)
      (fun _ _ => contMDiff_const) (isSmoothPairPath_sub hAs hβ.1) hAβ
    simpa only [turnPair, matForm_one] using hone
  have hleft : Tendsto V atBot (𝓝 (gaugeDegree e g₁)) := by
    have h := tendsto_perturbedChernSimons (P := P) (π := π) (Iic_mem_atBot 0)
      tendsto_abs_atBot_atTop hα.1 hA' hAα
    have hval : perturbedChernSimons P π α + 1 / (2 * Real.pi ^ 2) * P.eval π 0 =
        gaugeDegree e g₁ := by
      simp only [perturbedChernSimons]
      rw [hαg, chernSimons_gaugeTransform e isConnection_trivial hg₁,
        perturbation_eval_gaugeTransform P π hg₁ isConnection_trivial, hcs0]
      ring
    refine hval ▸ (h.add_const (1 / (2 * Real.pi ^ 2) * P.eval π 0)).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht
    have hBt : B t = A t := by
      rw [hBA t, H.frame_left t ht.le, transition_self_eq_one, matForm_one]
    simp only [V, f, hBt, Real.smoothTransition.zero_of_nonpos ht.le,
      hc0 t fun h => h.1.not_gt ht, he0, perturbedChernSimons]
    ring
  have hright : Tendsto V atTop (𝓝 (gaugeDegree e' g₂)) := by
    have h := tendsto_perturbedChernSimons (e := e') (P := P') (π := π') (Ici_mem_atTop 0)
      tendsto_abs_atTop_atTop hβ.1 hA' (S := Ici 0) hsmall
    have hval : perturbedChernSimons P' π' β + 1 / (2 * Real.pi ^ 2) * P'.eval π' 0 =
        gaugeDegree e' g₂ := by
      simp only [perturbedChernSimons]
      rw [hβg, chernSimons_gaugeTransform e' isConnection_trivial hg₂,
        perturbation_eval_gaugeTransform P' π' hg₂ isConnection_trivial, hcs0]
      ring
    refine hval ▸ (h.add_const (1 / (2 * Real.pi ^ 2) * P'.eval π' 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with t ht
    have hTBt : matForm T (B t) = A t := by rw [hBA t, H.frame_right t ht.le]
    simp only [V, f, hTBt, Real.smoothTransition.one_of_one_le ht.le,
      hc0 t fun h => h.2.not_gt ht, he0, perturbedChernSimons]
    rw [← hTBt, chernSimons_matForm e e' (hB' t)]
    ring
  rw [hdeg] at hright
  have hconst : ∀ t, V t = gaugeDegree e g₁ := fun t =>
    le_antisymm (ge_of_tendsto hleft <| by
      filter_upwards [eventually_le_atBot t] with s hs using hanti hs)
      (le_of_tendsto hright <| by
      filter_upwards [eventually_ge_atTop t] with s hs using hanti hs)
  -- no velocity
  have hZ : ∀ t, Z t = 0 := fun t => by
    have h0 : l2Inner e (Z t) (Z t) ≤ 0 := by
      have hd := (hV t).unique ((hasDerivAt_const t (gaugeDegree e g₁)).congr_of_eventuallyEq
        (.of_forall hconst))
      have h := hdiss t
      rw [hd] at h
      have hpi : 0 < 1 / (2 * Real.pi ^ 2) := by positivity
      nlinarith [mul_pos (mul_pos hpi (sub_pos.2 hq)) (hκ t)]
    exact eq_zero_of_l2Inner_self_eq_zero (fun a => (continuous_starCurvature e (hB' t) a).add
      (continuous_baseGradient H t (hB' t) a))
      (le_antisymm h0 (l2Inner_self_nonneg _))
  have hv0 : ∀ t a x, HasDerivAt (fun s => B s a x) 0 t := fun t a x => by
    refine (hasDerivAt_formVelocity hB t a x).congr_deriv ?_
    rw [hvel t, continuationField,
      show starCurvature e (B t) + H.baseGradient t (B t) = 0 from hZ t]
    simp [matForm]
  have hBc : ∀ t, B t = α := fun t => funext fun a => funext fun x => by
    have hcst : ∀ s, B s a x = B t a x := fun s => is_const_of_deriv_eq_zero
      (fun r => (hv0 r a x).differentiableAt) (fun r => (hv0 r a x).deriv) s t
    refine tendsto_nhds_unique (tendsto_const_nhds (f := (atBot : Filter ℝ))) ?_
    refine (tendsto_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hAα a x).congr' ?_
    filter_upwards [eventually_le_atBot 0] with s hs
    rw [← hcst s, hBA s, H.frame_left s hs, transition_self_eq_one, matForm_one]
  refine ⟨g₁, hg₁, fun t => ?_⟩
  rw [hBA t, hBc t, hαg, ← gaugeTransform_matForm]
  congr 1
  funext a x
  simp [matForm]

end FarTopology.InstantonClosed

end
