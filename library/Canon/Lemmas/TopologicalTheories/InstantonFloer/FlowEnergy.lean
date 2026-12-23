/-
The total energy of a trajectory of the perturbed Chern-Simons functional.
-/
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# The total energy of a trajectory

The perturbed functional is Lipschitz for the supremum on sets with a bound on one derivative, so
along a trajectory it tends to the values at the ends.  Hence the energy `∫ |∂A|²` is finite and
equals `2π² (CS_π α - CS_π β)`; a trajectory with equal values at its ends is constant.

## Main results

* `FarTopology.InstantonClosed.exists_norm_starCurvature_le`: a bound for the curvature.
* `FarTopology.InstantonClosed.exists_abs_perturbedChernSimons_sub_le`: the Lipschitz bound.
* `FarTopology.InstantonClosed.tendsto_perturbedChernSimons_atBot`, `..._atTop`: the limits.
* `FarTopology.InstantonClosed.integral_energy`: the energy of a trajectory.
* `FarTopology.InstantonClosed.eq_of_perturbedChernSimons_eq`: zero energy means constant.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The bracket of two quaternions has at most twice the product of the norms. -/
theorem norm_lie_le (u v : ℍ[ℝ]) : ‖⁅u, v⁆‖ ≤ 2 * (‖u‖ * ‖v‖) := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_comm ‖u‖ ‖v‖]

/-- The bound on derivatives along the frame, read for order at most one. -/
theorem norm_le_of_hasCBound {e : OrientedFrame o} {m : ℕ} {R : ℝ} {b : Form M}
    (h : HasCBound e m R b) (a : Fin 3) (x : M) : ‖b a x‖ ≤ R :=
  h [] (Nat.zero_le _) a x

/-- A bound on one derivative bounds the first derivatives along the frame. -/
theorem norm_deriv_le_of_hasCBound {e : OrientedFrame o} {m : ℕ} {R : ℝ} {b : Form M}
    (h : HasCBound e m R b) (hm : 1 ≤ m) (i a : Fin 3) (x : M) : ‖e.deriv i (b a) x‖ ≤ R :=
  h [i] hm a x

/-- A bound on one derivative bounds the curvature quadratically. -/
theorem exists_norm_starCurvature_le [CompactSpace M] (e : OrientedFrame o) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Form M) (R : ℝ), 0 ≤ R → HasCBound e 1 R A → ∀ a x,
      ‖starCurvature e A a x‖ ≤ K * R * (1 + R) := by
  have hc : ∀ i j k : Fin 3, ∃ C, ∀ x, ‖Manifold.structureFunction e.isFrame i j k x‖ ≤ C :=
    fun i j k => isCompact_univ.exists_bound_of_continuousOn
      (Manifold.contMDiff_structureFunction e.isFrame i j k).continuous.continuousOn
      |>.imp fun C hC x => hC x trivial
  choose C hC using hc
  set S := ∑ i, ∑ j, ∑ k, |C i j k| with hS
  have hSle : ∀ i j k x, ‖Manifold.structureFunction e.isFrame i j k x‖ ≤ S := fun i j k x =>
    ((hC i j k x).trans (le_abs_self _)).trans <|
      (Finset.single_le_sum (fun k _ => abs_nonneg (C i j k)) (Finset.mem_univ k)).trans <|
      (Finset.single_le_sum (f := fun j => ∑ k, |C i j k|)
        (fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun i => ∑ j, ∑ k, |C i j k|)
        (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _)
        (Finset.mem_univ i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨2 + 3 * S + 2, by linarith, fun A R hR hA a x => ?_⟩
  unfold starCurvature
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_deriv_le_of_hasCBound hA le_rfl _ _ x)
      (norm_deriv_le_of_hasCBound hA le_rfl _ _ x)))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => S * R) fun k _ =>
      (norm_smul_le _ _).trans (mul_le_mul (hSle _ _ k x) (norm_le_of_hasCBound hA k x)
        (norm_nonneg _) hS0))))) ((norm_lie_le _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_of_hasCBound hA _ x)
        (norm_le_of_hasCBound hA _ x) (norm_nonneg _) hR) zero_le_two))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  nlinarith [mul_nonneg hS0 (mul_nonneg hR hR)]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {e : OrientedFrame o}
  (P : PerturbationFamily e)

/-- **The perturbed functional is Lipschitz on sets with a bound on one derivative.** -/
theorem exists_abs_perturbedChernSimons_sub_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) (A b : Form M) (R r : ℝ), IsConnection A → IsConnection b → 0 ≤ R → 0 ≤ r →
      HasCBound e 1 R A → HasCBound e 1 R b → (∀ a x, ‖b a x‖ ≤ r) →
        |perturbedChernSimons P π (A + b) - perturbedChernSimons P π A| ≤
          K * (R * (1 + R) + P.norm π) * r := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, hK0, hK⟩ := exists_norm_starCurvature_le e
  obtain ⟨K', hK'⟩ := P.exists_norm_gradient_le
  set vol := (Manifold.frameVolume e.toFun).real univ
  have hvol : 0 ≤ vol := measureReal_nonneg
  have hc0 : 0 ≤ 1 / (2 * Real.pi ^ 2) := by positivity
  refine ⟨1 / (2 * Real.pi ^ 2) * (3 * (4 * K + |K'|) * vol), by positivity,
    fun π A b R r hA hb hR hr hAR hbR hbr => ?_⟩
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  -- the affine path from `A` to `A + b`
  have hp : IsSmoothPath fun s : ℝ => A + s • b := fun a => by
    show ContMDiff _ _ _ fun p : ℝ × M => A a p.2 + p.1 • b a p.2
    exact ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))
  have hv : ∀ s, formVelocity (fun s : ℝ => A + s • b) s = b := fun s => by
    funext a x
    exact (((hasDerivAt_id s).smul_const (b a x)).const_add (A a x)).deriv.trans (one_smul ℝ _)
  have hd := fun s => hasDerivAt_perturbedChernSimons P π hp (fun s => hA.add (hb.smul s)) s
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖-(1 / (2 * Real.pi ^ 2)) * l2Inner e (vectorField P π (A + s • b))
          (formVelocity (fun s : ℝ => A + s • b) s)‖ ≤
        1 / (2 * Real.pi ^ 2) * (3 * (4 * K + |K'|) * vol) * (R * (1 + R) + P.norm π) * r := by
    intro s hs
    rw [hv, norm_mul, norm_neg, Real.norm_of_nonneg hc0, Real.norm_eq_abs]
    have hAs : HasCBound e 1 (2 * R) (A + s • b) := by
      intro w hw a x
      have hlin : e.iteratedDeriv w ((A + s • b) a) x =
          e.iteratedDeriv w (A a) x + s • e.iteratedDeriv w (b a) x := by
        match w, hw with
        | [], _ => rfl
        | [i], _ =>
          show e.deriv i (fun y => A a y + s • b a y) x = _
          have hsb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => s • b a y :=
            (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := s)).smul (hb a).1
          rw [e.deriv_fun_add i (((hA a).1 x).mdifferentiableAt (by simp))
            ((hsb x).mdifferentiableAt (by simp))]
          congr 1
          exact e.deriv_const_smul i s ((hb a).1.mdifferentiableAt (by simp))
      rw [hlin, two_mul]
      refine (norm_add_le _ _).trans (add_le_add (hAR w hw a x) ?_)
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hbR w hw a x)
    have hV : ∀ a x, ‖vectorField P π (A + s • b) a x‖ ≤
        (4 * K + |K'|) * (R * (1 + R) + P.norm π) := fun a x => by
      refine (norm_add_le _ _).trans ((add_le_add (hK _ _ (by positivity) hAs a x)
        ((hK' π _ (hA.add (hb.smul s)) a x).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K') hn))).trans ?_)
      nlinarith [abs_nonneg K', mul_nonneg hK0 hn, mul_nonneg (abs_nonneg K') hR,
        mul_nonneg (abs_nonneg K') (mul_nonneg hR hR), mul_nonneg hK0 hR,
        mul_nonneg hK0 (mul_nonneg hR hR)]
    refine (mul_le_mul_of_nonneg_left (abs_l2Inner_le (by positivity) hV hbr) hc0).trans_eq ?_
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hbound (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa using h

variable {P} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- At the ends a trajectory approaches its limit with one derivative, exponentially. -/
theorem exists_hasCBound_one_of_isExpSmall {S : Set ℝ} {γ : Form M}
    (h : IsExpSmall e S fun t => (0, A t - γ)) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, HasCBound e 1 (C * Real.exp (-δ * |t|)) (A t - γ) := by
  obtain ⟨δ, hδ, h⟩ := h
  choose C hC using h 0
  refine ⟨δ, hδ, |C []| + ∑ i, |C [i]|, by positivity, fun t ht w hw a x => ?_⟩
  refine ((hC w t ht x).2 a).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  match w, hw with
  | [], _ => exact (le_abs_self _).trans (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => abs_nonneg _))
  | [i], _ => exact ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C [j]|) (fun j _ => abs_nonneg (C [j]))
        (Finset.mem_univ i))).trans (le_add_of_nonneg_left (abs_nonneg _))

/-- The perturbed functional along a path that approaches a connection exponentially tends to its
value there. -/
theorem tendsto_perturbedChernSimons {S : Set ℝ} {γ : Form M} {l : Filter ℝ} (hl : S ∈ l)
    (habs : Tendsto (fun t : ℝ => |t|) l atTop) (hγ : IsConnection γ)
    (hA : ∀ t, IsConnection (A t)) (h : IsExpSmall e S fun t => (0, A t - γ)) :
    Tendsto (fun t => perturbedChernSimons P π (A t)) l (𝓝 (perturbedChernSimons P π γ)) := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := exists_hasCBound_one_of_isExpSmall h
  obtain ⟨Rγ, hRγ0, hRγ⟩ := hγ.exists_hasCBound e 1
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le P
  set R := max Rγ C
  have hb : Tendsto (fun t => K * (R * (1 + R) + P.norm π) * (C * Real.exp (-δ * |t|))) l
      (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C).const_mul
        (K * (R * (1 + R) + P.norm π))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun t => norm_nonneg _)
    (mem_of_superset hl fun t ht => ?_) hb)
  have he : C * Real.exp (-δ * |t|) ≤ C :=
    mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
  have := hK π γ (A t - γ) R (C * Real.exp (-δ * |t|)) hγ
    (by simpa [sub_eq_add_neg] using (hA t).add (hγ.smul (-1)))
    (hC0.trans (le_max_right _ _)) (by positivity)
    (fun w hw a x => (hRγ w hw a x).trans (le_max_left _ _))
    (fun w hw a x => (hC t ht w hw a x).trans (he.trans (le_max_right _ _)))
    (norm_le_of_hasCBound (hC t ht))
  simpa using this

/-- At the negative end the functional tends to the value at the initial connection. -/
theorem tendsto_perturbedChernSimons_atBot (h : IsFlowLine P π α β A) (hα : IsConnection α) :
    Tendsto (fun t => perturbedChernSimons P π (A t)) atBot
      (𝓝 (perturbedChernSimons P π α)) :=
  tendsto_perturbedChernSimons (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hα h.1 h.2.2.2.1

/-- At the positive end the functional tends to the value at the final connection. -/
theorem tendsto_perturbedChernSimons_atTop (h : IsFlowLine P π α β A) (hβ : IsConnection β) :
    Tendsto (fun t => perturbedChernSimons P π (A t)) atTop
      (𝓝 (perturbedChernSimons P π β)) :=
  tendsto_perturbedChernSimons (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hβ h.1 h.2.2.2.2

omit [T2Space M] [CompactSpace M] in
/-- The squared norm of a form is not negative. -/
theorem l2Inner_self_nonneg (b : Form M) : 0 ≤ l2Inner e b b :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

/-- The perturbed functional does not increase along a trajectory. -/
theorem antitone_perturbedChernSimons (h : IsFlowLine P π α β A) :
    Antitone fun t => perturbedChernSimons P π (A t) :=
  antitone_of_hasDerivAt_nonpos (fun t => hasDerivAt_perturbedChernSimons_of_flow h t) fun t =>
    mul_nonpos_of_nonpos_of_nonneg (by simp only [neg_nonpos]; positivity) (l2Inner_self_nonneg _)

/-- **The energy of a trajectory** is finite and equals `2π²` times the drop of the functional. -/
theorem integral_energy (h : IsFlowLine P π α β A) (hα : IsConnection α) (hβ : IsConnection β) :
    Integrable (fun t => l2Inner e (formVelocity A t) (formVelocity A t)) ∧
      ∫ t, l2Inner e (formVelocity A t) (formVelocity A t) =
        2 * Real.pi ^ 2 * (perturbedChernSimons P π α - perturbedChernSimons P π β) := by
  set E := fun t => l2Inner e (formVelocity A t) (formVelocity A t)
  set G := fun t => -(2 * Real.pi ^ 2) * perturbedChernSimons P π (A t)
  have hd : ∀ t, HasDerivAt G (E t) t := fun t => by
    refine ((hasDerivAt_perturbedChernSimons_of_flow h t).const_mul
      (-(2 * Real.pi ^ 2))).congr_deriv ?_
    simp only [E]
    field_simp
  have hb := (tendsto_perturbedChernSimons_atBot h hα).const_mul (-(2 * Real.pi ^ 2))
  have ht := (tendsto_perturbedChernSimons_atTop h hβ).const_mul (-(2 * Real.pi ^ 2))
  have hcont : Continuous G := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hint : Integrable E := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ (integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
      (fun t _ => hd t) (fun t _ => l2Inner_self_nonneg _) ht)
    have hn : IntegrableOn (fun t => E (-t)) (Ioi 0) := by
      refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t => -G (-t)) (fun t _ => ?_)
        (fun t _ => l2Inner_self_nonneg _) (hb.comp tendsto_neg_atTop_atBot).neg
      simpa using ((hd (-t)).scomp t (hasDerivAt_neg t)).fun_neg
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have h' := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hn
    simpa [Function.comp_def] using h'
  refine ⟨hint, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hd hint hb ht]
  ring

/-- A trajectory does not increase the functional. -/
theorem perturbedChernSimons_le_of_isFlowLine (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) : perturbedChernSimons P π β ≤ perturbedChernSimons P π α := by
  have h0 := integral_energy h hα hβ
  have : 0 ≤ 2 * Real.pi ^ 2 * (perturbedChernSimons P π α - perturbedChernSimons P π β) :=
    h0.2 ▸ integral_nonneg fun t => l2Inner_self_nonneg _
  linarith [(mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2 * Real.pi ^ 2 by positivity)).1 this]

/-- **A trajectory without energy is constant.** -/
theorem eq_of_perturbedChernSimons_eq (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β)
    (heq : perturbedChernSimons P π α = perturbedChernSimons P π β) (t : ℝ) :
    formVelocity A t = 0 := by
  have hconst : ∀ s, perturbedChernSimons P π (A s) = perturbedChernSimons P π α := fun s =>
    le_antisymm (ge_of_tendsto (tendsto_perturbedChernSimons_atBot h hα)
      (eventually_atBot.2 ⟨s, fun r hr => antitone_perturbedChernSimons h hr⟩))
      (heq ▸ le_of_tendsto (tendsto_perturbedChernSimons_atTop h hβ)
        (eventually_atTop.2 ⟨s, fun r hr => antitone_perturbedChernSimons h hr⟩))
  have hd := hasDerivAt_perturbedChernSimons_of_flow h t
  have h0 := hd.unique ((hasDerivAt_const t (perturbedChernSimons P π α)).congr_of_eventuallyEq
    (.of_forall fun s => hconst s))
  have hE : l2Inner e (formVelocity A t) (formVelocity A t) = 0 := by
    simpa [Real.pi_ne_zero] using h0
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have hc : ∀ a, Continuous (formVelocity A t a) := fun a =>
    (contMDiff_slice (isSmoothPath_formVelocity (isSmoothPath_of_isFlowLine h) a) t).continuous
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
    (integrable_inner_forms e hc hc)).1 hE
  have hz' := (continuous_finsetSum _ fun a _ => (hc a).inner (hc a)).ae_eq_iff_eq
    (Manifold.frameVolume e.toFun) continuous_const |>.1 hz
  funext a x
  exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    (fun b _ => real_inner_self_nonneg)).1 (congrFun hz' x) a (Finset.mem_univ a))

end FarTopology.InstantonClosed
