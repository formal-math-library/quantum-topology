/-
Linearised equations which differ far out in the direction normal to the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalLimits
import Canon.Lemmas.MonopoleFloer.Push.NormalPart
import Canon.Lemmas.MonopoleFloer.Signs.TimeCut
import Canon.Lemmas.MonopoleFloer.Signs.TrajectoryTerms

/-!
# Terms which change far out

Let the linearised equation along a trajectory of the blow-up be invertible with finitely many
conditions.  If it changes far out only, in the direction normal to the boundary and up to a small
term, then it is still bounded below, with a constant which does not depend on the change, as long
as the rate in the normal direction keeps its sign on average.  Far out the normal component is
bounded by an equation of its own, and without it the equation is that of the limit.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_le_of_far`
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

/-- A function is changed at early times, so that its derivative is bounded below there. -/
private theorem exists_extension {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) {M : ℝ} (hM : ∀ t, |A t| ≤ M)
    (T : ℝ) : ∃ B : ℝ → ℝ, ContDiff ℝ 1 B ∧ (∀ t, |B t| ≤ M + 1) ∧
      (∀ t, T ≤ t → deriv B t = deriv A t) ∧ ∀ t ≤ T, min 0 (deriv A T) ≤ deriv B t := by
  set d := deriv A T with hd
  have hk : 0 < |d| + 1 := by positivity
  set k := |d| + 1
  let f (t : ℝ) : ℝ := deriv A (max t T) * Real.exp (k * min (t - T) 0)
  have hA' : Continuous (deriv A) := hA.continuous_deriv_one
  have hf : Continuous f := by fun_prop
  have h1 (t : ℝ) (ht : T ≤ t) : f t = deriv A t := by simp [f, ht]
  have h2 (t : ℝ) (ht : t ≤ T) : f t = d * Real.exp (k * (t - T)) := by simp [f, ht, hd]
  have h3 (t : ℝ) (ht : t ≤ T) : Real.exp (k * (t - T)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.2 ht))
  have hB (t : ℝ) : HasDerivAt (fun t => A T + ∫ s in T..t, f s) (f t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add _
  refine ⟨_, contDiff_one_iff_deriv.2 ⟨fun t => (hB t).differentiableAt,
    hf.congr fun t => (hB t).deriv.symm⟩, fun t => ?_, fun t ht => (hB t).deriv.trans (h1 t ht),
      fun t ht => ?_⟩
  · show |A T + ∫ s in T..t, f s| ≤ M + 1
    rcases le_total T t with ht | ht
    · rw [intervalIntegral.integral_congr (g := deriv A) fun s hs => h1 s (uIcc_of_le ht ▸ hs).1,
        intervalIntegral.integral_deriv_eq_sub (fun s _ => hA.differentiable_one s)
          (hA'.intervalIntegrable _ _), add_sub_cancel]
      exact (hM t).trans (by linarith)
    · have h4 (s : ℝ) : HasDerivAt (fun s => d / k * Real.exp (k * (s - T)))
          (d * Real.exp (k * (s - T))) s :=
        (((((hasDerivAt_id s).sub_const T).const_mul k).exp).const_mul (d / k)).congr_deriv (by
          rw [mul_one, mul_comm (Real.exp _), ← mul_assoc, div_mul_cancel₀ _ hk.ne']
          rfl)
      rw [intervalIntegral.integral_congr fun s hs => h2 s (uIcc_of_ge ht ▸ hs).2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h4 s)
          (Continuous.intervalIntegrable (by fun_prop) _ _), sub_self, mul_zero, Real.exp_zero,
          ← mul_sub]
      refine (abs_add_le _ _).trans (add_le_add (hM T) ?_)
      rw [abs_mul, abs_div, abs_of_pos hk]
      refine mul_le_one₀ ((div_le_one hk).2 (by simp [k])) (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos (k * (t - T)), h3 t ht]
  · rw [(hB t).deriv, h2 t ht]
    rcases le_total 0 d with h0 | h0
    · exact (min_le_left _ _).trans (by positivity)
    · exact (min_le_right _ _).trans (by nlinarith [h3 t ht])

/-- **Three parts of a vector**, two of which are bounded without the conditions `ℓ`. -/
private theorem exists_norm_le_of_parts {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : E →L[ℝ] F) {C K₀ K₁ K₂ : ℝ} (hC : 0 ≤ C)
    (h₀ : 0 ≤ K₀) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) : ∃ η > 0, ∃ K, ∀ {v v₀ v₁ v₂ : E} {x y : ℝ},
      v₁ + v₂ + v₀ = v → ‖v₁‖ ≤ K₁ * (x + η * ‖v‖) → ‖v₂‖ ≤ K₂ * (x + η * ‖v‖) →
      ‖v₀‖ ≤ K₀ * (y + ‖ℓ v₀‖) → y ≤ x + C * (η + η + η) * ‖v‖ → ‖v‖ ≤ K * (x + ‖ℓ v‖) := by
  set B := (1 + K₀ * ‖ℓ‖) * (K₁ + K₂)
  have hB : 0 ≤ B := by positivity
  have hp : 0 < 3 * C * K₀ + B + 1 := by positivity
  refine ⟨(2 * (3 * C * K₀ + B + 1))⁻¹, by positivity, 2 * (K₀ + B),
    fun {v v₀ v₁ v₂ x y} hv hv₁ hv₂ hv₀ hy => ?_⟩
  set η := (2 * (3 * C * K₀ + B + 1))⁻¹
  have h3 : (1 + K₀ * ‖ℓ‖) * (‖v₁‖ + ‖v₂‖) ≤ B * (x + η * ‖v‖) :=
    (mul_le_mul_of_nonneg_left (add_le_add hv₁ hv₂) (by positivity)).trans_eq (by ring)
  have h4 : ‖ℓ v₀‖ ≤ ‖ℓ v‖ + ‖ℓ‖ * (‖v₁‖ + ‖v₂‖) := by
    rw [eq_sub_of_add_eq' hv, map_sub, map_add, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
      (add_le_add (ℓ.le_opNorm _) (ℓ.le_opNorm _))))
  have h5 := mul_le_mul_of_nonneg_left (add_le_add hy h4) h₀
  have h6 : (3 * C * K₀ + B + 1) * η * ‖v‖ = ‖v‖ / 2 := by
    simp only [η]
    field_simp
  have h7 : 0 ≤ η * ‖v‖ := by positivity
  have h8 := mul_nonneg hB (norm_nonneg (ℓ v))
  have h9 : ‖v‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₀‖ := by
    rw [← hv]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

namespace FurtherProofs.InstantonKnot

/-- Operators which are invertible with conditions are bounded below. -/
theorem exists_norm_le_of_withForms {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℕ} {L : E →L[ℝ] F} {ℓ : E →L[ℝ] Fin l → ℝ}
    (h : (withForms L ℓ).IsInvertible) : ∃ K, 0 ≤ K ∧ ∀ v, ‖v‖ ≤ K * (‖L v‖ + ‖ℓ v‖) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨‖A.symm.toContinuousLinearMap‖, norm_nonneg _, fun v => ?_⟩
  have h1 := A.symm.toContinuousLinearMap.le_opNorm (A (v, 0))
  have h2 : A (v, 0) = (L v, ℓ v) := congrArg (· (v, 0)) hA
  rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply, h2] at h1
  refine (norm_fst_le (v, (0 : Fin 0 → ℝ))).trans
    (h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

namespace MetricBundle

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (F : MetricBundle T V)

/-- **Multiples of a slice term.** -/
private theorem norm_sliceTerm_le_mul
    {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {m : ℝ → ℝ}
    {C : ℝ} (hm : ∀ t, |m t| ≤ C) (h : ∀ t, b' t = m t • b t) (f : Lp V 2 T.cylinder.volume) :
    ‖F.sliceTerm b' f‖ ≤ C * ‖F.sliceTerm b f‖ := by
  rw [← F.sliceEquiv.norm_map, ← F.sliceEquiv.norm_map (F.sliceTerm b f)]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm b' f, F.coeFn_sliceEquiv_sliceTerm b f] with t h1 h2
  rw [h1, h2, h, smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_right (hm t) (norm_nonneg _)

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

private theorem norm_lineOperator_sub_le_mul (hL' : ∀ p, ‖L' p‖ = ‖p‖)
    {b N b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {m : ℝ → ℝ}
    {C : ℝ} (hm : ∀ t, |m t| ≤ C) (h : ∀ t, b' t = b t + m t • N t) (v : F'.jets) :
    ‖F.lineOperator F' γ L L' b' v - F.lineOperator F' γ L L' b v‖ ≤
      C * ‖F.lineOperator F' γ L L' (b + N) v - F.lineOperator F' γ L L' b v‖ := by
  have h1 (g : Lp V 2 Ψ.frame.cylinder.volume) :
      ‖L'.compLpL 2 Ψ.frame.cylinder.volume g‖ = ‖g‖ := by
    refine (Lp.norm_le_norm_of_ae_le ?_).antisymm (Lp.norm_le_norm_of_ae_le ?_) <;>
      filter_upwards [L'.coeFn_compLpL (p := 2) g] with p hp <;> rw [hp, hL']
  have h2 (c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
      ‖F.lineOperator F' γ L L' c v - F.lineOperator F' γ L L' b v‖ =
        ‖F.sliceTerm (c - b) (L.compLpL 2 Ψ.frame.cylinder.volume (F'.jetValue v))‖ :=
    (congrArg norm (lineOperator_sub_apply b c v)).trans (h1 _)
  refine (h2 b').trans_le ((F.norm_sliceTerm_le_mul hm (fun t => ?_) _).trans_eq
    (congrArg (C * ·) (h2 (b + N)).symm))
  rw [add_sub_cancel_left, BoundedContinuousFunction.sub_apply, h, add_sub_cancel_left]

end MetricBundle

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- A multiple of a term of order zero. -/
theorem norm_line_sub_le {b N b' : ℝ →ᵇ D.ZeroTerm} {m : ℝ → ℝ} {M : ℝ}
    (hm : ∀ t, |m t| ≤ M) (h : ∀ t, b' t = b t + m t • N t) (v : D.spinc.pairs.jets) :
    ‖D.line b' v - D.line b v‖ ≤ M * ‖D.line (b + N) v - D.line b v‖ :=
  MetricBundle.norm_lineOperator_sub_le_mul (Ψ := D.metric.cylinderEnd 1 (by norm_num))
    (F := D.pairs) (F' := D.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) slicePair.symm.norm_map hm h v

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)

include hD

/-- **The equation near an end** whose limit lies in the boundary. -/
private theorem exists_norm_le_end (x : D.Point) {s : ℝ} (hs : s * s = 1) {ε : ℝ} (hε : 0 < ε)
    {M : ℝ} (hM : 0 ≤ M) : ∃ K, 0 ≤ K ∧ (x.1.radius = 0 →
      0 < s * rate D.isLocalFrameOn D.field D.perturbation x.1 →
      ∀ {T : ℝ} {m A : ℝ → ℝ} {b : ℝ →ᵇ D.ZeroTerm}, Continuous m → ContDiff ℝ 1 A →
      (∀ t, |m t| ≤ M ∧ |A t| ≤ M) → (∀ t, s * t ≤ T → m t = 0) → (∀ t, T ≤ s * t →
        ε ≤ s * (rate D.isLocalFrameOn D.field D.perturbation x.1 + m t + deriv A t)) →
      (∀ t, b t = D.pointTerm x.1 + m t • D.normalTerm x.1) → ∀ v, ‖v‖ ≤ K * ‖D.line b v‖) := by
  set ρ := rate D.isLocalFrameOn D.field D.perturbation x.1
  by_cases h : x.1.radius = 0 ∧ 0 < s * ρ
  swap
  · exact ⟨0, le_rfl, fun h0 hr => (h ⟨h0, hr⟩).elim⟩
  obtain ⟨h0, hr⟩ := h
  obtain ⟨K₁, h1⟩ := exists_norm_line_sub_le (a := Quot.mk _ x) (b := Quot.mk _ x)
    (CriticalClass.IsRepresentedBy.isTrajectory_const ⟨x.2, rfl⟩) (fun _ => h0)
    (c := .const ℝ (D.pointTerm x.1)) (N := .const ℝ (D.normalTerm x.1))
    (fun _ => isPointTerm_pointTerm x) (fun _ => rfl) hs (lt_min hε hr) (M + 1)
  obtain ⟨L, hL⟩ := isInvertible_line_point hD (.inl x)
  set K₂ := ‖(L.symm : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] D.spinc.pairs.jets)‖
  refine ⟨K₂ * (1 + M * |K₁|), by positivity, fun _ _ {T m A b} hm hA hMA hT hε' hb v => ?_⟩
  obtain ⟨B, hB, hB1, hB2, hB3⟩ := exists_extension (A := fun t => A (s * t))
    (hA.comp (contDiff_const.mul contDiff_id)) (fun t => (hMA _).2) T
  have h2 := h1 (A := fun t => B (s * t)) (c' := b) hm (hB.comp (contDiff_const.mul contDiff_id))
    (fun t => hB1 _) (fun t => ?_) hb v
  · have h3 := norm_line_sub_le (b := .const ℝ (D.pointTerm x.1))
      (N := .const ℝ (D.normalTerm x.1)) (fun t => (hMA t).1) hb v
    have h4 : ‖v‖ ≤ K₂ * ‖D.line (.const ℝ (D.pointTerm x.1)) v‖ := by
      have h5 := L.symm.toContinuousLinearMap.le_opNorm (L v)
      have h6 : L v = D.line (.const ℝ (D.pointTerm x.1)) v := congrArg (· v) hL
      rwa [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply, h6] at h5
    refine h4.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h5 := (norm_le_norm_add_norm_sub' (D.line (.const ℝ (D.pointTerm x.1)) v) (D.line b v))
    rw [norm_sub_rev] at h5
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K₁)
      (norm_nonneg _))) hM
    linarith
  · have h3 (f : ℝ → ℝ) (t : ℝ) : deriv (fun t => f (s * t)) t = s * deriv f (s * t) :=
      deriv_comp_mul_left s f t
    have h4 (t : ℝ) : s * (s * t) = t := by rw [← mul_assoc, hs, one_mul]
    rw [h3]
    rcases le_total T (s * t) with ht | ht
    · rw [hB2 _ ht, h3, h4, h4]
      exact (min_le_left _ _).trans (hε' t ht)
    · have h5 := hB3 _ ht
      have h6 := hε' (s * T) (h4 T).ge
      rw [hT _ (h4 T).le, add_zero, mul_add] at h6
      rw [h3] at h5
      rw [hT t ht, add_zero, mul_add, h4]
      rcases min_le_iff.1 h5 with h7 | h7
      · exact (min_le_right _ _).trans (by linarith)
      · exact (min_le_left _ _).trans (by linarith)

/-- **The part of a section near an end.** -/
private theorem exists_cutoff {x : D.Point} {s : ℝ} (hs : s * s = 1) {c : ℝ →ᵇ D.ZeroTerm}
    {N : ℝ → D.ZeroTerm} (hc : Tendsto (fun t => c (s * t)) atTop (𝓝 (D.pointTerm x.1)))
    (hN : Tendsto (fun t => N (s * t)) atTop (𝓝 (D.normalTerm x.1))) {ε : ℝ} (hε : 0 < ε) {M : ℝ}
    (hM : 0 ≤ M) : ∃ K, 0 ≤ K ∧ ∀ η > 0, ∃ R > 0, ∀ T ≥ R, ∀ {m A : ℝ → ℝ} {c' : ℝ →ᵇ D.ZeroTerm},
      Continuous m → ContDiff ℝ 1 A → (∀ t, |m t| ≤ M ∧ |A t| ≤ M) → (∀ t, |t| ≤ T → m t = 0) →
      ((∀ t, T ≤ s * t → m t = 0) ∨ x.1.radius = 0 ∧
        0 < s * rate D.isLocalFrameOn D.field D.perturbation x.1 ∧ ∀ t, T ≤ s * t →
          ε ≤ s * (rate D.isLocalFrameOn D.field D.perturbation x.1 + m t + deriv A t)) →
      (∀ t, ‖c' t - c t - m t • N t‖ ≤ η) →
      ∃ (θ : ℝ → ℝ) (h : IsTimeCutoff η θ), (∀ t, 0 ≤ θ t) ∧ (∀ t, s * t ≤ 0 → θ t = 0) ∧
        (∀ t, 0 ≤ s * t → θ t = 1 ∨ m t = 0) ∧
        ∀ v, ‖h.cut D v‖ ≤ K * (‖D.line c' v‖ + η * ‖v‖) := by
  set ρ := rate D.isLocalFrameOn D.field D.perturbation x.1
  obtain ⟨K, hK, h1⟩ := exists_norm_le_end hD x hs hε hM
  obtain ⟨C, hC, h2⟩ := IsTimeCutoff.exists_norm_line_cut_le D
  have hs1 : |s| = 1 := by rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simp
  refine ⟨K * (1 + 4 * C), by positivity, fun η hη => ?_⟩
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hc η hη).and
    (Metric.tendsto_nhds.1 hN (η / (M + 1)) (by positivity)))
  refine ⟨max (4 / η) (2 * R), lt_max_of_lt_left (by positivity),
    fun T hT m A c' hm hA hMA hm0 hmT hc' => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hT)
  have hm1 (t : ℝ) (h0 : 0 ≤ s * t) (ht : s * t ≤ T) : m t = 0 := by
    refine hm0 t ?_
    rwa [← one_mul |t|, ← hs1, ← abs_mul, abs_of_nonneg h0]
  rcases hmT with hmT | ⟨hx, hr, hmT⟩
  · have h3 : IsTimeCutoff η fun _ => 0 :=
      ⟨contDiff_const, fun t => by simp, fun t => by simpa using hη.le⟩
    refine ⟨_, h3, fun _ => le_rfl, fun _ _ => rfl, fun t ht => .inr ?_, fun v => ?_⟩
    · exact (le_total T (s * t)).elim (hmT t) (hm1 t ht)
    · rw [h3.cut_zero, norm_zero]
      positivity
  · have hT2 : 0 < 2 / T := by positivity
    have h3 := isTimeCutoff_step hs1 hη ((le_max_left _ _).trans hT)
    have h4 (t : ℝ) : s * (s * t) = t := by rw [← mul_assoc, hs, one_mul]
    refine ⟨_, h3, fun _ => Real.smoothTransition.nonneg _, fun t ht =>
      Real.smoothTransition.zero_of_nonpos ?_, fun t ht => (le_total T (s * t)).imp (fun h =>
        Real.smoothTransition.one_of_one_le ?_) (hm1 t ht), fun v => ?_⟩
    · linarith [mul_nonpos_of_nonneg_of_nonpos hT2.le ht]
    · rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hT0]
      linarith
    · let m' (t : ℝ) : ℝ := m (s * max (s * t) 0)
      have h5 (t : ℝ) (ht : 0 ≤ s * t) : m' t = m t := by simp only [m', max_eq_left ht, h4]
      let b : ℝ →ᵇ D.ZeroTerm := .ofNormedAddCommGroup
        (fun t => D.pointTerm x.1 + m' t • D.normalTerm x.1) (by fun_prop)
          (‖D.pointTerm x.1‖ + M * ‖D.normalTerm x.1‖) fun t => by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hMA _).1 (norm_nonneg _)
      have h6 := h1 hx hr (T := T) (m := m') (b := b) (by fun_prop) hA
        (fun t => ⟨(hMA _).1, (hMA t).2⟩) (fun t ht => hm0 _ ?_)
        (fun t ht => (h5 t (hT0.le.trans ht)).symm ▸ hmT t ht) (fun _ => rfl) (h3.cut D v)
      · have h7 := h2 h3 (ε := 3 * η) (b := c') (b' := b) (by positivity) (fun t ht => ?_) v
        · refine h6.trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (h7.trans ?_) hK
          have h8 : 0 ≤ C * ‖D.line c' v‖ := by positivity
          have h9 : 0 ≤ η * ‖v‖ := by positivity
          linarith
        · have h7 : T / 2 < s * t := by
            by_contra! h7
            refine ht (Real.smoothTransition.zero_of_nonpos ?_)
            rw [sub_nonpos, div_mul_eq_mul_div, div_le_one hT0]
            linarith
          obtain ⟨h8, h9⟩ := hR (s * t) (by linarith [(le_max_right (4 / η) (2 * R)).trans hT])
          rw [h4, dist_eq_norm] at h8 h9
          have h10 : b t - c' t = -(c t - D.pointTerm x.1) - m t • (N t - D.normalTerm x.1) -
              (c' t - c t - m t • N t) := by
            show D.pointTerm x.1 + m' t • D.normalTerm x.1 - c' t = _
            rw [h5 t (by linarith), smul_sub]
            abel
          have h11 : |m t| * ‖N t - D.normalTerm x.1‖ ≤ η := by
            refine (mul_le_mul (hMA t).1 h9.le (norm_nonneg _) hM).trans ?_
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            linarith
          rw [h10]
          refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (hc' t)).trans ?_)
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
          linarith
      · rw [abs_mul, hs1, one_mul, abs_of_nonneg (le_max_right _ _)]
        exact max_le ht hT0.le

/-- **The equation changes far out** in the normal direction only, up to a small term.  The bound
does not depend on the time `T` from which on it changes. -/
theorem exists_norm_le_of_far {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory _ _ _ a b γ) {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1)
    (h₁ : TendsToPoint D.frame atTop γ y.1) {c : ℝ →ᵇ D.ZeroTerm}
    (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {l : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin l → ℝ}
    (hi : (withForms (D.line c) ℓ).IsInvertible) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ R K κ : ℝ, 0 < κ ∧ ∀ T ≥ R, ∀ {m A : ℝ → ℝ} {c' : ℝ →ᵇ D.ZeroTerm}, Continuous m →
      ContDiff ℝ 1 A → (∀ t, |m t| ≤ M ∧ |A t| ≤ M) → (∀ t, |t| ≤ T → m t = 0) →
      ((∀ t, T ≤ t → m t = 0) ∨ y.1.radius = 0 ∧
        0 < rate D.isLocalFrameOn D.field D.perturbation y.1 ∧ ∀ t, T ≤ t →
          ε ≤ rate D.isLocalFrameOn D.field D.perturbation y.1 + m t + deriv A t) →
      ((∀ t, t ≤ -T → m t = 0) ∨ x.1.radius = 0 ∧
        rate D.isLocalFrameOn D.field D.perturbation x.1 < 0 ∧ ∀ t, t ≤ -T →
          rate D.isLocalFrameOn D.field D.perturbation x.1 + m t + deriv A t ≤ -ε) →
      (∀ t, ‖c' t - c t - m t • D.normalTerm (γ t)‖ ≤ κ) →
        ∀ v, ‖v‖ ≤ K * (‖D.line c' v‖ + ‖ℓ v‖) := by
  rcases lt_or_ge M 0 with hM | hM
  · exact ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ h =>
      (hM.not_ge ((abs_nonneg _).trans (h 0).1)).elim⟩
  obtain ⟨hc₀, hc₁⟩ := tendsto_of_forall_isPointTerm hγ h₀ h₁ hc
  have hN₀ : Tendsto (fun t => D.normalTerm (γ t)) atBot (𝓝 (D.normalTerm x.1)) :=
    tendsto_normalTerm hγ.2.1 x.2.1 (h₀.2.2 [])
  have hN₁ : Tendsto (fun t => D.normalTerm (γ t)) atTop (𝓝 (D.normalTerm y.1)) :=
    tendsto_normalTerm hγ.2.1 y.2.1 (h₁.2.2 [])
  obtain ⟨K₁, hK₁, h1⟩ := exists_cutoff hD (x := y) (s := 1) (one_mul 1) (c := c)
    (N := fun t => D.normalTerm (γ t)) (by simpa using hc₁) (by simpa using hN₁) hε hM
  obtain ⟨K₂, hK₂, h2⟩ := exists_cutoff hD (x := x) (s := -1) (by norm_num) (c := c)
    (N := fun t => D.normalTerm (γ t)) (by simpa using hc₀)
    (by simpa [Function.comp_def] using hN₀.comp tendsto_neg_atTop_atBot) hε hM
  obtain ⟨C, hC, h3⟩ := IsTimeCutoff.exists_norm_line_cut_le D
  obtain ⟨K₀, hK₀, h4⟩ := exists_norm_le_of_withForms hi
  obtain ⟨η, hη, K, h5⟩ := exists_norm_le_of_parts ℓ hC hK₀ hK₁ hK₂
  obtain ⟨R₁, -, h6⟩ := h1 η hη
  obtain ⟨R₂, -, h7⟩ := h2 η hη
  refine ⟨max R₁ R₂, K, η, hη, fun T hT {m A c'} hm hA hMA hm0 hy hx hc' v => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.1 hT
  obtain ⟨θ₁, H₁, hθ₁, hθ₁', hm₁, h8⟩ := h6 T hT₁ hm hA hMA hm0
    (by simpa only [one_mul] using hy) hc'
  obtain ⟨θ₂, H₂, hθ₂, hθ₂', hm₂, h9⟩ := h7 T hT₂ hm hA hMA hm0 (hx.imp
    (fun h t ht => h t (by linarith)) fun h => ⟨h.1, by linarith [h.2.1], fun t ht => by
      linarith [h.2.2 t (by linarith)]⟩) hc'
  have h10 (t : ℝ) : θ₁ t = 0 ∨ θ₂ t = 0 :=
    (le_total t 0).imp (fun h => hθ₁' t (by linarith)) fun h => hθ₂' t (by linarith)
  have H₀ := H₁.one_sub_sub H₂ hθ₁ hθ₂ h10
  have h11 := h3 H₀ (b := c') (b' := c) hη.le (fun t ht => ?_) v
  · exact h5 (H₁.cut_add_cut H₂ H₀ (fun t => by ring) v) (h8 v) (h9 v) (h4 (H₀.cut D v)) h11
  · have h12 : m t = 0 := by
      rcases le_total 0 t with h | h
      · exact (hm₁ t (by linarith)).resolve_left fun h' => ht (by
          simp [h', hθ₂' t (by linarith)])
      · exact (hm₂ t (by linarith)).resolve_left fun h' => ht (by
          simp [h', hθ₁' t (by linarith)])
    have h13 := hc' t
    rwa [h12, zero_smul, sub_zero, norm_sub_rev] at h13

end FurtherProofs.MonopoleKnot.SliceDatum
