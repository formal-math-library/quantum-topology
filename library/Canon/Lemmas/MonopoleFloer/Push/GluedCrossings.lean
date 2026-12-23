/-
Crossings which are glued to operators along trajectories in the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Push.Crossings
import Canon.Lemmas.MonopoleFloer.Push.PositiveNormal
import Canon.Lemmas.MonopoleFloer.Signs.MovedOperators
import Canon.Lemmas.MonopoleFloer.Signs.TrajectoryTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedKernelSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedTrajectories

/-!
# Crossings behind obstructed trajectories

The linearised equation along a trajectory in the boundary of the blow-up, from a boundary stable to
a boundary unstable point, needs one further unknown.  If the rate in the direction normal to the
boundary is raised to one at late times, then it does not need it.  This operator is glued from the
one of the trajectory and from a crossing at the late end.  So its sign is the product of their
signs, up to the order of the equations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.HasKernelSign.exists_raised`: **the sign** of the raised
  operator.
-/

open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology
open Filter MeasureTheory MonopoleFloer Set

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}

/-- Translations keep the signs of operators between limits. -/
private theorem keepsSigns_limits (hρ : D.IsLimitLine ρ) (r s : D.Limit) (c : ℝ) :
    KeepsSigns (D.moveJets c) (D.moveLp c) (D.lines (-1) (by norm_num) r.term s.term) (ρ r s) :=
  keepsSigns_lines r.isInvertible_line s.isInvertible_line (hρ.orients r s) c

/-- The operators over a cylinder which is moved. -/
private theorem moveLp_symm_comp_line (c : ℝ) (b : ℝ →ᵇ D.ZeroTerm) :
    ((D.moveLp (-c)).symm : _ →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume) ∘L D.line b ∘L
      (D.moveJets (-c) : _ →L[ℝ] D.spinc.pairs.jets) =
        D.line (b.compContinuous ⟨(· + c), by fun_prop⟩) := by
  have h := MetricBundle.moveLp_symm_comp_lineOperator
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs (-c) b
  simp only [neg_neg] at h
  exact h

/-- The second half of a pair which is moved in time. -/
private theorem tendsto_snd_cut (d : ℝ) (v : D.spinc.pairs.jets) :
    Tendsto (fun i : Ioi (0 : ℝ) => ((D.cuts (-1) (by norm_num) d i).cut
      ((D.moveJets (-(2 * i - 2 * d))).symm v)).2) atTop (𝓝 v) := by
  have h := MetricFrame.End.tendsto_snd_cut (Ψ := D.metric.cylinderEnd (-1) (by norm_num))
    (W := PairSpace) D.isIdentification_pairs d v
  simp only [← neg_one_mul (2 * _ - 2 * d)]
  exact h

/-- Operators split in the limit if their terms do. -/
private theorem isSplitting_line {d : ℝ} {b : Ioi (0 : ℝ) → ℝ →ᵇ D.ZeroTerm}
    {b₁ b₂ : ℝ →ᵇ D.ZeroTerm}
    (h' : ∀ ε > 0, ∀ᶠ i : Ioi (0 : ℝ) in atTop, ∀ t : ℝ, 2 * d - 3 / 2 * i < t →
      ‖b₁ t - b i t‖ ≤ ε)
    (h'' : ∀ᶠ i : Ioi (0 : ℝ) in atTop, ∀ t : ℝ, t < 3 / 2 * i →
      b i (t + -(2 * i - 2 * d)) = b₂ t) :
    IsSplitting atTop (D.cuts (-1) (by norm_num) d) (fun i => D.line (b i))
      ((D.line b₁).prodMap (D.line b₂)) := by
  have h := MetricBundle.isSplitting_lineOperator
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) D.isIdentification_pairs (a := d)
    (b := b) (b' := b₁) (b'' := b₂)
  refine h (fun ε hε => (h' ε hε).mono fun i hi t ht => hi t ?_)
    fun ε hε => h''.mono fun i hi t ht => ?_
  · have h1 : -1 * t + 2 * d < 3 / 2 * i := ht
    linarith
  · have h1 : - -1 * t < 3 / 2 * i := ht
    have h2 := hi t (by linarith)
    rw [← neg_one_mul (2 * (i : ℝ) - 2 * d)] at h2
    exact ((congrArg (‖b₂ t - ·‖) h2).trans (by rw [sub_self, norm_zero])).trans_le hε.le

/-- A function which goes from zero to `m`. -/
private theorem exists_step (m : ℝ) :
    ∃ f : ℝ →ᵇ ℝ, (∀ t ≤ 0, f t = 0) ∧ ∀ t, 1 ≤ t → f t = m := by
  refine ⟨.ofNormedAddCommGroup (fun t => m * projIcc (0 : ℝ) 1 zero_le_one t) (by fun_prop) |m|
    fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg m) ?_
    rw [Real.norm_of_nonneg (projIcc _ _ _ t).2.1]
    exact (projIcc _ _ _ t).2.2
  · show m * projIcc (0 : ℝ) 1 zero_le_one t = 0
    rw [projIcc_of_le_left _ ht]
    exact mul_zero m
  · show m * projIcc (0 : ℝ) 1 zero_le_one t = m
    rw [projIcc_of_right_le _ ht]
    exact mul_one m

/-- A bump function. -/
private theorem exists_bump :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ t, 0 ≤ χ t) ∧ χ ≠ 0 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨χ, χ.contDiff, χ.hasCompactSupport, fun t => χ.nonneg, fun h => one_ne_zero <|
    (χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)).symm.trans (congrFun h 0)⟩

/-- The limits of a crossing. -/
private theorem line_const_add_smul_mem_lines {β P : D.ZeroTerm} {f : ℝ →ᵇ ℝ} {m : ℝ}
    (hf0 : ∀ t ≤ 0, f t = 0) (hf1 : ∀ t, 1 ≤ t → f t = m) :
    D.line (.const ℝ β + f • .const ℝ P) ∈ D.lines (-1) (by norm_num) (β + m • P) β := by
  refine line_mem_lines_of_tendsto (tendsto_const_nhds.congr' ?_) (tendsto_const_nhds.congr' ?_)
  · filter_upwards [eventually_le_atBot 0] with t ht
    show β = β + f t • P
    rw [hf0 t ht, zero_smul, add_zero]
  · filter_upwards [eventually_ge_atTop 1] with t ht
    show β + m • P = β + f t • P
    rw [hf1 t ht]

section Split

variable {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
  {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
  {c N : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t))
  (hN : ∀ t, N t = D.normalTerm (γ t)) {f : ℝ →ᵇ ℝ} (hf0 : ∀ t ≤ 0, f t = 0)

include hγ h₀ h₁ hc hN hf0

/-- The limits of the raised operators. -/
private theorem line_add_smul_mem_lines {m : ℝ} (hf1 : ∀ t, 1 ≤ t → f t = m) (s : ℝ) :
    D.line (c + f.compContinuous ⟨(· - s), by fun_prop⟩ • N) ∈ D.lines (-1) (by norm_num)
      (D.pointTerm y.1 + m • D.normalTerm y.1) (D.pointTerm x.1) := by
  obtain ⟨h2, h3⟩ := tendsto_of_forall_isPointTerm hγ h₀ h₁ hc
  have h4 : Tendsto N atTop (𝓝 (D.normalTerm y.1)) :=
    (tendsto_normalTerm hγ.2.1 y.2.1 fun ε hε => h₁.2.2 [] ε hε).congr fun t => (hN t).symm
  refine line_mem_lines_of_tendsto (h2.congr' ?_) ((h3.add (h4.const_smul m)).congr' ?_)
  · filter_upwards [eventually_le_atBot s] with t ht
    show c t = c t + f (t - s) • N t
    rw [hf0 _ (by linarith), zero_smul, add_zero]
  · filter_upwards [eventually_ge_atTop (s + 1)] with t ht
    show c t + m • N t = c t + f (t - s) • N t
    rw [hf1 _ (by linarith)]

/-- The raised operators split. -/
private theorem isSplitting_line_add_smul (d : ℝ) : IsSplitting atTop (D.cuts (-1) (by norm_num) d)
    (fun i => D.line ((c + f.compContinuous ⟨(· - (2 * i - 2 * d)), by fun_prop⟩ •
      N).compContinuous ⟨(· + (2 * i - 2 * d)), by fun_prop⟩))
    ((D.line (.const ℝ (D.pointTerm y.1) + f • .const ℝ (D.normalTerm y.1))).prodMap
      (D.line c)) := by
  obtain ⟨-, h3⟩ := tendsto_of_forall_isPointTerm hγ h₀ h₁ hc
  have h4 : Tendsto N atTop (𝓝 (D.normalTerm y.1)) :=
    (tendsto_normalTerm hγ.2.1 y.2.1 fun ε hε => h₁.2.2 [] ε hε).congr fun t => (hN t).symm
  refine isSplitting_line (fun ε hε => ?_) ?_
  · have h5 : 0 < ε / (2 * (‖f‖ + 1)) := by positivity
    obtain ⟨R, hR⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 h3 _ (half_pos hε)).and
      (Metric.tendsto_nhds.1 h4 _ h5))
    filter_upwards [(map_val_Ioi_atTop (0 : ℝ)).le (eventually_ge_atTop (2 * R))] with i hi t ht
    have hi : 2 * R ≤ i := hi
    obtain ⟨h6, h7⟩ := hR (t + (2 * i - 2 * d)) (by linarith)
    show ‖D.pointTerm y.1 + f t • D.normalTerm y.1 - (c (t + (2 * i - 2 * d)) +
      f (t + (2 * i - 2 * d) - (2 * i - 2 * d)) • N (t + (2 * i - 2 * d)))‖ ≤ ε
    rw [add_sub_cancel_right, add_sub_add_comm, ← smul_sub]
    rw [dist_comm, dist_eq_norm] at h6 h7
    have h8 : ‖f t • (D.normalTerm y.1 - N (t + (2 * i - 2 * d)))‖ ≤ ε / 2 := by
      rw [norm_smul]
      refine (mul_le_mul (f.norm_coe_le_norm t) h7.le (norm_nonneg _) (norm_nonneg _)).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [norm_nonneg f]
    exact (norm_add_le _ _).trans ((add_le_add h6.le h8).trans_eq (add_halves ε))
  · filter_upwards [(map_val_Ioi_atTop (0 : ℝ)).le (eventually_ge_atTop (4 * d))] with i hi t ht
    have hi : 4 * d ≤ i := hi
    show c (t + -(2 * i - 2 * d) + (2 * i - 2 * d)) +
      f (t + -(2 * i - 2 * d) + (2 * i - 2 * d) - (2 * i - 2 * d)) •
        N (t + -(2 * i - 2 * d) + (2 * i - 2 * d)) = c t
    rw [neg_add_cancel_right, hf0 _ (by linarith), zero_smul, add_zero]

end Split

/-- **A crossing behind an obstructed trajectory**: if the rate in the direction normal to the
boundary is raised late, then the obstructing vector is not needed. -/
theorem HasKernelSign.exists_raised
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (hρ : D.IsLimitLine ρ)
    {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (h0 : ∀ t, (γ t).radius = 0) {x y : D.Point} (h₀ : TendsToPoint D.frame atBot γ x.1)
    (h₁ : TendsToPoint D.frame atTop γ y.1) (ha : a ∈ stableClasses _ _ _) {c : ℝ →ᵇ D.ZeroTerm}
    (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {ψ : ExtendedPath D.Slice}
    (hψ : IsObstructingVector γ ψ) {k : ℕ} {w : Fin k → D.spinc.pairs.jets}
    (hw : ∀ j, D.line c (w j) = 0) {s : ℤ}
    (hs : HasKernelSign (ρ (.inl (placed hD y)) (.inl (placed hD x))) (D.line c)
      ![D.pathLp ψ] w s) (hy : y.1.radius = 0) {κ : ℤ} (hκ : IsCrossingSign hD ρ y hy κ) :
    ∃ (f : ℝ → ℝ) (c' : ℝ →ᵇ D.ZeroTerm), Continuous f ∧ (∀ᶠ t in atBot, f t = 0) ∧
      (∀ᶠ t in atTop, f t = 1 - rate D.isLocalFrameOn D.field D.perturbation y.1) ∧
      (∀ t, c' t = c t + f t • D.normalTerm (γ t)) ∧ (∀ j, D.line c' (w j) = 0) ∧
      HasKernelSign (ρ (.inl (raised hD y hy)) (.inl (placed hD x))) (D.line c') ![] w
        ((-1) ^ k * (κ * s)) := by
  obtain ⟨f, hf0, hf1⟩ := exists_step (1 - rate D.isLocalFrameOn D.field D.perturbation y.1)
  obtain ⟨N, hN⟩ := exists_forall_normalTerm hγ
  obtain ⟨d, hd⟩ := (hρ.multiplies (.inl (raised hD y hy)) (.inl (placed hD y))
    (.inl (placed hD x))).exists
  obtain ⟨χ, h2, h3, h4, h5⟩ := exists_bump
  obtain ⟨ℓ, h6⟩ : ∃ ℓ : D.spinc.pairs.jets →L[ℝ] Fin 1 → ℝ, ∀ v i, ℓ v i =
      ⟪D.pathLp fun t => (0, (0, fun z => χ t • y.1.spinor z)), D.spinc.pairs.jetValue v⟫ :=
    ⟨.pi fun _ => innerSL ℝ _ ∘L D.spinc.pairs.jetValue, fun _ _ => rfl⟩
  obtain ⟨hℓ, hκ⟩ := hκ (c := .const ℝ (D.pointTerm y.1) + f • .const ℝ (D.normalTerm y.1))
    f.continuous ((eventually_le_atBot 0).mono hf0) ((eventually_ge_atTop 1).mono hf1)
    (fun t => rfl) h2 h3 h4 h5 h6
  have h7 := hs.eventually_glued hd (MetricFrame.End.isExhausting_laterPieces PairSpace
    D.isIdentification_pairs d) (hρ.orients _ _) (line_const_add_smul_mem_lines hf0 hf1) hℓ
    (line_mem_lines_of_forall_isPointTerm hγ h₀ h₁ hc)
    (fun i => line_add_smul_mem_lines hγ h₀ h₁ hc hN hf0 hf1 (2 * i - 2 * d))
    (fun i => keepsSigns_limits hρ _ _ (-(2 * i - 2 * d))) (tendsto_snd_cut d)
    (by
      simp only [moveLp_symm_comp_line]
      exact isSplitting_line_add_smul hγ h₀ h₁ hc hN hf0 d) fun ε hε => ?_
  · obtain ⟨i, hi⟩ := h7.exists
    have h8 (t : ℝ) : (c + f.compContinuous ⟨(· - (2 * i - 2 * d)), by fun_prop⟩ • N) t =
        c t + f (t - (2 * i - 2 * d)) • D.normalTerm (γ t) := by
      rw [← hN]
      rfl
    refine ⟨fun t => f (t - (2 * i - 2 * d)), _, by fun_prop, ?_, ?_, h8,
      fun j => line_eq_zero_of_forall_add_smul hγ h0 ha hc h8 (hw j), hκ ▸ hi⟩
    · filter_upwards [eventually_le_atBot (2 * (i : ℝ) - 2 * d)] with t ht
      exact hf0 _ (by linarith)
    · filter_upwards [eventually_ge_atTop (2 * (i : ℝ) - 2 * d + 1)] with t ht
      exact hf1 _ (by linarith)
  · refine (eventually_inner_fst_cut_le hγ h0 ha hc f.continuous ((eventually_le_atBot 0).mono hf0)
      h2 h3 h4 hy h₁ hψ (d := d) (β := fun i => (c + f.compContinuous ⟨(· - (2 * i - 2 * d)),
        by fun_prop⟩ • N).compContinuous ⟨(· + (2 * i - 2 * d)), by fun_prop⟩) (fun i t => ?_)
          hε).mono fun i hi v p hp hv => (h6 _ 0).trans_le (hi v p hp ?_)
    · show c (t + (2 * i - 2 * d)) + f (t + (2 * i - 2 * d) - (2 * i - 2 * d)) •
        N (t + (2 * i - 2 * d)) = _
      rw [add_sub_cancel_right, hN]
    · rw [← moveLp_symm_comp_line]
      exact hv

end FurtherProofs.MonopoleKnot.SliceDatum
