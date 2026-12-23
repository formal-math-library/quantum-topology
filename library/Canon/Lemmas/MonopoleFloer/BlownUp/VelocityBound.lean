/-
The vector field on the blow-up is bounded near its points.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorGradient
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction

/-!
# Bounds of the vector field on the blow-up

The spinor part of a tame perturbation on the blow-up is a mean of derivatives of the perturbation,
and these are bounded operators from `L²_1` to `L²` which depend continuously on the point.  So the
velocity of a trajectory is bounded near its limits, also on the boundary.

## Main result

* `MonopoleFloer.exists_tangentInner_blownGradient_le`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

omit [T2Space Y] [CompactSpace Y] in
/-- The norm of a spinor. -/
theorem fieldNorm_spinor (φ : Y → ℍ[ℝ]) :
    fieldNorm e 0 (0, φ) = √(∫ y, ‖φ y‖ ^ 2 ∂frameVolume e) := by
  rw [← Real.sqrt_sq (show 0 ≤ fieldNorm e 0 (0, φ) from Real.sqrt_nonneg _), fieldNorm_zero_sq]
  simp

/-- The derivatives of a tame perturbation at the points of a convergent sequence have a common
bound. -/
theorem exists_eventually_fieldNorm_fieldDerivative_le (hq : IsTame he u q) {x : ℕ → Field Y}
    (hx : ∀ n, IsSmoothField (x n)) {x₀ : Field Y} (hx₀ : IsSmoothField x₀)
    (h : Tendsto (fun n => fieldNorm e 1 (x n - x₀)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k, IsSmoothField k →
      fieldNorm e 0 (fieldDerivative q ![k] (x n)) ≤ C * fieldNorm e 1 k := by
  have h1 : Tendsto (fun p : ℕ × ℕ => fieldNorm e 1 (x p.1 - x p.2)) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun p => ?_)
      (by simpa using (h.comp tendsto_fst).add (h.comp tendsto_snd))
    exact (fieldNorm_sub_le he (hx _) hx₀ (hx _) 1).trans_eq
      (congrArg _ (fieldNorm_sub_comm he hx₀ (hx _) 1))
  obtain ⟨⟨n, m⟩, hN⟩ := eventually_atTop.1 (hq.derivative_slice_continuous x hx h1 1 one_pos)
  obtain ⟨C, hC⟩ := hq.derivative_slice (x m) (hx m)
  refine ⟨1 + C, eventually_atTop.2 ⟨n, fun i hi k hk => ?_⟩⟩
  have hD (i : ℕ) := isSmoothField_fieldDerivative hq.smooth (hx i) hk
  rw [add_mul, ← sub_add_cancel (fieldDerivative q ![k] (x i)) (fieldDerivative q ![k] (x m))]
  exact (fieldNorm_add_le he 0 ⟨(hD i).1.sub (hD m).1, (hD i).2.sub (hD m).2⟩ (hD m)).trans
    (add_le_add (hN (i, m) ⟨hi, le_rfl⟩ k hk) (hC k hk))

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The spinor part of the gradient on the blow-up is smooth, also on the boundary. -/
theorem contMDiff_spinorGradient_of_isTame {c : BlownUp Y} (hc : IsSmoothField (c.form, c.spinor)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (spinorGradient he u q c) := by
  have h := contMDiff_spinorGradient_family hu hu0 hq (isSmoothFamily_const (P := ℝ) hc)
    (r := fun _ => c.radius) contDiff_const
  exact (isSmoothField_slice (z := fun _ : ℝ => ((0, spinorGradient he u q c) : Field Y))
    ⟨contMDiff_const, h⟩ 0).2

/-- The mean value theorem for the perturbation on the blow-up. -/
theorem exists_fieldNorm_blownPerturbation_le {c : BlownUp Y}
    (hc : IsSmoothField (c.form, c.spinor)) (hr : 0 ≤ c.radius) : ∃ s ∈ Icc 0 c.radius,
      fieldNorm e 0 (0, blownPerturbation q c) ≤
        fieldNorm e 0 (fieldDerivative q ![(0, c.spinor)] (c.form, s • c.spinor)) := by
  have hφ : IsSmoothField ((0, c.spinor) : Field Y) := ⟨contMDiff_const, hc.2⟩
  have ha : IsSmoothField ((c.form, 0) : Field Y) := ⟨hc.1, contMDiff_const⟩
  have e1 (s : ℝ) : ((c.form, s • c.spinor) : Field Y) = (c.form, 0) + s • (0, c.spinor) := by simp
  have hz (s : ℝ) : IsSmoothField ((c.form, s • c.spinor) : Field Y) :=
    e1 s ▸ isSmoothField_add_smul ha hφ s
  have hD (s : ℝ) := isSmoothField_fieldDerivative hq.smooth (hz s) hφ
  rcases hr.eq_or_lt with h0 | h0
  · refine ⟨0, ⟨le_rfl, hr⟩, ?_⟩
    have h1 : blownPerturbation q c =
        (fieldDerivative q ![(0, c.spinor)] (c.form, (0 : ℝ) • c.spinor)).2 := funext fun y => by
      rw [blownPerturbation, if_neg (not_not.2 h0.symm)]
      simp [fieldDerivative]
    rw [h1, fieldNorm_spinor]
    exact sqrt_integral_spinor_le he (hD 0)
  · set v := (q c.blowDown).2
    have hv : IsSmoothField ((0, v) : Field Y) :=
      ⟨contMDiff_const, (isSmoothField_apply hq.smooth (hz c.radius)).2⟩
    have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => fieldInner e (q (c.form, s • c.spinor)) (0, v))
        (fieldInner e (fieldDerivative q ![(0, c.spinor)] (c.form, s • c.spinor)) (0, v)) s := by
      have h2 := hasDerivAt_fieldInner he hq.smooth (hz s) hφ hv
      rw [← sub_self s] at h2
      refine (h2.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp [← add_smul]
    obtain ⟨s, hs, h2⟩ := exists_hasDerivAt_eq_slope _ _ h0
      (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s _ => h1 s
    refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
    have h3 : blownPerturbation q c = c.radius⁻¹ • v := funext fun y => if_pos h0.ne'
    have h4 : fieldInner e (q (c.form, c.radius • c.spinor)) (0, v) = fieldNorm e 0 (0, v) ^ 2 := by
      simp [fieldInner, fieldNorm_zero_sq, v, BlownUp.blowDown]
    have h5 : fieldInner e (q (c.form, (0 : ℝ) • c.spinor)) (0, v) = 0 := by
      simp [fieldInner, apply_snd_eq_zero hq hu0 (contMDiff_direction he u hu hu0) hc.1]
    have h6 := (le_abs_self _).trans (abs_fieldInner_le he (hD s) hv)
    rw [h2, h4, h5, sub_zero, sub_zero, sq, mul_div_right_comm] at h6
    rw [h3, show ((0, c.radius⁻¹ • v) : Field Y) = c.radius⁻¹ • (0, v) by simp,
      fieldNorm_smul he 0 hv, abs_of_pos (inv_pos.2 h0), inv_mul_eq_div]
    rcases (show 0 ≤ fieldNorm e 0 (0, v) from Real.sqrt_nonneg _).eq_or_lt with h7 | h7
    · rw [← h7, zero_div]
      exact Real.sqrt_nonneg _
    · exact le_of_mul_le_mul_right h6 h7

variable {l : Filter ℝ} [l.IsCountablyGenerated] {γ : ℝ → BlownUp Y}
  (hγ : ∀ t, IsConfiguration e (γ t)) {c : BlownUp Y} (hc : IsConfiguration e c)
  (h : TendsToPoint e l γ c)

include hγ hc h

/-- The perturbation on the blow-up is bounded near a point. -/
theorem exists_fieldNorm_blownPerturbation_le_of_tendsToPoint :
    ∃ B : ℝ, ∀ᶠ t in l, fieldNorm e 0 (0, blownPerturbation q (γ t)) ≤ B := by
  by_contra! hB
  choose s hs hle using fun t => exists_fieldNorm_blownPerturbation_le hu hu0 hq (hγ t).1 (hγ t).2.1
  obtain ⟨U, hU⟩ := l.exists_antitone_basis
  choose θ hlt hθ using fun n : ℕ => ((hB n).and_eventually (hU.mem n)).exists
  have hθ' := hU.tendsto hθ
  -- the points on the segments converge along a subsequence
  obtain ⟨σ, -, n, hn, hσ⟩ := isCompact_Icc.tendsto_subseq' (x := fun n => s (θ n))
    ((hθ'.eventually (h.2.1.eventually_le_const (lt_add_one _))).mono fun n hn =>
      ⟨(hs _).1, (hs _).2.trans hn⟩).frequently
  have hl : map (θ ∘ n) atTop ≤ l := hθ'.comp hn.tendsto_atTop
  have h1 : TendsToField e (map (θ ∘ n) atTop) (fun t => ((γ t).form, s t • (γ t).spinor))
      (c.form, σ • c.spinor) :=
    tendsToField_blowDown he (γ := fun t => ⟨(γ t).form, s t, (γ t).spinor⟩)
      (c := ⟨c.form, σ, c.spinor⟩) (fun t => (hγ t).1) hc.1
        ⟨fun w ε hε => (h.1 w ε hε).filter_mono hl, hσ,
          fun w ε hε => (h.2.2 w ε hε).filter_mono hl⟩
  have hz (t : ℝ) : IsSmoothField ((γ t).form, s t • (γ t).spinor) :=
    ⟨(hγ t).1.1, (s t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hγ t).1.2⟩
  have hx : IsSmoothField (c.form, σ • c.spinor) :=
    ⟨hc.1.1, (σ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  obtain ⟨C, hC⟩ := exists_eventually_fieldNorm_fieldDerivative_le hq (fun i => hz (θ (n i))) hx
    (((tendsToField_iff he hz hx).1 h1 1).comp tendsto_map)
  have hφ {c : BlownUp Y} (hc : IsConfiguration e c) : IsSmoothField ((0, c.spinor) : Field Y) :=
    ⟨contMDiff_const, hc.1.2⟩
  have h2 := (((tendsToField_iff he (fun t => hφ (hγ t)) (hφ hc)).1
    ⟨fun w ε hε => .of_forall fun t x => by simpa using hε, h.2.2⟩ 1).mono_left hl).comp tendsto_map
  obtain ⟨i, h3, h4, h5⟩ := (hC.and ((h2.eventually_le_const one_pos).and
    (eventually_ge_atTop ⌈|C| * (1 + fieldNorm e 1 (0, c.spinor))⌉₊))).exists
  have h6 := fieldNorm_add_le he 1 (x := (0, (γ (θ (n i))).spinor) - (0, c.spinor))
    ⟨(hφ (hγ _)).1.sub (hφ hc).1, (hφ (hγ _)).2.sub (hφ hc).2⟩ (hφ hc)
  rw [sub_add_cancel] at h6
  exact (hlt (n i)).not_ge (((hle _).trans ((h3 _ (hφ (hγ _))).trans (mul_le_mul (le_abs_self C)
    (h6.trans (add_le_add_left h4 _)) (Real.sqrt_nonneg _) (abs_nonneg C)))).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.2 (h5.trans (hn.id_le i)))))

/-- **The vector field on the blow-up is bounded near a point.** -/
theorem exists_tangentInner_blownGradient_le : ∃ B : ℝ, ∀ᶠ t in l,
    tangentInner e (blownGradient he u q (γ t)) (blownGradient he u q (γ t)) ≤ B := by
  have hd {c : BlownUp Y} (hc : IsConfiguration e c) : IsSmoothField c.blowDown :=
    ⟨hc.1.1, (c.radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hc.1.2⟩
  obtain ⟨B₁, hB₁⟩ := exists_fieldNorm_gradient_le hu hu0 hq (fun t => hd (hγ t)) (hd hc)
    (tendsToField_blowDown he (fun t => (hγ t).1) hc.1 h)
  obtain ⟨B₂, hB₂⟩ := exists_fieldNorm_gradient_le hu hu0 hq (fun t => (hγ t).1) hc.1 ⟨h.1, h.2.2⟩
  obtain ⟨B₃, hB₃⟩ := exists_fieldNorm_blownPerturbation_le_of_tendsToPoint hu hu0 hq hγ hc h
  obtain ⟨C, hC⟩ := hq.linear_bound
  set M := B₂ + (C * (√1 + 1) + B₃)
  refine ⟨(B₁ + B₁ + (M + M)) ^ 2 + (M * (c.radius + 1)) ^ 2, ?_⟩
  filter_upwards [hB₁, hB₂, hB₃, h.2.1.eventually_le_const (lt_add_one _)] with t h1 h2 h3 h4
  have hG := isSmoothMap_gradient (he := he) (contMDiff_direction he u hu hu0) hq.smooth
  have hs {x : Field Y} (hx : IsSmoothField x) : IsSmoothField ((0, x.2) : Field Y) :=
    ⟨contMDiff_const, hx.2⟩
  have hadd {x y : Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y) : IsSmoothField (x + y) :=
    ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  have hle {x : Field Y} (hx : IsSmoothField x) : fieldNorm e 0 (0, x.2) ≤ fieldNorm e 0 x :=
    (fieldNorm_spinor _).trans_le (sqrt_integral_spinor_le he hx)
  set φ := (γ t).spinor
  set S := spinorGradient he u q (γ t)
  set r := rate he u q (γ t)
  set x : Field Y := ((γ t).form, φ)
  have hx : IsSmoothField x := (hγ t).1
  have hGx := isSmoothField_apply hG hx
  have hqx := isSmoothField_apply hq.smooth hx
  have hGd := isSmoothField_apply hG (hd (hγ t))
  have hS : IsSmoothField ((0, S) : Field Y) :=
    ⟨contMDiff_const, contMDiff_spinorGradient_of_isTame hu hu0 hq hx⟩
  have e1 : blownPerturbation q (γ t) = S - ((gradient he u q x).2 - (q x).2) := by
    ext1 y
    simp [S, spinorGradient, gradient, x, φ]
  have hb : IsSmoothField ((0, blownPerturbation q (γ t)) : Field Y) :=
    ⟨contMDiff_const, e1 ▸ hS.2.sub (hGx.2.sub hqx.2)⟩
  have h5 : fieldNorm e 0 (0, S) ≤ M := by
    have e2 : ((0, S) : Field Y) = (0, (gradient he u q x).2) +
        ((-1 : ℝ) • (0, (q x).2) + (0, blownPerturbation q (γ t))) := by
      rw [e1]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, Prod.smul_snd]
      module
    rw [e2]
    have h5 := isSmoothField_smul (hs hqx) (-1)
    refine (fieldNorm_add_le he 0 (hs hGx) (hadd h5 hb)).trans (add_le_add ((hle hGx).trans h2)
      ((fieldNorm_add_le he 0 h5 hb).trans (add_le_add ?_ h3)))
    rw [fieldNorm_smul he 0 (hs hqx), abs_neg, abs_one, one_mul]
    exact (hle hqx).trans ((hC x hx).trans_eq (by rw [(hγ t).2.2]))
  have h6 : |r| ≤ M := by
    have h7 := abs_fieldInner_le he (hs hx) hS
    have h8 : fieldInner e (0, x.2) (0, S) = r := by simp [fieldInner, r, rate, S, x, φ]
    rw [h8, fieldNorm_spinor, (hγ t).2.2, Real.sqrt_one, one_mul] at h7
    exact h7.trans h5
  set X := blownGradient he u q (γ t)
  have e3 : ((X.1, X.2.2) : Field Y) = (gradient he u q (γ t).blowDown +
      (-1 : ℝ) • (0, (gradient he u q (γ t).blowDown).2)) + ((0, S) + (-r) • (0, x.2)) := by
    refine Prod.ext (by simp [X, blownGradient]) (funext fun y => ?_)
    simp [X, blownGradient, S, r, x, φ, sub_eq_add_neg]
  have h7 := isSmoothField_smul (hs hGd) (-1)
  have h8 := isSmoothField_smul (hs hx) (-r)
  have hX : IsSmoothField ((X.1, X.2.2) : Field Y) := e3 ▸ hadd (hadd hGd h7) (hadd hS h8)
  have h9 : fieldNorm e 0 (X.1, X.2.2) ≤ B₁ + B₁ + (M + M) := by
    rw [e3]
    refine (fieldNorm_add_le he 0 (hadd hGd h7) (hadd hS h8)).trans (add_le_add
      ((fieldNorm_add_le he 0 hGd h7).trans (add_le_add h1 ?_))
        ((fieldNorm_add_le he 0 hS h8).trans (add_le_add h5 ?_)))
    · rw [fieldNorm_smul he 0 (hs hGd), abs_neg, abs_one, one_mul]
      exact (hle hGd).trans h1
    · rwa [fieldNorm_smul he 0 (hs hx), fieldNorm_spinor, (hγ t).2.2, Real.sqrt_one, mul_one,
        abs_neg]
  have h10 : 0 ≤ fieldNorm e 0 (X.1, X.2.2) := Real.sqrt_nonneg _
  refine add_le_add ((le_abs_self _).trans ((abs_fieldInner_le he hX hX).trans ?_)) ?_
  · rw [← sq]
    exact pow_le_pow_left₀ h10 h9 2
  · rw [← sq, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [show X.2.1 = r * (γ t).radius from rfl, abs_mul, abs_of_nonneg (hγ t).2.1]
    exact mul_le_mul h6 h4 (hγ t).2.1 ((abs_nonneg _).trans h6)

end MonopoleFloer
