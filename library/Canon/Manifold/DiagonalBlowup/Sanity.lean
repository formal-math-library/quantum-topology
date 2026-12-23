import Canon.Manifold.DiagonalBlowup
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Tests of forms on the blow-up of the diagonal

On pairs of points of the line the sign of the difference is a smooth function on the blow-up,
though it jumps at the diagonal, and so are the gap and, in every dimension, the coordinates of
the direction from the first point to the second; changing the values on the diagonal does
nothing.  The reciprocal and the square root of the gap do not extend, and a function that is not
smooth at pairs of points in two different components is excluded.  The pull-back of `dy` by the
polar map is `dz + u dr + r du`.
-/

namespace Manifold.DiagonalBlowupSanity

noncomputable section

open Set
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

/-- A function of pairs of points, as a form of degree zero. -/
abbrev pairFunction (f : M × M → ℝ) (p : M × M) :
    TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f p)

/-- The second coordinate of a tangent vector at a pair of reals: the form `dy`. -/
abbrev secondDifferential (p : ℝ × ℝ) :
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- A function that is smooth as a map of the polar coordinates gives a smooth zero-form. -/
theorem contDiffOn_constOfIsEmpty {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {g : P → ℝ} {s : Set P} (h : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun q => (ContinuousAlternatingMap.constOfIsEmpty ℝ Q (Fin 0) (g q) :
      Q [⋀^Fin 0]→L[ℝ] ℝ)) s := by
  have h' : ContDiffOn ℝ ∞ (fun q =>
      g q • ContinuousAlternatingMap.constOfIsEmpty ℝ Q (Fin 0) (1 : ℝ)) s := h.smul contDiffOn_const
  exact h'.congr fun q _ => by ext v; simp

/-- The values of a smooth zero-form are smooth. -/
theorem contDiffOn_of_constOfIsEmpty {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : P → Q [⋀^Fin 0]→L[ℝ] ℝ} {s : Set P} {n : ℕ∞ω}
    (h : ContDiffOn ℝ n F s) (v : Fin 0 → Q) : ContDiffOn ℝ n (fun q => F q v) s :=
  (ContinuousAlternatingMap.apply ℝ Q ℝ v).contDiff.comp_contDiffOn h

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A zero-form read in a chart is the function read in the chart. -/
theorem formInChartB_pairFunction (f : M × M → ℝ) (p₀ : M × M) (z : E × E) :
    formInChartB (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p₀ (pairFunction f) z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (E × E) (Fin 0)
        (f ((extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p₀).symm z)) := by
  ext v
  rfl

/-- A zero-form pulled back by the polar map is the function composed with it. -/
theorem polarPullback_pairFunction (f : M × M → ℝ) (x₀ : M) (q : E × ℝ × E) :
    polarPullback x₀ (pairFunction f) q =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (E × ℝ × E) (Fin 0)
        (f ((extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (x₀, x₀)).symm (polarMap q))) := by
  ext v
  rfl

section Space

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The chart of the model space at a pair is the identity. -/
theorem extChartAt_pair_symm [NormedSpace ℝ E] (p₀ z : E × E) :
    (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) p₀).symm z = z := by
  simp [chartAt_self_eq]

/-- A function of pairs of vectors is a form on the blow-up when it is smooth off the diagonal
and in polar coordinates a smooth function up to `r = 0`. -/
theorem isBlowupForm_of_polar {f : E × E → ℝ} {g : E × ℝ × E → ℝ}
    (hf : ∀ w : E × E, w.1 ≠ w.2 → ContDiffAt ℝ ∞ f w)
    (hg : ContDiffOn ℝ ∞ g {q | 0 ≤ q.2.1 ∧ q.2.2 ≠ 0})
    (hfg : ∀ q : E × ℝ × E, 0 < q.2.1 → q.2.2 ≠ 0 → g q = f (polarMap q)) :
    IsBlowupForm (pairFunction (E := E) f) := by
  refine ⟨fun p₀ => ?_, fun x₀ => ?_⟩
  · refine (contDiffOn_constOfIsEmpty (g := f) fun w hw => ?_).congr fun w _ => ?_
    · exact (hf w (by simpa only [mem_ofPred_eq, extChartAt_pair_symm] using hw.2)).contDiffWithinAt
    · rw [formInChartB_pairFunction, extChartAt_pair_symm]
  · refine ⟨_, (contDiffOn_constOfIsEmpty hg).mono fun q hq => ⟨hq.2.2.1, hq.2.2.2⟩,
      fun q hq hr => ?_⟩
    rw [polarPullback_pairFunction, extChartAt_pair_symm, hfg q hr hq.2.2.2]

/-- In polar coordinates a form on the blow-up of a space of vectors is continuous up to
`r = 0` along every ray. -/
theorem exists_continuousOn_ray {f : E × E → ℝ} (h : IsBlowupForm (pairFunction (E := E) f)) (z u : E)
    (hu : u ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ici 0) ∧ ∀ r, 0 < r → g r = f (z, z + r • u) := by
  obtain ⟨F, hF, hFq⟩ := h.2 (0 : E)
  have hdom : ∀ r : ℝ, 0 ≤ r → ((z, r, u) : E × ℝ × E) ∈ polarDomain (0 : E) := fun r hr =>
    ⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq], hr, hu⟩
  refine ⟨fun r => F (z, r, u) (fun i => i.elim0),
    (contDiffOn_of_constOfIsEmpty hF _).comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn fun r hr => hdom r hr,
    fun r hr => ?_⟩
  show F (z, r, u) _ = _
  rw [hFq _ (hdom r hr.le) hr, polarPullback_pairFunction, extChartAt_pair_symm]
  rfl

end Space

/-- The sign of the difference is a function on the blow-up of the line, though it has no
continuous extension to the square. -/
theorem isBlowupForm_sign :
    IsBlowupForm (pairFunction (E := ℝ) fun p : ℝ × ℝ => if p.1 < p.2 then (1 : ℝ) else -1) := by
  refine isBlowupForm_of_polar (g := fun q => if 0 < q.2.2 then (1 : ℝ) else -1) (fun w hw => ?_)
    (fun q hq => ?_) fun q hr hu => ?_
  · rcases lt_or_gt_of_ne hw with h | h
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds h] with p hp
      exact if_pos hp
    · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds h] with p hp
      exact if_neg (not_lt.2 (le_of_lt hp))
  · rcases lt_or_gt_of_ne hq.2 with h | h
    · refine ((contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).mem_nhds h]
        with p hp
      exact if_neg (not_lt.2 (le_of_lt hp))
    · refine ((contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds h]
        with p hp
      exact if_pos hp
  · simp only [polarMap, lt_add_iff_pos_right, smul_eq_mul, mul_pos_iff_of_pos_left hr]

/-- The gap between two reals is a function on the blow-up of the line. -/
theorem isBlowupForm_gap :
    IsBlowupForm (pairFunction (E := ℝ) fun p : ℝ × ℝ => |p.2 - p.1|) := by
  refine isBlowupForm_of_polar (g := fun q => q.2.1 * |q.2.2|) (fun w hw => ?_) (fun q hq => ?_)
    fun q hr _ => ?_
  · exact (contDiffAt_abs (sub_ne_zero.2 (Ne.symm hw))).comp w (contDiffAt_snd.sub contDiffAt_fst)
  · exact ((contDiffAt_fst.comp q contDiffAt_snd).mul
      ((contDiffAt_abs hq.2).comp q (contDiffAt_snd.comp q contDiffAt_snd))).contDiffWithinAt
  · simp [polarMap, abs_mul, abs_of_pos hr]

/-- A coordinate of the direction between two vectors of the plane is a function on the
blow-up. -/
theorem isBlowupForm_direction :
    IsBlowupForm (pairFunction (E := EuclideanSpace ℝ (Fin 2))
      fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        ‖p.2 - p.1‖⁻¹ * (p.2 - p.1) 0) := by
  refine isBlowupForm_of_polar (g := fun q => ‖q.2.2‖⁻¹ * q.2.2 0) (fun w hw => ?_)
    (fun q hq => ?_) fun q hr hu => ?_
  · have hne : w.2 - w.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
    exact (((contDiffAt_snd.sub contDiffAt_fst).norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
        (contDiff_snd.sub contDiff_fst)).contDiffAt)
  · exact ((((contDiffAt_snd.comp q contDiffAt_snd).norm ℝ hq.2).inv
      (norm_ne_zero_iff.2 hq.2)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp
        (contDiff_snd.comp contDiff_snd)).contDiffAt)).contDiffWithinAt
  · simp only [polarMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      PiLp.smul_apply, smul_eq_mul]
    field_simp

/-- The values on the diagonal play no part. -/
theorem isBlowupForm_diagonal :
    IsBlowupForm (pairFunction (E := ℝ) fun p : ℝ × ℝ => if p.1 = p.2 then (1 : ℝ) else 0) := by
  refine isBlowupForm_of_polar (g := fun _ => 0) (fun w hw => ?_) contDiffOn_const fun q hr hu => ?_
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hw] with p hp
    exact if_neg hp
  · simp [polarMap, hr.ne', hu]

/-- The reciprocal of the difference is no function on the blow-up. -/
theorem not_isBlowupForm_inv :
    ¬ IsBlowupForm (pairFunction (E := ℝ) fun p : ℝ × ℝ => (p.2 - p.1)⁻¹) := by
  intro h
  obtain ⟨g, hg, hgr⟩ := exists_continuousOn_ray h 0 1 one_ne_zero
  have h1 : Filter.Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds (g 0)) :=
    (hg.continuousOn 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h2 : Filter.Tendsto g (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hgr r hr]
    simp
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1

/-- The square root of the gap is no function on the blow-up: it is continuous up to the
boundary but not smooth. -/
theorem not_isBlowupForm_sqrt :
    ¬ IsBlowupForm (pairFunction (E := ℝ) fun p : ℝ × ℝ => Real.sqrt |p.2 - p.1|) := by
  intro h
  obtain ⟨g, hg, hgr⟩ := exists_continuousOn_ray h 0 1 one_ne_zero
  have hr' : ∀ r : ℝ, 0 < r → g r = Real.sqrt r := fun r hr => by
    rw [hgr r hr]; simp [abs_of_pos hr]
  have h0 : g 0 = 0 := by
    refine tendsto_nhds_unique ((hg.continuousOn 0 self_mem_Ici).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
    refine (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
      |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hr' r hr).symm
  have hd : DifferentiableWithinAt ℝ g (Ici 0) 0 :=
    (hg 0 self_mem_Ici).differentiableWithinAt (by simp)
  have hs : DifferentiableWithinAt ℝ (fun r => g r * g r) (Ici 0) 0 := hd.mul hd
  have h1 : derivWithin (fun r => g r * g r) (Ici 0) 0 = 0 := by
    change derivWithin (g * g) (Ici 0) 0 = 0
    rw [(hd.hasDerivWithinAt.mul hd.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici), h0]
    ring
  have h2 : derivWithin (fun r => g r * g r) (Ici 0) 0 = 1 := by
    have he : ∀ r ∈ Ici (0 : ℝ), g r * g r = r := fun r hr => by
      rcases (mem_Ici.1 hr).eq_or_lt with rfl | hr0
      · rw [h0, mul_zero]
      · rw [hr' r hr0, Real.mul_self_sqrt hr0.le]
    rw [derivWithin_congr (f := fun r => r) he (he 0 self_mem_Ici)]
    exact (hasDerivWithinAt_id _ _).derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  rw [h1] at h2
  exact zero_ne_one h2

/-- A function that is not smooth at pairs of points of two components is no function on the
blow-up. -/
theorem not_isBlowupForm_cross :
    ¬ IsBlowupForm (pairFunction (E := ℝ) fun p : (ℝ ⊕ ℝ) × (ℝ ⊕ ℝ) =>
      Sum.elim (fun x => Sum.elim (fun _ => (0 : ℝ)) (fun _ => |x|) p.2) (fun _ => 0) p.1) := by
  intro h
  set f : (ℝ ⊕ ℝ) × (ℝ ⊕ ℝ) → ℝ := fun p =>
    Sum.elim (fun x => Sum.elim (fun _ => (0 : ℝ)) (fun _ => |x|) p.2) (fun _ => 0) p.1 with hf
  have h1 := h.1 ((Sum.inl 0, Sum.inr 0) : (ℝ ⊕ ℝ) × (ℝ ⊕ ℝ))
  have hs : ∀ w : ℝ × ℝ, (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      ((Sum.inl 0, Sum.inr 0) : (ℝ ⊕ ℝ) × (ℝ ⊕ ℝ))).symm w = (Sum.inl w.1, Sum.inr w.2) := by
    intro w
    simp [chartAt_self_eq, ChartedSpace.sum_chartAt_inl, ChartedSpace.sum_chartAt_inr]
    rfl
  have hmem : ∀ t : ℝ, ((t, 0) : ℝ × ℝ) ∈ (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      ((Sum.inl 0, Sum.inr 0) : (ℝ ⊕ ℝ) × (ℝ ⊕ ℝ))).target ∩
      {w | ((extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        ((Sum.inl 0, Sum.inr 0) : (ℝ ⊕ ℝ) × (ℝ ⊕ ℝ))).symm w).1 ≠
        ((extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
          ((Sum.inl 0, Sum.inr 0) : (ℝ ⊕ ℝ) × (ℝ ⊕ ℝ))).symm w).2} := fun t =>
    ⟨by simp [chartAt_self_eq, ChartedSpace.sum_chartAt_inl, ChartedSpace.sum_chartAt_inr],
      by rw [mem_ofPred_eq, hs]; exact Sum.inl_ne_inr⟩
  have h2 : ContDiffOn ℝ ∞ (fun t : ℝ => |t|) univ := by
    refine ((contDiffOn_of_constOfIsEmpty h1 (fun i => i.elim0)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => hmem t).congr fun t _ => ?_
    show |t| = formInChartB _ _ (pairFunction f) (t, 0) _
    rw [formInChartB_pairFunction, hs]
    rfl
  exact not_differentiableAt_abs_zero
    ((h2.contDiffAt Filter.univ_mem).differentiableAt (by simp))

/-- In polar coordinates `dy` is `dz + u dr + r du`. -/
theorem polarPullback_secondDifferential :
    ∀ z r u a s w : ℝ, polarPullback (0 : ℝ) secondDifferential (z, r, u) ![(a, s, w)] =
      a + s * u + r * w := by
  intro z r u a s w
  have hc : tangentCoordChange (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ))
      (polarMap (z, r, u)) (polarMap (z, r, u)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (x := ((0 : ℝ), (0 : ℝ))) (by simp [chartAt_self_eq])
  have hd : HasFDerivAt polarMap ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (r • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight u)))
      ((z, r, u) : ℝ × ℝ × ℝ) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.add
      (HasFDerivAt.smul (c := fun q : ℝ × ℝ × ℝ => q.2.1) (f := fun q : ℝ × ℝ × ℝ => q.2.2)
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (z, r, u) hasFDerivAt_snd)
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (z, r, u) hasFDerivAt_snd)))
  rw [polarPullback, formInChartB, extChartAt_pair_symm, hc, hd.fderiv]
  show a + (r * w + s * u) = a + s * u + r * w
  ring

end

end Manifold.DiagonalBlowupSanity
