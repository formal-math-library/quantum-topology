/-
The two crossings at a double point of a system and their oriented smoothing.
-/
import Canon.Lemmas.Homfly.FramedSkein.SmoothingBands
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Band
import Canon.Lemmas.SkeinStructure.CrossingWindow.Triple

/-!
# The resolutions of a double point

Let thin bands be exact strips near the double point of their centre lines, in a chart `C`.  At a
small scale `μ` hills at heights of the two signs are put into the windows.  The two families of
bands are the positive and the negative crossing of a skein triple, whose oriented smoothing is
given by bands with a known local form.

## Main definitions

* `SkeinsOnBranes.Hyperbolic.IsExactBand`: the thin bands.
* `SkeinsOnBranes.Hyperbolic.crossingBand`: the bands with hills.

## Main results

* `SkeinsOnBranes.Hyperbolic.IsNodalCore.exists_isExactBand`: exact bands exist.
* `SkeinsOnBranes.Hyperbolic.IsExactBand.eventually_isBandFamily`: with hills they are bands.
* `SkeinsOnBranes.Hyperbolic.IsExactBand.exists_triple`: the triple.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The windows cut down to a smaller half-width. -/
def Windows.restrict (Wn : Windows n) (a : ℝ) (ha : 0 < a) (hle : a ≤ Wn.half) : Windows n where
  idx := Wn.idx
  pos := Wn.pos
  speed := Wn.speed
  half := a
  half_pos := ha
  speed_pos := Wn.speed_pos
  short w := (mul_le_mul_of_nonneg_left hle (Wn.speed_pos w).le).trans_lt (Wn.short w)
  apart hi θ θ' m hθ hθ' := Wn.apart hi θ θ' m (hθ.trans hle) (hθ'.trans hle)

variable (I) in
/-- Immersed periodic strips, embedded but for the two exact horizontal strips in the windows. -/
structure IsExactBand (C : EuclideanSpace ℝ (Fin 3) → M) (Wn : Windows n) (W : ℝ)
    (B : Fin n → ℝ × ℝ → M) : Prop where
  width_pos : 0 < W
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (B i)
  periodic : ∀ i s t, B i (s + 1, t) = B i (s, t)
  exact : ∀ w (m : ℤ) θ s, |θ| ≤ Wn.half →
    B (Wn.idx w) (Wn.pos w + Wn.speed w * θ + m, s) =
      C (point (strandSign w * θ + -1 * W * s) θ 0)
  immersed : ∀ i u s, |s| ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B i) (u, s))
  injective : ∀ i j u s u' s', |s| ≤ 1 → |s'| ≤ 1 → B i (u, s) = B j (u', s') →
    (i = j ∧ s = s' ∧ ∃ k : ℤ, u' = u + k) ∨
      ((∃ w, Wn.Mem Wn.half w i u) ∧ ∃ w, Wn.Mem Wn.half w j u')

/-- Bands with hills of the sign `ζ` and the scale `μ` in the windows. -/
def crossingBand (C : EuclideanSpace ℝ (Fin 3) → M) (Wn : Windows n) (W : ℝ)
    (B : Fin n → ℝ × ℝ → M) (ζ μ : ℝ) :
    Fin n → ℝ × ℝ → M :=
  Wn.glue (fun i p => B i (p.1, μ / (2 * W) * p.2))
    fun w p => C (μ • crossingPoint ζ (-1) w (p.1 / μ) p.2)

/-- A scaled point of the crossing in coordinates. -/
theorem smul_crossingPoint {μ : ℝ} (hμ : μ ≠ 0) (ζ e : ℝ) (w : Fin 2) (θ s : ℝ) :
    μ • crossingPoint ζ e w (θ / μ) s =
      point (strandSign w * θ + μ * e * s / 2) θ (μ * (ζ * strandSign w * hill (θ / μ))) := by
  rw [crossingPoint, smul_point, point_inj]
  refine ⟨?_, ?_, rfl⟩ <;> field_simp

/-- A point of a crossing determines its band and its parameters. -/
theorem crossingPoint_injective {ζ e : ℝ} (hζ : |ζ| = 1) (he : |e| = 1) {w w' : Fin 2}
    {θ s θ' s' : ℝ} (hs : |s| ≤ 1) (hs' : |s'| ≤ 1)
    (h : crossingPoint ζ e w θ s = crossingPoint ζ e w' θ' s') : w = w' ∧ θ = θ' ∧ s = s' := by
  rw [crossingPoint, crossingPoint, point_inj] at h
  obtain ⟨hx, rfl, hh⟩ := h
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hw : w = w' := by
    by_contra hne
    have hσ : strandSign w' = -strandSign w := by
      fin_cases w <;> fin_cases w' <;> simp [strandSign] at hne ⊢
    rw [hσ] at hx hh
    have h2 : |θ| ≤ 1 / 2 := by
      have h3 : 2 * strandSign w * θ = e * (s' - s) / 2 := by linarith
      have h4 := congrArg abs h3
      rw [abs_mul, abs_mul, abs_strandSign, abs_div, abs_mul, he, abs_two, mul_one, one_mul] at h4
      linarith [abs_sub s' s]
    have hpos : 0 < hill θ := hill_pos_iff.2 (lt_of_le_of_lt h2 (by norm_num))
    have hne0 : ζ * strandSign w ≠ 0 := by
      refine mul_ne_zero (fun h => by simp [h] at hζ) fun h => ?_
      have := abs_strandSign w
      simp [h] at this
    have : ζ * strandSign w * hill θ = 0 := by linarith
    exact hpos.ne' ((mul_eq_zero.1 this).resolve_left hne0)
  subst hw
  refine ⟨rfl, rfl, mul_left_cancel₀ he0 ?_⟩
  linarith

/-- The values with hills in a window. -/
theorem crossingBand_apply {X : Type*} (C : EuclideanSpace ℝ (Fin 3) → X) (Wn : Windows n) (W : ℝ)
    (B : Fin n → ℝ × ℝ → X) (ζ μ : ℝ) (w : Fin 2) (m : ℤ) {θ : ℝ} (hθ : |θ| < Wn.half) (s : ℝ) :
    crossingBand C Wn W B ζ μ (Wn.idx w) (Wn.pos w + Wn.speed w * θ + m, s) =
      C (μ • crossingPoint ζ (-1) w (θ / μ) s) :=
  Wn.glue_apply w m hθ s

/-- A point with hills which is not a point of the exact bands is near the double point. -/
theorem norm_smul_crossingPoint_lt {μ ζ θ s : ℝ} (hμ : 0 < μ) (hζ : |ζ| = 1) (hθ : |θ| < μ)
    (hs : |s| ≤ 1) (w : Fin 2) : ‖μ • crossingPoint ζ (-1) w (θ / μ) s‖ ≤ 4 * μ := by
  have h1 : |θ / μ| < 1 := by rw [abs_div, abs_of_pos hμ, div_lt_one hμ]; exact hθ
  rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_comm 4 μ]
  refine mul_le_mul_of_nonneg_left ?_ hμ.le
  obtain ⟨a0, a1⟩ := abs_lt.1 h1
  obtain ⟨s0, s1⟩ := abs_le.1 hs
  have e2 : (ζ * strandSign w * hill (θ / μ)) ^ 2 ≤ 1 := by
    have hz : ζ * ζ = 1 := by rw [← abs_mul_abs_self, hζ, one_mul]
    have hw : strandSign w * strandSign w = 1 := by
      rw [← abs_mul_abs_self, abs_strandSign, one_mul]
    have e : (ζ * strandSign w * hill (θ / μ)) ^ 2 = hill (θ / μ) ^ 2 := by
      linear_combination (strandSign w * strandSign w * hill (θ / μ) ^ 2) * hz +
        hill (θ / μ) ^ 2 * hw
    rw [e]
    nlinarith [hill_nonneg (θ / μ), hill_le_one (θ / μ)]
  have e0 : (strandSign w * (θ / μ) + -1 * s / 2) ^ 2 ≤ 9 / 4 := by
    fin_cases w <;> simp [strandSign] <;> nlinarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [crossingPoint, point, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith

/-- In the scaled chart the bands with hills follow the picture of a crossing. -/
theorem isWindowed_crossingBand {X : Type*} (C : EuclideanSpace ℝ (Fin 3) → X) (Wn : Windows n)
    (W : ℝ)
    (B : Fin n → ℝ × ℝ → X) (ζ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hle : μ * (radius + 2) ≤ Wn.half) :
    IsWindowed (fun q : EuclideanSpace ℝ (Fin 3) => C (μ • q)) (crossingPoint ζ (-1))
      (crossingBand C Wn W B ζ μ) Wn.idx
      Wn.pos fun w => Wn.speed w * μ where
  speed_pos w := mul_pos (Wn.speed_pos w) hμ
  eq w θ s hθ := by
    have hlt : |μ * θ| < Wn.half := by
      rw [abs_mul, abs_of_pos hμ]
      nlinarith
    have := crossingBand_apply C Wn W B ζ μ w 0 hlt s
    rw [Int.cast_zero, add_zero, ← mul_assoc, mul_div_cancel_left₀ θ hμ.ne'] at this
    exact this

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {C : EuclideanSpace ℝ (Fin 3) → M}
  {Wn : Windows n}
  {W : ℝ} {B b : Fin n → ℝ × ℝ → M}

/-- A scaled chart is a ball. -/
theorem isOrientedBall_comp_smul (hC : IsOrientedBall o C) (hinj : Function.Injective C) {μ : ℝ}
    (hμ : 0 < μ) : IsOrientedBall o fun q : EuclideanSpace ℝ (Fin 3) => C (μ • q) := by
  refine ⟨hC.1.comp (contDiff_const_smul μ).contMDiff, fun x => ?_,
    fun p _ q _ h => smul_right_injective (EuclideanSpace ℝ (Fin 3)) hμ.ne' (hinj h)⟩
  have hd : 0 < (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => μ • q) x).det := by
    rw [show fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => μ • q) x =
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) from
      ((hasFDerivAt_id x).const_smul μ).fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_smul, hμ]
  exact Manifold.Orientation.PreservesAt.comp (g := C)
    (f := fun q : EuclideanSpace ℝ (Fin 3) => μ • q)
    (hC.2.1 (μ • x)) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hd)
    (hC.1.mdifferentiableAt (by simp))
    ((contDiff_const_smul μ).contMDiff.mdifferentiableAt (n := ∞) (by simp))

/-- Exact bands along a system with one double point exist, on smaller windows. -/
theorem IsNodalCore.exists_isExactBand [BoundarylessManifold I M] [T2Space M]
    [FiniteDimensional ℝ E] (h : IsNodalCore I C Wn b) (hC : IsOrientedBall o C)
    (hinj : Function.Injective C) :
    ∃ (a : ℝ) (ha : 0 < a) (hle : a ≤ Wn.half) (W : ℝ) (B : Fin n → ℝ × ℝ → M),
      IsExactBand I C (Wn.restrict a ha hle) W B ∧ (∀ i u, B i (u, 0) = b i (u, 0)) ∧
      ∀ i u, ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective fun v : ℝ × ℝ =>
        (1 - l) • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (u, 0) v) +
          l • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (B i) (u, 0) v) := by
  obtain ⟨a, W, B, ha, hle, hW, hs, hper, hc, hex, himm, hB, hhom⟩ :=
    h.exists_exact hC hinj (-1) (by norm_num)
  exact ⟨a, ha, hle.le, W, B, ⟨hW, hs, hper, hex, himm, hB⟩, hc, hhom⟩

namespace IsExactBand

variable (h : IsExactBand I C Wn W B)
include h

omit [IsManifold I ∞ M] in
/-- Away from the hills the bands with hills are the exact bands, made thinner. -/
theorem crossingBand_eq_of_le {ζ μ : ℝ} (hμ : 0 < μ) {i : Fin n} {u : ℝ}
    (hu : ∀ w, Wn.Mem Wn.half w i u → μ ≤ |Wn.coord w u|) (s : ℝ) :
    crossingBand C Wn W B ζ μ i (u, s) = B i (u, μ / (2 * W) * s) := by
  by_cases hm : ∃ w, Wn.Mem Wn.half w i u
  · obtain ⟨w, hw⟩ := hm
    obtain ⟨k, hk⟩ := Wn.exists_eq_coord w u
    have hhill : hill (Wn.coord w u / μ) = 0 := hill_of_one_le (by
      rw [abs_div, abs_of_pos hμ, le_div_iff₀ hμ, one_mul]
      exact hu w hw)
    rw [crossingBand, Wn.glue_of_mem hw, smul_crossingPoint hμ.ne', hhill]
    conv_rhs => rw [hk, ← hw.1, h.exact w k _ _ hw.2.le]
    congr 1
    rw [point_inj]
    refine ⟨?_, rfl, by ring⟩
    field_simp [h.width_pos.ne']
  · push Not at hm
    rw [crossingBand, Wn.glue_of_notMem hm]

omit [IsManifold I ∞ M] in
/-- The bands outside the windows stay away from the double point. -/
theorem exists_radius [T2Space M] (hC : Continuous C) :
    ∃ r : ℝ, 0 < r ∧ ∀ i u s, (∀ w, ¬ Wn.Mem Wn.half w i u) → |s| ≤ 1 →
      ∀ q : (EuclideanSpace ℝ (Fin 3)), ‖q‖ < r → B i (u, s) ≠ C q := by
  set K : Set M := ⋃ i, B i '' ({u | ∀ w, Wn.idx w = i → Wn.half ≤ |Wn.coord w u|} ∩ Icc 0 1) ×ˢ
    Icc (-1 : ℝ) 1 with hKdef
  have hKc : IsCompact K := by
    refine isCompact_iUnion fun i => IsCompact.image ?_ (h.contMDiff i).continuous
    refine (isCompact_Icc.inter_left ?_).prod isCompact_Icc
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le continuous_const (Wn.continuous_abs_coord w)
  have h0 : C 0 ∉ K := by
    simp only [hKdef, mem_iUnion, mem_image, not_exists, not_and]
    rintro i ⟨u, s⟩ ⟨⟨hu, -⟩, hs⟩ heq
    have hnot : ∀ w, ¬ Wn.Mem Wn.half w i u := fun w hw => (hu w hw.1).not_gt hw.2
    have hc : B (Wn.idx 0) (Wn.pos 0, 0) = C 0 := by
      have := h.exact 0 0 0 0 (by rw [abs_zero]; exact Wn.half_pos.le)
      simpa [point_zero] using this
    rcases h.injective i (Wn.idx 0) u s (Wn.pos 0) 0 (abs_le.2 hs) (by simp)
      (heq.trans hc.symm) with ⟨rfl, -, k, hk⟩ | ⟨⟨w, hw⟩, -⟩
    · refine hnot 0 ⟨rfl, ?_⟩
      have : Wn.coord 0 u = 0 := by
        have := Wn.coord_apply 0 (-k) (θ := 0) (by rw [abs_zero]; exact Wn.half_pos.le)
        rwa [show Wn.pos 0 + Wn.speed 0 * 0 + ((-k : ℤ) : ℝ) = u by push_cast; linarith] at this
      rw [this, abs_zero]
      exact Wn.half_pos
    · exact hnot w hw
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (hC.continuousAt.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds h0))
  refine ⟨r, hr, fun i u s hu hs q hq heq => hball (mem_ball_zero_iff.2 hq) ?_⟩
  rw [← heq, hKdef, mem_iUnion]
  refine ⟨i, (Int.fract u, s), ⟨⟨fun w hw => ?_, Int.fract_nonneg u, (Int.fract_lt_one u).le⟩,
    abs_le.1 hs⟩, ?_⟩
  · have hp : Function.Periodic (Wn.coord w) 1 := fun y => Wn.coord_add_one w y
    have := (hp.int_mul ⌊u⌋) (Int.fract u)
    rw [mul_one, Int.fract_add_floor] at this
    rw [← this]
    exact not_lt.1 fun hlt => hu w ⟨hw, hlt⟩
  · conv_rhs => rw [← Int.fract_add_floor u]
    rw [apply_add_int_of_periodic (h.periodic i)]

omit [IsManifold I ∞ M] in
/-- The bands with hills are smooth. -/
theorem contMDiff_crossingBand (hC : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ C) (ζ : ℝ)
    {μ : ℝ} (hμ : 0 < μ)
    (hμh : 2 * μ ≤ Wn.half) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (crossingBand C Wn W B ζ μ i) := by
  refine Wn.contMDiff_glue (a := μ) (b := fun i p => B i (p.1, μ / (2 * W) * p.2)) (by linarith)
    (fun w θ s h1 h2 => ?_) (fun i s t => h.periodic i s _) (fun i => (h.contMDiff i).comp
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff) (fun w p _ => ?_) i
  · have hhill : hill (θ / μ) = 0 := hill_of_one_le (by
      rw [abs_div, abs_of_pos hμ, le_div_iff₀ hμ, one_mul]
      exact h1)
    have := h.exact w 0 θ (μ / (2 * W) * s) h2
    rw [Int.cast_zero, add_zero] at this
    rw [this, smul_crossingPoint hμ.ne', hhill]
    congr 1
    rw [point_inj]
    refine ⟨?_, rfl, by ring⟩
    field_simp [h.width_pos.ne']
  · refine (hC _).comp p (ContDiffAt.contMDiffAt ?_)
    have hcp : ContDiff ℝ ∞ fun q : ℝ × ℝ => crossingPoint ζ (-1) w q.1 q.2 := by
      have := contDiff_shearedPoint ζ (-1) w
      simpa [Function.comp_def, shearedPoint_zero] using
        this.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
    exact (((contDiff_const_smul μ).comp
      (hcp.comp ((contDiff_fst.div_const μ).prodMk contDiff_snd))).contDiffAt)

variable [BoundarylessManifold I M] [T2Space M]

/-- **With hills the exact bands are bands**, and outside the windows of radius `6` of the scale
they miss the core of the scaled chart. -/
theorem eventually_isBandFamily (hC : IsOrientedBall o C) (hinj : Function.Injective C) {ζ : ℝ}
    (hζ : |ζ| = 1) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), IsBandFamily I (crossingBand C Wn W B ζ μ) ∧
      ∀ i u s, |s| ≤ 1 → (∀ w, Wn.Mem Wn.half w i u → 6 * μ < |Wn.coord w u|) →
        crossingBand C Wn W B ζ μ i (u, s) ∉
          (fun q : EuclideanSpace ℝ (Fin 3) => C (μ • q)) '' core := by
  obtain ⟨r, hr, hfar⟩ := h.exists_radius hC.1.continuous
  have hW := h.width_pos
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (lt_min (lt_min (half_pos Wn.half_pos) (by positivity : 0 < 2 * W))
      (by positivity : 0 < r / 12)))] with μ hμ hlt
  replace hμ : 0 < μ := hμ
  obtain ⟨⟨hμh, hμW⟩, hμr⟩ : (μ < Wn.half / 2 ∧ μ < 2 * W) ∧ μ < r / 12 := by
    simpa [lt_min_iff] using hlt
  have hsc : ∀ s : ℝ, |s| ≤ 1 → |μ / (2 * W) * s| ≤ 1 := fun s hs => by
    rw [abs_mul, abs_of_pos (by positivity : 0 < μ / (2 * W))]
    exact mul_le_one₀ ((div_le_one (by positivity)).2 hμW.le) (abs_nonneg s) hs
  have hsm := h.contMDiff_crossingBand hC.1 ζ hμ (by linarith)
  have hμball := isOrientedBall_comp_smul hC hinj hμ
  -- a parameter is at a hill or the band there is exact
  have hcases : ∀ i u, (∃ w, Wn.Mem Wn.half w i u ∧ |Wn.coord w u| < μ) ∨
      ∀ s, crossingBand C Wn W B ζ μ i (u, s) = B i (u, μ / (2 * W) * s) := fun i u => by
    by_cases hh : ∃ w, Wn.Mem Wn.half w i u ∧ |Wn.coord w u| < μ
    · exact Or.inl hh
    · push Not at hh
      exact Or.inr (h.crossingBand_eq_of_le hμ hh)
  have hsame : ∀ {w : Fin 2} {i : Fin n} {u : ℝ} (k : ℤ),
      Wn.Mem Wn.half w i u → Wn.Mem Wn.half w i (u + k) := fun {w i u} k hw => by
    have hp : Function.Periodic (Wn.coord w) 1 := fun y => Wn.coord_add_one w y
    have := (hp.int_mul k) u
    rw [mul_one] at this
    exact ⟨hw.1, by rw [this]; exact hw.2⟩
  -- a parameter of a window meets none outside the windows
  have hmixed : ∀ i u s j u' s', |s| ≤ 1 → |s'| ≤ 1 → (∃ w, Wn.Mem Wn.half w i u) →
      (∀ w, ¬ Wn.Mem Wn.half w j u') →
      crossingBand C Wn W B ζ μ i (u, s) ≠ crossingBand C Wn W B ζ μ j (u', s') := by
    rintro i u s j u' s' hs hs' ⟨w, hw⟩ hout heq
    rw [h.crossingBand_eq_of_le hμ (i := j) (fun w hw => absurd hw (hout w))] at heq
    rcases hcases i u with ⟨w₁, hw₁, hlt₁⟩ | hB
    · rw [crossingBand, Wn.glue_of_mem hw₁] at heq
      exact hfar j u' _ hout (hsc s' hs') _
        ((norm_smul_crossingPoint_lt hμ hζ hlt₁ hs w₁).trans_lt (by linarith)) heq.symm
    · rw [hB] at heq
      rcases h.injective i j u _ u' _ (hsc s hs) (hsc s' hs') heq with
        ⟨rfl, -, k, rfl⟩ | ⟨-, w', hw'⟩
      · exact hout w (hsame k hw)
      · exact hout w' hw'
  refine ⟨⟨hsm, fun i s t => Wn.glue_add_one (b := fun i p => B i (p.1, μ / (2 * W) * p.2))
      (fun i s t => h.periodic i s _) i s t,
    fun i u s hs => ?_, fun i j u s u' s' hs hs' heq => ?_,
    fun i u s _ => BoundarylessManifold.isInteriorPoint⟩, fun i u s hs hu => ?_⟩
  · by_cases hm : ∃ w, Wn.Mem Wn.half w i u ∧ |Wn.coord w u| ≤ μ
    · -- at an end of a hill, read in the chart as well
      obtain ⟨w, hw, -⟩ := hm
      obtain ⟨k, hk⟩ := Wn.coord_eventually_eq hw.2.le
      have hv := Wn.speed_pos w
      have hev : crossingBand C Wn W B ζ μ i =ᶠ[𝓝 (u, s)] fun p =>
          C (μ • shearedPoint ζ (-1) 0 w
            ((p.1 - (Wn.pos w + k)) / (Wn.speed w * μ), p.2)) := by
        have htend : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (u, s)) (𝓝 u) :=
          continuous_fst.tendsto _
        filter_upwards [htend.eventually hk, htend.eventually
          ((Wn.continuous_abs_coord w).continuousAt.eventually_lt continuousAt_const hw.2)]
          with p hp hlt
        rw [show p = (p.1, p.2) from rfl, crossingBand, Wn.glue_of_mem ⟨hw.1, hlt⟩,
          shearedPoint_zero, hp]
        congr 3
        field_simp
        ring
      rw [hev.mfderiv_eq]
      refine StripSurgery.injective_mfderiv_comp_of_isOrientedBall hμball
        (g := fun p : ℝ × ℝ => shearedPoint ζ (-1) 0 w
          ((p.1 - (Wn.pos w + k)) / (Wn.speed w * μ), p.2))
        ((((contDiff_shearedPoint ζ (-1) w).comp (contDiff_const.prodMk
          (((contDiff_fst.sub contDiff_const).div_const _).prodMk contDiff_snd))).differentiable
            (by simp)) _) ?_
      exact injective_fderiv_shearedPoint (by simp) ⟨le_rfl, zero_le_one⟩ w (by positivity) _ hs
    · push Not at hm
      have hev : crossingBand C Wn W B ζ μ i =ᶠ[𝓝 (u, s)]
          fun p => B i (p.1, μ / (2 * W) * p.2) := by
        have hfar' : ∀ᶠ u' in 𝓝 u, ∀ w, Wn.idx w = i → μ ≤ |Wn.coord w u'| := by
          refine eventually_all.2 fun w => ?_
          by_cases hwi : Wn.idx w = i
          · have hlt : μ < |Wn.coord w u| := by
              rcases lt_or_ge |Wn.coord w u| Wn.half with hl | hl
              · exact hm w ⟨hwi, hl⟩
              · linarith
            exact (continuousAt_const.eventually_lt
              (Wn.continuous_abs_coord w).continuousAt hlt).mono fun _ h' _ => h'.le
          · exact Eventually.of_forall fun _ h' => absurd h' hwi
        filter_upwards [(continuous_fst.tendsto ((u, s) : ℝ × ℝ)).eventually hfar'] with p hp
        exact h.crossingBand_eq_of_le hμ (fun w hw => hp w hw.1) p.2
      rw [hev.mfderiv_eq]
      intro v v' hvv
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (B i) (u, μ / (2 * W) * s) :=
        (h.contMDiff i).mdifferentiableAt (by simp)
      have h2 := ((mfderiv_comp_scale hd v).symm.trans hvv).trans (mfderiv_comp_scale hd v')
      obtain ⟨hx, hy⟩ := Prod.mk.inj (h.immersed i u _ (hsc s hs) h2)
      exact Prod.ext hx (mul_left_cancel₀ (by positivity) hy)
  · by_cases hi : ∃ w, Wn.Mem Wn.half w i u
    · by_cases hj : ∃ w, Wn.Mem Wn.half w j u'
      · obtain ⟨w, hw⟩ := hi
        obtain ⟨w', hw'⟩ := hj
        rw [crossingBand, Wn.glue_of_mem hw, Wn.glue_of_mem hw'] at heq
        obtain ⟨rfl, hθ, hss⟩ := crossingPoint_injective hζ (by simp) hs hs'
          (smul_right_injective (EuclideanSpace ℝ (Fin 3)) hμ.ne' (hinj heq))
        obtain ⟨k, hk⟩ := Wn.exists_eq_coord w u
        obtain ⟨k', hk'⟩ := Wn.exists_eq_coord w u'
        refine ⟨hw.1.symm.trans hw'.1, hss, k' - k, ?_⟩
        have hθ' : Wn.coord w u = Wn.coord w u' := (div_left_inj' hμ.ne').1 hθ
        push_cast
        rw [hθ'] at hk
        linarith
      · push Not at hj
        exact absurd heq (hmixed i u s j u' s' hs hs' hi hj)
    · by_cases hj : ∃ w, Wn.Mem Wn.half w j u'
      · push Not at hi
        exact absurd heq.symm (hmixed j u' s' i u s hs' hs hj hi)
      · push Not at hi hj
        rw [h.crossingBand_eq_of_le hμ (fun w hw => absurd hw (hi w)),
          h.crossingBand_eq_of_le hμ (fun w hw => absurd hw (hj w))] at heq
        rcases h.injective i j u _ u' _ (hsc s hs) (hsc s' hs') heq with
          ⟨rfl, hss, k⟩ | ⟨⟨w, hw⟩, -⟩
        · exact ⟨rfl, mul_left_cancel₀ (by positivity) hss, k⟩
        · exact absurd hw (hi w)
  · rintro ⟨q, ⟨h0, h1, h2⟩, hq⟩
    by_cases hm : ∃ w, Wn.Mem Wn.half w i u
    · obtain ⟨w, hw⟩ := hm
      rw [crossingBand, Wn.glue_of_mem hw] at hq
      have := smul_right_injective (EuclideanSpace ℝ (Fin 3)) hμ.ne' (hinj hq)
      have h' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) this
      simp [crossingPoint, point] at h'
      rw [h', abs_div, abs_of_pos hμ, div_le_iff₀ hμ] at h1
      linarith [hu w hw]
    · push Not at hm
      rw [h.crossingBand_eq_of_le hμ (fun w hw => absurd hw (hm w))] at hq
      refine hfar i u _ hm (hsc s hs) _ ?_ hq.symm
      rw [norm_smul, Real.norm_of_nonneg hμ.le]
      have hn : ‖q‖ ≤ 11 := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs]
        nlinarith [abs_nonneg (q 0), abs_nonneg (q 1), abs_nonneg (q 2)]
      calc μ * ‖q‖ ≤ μ * 11 := mul_le_mul_of_nonneg_left hn hμ.le
        _ < r := by linarith

variable [FiniteDimensional ℝ E]

/-- **The skein triple at the double point.**  For some small scale the two families with hills
and the bands of an oriented smoothing satisfy the crossing relation; the smoothing is, near each
of its parameters, a piece of the exact bands away from the hills, run forwards, or lies in the
middle plane of the ball. -/
theorem exists_triple (hC : IsOrientedBall o C) (hinj : Function.Injective C) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) :
    ∃ μ, 0 < μ ∧ μ < μ₀ ∧ μ * (radius + 2) ≤ Wn.half ∧
      ∃ (hp : IsBandFamily I (crossingBand C Wn W B 1 μ))
        (hm : IsBandFamily I (crossingBand C Wn W B (-1) μ))
        (bp : Fin n → ℝ × ℝ → M) (m : ℕ) (bz : Fin m → ℝ × ℝ → M) (hz : IsBandFamily I bz),
        (bp = sheared (fun q : EuclideanSpace ℝ (Fin 3) => C (μ • q)) 1 (-1)
          (crossingBand C Wn W B 1 μ) Wn.idx Wn.pos
          (fun w => Wn.speed w * μ) 1) ∧
        IsBandFamily I bp ∧
        (∀ x, (∃ i s, bz i (s, 0) = x) ↔
          ((∃ i s, bp i (s, 0) = x) ∧ x ∉ (fun p => C (μ • picture p)) '' standardBall) ∨
            x ∈ (fun p => C (μ • picture p)) '' (KauffmanSphere.zeroArcs ∩ standardBall)) ∧
        (∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ), 0 < w ∧ |e| = 1 ∧
            ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), bz i q = bp i₀ (a + w * q.1, e * q.2)) ∨
          (bz i (s, 0) ∈ (fun p => C (μ • picture p)) '' KauffmanSphere.crossBox ∧
            ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
              bz i q ∈ (fun p => C (μ • picture p)) '' {p | p 2 = 0})) ∧
        ∀ {R : Type} [CommRing R] (a z δ : R),
          Homfly.FramedSkein.mk o a z δ _ hp - Homfly.FramedSkein.mk o a z δ _ hm =
            z • Homfly.FramedSkein.mk o a z δ bz hz := by
  have hR := six_le_radius
  have hsmall : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 < μ ∧ μ < μ₀ ∧ μ * (radius + 2) ≤ Wn.half := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
      (lt_min hμ₀ (div_pos Wn.half_pos (by linarith : 0 < radius + 2))))] with μ hμ hlt
    have h' : μ < μ₀ ∧ μ < Wn.half / (radius + 2) := by simpa [lt_min_iff] using hlt
    exact ⟨hμ, h'.1, ((lt_div_iff₀ (by linarith)).1 h'.2).le⟩
  obtain ⟨μ, ⟨hμ, hμμ₀, hle⟩, ⟨hp, hclp⟩, hm, -⟩ :=
    (hsmall.and ((h.eventually_isBandFamily hC hinj abs_one).and
      (h.eventually_isBandFamily hC hinj (ζ := -1) (by simp)))).exists
  set Cμ : EuclideanSpace ℝ (Fin 3) → M := fun q => C (μ • q) with hCμ
  set speed : Fin 2 → ℝ := fun w => Wn.speed w * μ with hspeed
  set bp₀ := crossingBand C Wn W B 1 μ with hbp₀
  set bm₀ := crossingBand C Wn W B (-1) μ with hbm₀
  have hball := isOrientedBall_comp_smul hC hinj hμ
  have hinjμ : InjOn Cμ window := fun p _ q _ hpq => 
    smul_right_injective (EuclideanSpace ℝ (Fin 3)) hμ.ne' (hinj hpq)
  have hWp := isWindowed_crossingBand C Wn W B 1 hμ hle
  have hWm := isWindowed_crossingBand C Wn W B (-1) hμ hle
  have he : |(-1 : ℝ)| = 1 := by simp
  have hfar : ∀ i u, u ∉ windowSet Wn.idx Wn.pos speed i → ∀ w, Wn.Mem Wn.half w i u →
      radius * μ ≤ |Wn.coord w u| := fun i u hu w hw => by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨k, hk⟩ := Wn.exists_eq_coord w u
    refine hu ⟨(w, k, Wn.coord w u / μ), hw.1, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hμ, div_lt_iff₀ hμ]
      exact hlt
    · simp only [hspeed]
      field_simp
      exact hk
  have hoff : ∀ i u, u ∉ windowSet Wn.idx Wn.pos speed i → ∀ s, |s| ≤ 1 →
      bm₀ i (u, s) = bp₀ i (u, s) := fun i u hu s _ => by
    have hge : ∀ w, Wn.Mem Wn.half w i u → μ ≤ |Wn.coord w u| := fun w hw =>
      le_trans (by nlinarith) (hfar i u hu w hw)
    rw [hbm₀, hbp₀, h.crossingBand_eq_of_le hμ hge, h.crossingBand_eq_of_le hμ hge]
  have hclear : ∀ i u, u ∉ windowSet Wn.idx Wn.pos speed i → ∀ s, |s| ≤ 1 →
      bp₀ i (u, s) ∉ Cμ '' core := fun i u hu s hs => hclp i u s hs fun w hw =>
    lt_of_lt_of_le (mul_lt_mul_of_pos_right six_lt_radius hμ) (hfar i u hu w hw)
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hclear' : ∀ i u, u ∉ windowSet Wn.idx Wn.pos speed i → ∀ s, |s| ≤ 1 →
      bm₀ i (u, s) ∉ Cμ '' core := fun i u hu s hs => by
    rw [hoff i u hu s hs]
    exact hclear i u hu s hs
  set bp := sheared Cμ 1 (-1) bp₀ Wn.idx Wn.pos speed 1 with hbpdef
  set bm := sheared Cμ (-1) (-1) bm₀ Wn.idx Wn.pos speed 1 with hbmdef
  have hbp : IsBandFamily I bp :=
    isBandFamily_sheared hp hWp abs_one he hball.1 hball.2.1 hinjμ hclear hu1
  have hbm : IsBandFamily I bm :=
    isBandFamily_sheared hm hWm he he hball.1 hball.2.1 hinjμ hclear' hu1
  have hφ : IsOrientedBall o fun p => Cμ (picture p) :=
    isOrientedBall_picture hball.1 hball.2.1 (hinjμ.mono core_subset_window)
  have hwin : ∀ {ζ : ℝ}, |ζ| = 1 → ∀ {b₀ : Fin n → ℝ × ℝ → M}, IsBandFamily I b₀ →
      IsWindowed Cμ (crossingPoint ζ (-1)) b₀ Wn.idx Wn.pos speed → ∀ w t s, |t| ≤ 3 →
      sheared Cμ ζ (-1) b₀ Wn.idx Wn.pos speed 1 (Wn.idx w) (Wn.pos w + speed w * t, s) =
        Cμ (shearedPoint ζ (-1) 1 w (t, s)) := fun {ζ} hζ {b₀} hb₀ hW w t s ht => by
    have := sheared_eq hW hb₀.2.1 hζ he hinjμ 1 w 0 (show |t| ≤ radius + 1 by linarith) s
    rwa [Int.cast_zero, add_zero] at this
  have hover : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp (Wn.idx 0) (Wn.pos 0 + speed 0 * t, 1 * s) = Cμ (picture (overStrip (t, s))) ∧
      bm (Wn.idx 0) (Wn.pos 0 + speed 0 * t, 1 * s) =
        Cμ (picture (oppositeUnderStrip (t, s))) := fun t ht s _ => by
    rw [hbpdef, hbmdef, hwin abs_one hp hWp 0 t _ (abs_le.2 ht), hwin he hm hWm 0 t _ (abs_le.2 ht),
      ← picture_overStrip he (abs_le.2 ht), ← picture_oppositeUnderStrip he (abs_le.2 ht)]
    simp
  have hunder : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp (Wn.idx 1) (Wn.pos 1 + speed 1 * t, -1 * s) = Cμ (picture (underStrip (t, s))) ∧
      bm (Wn.idx 1) (Wn.pos 1 + speed 1 * t, -1 * s) =
        Cμ (picture (oppositeOverStrip (t, s))) := fun t ht s _ => by
    rw [hbpdef, hbmdef, hwin abs_one hp hWp 1 t _ (abs_le.2 ht), hwin he hm hWm 1 t _ (abs_le.2 ht),
      ← picture_underStrip he (abs_le.2 ht), ← picture_oppositeOverStrip he (abs_le.2 ht)]
    exact ⟨rfl, rfl⟩
  have hinter := bandSet_sheared_inter hinjμ he hp.2.1 hWp hclear
  have hout := sheared_eq_of_notMem_ball hinjμ he hp.2.1 hm.2.1 hWp hWm hoff
  obtain ⟨m, bz, hz, hset, hcore, hr, hr', hloc⟩ := exists_bands_of_oriented_smoothing_strips hbp hφ
    (mul_pos (Wn.speed_pos 0) hμ) (mul_pos (Wn.speed_pos 1) hμ)
    (fun t ht s hs => (hover t ht s hs).1) (fun t ht s hs => (hunder t ht s hs).1) hinter
  refine ⟨μ, hμ, hμμ₀, hle, hp, hm, bp, m, bz, hz, rfl, hbp, hcore, hloc, fun {R} _ a z δ => ?_⟩
  have htriple : Homfly.IsFramedSkeinTriple o bp bm bz := by
    refine ⟨_, hφ, hbp, hbm, hz, ⟨Wn.idx 0, Wn.pos 0, speed 0, 1,
      mul_pos (Wn.speed_pos 0) hμ, abs_one, hover⟩, ⟨Wn.idx 1, Wn.pos 1, speed 1, -1,
      mul_pos (Wn.speed_pos 1) hμ, he, hunder⟩, hinter, hout, ?_, ?_, hr, hr'⟩
    · rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union]
      exact inter_eq_left.2 (image_mono inter_subset_right)
    · rw [hset, union_sdiff_distrib, sdiff_sdiff, union_self,
        sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  rw [← Homfly.FramedSkein.mk_congr o a z δ
      (mk_sheared hp hWp abs_one he hball.1 hball.2.1 hinjμ hclear hbp),
    ← Homfly.FramedSkein.mk_congr o a z δ
      (mk_sheared hm hWm he he hball.1 hball.2.1 hinjμ hclear' hbm)]
  exact Homfly.FramedSkein.mk_triple hbp hbm hz htriple

end IsExactBand

end SkeinsOnBranes.Hyperbolic
