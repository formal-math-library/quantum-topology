/-
The direction of a chart of the bigon at a wall.
-/
import Canon.Lemmas.Skein.BigonCharts
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.BigonRotation
import Canon.Lemmas.Manifold.HalfLineProdReal
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The direction of a chart of the bigon at a wall

An orientation-preserving chart `ψ` of the bigon `[0, 1] × ℝ` at a boundary point
(`Skein.IsOrientedHalfDisc`) carries the boundary line of the half-plane into one wall of the
strip.  The boundary of the half-plane runs in the direction of decreasing second coordinate,
and the boundary of the bigon runs upwards on the right wall and downwards on the left wall.  So
the second coordinate of `ψ` decreases along the boundary line at the right wall and increases
at the left wall, and, the chart being an immersion, its derivative does not vanish.  By
continuity of the derivative up to the boundary the same holds along the small arcs of parabola
`t ↦ (l² t (1 - t), l (2 t - 1))` around the origin.

At the right wall the chart is read in the explicit chart `(x₀, x₁) ↦ (1 / (1 + x₀), -x₁)` of
the bigon: this gives an orientation-preserving chart of the half-plane at its boundary, for
which the direction of the boundary line is known.  The left wall is reduced to the right wall
by the rotation of the bigon.

## Main statements

* `Skein.Bigon.isOrientedHalfDisc_rightPull`: a chart at the right wall, read in the explicit
  chart, is an orientation-preserving chart of the half-plane at its boundary.
* `Skein.Bigon.fderivWithin_snd_boundary_neg`: the derivative of the second coordinate along
  the boundary line is negative at the right wall.
* `Skein.Bigon.exists_forall_derivWithin_parabola_neg`: a smooth function on the closed
  half-plane which decreases along the boundary line at the origin decreases along the small
  arcs of parabola.
* `Skein.Bigon.exists_forall_derivWithin_snd_neg`: the sign of the derivative of the second
  coordinate along the small arcs of parabola, at both walls.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

open HalfPlaneBoundary Manifold

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ}

/-- A chart of the bigon at a point of the right edge does not meet the left edge. -/
theorem fst_pos_of_fst_zero_eq_one (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) (x : EuclideanHalfSpace 2) : 0 < ((ψ x).1 : ℝ) := by
  rcases (ψ x).1.2.1.eq_or_lt with h | h
  · exfalso
    have hb : ψ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (mem_boundary_strip_iff _).2 (Or.inl h.symm)
    have hx0 := (hψ.2.2.2 x).1 hb
    have e : x = halfPlanePt 0 (x.1 1) := eq_halfPlanePt_zero hx0 rfl
    have h2 := fst_halfPlanePt_eq hψ (x.1 1)
    rw [← e, h1] at h2
    linarith
  · exact h

/-- A chart of the bigon at a point of the right edge, read in the chart
`(x₀, x₁) ↦ (1 / (1 + x₀), -x₁)` of the right edge. -/
def rightPull (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (x : EuclideanHalfSpace 2) :
    EuclideanHalfSpace 2 :=
  halfLineProdReal (halfLineMk (1 / ((ψ x).1 : ℝ) - 1), -(ψ x).2)

/-- The first coordinate of a chart at the right edge, read in the chart of the right edge. -/
theorem rightPull_val_zero (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) (x : EuclideanHalfSpace 2) :
    (rightPull ψ x).val 0 = 1 / ((ψ x).1 : ℝ) - 1 := by
  have hpos := fst_pos_of_fst_zero_eq_one hψ h1 x
  have hle : ((ψ x).1 : ℝ) ≤ 1 := (ψ x).1.2.2
  have h0 : 0 ≤ 1 / ((ψ x).1 : ℝ) - 1 := by
    rw [sub_nonneg, le_div_iff₀ hpos]
    linarith
  rw [rightPull, halfLineProdReal_apply_zero]
  change halfLineCoord (halfLineMk _) = _
  exact halfLineCoord_mk_of_nonneg h0

/-- The second coordinate of a chart, read in the chart of the right edge. -/
theorem rightPull_val_one (x : EuclideanHalfSpace 2) :
    (rightPull ψ x).val 1 = -(ψ x).2 := by
  rw [rightPull, halfLineProdReal_apply_one]

/-- The chart of the right edge carries a chart at the right edge, read in it, back to the
chart. -/
theorem rightChart_rightPull (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) (x : EuclideanHalfSpace 2) :
    rightChart 1 0 (rightPull ψ x) = ψ x := by
  have hpos := fst_pos_of_fst_zero_eq_one hψ h1 x
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [rightChart_fst_coe, rightPull_val_zero hψ h1]
    field_simp
    ring
  · change 0 - 1 * (rightPull ψ x).val 1 = (ψ x).2
    rw [rightPull_val_one]
    ring

/-- The chart read in the chart of the right edge is smooth. -/
theorem contMDiff_rightPull (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (rightPull ψ) := by
  have hX : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (fun x => ((ψ x).1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp hψ.1)
  have hinv : ContDiffOn ℝ ∞ (fun X : ℝ => 1 / X - 1) (Ioi 0) :=
    (contDiffOn_const.div contDiffOn_id fun X hX => (ne_of_gt hX)).sub contDiffOn_const
  have hX' : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (fun x => 1 / ((ψ x).1 : ℝ) - 1) :=
    hinv.contMDiffOn.comp_contMDiff hX fun x => fst_pos_of_fst_zero_eq_one hψ h1 x
  have h0 : ∀ x, 0 ≤ 1 / ((ψ x).1 : ℝ) - 1 := fun x => by
    rw [← rightPull_val_zero hψ h1 x]
    exact (rightPull ψ x).2
  have hY : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (fun x => -(ψ x).2) :=
    (contMDiff_snd.comp hψ.1).neg
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ halfLineProdReal :=
    contMDiffOn_univ.1 (contMDiffOn_halfLineProdReal ∞ univ)
  have hq := (contMDiff_halfLineMk_comp hX' h0).prodMk hY
  rw [chartedSpaceSelf_prod] at hq
  exact hp.comp hq

/-- The chart read in the chart of the right edge is an orientation-preserving chart of the
half-plane at its boundary. -/
theorem isOrientedHalfDisc_rightPull (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) : IsOrientedHalfDisc halfPlaneOrientation (rightPull ψ) := by
  have hsm := contMDiff_rightPull hψ h1
  have hχ := isOrientedHalfDisc_rightChart one_pos 0
  have hcomp : rightChart 1 0 ∘ rightPull ψ = ψ := funext (rightChart_rightPull hψ h1)
  refine ⟨hsm, fun x => ?_, fun x hx y hy hxy => ?_, fun x => ?_⟩
  · refine Orientation.PreservesAt.of_comp_left (g := rightChart 1 0) (o'' := orientation)
      (hχ.2.1 _) ?_ (hχ.1.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
    rw [hcomp]
    exact hψ.2.1 x
  · refine hψ.2.2.1 hx hy ?_
    rw [← rightChart_rightPull hψ h1 x, ← rightChart_rightPull hψ h1 y, hxy]
  · rw [Manifold.mem_boundary_euclideanHalfSpace_iff, rightPull_val_zero hψ h1, ← hψ.2.2.2 x,
      mem_boundary_strip_iff]
    have hpos := fst_pos_of_fst_zero_eq_one hψ h1 x
    constructor
    · intro h
      right
      field_simp at h
      linarith
    · rintro (h | h)
      · exact absurd h hpos.ne'
      · rw [h]
        norm_num

/-- **The direction of a chart at the right edge.**  Along the boundary line of the half-plane
the second coordinate of a chart of the bigon at a point of the right edge decreases, with
non-vanishing derivative: the derivative of the second coordinate in the direction of the
boundary line is negative at every boundary point. -/
theorem fderivWithin_snd_boundary_neg (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) (u : ℝ) :
    fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 2) => (ψ ((𝓡∂ 2).symm z)).2) (range (𝓡∂ 2))
      ((𝓡∂ 2) (bpt u)) (EuclideanSpace.single 1 1) < 0 := by
  have hφ := isOrientedHalfDisc_rightPull hψ h1
  obtain ⟨-, hpos⟩ := fderivWithin_boundary hφ u
  have hD := hasFDerivWithinAt_model hφ.1 (bpt u)
  have hG : HasFDerivWithinAt (fun z : EuclideanSpace ℝ (Fin 2) => (ψ ((𝓡∂ 2).symm z)).2)
      (-((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (fderivWithin ℝ ((𝓡∂ 2) ∘ rightPull ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2))
          ((𝓡∂ 2) (bpt u))))) (range (𝓡∂ 2)) ((𝓡∂ 2) (bpt u)) := by
    have h2 := ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt _ hD).neg
    have key : ∀ z : EuclideanSpace ℝ (Fin 2), (ψ ((𝓡∂ 2).symm z)).2 =
        -((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          (((𝓡∂ 2) ∘ rightPull ψ ∘ (𝓡∂ 2).symm) z)) := by
      intro z
      change _ = -((rightPull ψ ((𝓡∂ 2).symm z)).val 1)
      rw [rightPull_val_one, neg_neg]
    exact h2.congr (fun z _ => key z) (key _)
  rw [hG.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _))]
  change -(fderivWithin ℝ ((𝓡∂ 2) ∘ rightPull ψ ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2))
    ((𝓡∂ 2) (bpt u)) (EuclideanSpace.single 1 1) 1) < 0
  linarith

/-- The point `(a, b)` of the model plane as a combination of the two basis vectors. -/
theorem vec_eq_smul_add_smul (a b : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- **Small parabolas at a boundary point.**  Let `G` be a smooth function on the closed
half-plane whose derivative at the origin in the direction of the boundary line is negative.
Then `G` decreases along the arcs of parabola `t ↦ (l² t (1 - t), l (2 t - 1))`, `0 ≤ t ≤ 1`,
for all small `l > 0`, with negative derivative. -/
theorem exists_forall_derivWithin_parabola_neg {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG : ContDiffOn ℝ ∞ G (range (𝓡∂ 2)))
    (hneg : fderivWithin ℝ G (range (𝓡∂ 2)) 0 (EuclideanSpace.single 1 1) < 0) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun t : ℝ => G !₂[l ^ 2 * (t * (1 - t)), l * (2 * t - 1)]) (Icc 0 1) t < 0 := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := range (𝓡∂ 2) with hS
  have hSu : UniqueDiffOn ℝ S := (𝓡∂ 2).uniqueDiffOn
  have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := mem_range_model (by simp)
  have hc : ContinuousOn (fun z => fderivWithin ℝ G S z) S :=
    hG.continuousOn_fderivWithin hSu (by simp)
  have hA : ContinuousOn (fun z => fderivWithin ℝ G S z (EuclideanSpace.single 0 1)) S :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).continuous.comp_continuousOn hc
  have hB : ContinuousOn (fun z => fderivWithin ℝ G S z (EuclideanSpace.single 1 1)) S :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).continuous.comp_continuousOn hc
  set A : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => fderivWithin ℝ G S z (EuclideanSpace.single 0 1)
    with hAdef
  set B : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => fderivWithin ℝ G S z (EuclideanSpace.single 1 1)
    with hBdef
  set c : ℝ := -B 0 with hcdef
  have hcpos : 0 < c := by
    rw [hcdef]
    exact neg_pos.2 hneg
  set M : ℝ := |A 0| + 1 with hMdef
  have hMpos : 0 < M := by positivity
  -- near the origin the two partial derivatives are under control
  have hev : ∀ᶠ z in 𝓝[S] (0 : EuclideanSpace ℝ (Fin 2)), B z < -(c / 2) ∧ |A z| < M := by
    have hB0 : ∀ᶠ z in 𝓝[S] (0 : EuclideanSpace ℝ (Fin 2)), B z < -(c / 2) :=
      (hB 0 h0S).eventually (gt_mem_nhds (by rw [hcdef]; linarith))
    have hA0 : ∀ᶠ z in 𝓝[S] (0 : EuclideanSpace ℝ (Fin 2)), |A z| < M :=
      ((continuous_abs.continuousAt.comp_continuousWithinAt (hA 0 h0S))).eventually
        (gt_mem_nhds (by rw [hMdef]; exact lt_add_one _))
    exact hB0.and hA0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min 1 (min (ε / 3) (c / M)), lt_min one_pos (lt_min (by positivity) (by positivity)),
    fun l hl hl₀ t ht => ?_⟩
  have hl1 : l ≤ 1 := hl₀.trans (min_le_left _ _)
  have hlε : l ≤ ε / 3 := hl₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlc : l ≤ c / M := hl₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the arc of parabola and its velocity
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    (l ^ 2 * (t * (1 - t))) • EuclideanSpace.single 0 (1 : ℝ) +
      (l * (2 * t - 1)) • EuclideanSpace.single 1 (1 : ℝ) with hγ
  have hγeq : ∀ t : ℝ, (!₂[l ^ 2 * (t * (1 - t)), l * (2 * t - 1)] : EuclideanSpace ℝ (Fin 2)) =
      γ t := fun t => vec_eq_smul_add_smul _ _
  have hγ0 : ∀ t : ℝ, γ t 0 = l ^ 2 * (t * (1 - t)) := fun t => by
    rw [← hγeq]
    rfl
  have hγ1 : ∀ t : ℝ, γ t 1 = l * (2 * t - 1) := fun t => by
    rw [← hγeq]
    rfl
  have hγS : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht => mem_range_model (by
    rw [hγ0]
    exact mul_nonneg (sq_nonneg l) (mul_nonneg ht.1 (sub_nonneg.2 ht.2)))
  have hγd : HasDerivAt γ ((l ^ 2 * (1 - 2 * t)) • EuclideanSpace.single 0 (1 : ℝ) +
      (l * 2) • EuclideanSpace.single 1 (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun t : ℝ => l ^ 2 * (t * (1 - t))) (l ^ 2 * (1 - 2 * t)) t := by
      have := ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul (l ^ 2)
      refine HasDerivAt.congr_deriv this ?_
      simp only [id_eq]
      ring
    have h2 : HasDerivAt (fun t : ℝ => l * (2 * t - 1)) (l * 2) t := by
      have := (((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul l
      refine HasDerivAt.congr_deriv this ?_
      ring
    exact (h1.smul_const _).add (h2.smul_const _)
  have hcomp : HasDerivWithinAt (fun t => G (γ t))
      (fderivWithin ℝ G S (γ t) ((l ^ 2 * (1 - 2 * t)) • EuclideanSpace.single 0 (1 : ℝ) +
        (l * 2) • EuclideanSpace.single 1 (1 : ℝ))) (Icc 0 1) t :=
    ((hG.differentiableOn (by simp) (γ t) (hγS t ht)).hasFDerivWithinAt).comp_hasDerivWithinAt t
      hγd.hasDerivWithinAt hγS
  have hfun : (fun t : ℝ => G !₂[l ^ 2 * (t * (1 - t)), l * (2 * t - 1)]) = fun t => G (γ t) :=
    funext fun t => by rw [hγeq]
  rw [hfun, hcomp.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), map_add, map_smul, map_smul]
  change l ^ 2 * (1 - 2 * t) * A (γ t) + l * 2 * B (γ t) < 0
  -- the point of the arc is close to the origin
  have hdist : dist (γ t) 0 < ε := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, hγ0, hγ1]
    have ht0 := ht.1
    have ht1 := ht.2
    have hb0 : |l ^ 2 * (t * (1 - t))| ≤ l := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg l) (mul_nonneg ht0 (sub_nonneg.2 ht1)))]
      nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), sq_nonneg (2 * t - 1)]
    have hb1 : |l * (2 * t - 1)| ≤ l := by
      rw [abs_mul, abs_of_pos hl]
      have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have hsq : ‖l ^ 2 * (t * (1 - t))‖ ^ 2 + ‖l * (2 * t - 1)‖ ^ 2 ≤ (2 * l) ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (l ^ 2 * (t * (1 - t))), abs_nonneg (l * (2 * t - 1))]
    calc Real.sqrt (‖l ^ 2 * (t * (1 - t))‖ ^ 2 + ‖l * (2 * t - 1)‖ ^ 2)
        ≤ Real.sqrt ((2 * l) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * l := Real.sqrt_sq (by linarith)
      _ < ε := by linarith
  obtain ⟨hBt, hAt⟩ := hball ⟨Metric.mem_ball.2 hdist, hγS t ht⟩
  have hlM : l * M ≤ c := by
    rw [le_div_iff₀ hMpos] at hlc
    exact hlc
  have h12 : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hprod : |l * (1 - 2 * t) * A (γ t)| ≤ l * M := by
    rw [abs_mul, abs_mul, abs_of_pos hl]
    have : |1 - 2 * t| * |A (γ t)| ≤ 1 * M :=
      mul_le_mul h12 hAt.le (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg (1 - 2 * t), abs_nonneg (A (γ t))]
  have hkey : l * (1 - 2 * t) * A (γ t) + 2 * B (γ t) < 0 := by
    have := (abs_le.1 hprod).2
    linarith
  have : l ^ 2 * (1 - 2 * t) * A (γ t) + l * 2 * B (γ t) =
      l * (l * (1 - 2 * t) * A (γ t) + 2 * B (γ t)) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg hl hkey

/-- The second coordinate of a chart of the bigon, read through the model of the half-plane,
is smooth on the closed half-plane. -/
theorem contDiffOn_snd_model (hψ : IsOrientedHalfDisc orientation ψ) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => (ψ ((𝓡∂ 2).symm z)).2)
      (range (𝓡∂ 2)) := by
  have h : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (ψ x).2) := contMDiff_snd.comp hψ.1
  exact (contMDiff_modelSpace_iff (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))).1 h

/-- The point `(a, b)` of the half-plane, for `0 ≤ a`, read through the model. -/
theorem model_halfPlanePt {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ((𝓡∂ 2) (halfPlanePt a b) : EuclideanSpace ℝ (Fin 2)) = !₂[a, b] := by
  ext i
  fin_cases i
  · exact (halfPlanePt_val_zero a b).trans (max_eq_left ha)
  · exact halfPlanePt_val_one a b

/-- **The sign at the right edge.**  For a chart of the bigon at a point of the right edge, the
second coordinate decreases along the small arcs of parabola
`t ↦ (l² t (1 - t), l (2 t - 1))` around the origin, with negative derivative. -/
theorem exists_forall_derivWithin_snd_neg_of_right (hψ : IsOrientedHalfDisc orientation ψ)
    (h1 : ((ψ 0).1 : ℝ) = 1) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ t ∈ Icc (0 : ℝ) 1,
      derivWithin (fun t : ℝ => (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2)
        (Icc 0 1) t < 0 := by
  have hneg := fderivWithin_snd_boundary_neg hψ h1 0
  have e0 : ((𝓡∂ 2) (bpt 0) : EuclideanSpace ℝ (Fin 2)) = 0 := by rw [model_bpt, zero_smul]
  rw [e0] at hneg
  obtain ⟨l₀, hl₀, h⟩ := exists_forall_derivWithin_parabola_neg (contDiffOn_snd_model hψ) hneg
  refine ⟨l₀, hl₀, fun l hl hle t ht => ?_⟩
  have hcongr : ∀ s ∈ Icc (0 : ℝ) 1,
      (ψ (halfPlanePt (l ^ 2 * (s * (1 - s))) (l * (2 * s - 1)))).2 =
        (ψ ((𝓡∂ 2).symm !₂[l ^ 2 * (s * (1 - s)), l * (2 * s - 1)])).2 := by
    intro s hs
    have hnn : 0 ≤ l ^ 2 * (s * (1 - s)) :=
      mul_nonneg (sq_nonneg l) (mul_nonneg hs.1 (sub_nonneg.2 hs.2))
    rw [← model_halfPlanePt hnn, (𝓡∂ 2).left_inv]
  rw [derivWithin_congr hcongr (hcongr t ht)]
  exact h l hl hle t ht

/-- The rotation of the bigon carries a chart at a boundary point to a chart at a boundary
point. -/
theorem isOrientedHalfDisc_rotate_comp (hψ : IsOrientedHalfDisc orientation ψ) :
    IsOrientedHalfDisc orientation (rotate ∘ ψ) := by
  refine ⟨contMDiff_rotate.comp hψ.1, fun x => ?_, rotate_injective.comp_injOn hψ.2.2.1,
    fun x => ?_⟩
  · exact Orientation.PreservesAt.comp (preserves_rotate (ψ x)) (hψ.2.1 x)
      (contMDiff_rotate.mdifferentiableAt (by simp)) (hψ.1.mdifferentiableAt (by simp))
  · rw [← hψ.2.2.2 x, mem_boundary_strip_iff, mem_boundary_strip_iff]
    change (1 - ((ψ x).1 : ℝ) = 0 ∨ 1 - ((ψ x).1 : ℝ) = 1) ↔ _
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith

/-- **The sign at the left edge.**  For a chart of the bigon at a point of the left edge, the
second coordinate increases along the small arcs of parabola around the origin, with positive
derivative. -/
theorem exists_forall_derivWithin_snd_pos_of_left (hψ : IsOrientedHalfDisc orientation ψ)
    (h0 : ((ψ 0).1 : ℝ) = 0) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l : ℝ, 0 < l → l ≤ l₀ → ∀ t ∈ Icc (0 : ℝ) 1,
      0 < derivWithin (fun t : ℝ => (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2)
        (Icc 0 1) t := by
  have h1 : (((rotate ∘ ψ) 0).1 : ℝ) = 1 := by
    change 1 - ((ψ 0).1 : ℝ) = 1
    rw [h0, sub_zero]
  obtain ⟨l₀, hl₀, h⟩ :=
    exists_forall_derivWithin_snd_neg_of_right (isOrientedHalfDisc_rotate_comp hψ) h1
  refine ⟨l₀, hl₀, fun l hl hle t ht => ?_⟩
  have h2 := h l hl hle t ht
  have e : (fun t : ℝ =>
      ((rotate ∘ ψ) (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2) =
      -fun t : ℝ => (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2 := rfl
  rw [e, derivWithin.neg] at h2
  linarith

/-- **The sign at a wall.**  Let `ψ` be a chart of the bigon at a boundary point, and let `e`,
which is `0` or `1`, be the first coordinate of `ψ 0`.  Along the small arcs of parabola
`t ↦ (l² t (1 - t), l (2 t - 1))` around the origin the second coordinate of the strip is
strictly monotone: it decreases at the right wall (`e = 1`) and increases at the left wall
(`e = 0`), with non-vanishing derivative. -/
theorem exists_forall_derivWithin_snd_neg (hψ : IsOrientedHalfDisc orientation ψ) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ∈ Ioc 0 l₀, ∀ t ∈ Icc (0 : ℝ) 1,
      (2 * ((ψ 0).1 : ℝ) - 1) * derivWithin
        (fun t : ℝ => (ψ (halfPlanePt (l ^ 2 * (t * (1 - t))) (l * (2 * t - 1)))).2)
        (Icc 0 1) t < 0 := by
  have hb : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  rcases (mem_boundary_strip_iff _).1 hb with h0 | h1
  · obtain ⟨l₀, hl₀, h⟩ := exists_forall_derivWithin_snd_pos_of_left hψ h0
    refine ⟨l₀, hl₀, fun l hl t ht => ?_⟩
    rw [h0]
    linarith [h l hl.1 hl.2 t ht]
  · obtain ⟨l₀, hl₀, h⟩ := exists_forall_derivWithin_snd_neg_of_right hψ h1
    refine ⟨l₀, hl₀, fun l hl t ht => ?_⟩
    rw [h1]
    linarith [h l hl.1 hl.2 t ht]

end Skein.Bigon
