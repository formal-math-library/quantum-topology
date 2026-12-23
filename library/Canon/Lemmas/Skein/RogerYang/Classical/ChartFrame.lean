/-
The frames of the directions in a disc of a chart around a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcModel
import Canon.Lemmas.Skein.RogerYang.Classical.SpinCircle

/-!
# Frames in a disc around a puncture

In a disc of a complex coordinate of the chart at a point every direction has its frame in space,
depending continuously on the point and the angle.  The disc times the line of angles is convex,
so the sign of a curve of these frames depends on its ends alone: it is the product of the signs
at the ends of the straight curves from the centre and the angle `0`.  At the centre these signs
are the signs of the flat frames at the puncture.

## Main definitions

* `Skein.RogerYang.Classical.chartFrame`, `chartSign`: the frames and their signs.

## Main statements

* `Skein.RogerYang.Classical.chartSign_mul_seg`: the sign of a curve of frames in the disc.
* `Skein.RogerYang.Classical.chartSign_zero`: the signs at the centre.
-/

open scoped Manifold ContDiff
open Set FundamentalGroup Skein.FrameSign Manifold

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {v : Sbar}
  {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The frame in space of the direction of angle `q.2` at the point with coordinate `q.1`. -/
def chartFrame (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (v : Sbar)
    (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (q : ℂ × ℝ) : Frame :=
  immersionFrame (𝓡 2) j N
    (chartVec v (chartAt (EuclideanSpace ℝ (Fin 2)) v v + κ q.1, planeDir κ q.2))

/-- The sign of the straight curve of frames from the centre and the angle `0` to the coordinate
`ζ` and the angle `θ`. -/
def chartSign (j N : Sbar → EuclideanSpace ℝ (Fin 3)) (v : Sbar)
    (κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (ζ : ℂ) (θ : ℝ) : ℤˣ :=
  seg (fun r : ℝ => chartFrame j N v κ (r • ζ, r * θ)) 0 1

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The unit directions are not zero. -/
theorem planeDir_ne_zero (θ : ℝ) : planeDir κ θ ≠ 0 := fun h =>
  Circle.coe_ne_zero (Circle.exp θ) (κ.map_eq_zero_iff.1 h)

/-- The vector with the coordinates `(φ v, b)` at the centre of a chart is `b`. -/
theorem chartVec_center (v : Sbar) (b : EuclideanSpace ℝ (Fin 2)) :
    chartVec v (chartAt (EuclideanSpace ℝ (Fin 2)) v v, b) =
      (⟨v, b⟩ : TangentBundle (𝓡 2) Sbar) := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 2) (x := v)
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  refine Bundle.TotalSpace.ext ((chartAt (EuclideanSpace ℝ (Fin 2)) v).left_inv
    (mem_chart_source _ v)) (heq_of_eq ?_)
  exact (congrArg (fun L => L b) h).trans rfl

/-- At the centre the frames are the flat frames at the puncture. -/
theorem chartFrame_zero (θ : ℝ) : chartFrame j N v κ (0, θ) = punctureFrame j N v κ θ 0 := by
  rw [chartFrame, map_zero, add_zero, chartVec_center, punctureFrame, zero_smul, add_zero]
  rfl

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The frame of a vector depends on its ray alone. -/
theorem immersionFrame_chartVec_smul {a : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : 0 < s)
    (b : EuclideanSpace ℝ (Fin 2)) :
    immersionFrame (𝓡 2) j N (chartVec v (a, s • b)) =
      immersionFrame (𝓡 2) j N (chartVec v (a, b)) := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) v).symm a
  let x := (chartAt (EuclideanSpace ℝ (Fin 2)) v).symm a
  change flagFrame (immersionDeriv (𝓡 2) j x (A (s • b))) _ =
    flagFrame (immersionDeriv (𝓡 2) j x (A b)) _
  have e : immersionDeriv (𝓡 2) j x (A (s • b)) = s • immersionDeriv (𝓡 2) j x (A b) := by
    rw [map_smul]
    exact map_smul (immersionDeriv (𝓡 2) j x) s (A b)
  have h := flagFrame_smul_add (immersionDeriv (𝓡 2) j x (A b)) (WithLp.ofLp (N x)) hs 0 one_pos
  rw [zero_smul, zero_add, one_smul] at h
  rw [e]
  exact h

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The frame of a vector of angle `θ` is the frame of its direction. -/
theorem immersionFrame_chartVec_eq_chartFrame {ζ : ℂ} {b : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    (hs : 0 < s) (hb : b = s • planeDir κ θ) :
    immersionFrame (𝓡 2) j N (chartVec v (chartAt (EuclideanSpace ℝ (Fin 2)) v v + κ ζ, b)) =
      chartFrame j N v κ (ζ, θ) :=
  hb ▸ immersionFrame_chartVec_smul hs _

/-- The frames depend continuously on the coordinate and the angle. -/
theorem continuousOn_chartFrame
    (hF : Continuous fun w : PuncturedTangentBundle (𝓡 2) Sbar => immersionFrame (𝓡 2) j N w.1)
    {ρ : ℝ} (hball : Metric.ball (chartAt (EuclideanSpace ℝ (Fin 2)) v v) ρ ⊆
      (chartAt (EuclideanSpace ℝ (Fin 2)) v).target) :
    ContinuousOn (chartFrame j N v κ) (Metric.ball 0 ρ ×ˢ univ) := by
  have hm : ∀ q : ℂ × ℝ, q ∈ Metric.ball (0 : ℂ) ρ ×ˢ univ →
      chartAt (EuclideanSpace ℝ (Fin 2)) v v + κ q.1 ∈
        (chartAt (EuclideanSpace ℝ (Fin 2)) v).target := fun q hq => hball <| by
    simpa [dist_eq_norm] using hq.1
  rw [continuousOn_iff_continuous_domRestrict]
  refine hF.comp (f := fun q : (Metric.ball (0 : ℂ) ρ ×ˢ (univ : Set ℝ) : Set (ℂ × ℝ)) =>
    (⟨chartVec v (chartAt (EuclideanSpace ℝ (Fin 2)) v v + κ q.1.1, planeDir κ q.1.2),
      chartVec_ne_zero (hm _ q.2) (planeDir_ne_zero _)⟩ : PuncturedTangentBundle (𝓡 2) Sbar)) ?_
  have hc : Continuous fun q : ℂ × ℝ =>
      (chartAt (EuclideanSpace ℝ (Fin 2)) v v + κ q.1, planeDir κ q.2) :=
    (continuous_const.add (κ.continuous.comp continuous_fst)).prodMk
      (κ.continuous.comp (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd)))
  exact ((continuousOn_chartVec v).comp_continuous (hc.comp continuous_subtype_val)
    fun q => ⟨hm _ q.2, mem_univ _⟩).subtype_mk _

/-- At the centre the sign is the sign of the flat frame at the puncture. -/
theorem chartSign_zero (θ : ℝ) : chartSign j N v κ 0 θ = punctureSign j N v κ θ 0 :=
  segValue_congr fun r _ => by simp [chartFrame_zero]

/-- **The sign of a curve of frames in the disc** depends on its ends alone. -/
theorem chartSign_mul_seg
    (hF : Continuous fun w : PuncturedTangentBundle (𝓡 2) Sbar => immersionFrame (𝓡 2) j N w.1)
    {ρ : ℝ} (hball : Metric.ball (chartAt (EuclideanSpace ℝ (Fin 2)) v v) ρ ⊆
      (chartAt (EuclideanSpace ℝ (Fin 2)) v).target)
    {a b : ℝ} (hab : a ≤ b) {c : ℝ → ℂ × ℝ} (hc : ContinuousOn c (Icc a b))
    (hm : ∀ t ∈ Icc a b, ‖(c t).1‖ < ρ) :
    chartSign j N v κ (c a).1 (c a).2 * seg (fun t => chartFrame j N v κ (c t)) a b =
      chartSign j N v κ (c b).1 (c b).2 := by
  set K : Set (ℂ × ℝ) := Metric.ball (0 : ℂ) ρ ×ˢ univ
  have hK : Convex ℝ K := (convex_ball _ _).prod convex_univ
  have hg : ContinuousOn (chartFrame j N v κ) K := continuousOn_chartFrame hF hball
  let d : ℝ → ℂ × ℝ := fun t => max 0 (min (t - a + 1) 1) • c (max t a)
  have hd : ContinuousOn d (Icc (a - 1) b) :=
    (Continuous.continuousOn (f := fun t : ℝ => max 0 (min (t - a + 1) 1)) (by fun_prop)).smul
      (hc.comp (Continuous.continuousOn (f := fun t : ℝ => max t a) (by fun_prop))
        fun t ht => ⟨le_max_right _ _, max_le ht.2 hab⟩)
  have hdK : MapsTo d (Icc (a - 1) b) K := fun t ht => by
    refine ⟨mem_ball_zero_iff.2 ?_, mem_univ _⟩
    show ‖max 0 (min (t - a + 1) 1) • (c (max t a)).1‖ < ρ
    rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (max_le zero_le_one (min_le_right _ _))) (hm _ ⟨le_max_right _ _, max_le ht.2 hab⟩)
  have key : ∀ x ∈ Icc a b, chartSign j N v κ (c x).1 (c x).2 =
      seg (fun t => chartFrame j N v κ (d t)) (a - 1) x := fun x hx => by
    have hs : uIcc (a - 1) x = Icc (a - 1) x := uIcc_of_le (by linarith [hx.1])
    refine segValue_comp_eq_of_convex (φ := spin) (η := spider) (c₁ := fun r : ℝ => r • c x)
      (c₂ := d) (a := 0) (b := 1) hK hg (by fun_prop)
      (hs ▸ hd.mono (Icc_subset_Icc_right hx.2)) (fun r hr => ?_)
      (hs ▸ hdK.mono_left (Icc_subset_Icc_right hx.2)) ?_ ?_
    · rw [uIcc_of_le zero_le_one] at hr
      refine ⟨mem_ball_zero_iff.2 ?_, mem_univ _⟩
      show ‖r • (c x).1‖ < ρ
      rw [norm_smul, Real.norm_of_nonneg hr.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr.2) (hm x hx)
    · simp [d]
    · simp [d, max_eq_left hx.1, min_eq_right (by linarith [hx.1] : (1 : ℝ) ≤ x - a + 1)]
  have heq : seg (fun t => chartFrame j N v κ (c t)) a b =
      seg (fun t => chartFrame j N v κ (d t)) a b :=
    segValue_congr fun t ht => by
      rw [uIcc_of_le hab] at ht
      simp [d, max_eq_left ht.1, min_eq_right (by linarith [ht.1] : (1 : ℝ) ≤ t - a + 1)]
  rw [key a (left_mem_Icc.2 hab), key b (right_mem_Icc.2 hab), heq]
  exact segValue_mul_segValue ordConnected_Icc (hg.comp hd hdK)
    (left_mem_Icc.2 (by linarith)) ⟨by linarith, hab⟩ (right_mem_Icc.2 (by linarith))

end Skein.RogerYang.Classical
