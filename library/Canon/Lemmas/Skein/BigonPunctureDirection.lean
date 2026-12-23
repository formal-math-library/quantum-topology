/-
Charts at the punctures of the bigon run along its edges in the direction of the boundary.
-/
import Canon.Skein.ReducedStated.BoundaryElement
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Lemmas.Skein.BigonCornerDiagram

/-!
# Charts at the punctures of the bigon follow the direction of the boundary

The half-plane without the origin is a bigon.  On its edge with negative second coordinate the
boundary runs from the origin to infinity, that is in the direction of decreasing second
coordinate.  An orientation-preserving chart at a puncture that sends `(0, -1)` to the point `a`
of this edge is therefore a chart at the origin, and the sector that it cuts off contains every
point of the edge between `a` and the origin.

## Main statements

* `Skein.BigonPunctureDirection.isOrientedHalfDisc_slide`: a chart at a puncture, moved along
  the boundary by an exponential, is a chart at the boundary.
* `Skein.BigonPunctureDirection.exists_pos_hasDerivAt`: on the edge, the second coordinate of the
  image of `(0, t)` increases with `t` at `t = -1`.
* `Skein.BigonPunctureDirection.exists_eq_of_lt`: all points of the edge between the image of
  `(0, -1)` and the origin are images of points `(0, t)` with `-1 < t < 0`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.BigonPunctureDirection

open PuncturedHalfPlane

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The map of the half-plane that keeps the first coordinate and replaces the second coordinate
`u` by `c * exp (-u / 3)`. -/
def slide (c : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  pt (x.val 0) (c * Real.exp (-(x.val 1) / 3)) x.2

/-- The first coordinate of the slide. -/
theorem slide_val_zero (c : ℝ) (x : EuclideanHalfSpace 2) : (slide c x).val 0 = x.val 0 := by
  simp [slide]

/-- The second coordinate of the slide. -/
theorem slide_val_one (c : ℝ) (x : EuclideanHalfSpace 2) :
    (slide c x).val 1 = c * Real.exp (-(x.val 1) / 3) := by
  simp [slide]

/-- The slide avoids the origin. -/
theorem slide_ne_zero {c : ℝ} (hc : c ≠ 0) (x : EuclideanHalfSpace 2) : slide c x ≠ 0 :=
  ne_zero_of_val (Or.inr (by
    rw [slide_val_one]
    exact mul_ne_zero hc (Real.exp_pos _).ne'))

/-- The slide is injective. -/
theorem slide_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (slide c) := fun x y h => by
  have h0 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 0) h
  have h1 := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) h
  simp only [slide_val_zero, slide_val_one] at h0 h1
  have h2 := Real.exp_injective (mul_left_cancel₀ hc h1)
  exact ext_val h0 (by linarith)

/-- The slide is smooth. -/
theorem contMDiff_slide (c : ℝ) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (slide c) := by
  refine contMDiff_halfPlane_of_val ?_
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) =>
      (!₂[v 0, c * Real.exp (-(v 1) / 3)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_piLp_apply 2
    · exact contDiff_const.mul
        (Real.contDiff_exp.comp (((contDiff_piLp_apply 2).neg).div_const 3))
  exact h.comp_contMDiff (ModelWithCorners.contMDiff (𝓡∂ 2))

/-- The slide preserves the orientation for a negative factor. -/
theorem preservesAt_slide {c : ℝ} (hc : c < 0) (x : EuclideanHalfSpace 2) :
    halfPlaneOrientation.PreservesAt halfPlaneOrientation (slide c) x := by
  have h₀ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x.val :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h₁ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => c * Real.exp (-(v 1) / 3))
      ((c * Real.exp (-(x.val 1) / 3) * (-1 / 3)) •
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x.val := by
    have hu : HasDerivAt (fun u : ℝ => c * Real.exp (-u / 3))
        (c * (Real.exp (-(x.val 1) / 3) * (-1 / 3))) (x.val 1) :=
      (((hasDerivAt_id (x.val 1)).neg.div_const 3).exp).const_mul c
    rw [← mul_assoc] at hu
    have hp : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v 1)
        (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x.val :=
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun u : ℝ => c * Real.exp (-u / 3)) x.val hu hp
  refine (preservesAt_halfPlane_of_hasFDerivAt
    (Q := fun v => !₂[v 0, c * Real.exp (-(v 1) / 3)]) (G := slide c) (fun _ => rfl) x h₀ h₁ ?_).2
  simp
  nlinarith [Real.exp_pos (-(x.val 1) / 3)]

variable {ψ : EuclideanHalfSpace 2 → puncturedHalfPlane}

/-- The boundary points `(0, t)` with `0 < |t| ≤ 3` lie in the standard half-disc without its
centre. -/
theorem bd_mem {t : ℝ} (h0 : t ≠ 0) (h : |t| ≤ 3) : bd t ∈ standardHalfDisc \ {0} := by
  refine ⟨fun k => ?_, bd_ne_zero h0⟩
  fin_cases k
  · change |(bd t).val 0| ≤ 3
    rw [bd, pt_val_zero, abs_zero]
    norm_num
  · change |(bd t).val 1| ≤ 3
    rw [bd, pt_val_one]
    exact h

/-- A chart at a puncture of the bigon, moved along the boundary by the slide of factor `-1`, is
a chart at the boundary. -/
theorem isOrientedHalfDisc_slide
    (hψ : IsPunctureChart (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ψ) :
    IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (ψ ∘ slide (-1)) := by
  have hne : ∀ x, slide (-1) x ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)) :=
    slide_ne_zero (by norm_num)
  refine ⟨hψ.1.comp_contMDiff (contMDiff_slide _) hne, fun x => ?_, ?_, fun x => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hψ.2.1 _ (hne x))
      (preservesAt_slide (by norm_num) x)
      (((hψ.1 _ (hne x)).contMDiffAt
        (isOpen_compl_singleton.mem_nhds (hne x))).mdifferentiableAt (by simp))
      ((contMDiff_slide _).mdifferentiableAt (by simp))
  · have hmem : ∀ x ∈ standardHalfDisc, slide (-1) x ∈ standardHalfDisc \ {0} := by
      intro x hx
      refine ⟨fun k => ?_, hne x⟩
      fin_cases k
      · change |(slide (-1) x).val 0| ≤ 3
        rw [slide_val_zero]
        exact hx 0
      · change |(slide (-1) x).val 1| ≤ 3
        rw [slide_val_one, neg_one_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        have h1 : |x.val 1| ≤ 3 := hx 1
        have h2 : Real.exp (-(x.val 1) / 3) ≤ Real.exp 1 :=
          Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).1])
        linarith [Real.exp_one_lt_d9]
    intro x hx y hy e
    exact slide_injective (by norm_num) (congrArg Subtype.val
      (hψ.2.2.1.injective (a₁ := ⟨_, hmem x hx⟩) (a₂ := ⟨_, hmem y hy⟩) e))
  · rw [Function.comp_apply, hψ.2.2.2 _ (hne x), slide_val_zero]

/-- The slide of a negative factor, into the bigon, is a chart at the boundary. -/
theorem isOrientedHalfDisc_incl_slide {c : ℝ} (hc : c < 0) :
    IsOrientedHalfDisc (halfPlaneOrientation.restrictOpens puncturedHalfPlane)
      (incl ∘ slide c) := by
  have hne : ∀ x, slide c x ∈ ({0}ᶜ : Set (EuclideanHalfSpace 2)) := slide_ne_zero hc.ne
  refine ⟨contMDiffOn_incl.comp_contMDiff (contMDiff_slide _) hne, fun x => ?_, ?_, fun x => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (preservesAt_incl _ (hne x))
      (preservesAt_slide hc x)
      (((contMDiffOn_incl _ (hne x)).contMDiffAt
        (isOpen_compl_singleton.mem_nhds (hne x))).mdifferentiableAt (by simp))
      ((contMDiff_slide _).mdifferentiableAt (by simp))
  · intro x _ y _ e
    have h := congrArg Subtype.val e
    simp only [Function.comp_apply, coe_incl (slide_ne_zero hc.ne _)] at h
    exact slide_injective hc.ne h
  · rw [Function.comp_apply, incl_mem_boundary_iff (slide_ne_zero hc.ne x), slide_val_zero]

/-- The image under a slide of a boundary point. -/
theorem slide_bpt (c s : ℝ) : slide c (HalfPlaneBoundary.bpt s) = bd (c * Real.exp (-s / 3)) :=
  ext_val (by simp [bd, slide_val_zero, HalfPlaneBoundary.bpt])
    (by simp [bd, slide_val_one, HalfPlaneBoundary.bpt])

/-- **The second coordinate increases along a chart at a puncture on the edge with negative
second coordinate**: at the point `(0, -1)`. -/
theorem exists_pos_hasDerivAt
    (hψ : IsPunctureChart (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ψ)
    (ha : (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < 0) :
    ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun s : ℝ => (ψ (bd (-Real.exp (-s / 3))) : EuclideanHalfSpace 2).val 1) d 0 := by
  set a := (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 with hadef
  have hne : bd (-1) ≠ 0 := bd_ne_zero (by norm_num)
  have hz : ψ (slide (-1) (HalfPlaneBoundary.bpt 0)) =
      incl (slide a (HalfPlaneBoundary.bpt 0)) := by
    rw [slide_bpt, slide_bpt]
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    refine Subtype.ext ?_
    rw [coe_incl (bd_ne_zero ha.ne)]
    refine ext_val ?_ ?_
    · rw [(mem_boundary_iff _).1 ((hψ.2.2.2 _ hne).2 (by simp [bd]))]
      simp [bd]
    · rw [← hadef]
      simp [bd]
  obtain ⟨w, w', hw, hw', hpos⟩ := BoundaryDirection.exists_hasDerivAt_chart
    (isOrientedHalfDisc_slide hψ) (isOrientedHalfDisc_incl_slide ha) (u := 0) (u' := 0) hz
  have h1 : HasDerivAt
      (fun s : ℝ => (ψ (slide (-1) (HalfPlaneBoundary.bpt s)) : EuclideanHalfSpace 2).val 1)
      (w 1) 0 :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt _ hw
  have h2 : HasDerivAt
      (fun s : ℝ => (incl (slide a (HalfPlaneBoundary.bpt s)) : EuclideanHalfSpace 2).val 1)
      (w' 1) 0 :=
    ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt _ hw'
  simp only [slide_bpt, neg_one_mul] at h1 h2
  refine ⟨w 1, ?_, h1⟩
  have h3 : HasDerivAt (fun s : ℝ => a * Real.exp (-s / 3)) (a * (-1 / 3)) 0 := by
    have h4 := (((hasDerivAt_id (0 : ℝ)).neg.div_const 3).exp).const_mul a
    simpa using h4
  have h5 : (fun s : ℝ => (incl (bd (a * Real.exp (-s / 3))) : EuclideanHalfSpace 2).val 1) =
      fun s => a * Real.exp (-s / 3) := funext fun s => by
    rw [coe_incl (bd_ne_zero (mul_ne_zero ha.ne (Real.exp_pos _).ne'))]
    simp [bd]
  rw [h5] at h2
  have h6 : w' 1 = a * (-1 / 3) := h2.unique h3
  rw [h6] at hpos
  have h7 : 0 < a * (-1 / 3) := by linarith
  exact pos_of_mul_pos_left hpos h7.le

/-- **A chart at a puncture covers the edge up to the puncture.**  If a chart at a puncture of the
bigon sends `(0, -1)` to a point of the edge with negative second coordinate `a`, then it sends
some point `(0, t)` with `-1 < t < 0` to the point with second coordinate `b`, for all `b`
between `a` and `0`. -/
theorem exists_eq_of_lt
    (hψ : IsPunctureChart (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ψ) {b : ℝ}
    (hab : (ψ (bd (-1)) : EuclideanHalfSpace 2).val 1 < b) (hb : b < 0) :
    ∃ t ∈ Ioo (-1 : ℝ) 0, ψ (bd t) = incl (bd b) := by
  set F : ℝ → ℝ := fun t => (ψ (bd t) : EuclideanHalfSpace 2).val 1 with hF
  have hcont : ContinuousOn F (Ico (-1) 0) :=
    (continuous_val_one.comp continuous_subtype_val).comp_continuousOn
      (hψ.1.continuousOn.comp continuous_bd.continuousOn fun t ht => bd_ne_zero ht.2.ne)
  have hbdy : ∀ t < (0 : ℝ), ψ (bd t) ∈ (𝓡∂ 2).boundary puncturedHalfPlane := fun t ht =>
    (hψ.2.2.2 _ (bd_ne_zero ht.ne)).2 (by simp [bd])
  have heq : ∀ t < (0 : ℝ), ψ (bd t) = incl (bd (F t)) := by
    intro t ht
    refine Subtype.ext ?_
    rw [coe_incl (bd_ne_zero (val_one_ne_zero_of_mem_boundary (hbdy t ht)))]
    refine ext_val ?_ ?_
    · rw [(mem_boundary_iff _).1 (hbdy t ht)]
      simp [bd]
    · simp [bd]
  have hinj : InjOn F (Ico (-1) 0) := by
    intro t ht t' ht' e
    have hmem : ∀ u ∈ Ico (-1 : ℝ) 0, bd u ∈ standardHalfDisc \ {0} := fun u hu =>
      bd_mem hu.2.ne (by rw [abs_of_neg hu.2]; linarith [hu.1])
    have h := congrArg (fun z : EuclideanHalfSpace 2 => z.val 1) (congrArg Subtype.val
      (hψ.2.2.1.injective (a₁ := ⟨_, hmem t ht⟩) (a₂ := ⟨_, hmem t' ht'⟩)
        ((heq t ht.2).trans ((congrArg (fun v => incl (bd v)) e).trans (heq t' ht'.2).symm))))
    simpa [bd] using h
  have hgt : ∀ t ∈ Ioo (-1 : ℝ) 0, F (-1) < F t := by
    intro t ht
    have hsub : Icc (-1) t ⊆ Ico (-1 : ℝ) 0 := fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' ht.1.le (hcont.mono hsub) (hinj.mono hsub)
      with hm | hanti
    · exact hm (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le) ht.1
    · exfalso
      obtain ⟨d, hd, hder⟩ := exists_pos_hasDerivAt hψ (lt_trans hab hb)
      obtain ⟨δ, hδ, hslope⟩ := BoundaryDirection.exists_forall_slope_mul_pos hder hd.ne'
      set s := min (δ / 2) (3 * (1 + t)) with hs
      have hs0 : 0 < s := lt_min (by linarith) (by linarith [ht.1])
      have hsl := hslope s hs0.ne' (by
        rw [sub_zero, abs_of_pos hs0]
        linarith [min_le_left (δ / 2) (3 * (1 + t))])
      simp only [neg_zero, zero_div, Real.exp_zero, sub_zero] at hsl
      have hlt : -1 < -Real.exp (-s / 3) := by
        have : Real.exp (-s / 3) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        linarith
      have hle : -Real.exp (-s / 3) ≤ t := by
        have h1 := Real.add_one_le_exp (-s / 3)
        have h2 := min_le_right (δ / 2) (3 * (1 + t))
        linarith
      have hlt' : F (-Real.exp (-s / 3)) < F (-1) :=
        hanti (left_mem_Icc.2 ht.1.le) ⟨hlt.le, hle⟩ hlt
      have h3 : (F (-Real.exp (-s / 3)) - F (-1)) / s * d < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hs0) hd
      exact lt_asymm hsl h3
  by_contra hcon
  push Not at hcon
  have hlt : ∀ t ∈ Ioo (-1 : ℝ) 0, F t < b := by
    intro t ht
    by_contra h
    obtain ⟨t', ht', e⟩ := intermediate_value_Icc ht.1.le
      (hcont.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩) (⟨hab.le, not_lt.1 h⟩ : b ∈ Icc _ _)
    have hne : t' ≠ -1 := fun h' => hab.ne (by rw [← h']; exact e)
    exact hcon t' ⟨lt_of_le_of_ne ht'.1 (Ne.symm hne), ht'.2.trans_lt ht.2⟩
      (by rw [heq t' (ht'.2.trans_lt ht.2), e])
  -- all images would lie in a compact piece of the edge, away from the puncture
  have hK : IsCompact ((fun v => incl (bd v)) '' Icc (F (-1)) b) :=
    isCompact_Icc.image_of_continuousOn (contMDiffOn_incl.continuousOn.comp
      continuous_bd.continuousOn fun v hv => bd_ne_zero (hv.2.trans_lt hb).ne)
  have hC := (hψ.2.2.1.isCompact_preimage hK).image continuous_subtype_val
  have hin : ∀ t ∈ Ioo (-1 : ℝ) 0, bd t ∈ Subtype.val '' (((standardHalfDisc \ {0}).domRestrict ψ) ⁻¹'
      ((fun v => incl (bd v)) '' Icc (F (-1)) b)) := fun t ht =>
    ⟨⟨bd t, bd_mem ht.2.ne (by rw [abs_of_neg ht.2]; linarith [ht.1])⟩,
      ⟨F t, ⟨(hgt t ht).le, (hlt t ht).le⟩, (heq t ht.2).symm⟩, rfl⟩
  have hzero : bd 0 ∈ Subtype.val '' (((standardHalfDisc \ {0}).domRestrict ψ) ⁻¹'
      ((fun v => incl (bd v)) '' Icc (F (-1)) b)) := by
    refine hC.isClosed.mem_of_tendsto
      ((continuous_bd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht using hin t ht
  obtain ⟨z, -, hz⟩ := hzero
  refine z.2.2 ?_
  rw [hz]
  exact ext_val (by simp [bd]; rfl) (by simp [bd]; rfl)

end Skein.BigonPunctureDirection
