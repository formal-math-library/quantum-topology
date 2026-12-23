/-
Families of arcs in the closed half-plane: pushing the half circle onto the boundary line.
-/
import Canon.Lemmas.MarkedSurface.HalfPlanePLink

/-!
# Families of arcs in the closed half-plane

A family of arcs of the closed half-plane, one for each parameter `s` in `[0, 1]`, read from a
smooth map of the plane `(s, t) ↦ Γ s t`, is a smooth map of the square `[0, 1] × [0, 1]`.

## Main definitions and results

* `Manifold.HalfPlane.contMDiff_arcFamily`: a smooth family of plane paths gives a smooth map of
  the square into the half-plane.
* `Manifold.HalfPlane.pushPath`, `Manifold.HalfPlane.pushArc`: the family of arcs from `south`
  to `north` which starts at the half circle and ends at the segment of the boundary line. Every
  arc of the family is smooth with injective differential, and injective, and it meets the
  points `south` and `north` only at its two ends.
* `Manifold.HalfPlane.lowerSegment`: the segment of the boundary line from `south` to `origin`.
-/

open Set
open scoped Manifold ContDiff Real

namespace Manifold.HalfPlane

/-- A family of arcs of the half-plane along plane paths `Γ s`, `s ∈ [0, 1]`, which depend
smoothly on the pair of the two parameters, is a smooth map of the square `[0, 1] × [0, 1]` into
the half-plane. -/
theorem contMDiff_arcFamily {Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΓ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Γ s t 0)
    (hsm : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞
      fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => arc (Γ p.1) (hΓ p.1 p.1.2) p.2 := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_of_model_comp ?_
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
    contMDiff_subtypeVal_Icc.prodMap contMDiff_subtypeVal_Icc
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun q : ℝ × ℝ => Γ q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hsm.contMDiff
  exact (h2.comp h1).contMDiffOn

/-- The plane path number `s` of the family pushing the half circle onto the boundary line: the
point `(1 - s) (sin (π t), -cos (π t)) + s (0, 2 t - 1)`. -/
noncomputable def pushPath (s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - s) • semicirclePath t + s • boundaryPath t

/-- The first coordinate of the pushed path. -/
theorem pushPath_apply_zero (s t : ℝ) : pushPath s t 0 = (1 - s) * Real.sin (π * t) := by
  simp [pushPath, semicirclePath_apply_zero, boundaryPath_apply_zero]

/-- The second coordinate of the pushed path. -/
theorem pushPath_apply_one (s t : ℝ) :
    pushPath s t 1 = (1 - s) * -Real.cos (π * t) + s * (2 * t - 1) := by
  simp [pushPath, semicirclePath_apply_one, boundaryPath]

/-- For parameters between `0` and `1` the pushed paths stay in the closed half-plane. -/
theorem pushPath_apply_zero_nonneg :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ pushPath s t 0 := fun s hs t ht => by
  rw [pushPath_apply_zero]
  have h := semicirclePath_apply_zero_nonneg t ht
  rw [semicirclePath_apply_zero] at h
  exact mul_nonneg (sub_nonneg.2 hs.2) h

/-- The pushed paths depend smoothly on the pair of the two parameters. -/
theorem contDiff_pushPath : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushPath q.1 q.2 :=
  ((contDiff_const.sub contDiff_fst).smul (contDiff_semicirclePath.comp contDiff_snd)).add
    (contDiff_fst.smul (contDiff_boundaryPath.comp contDiff_snd))

/-- Every pushed path is smooth. -/
theorem contDiff_pushPath_right (s : ℝ) : ContDiff ℝ ∞ (pushPath s) :=
  (contDiff_semicirclePath.const_smul (1 - s)).add (contDiff_boundaryPath.const_smul s)

/-- The velocity of a pushed path. -/
theorem hasDerivAt_pushPath (s t : ℝ) :
    HasDerivAt (pushPath s)
      ((1 - s) • ((Real.cos (π * t) * π) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          (-Real.sin (π * t) * π) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) +
        s • ((2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) t :=
  ((hasDerivAt_semicirclePath t).const_smul (1 - s)).add
    ((hasDerivAt_boundaryPath t).const_smul s)

/-- For parameters between `0` and `1` the velocity of a pushed path is never zero. -/
theorem deriv_pushPath_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : deriv (pushPath s) t ≠ 0 := fun h => by
  rw [(hasDerivAt_pushPath s t).deriv] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    PiLp.zero_apply] at h0 h1
  norm_num at h0 h1
  have hsin : 0 ≤ Real.sin (π * t) := by
    have h2 := semicirclePath_apply_zero_nonneg t ht
    rwa [semicirclePath_apply_zero] at h2
  have hpi := Real.pi_pos
  have h3 : 0 ≤ (1 - s) * (Real.sin (π * t) * π) :=
    mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hsin hpi.le)
  have hs0 : s = 0 := by nlinarith [hs.1]
  subst hs0
  have h4 : Real.sin (π * t) = 0 := by
    rcases mul_eq_zero.1 (by linarith : Real.sin (π * t) * π = 0) with h5 | h5
    · exact h5
    · exact absurd h5 hpi.ne'
  have h5 : Real.cos (π * t) = 0 := by
    rcases h0 with h6 | h6
    · norm_num at h6
    · exact h6
  have h6 := Real.cos_sq_add_sin_sq (π * t)
  rw [h4, h5] at h6
  norm_num at h6

/-- For a parameter `s` between `0` and `1`, the second coordinate of the pushed path number `s`
increases strictly on `[0, 1]`. -/
theorem strictMonoOn_pushPath_apply_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (fun t => pushPath s t 1) (Icc (0 : ℝ) 1) := fun t ht t' ht' htt' => by
  change pushPath s t 1 < pushPath s t' 1
  rw [pushPath_apply_one, pushPath_apply_one]
  have hpi := Real.pi_pos
  have hcos : Real.cos (π * t') < Real.cos (π * t) :=
    Real.strictAntiOn_cos ⟨mul_nonneg hpi.le ht.1, by nlinarith [ht.2]⟩
      ⟨mul_nonneg hpi.le ht'.1, by nlinarith [ht'.2]⟩ (mul_lt_mul_of_pos_left htt' hpi)
  rcases hs.1.eq_or_lt with rfl | hs0
  · linarith
  · nlinarith [hs.2]

/-- Every pushed path starts at the point `(0, -1)`. -/
theorem pushPath_zero_right (s : ℝ) : pushPath s 0 = -EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i
  · simp [pushPath_apply_zero]
  · simp [pushPath_apply_one]
    ring

/-- Every pushed path ends at the point `(0, 1)`. -/
theorem pushPath_one_right (s : ℝ) : pushPath s 1 = EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i
  · simp [pushPath_apply_zero]
  · simp [pushPath_apply_one]
    ring

/-- The arc number `s` of the family pushing the half circle onto the boundary line. -/
noncomputable def pushArc (s : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc (pushPath s) (pushPath_apply_zero_nonneg s s.2)

/-- The family of pushed arcs is a smooth map of the square into the half-plane. -/
theorem contMDiff_pushArc :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞
      fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => pushArc p.1 p.2 :=
  contMDiff_arcFamily pushPath_apply_zero_nonneg contDiff_pushPath

/-- Every pushed arc is a smooth map of the interval into the half-plane. -/
theorem contMDiff_pushArc_right (s : Icc (0 : ℝ) 1) : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (pushArc s) :=
  contMDiff_arc _ (contDiff_pushPath_right s)

/-- The differential of every pushed arc is injective at every point, end points included. -/
theorem injective_mfderiv_pushArc (s t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (pushArc s) t) :=
  injective_mfderiv_arc _ (contDiff_pushPath_right s) t (deriv_pushPath_ne_zero s.2 t.2)

/-- Every pushed arc is injective. -/
theorem injective_pushArc (s : Icc (0 : ℝ) 1) : Function.Injective (pushArc s) := by
  intro t t' htt'
  have h : pushPath s t 1 = pushPath s t' 1 :=
    congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) htt'
  exact Subtype.ext ((strictMonoOn_pushPath_apply_one s.2).injOn t.2 t'.2 h)

/-- The first pushed arc is the half circle. -/
theorem pushArc_zero (t : Icc (0 : ℝ) 1) : pushArc 0 t = semicircle t := by
  refine Subtype.ext ?_
  change pushPath 0 t = semicirclePath t
  simp [pushPath]

/-- The last pushed arc lies on the boundary line. -/
theorem pushArc_one_mem_boundary (t : Icc (0 : ℝ) 1) :
    pushArc 1 t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  change pushPath 1 t 0 = 0
  simp [pushPath_apply_zero]

/-- Every pushed arc starts at `south`. -/
theorem pushArc_bot (s : Icc (0 : ℝ) 1) : pushArc s 0 = south :=
  Subtype.ext (pushPath_zero_right s)

/-- Every pushed arc ends at `north`. -/
theorem pushArc_top (s : Icc (0 : ℝ) 1) : pushArc s 1 = north :=
  Subtype.ext (pushPath_one_right s)

/-- The points of a pushed arc other than its two ends are neither `south` nor `north`. -/
theorem pushArc_notMem_pair (s t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    pushArc s t ∉ ({south, north} : Set (EuclideanHalfSpace 2)) := by
  rintro (h | h)
  · rw [← pushArc_bot s] at h
    exact h0.ne' (congrArg Subtype.val (injective_pushArc s h))
  · rw [mem_singleton_iff, ← pushArc_top s] at h
    exact h1.ne (congrArg Subtype.val (injective_pushArc s h))

/-- The path `t ↦ (0, t - 1)` along the boundary line. -/
noncomputable def lowerPath (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (t - 1) • EuclideanSpace.single 1 1

/-- The lower path along the boundary line has first coordinate zero. -/
theorem lowerPath_apply_zero (t : ℝ) : lowerPath t 0 = 0 := by
  simp [lowerPath]

/-- The second coordinate of the lower path along the boundary line. -/
theorem lowerPath_apply_one (t : ℝ) : lowerPath t 1 = t - 1 := by
  simp [lowerPath]

/-- The velocity of the lower path along the boundary line. -/
theorem hasDerivAt_lowerPath (t : ℝ) :
    HasDerivAt lowerPath (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h2 := h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  rw [one_smul] at h2
  exact h2

/-- The lower path along the boundary line is smooth. -/
theorem contDiff_lowerPath : ContDiff ℝ ∞ lowerPath :=
  (contDiff_id.sub contDiff_const).smul contDiff_const

/-- The velocity of the lower path along the boundary line is never zero. -/
theorem deriv_lowerPath_ne_zero (t : ℝ) : deriv lowerPath t ≠ 0 := by
  rw [(hasDerivAt_lowerPath t).deriv]
  simp

/-- The segment of the boundary line of the closed half-plane from `south` to `origin`. -/
noncomputable def lowerSegment : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 :=
  arc lowerPath fun t _ => (lowerPath_apply_zero t).ge

/-- The lower segment starts at `south`. -/
theorem lowerSegment_bot : lowerSegment 0 = south := by
  refine Subtype.ext ?_
  change lowerPath 0 = -EuclideanSpace.single 1 1
  simp [lowerPath]

/-- The lower segment ends at `origin`. -/
theorem lowerSegment_top : lowerSegment 1 = origin := by
  refine Subtype.ext ?_
  change lowerPath 1 = 0
  simp [lowerPath]

/-- The lower segment is a smooth map of the interval into the half-plane. -/
theorem contMDiff_lowerSegment : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ lowerSegment :=
  contMDiff_arc _ contDiff_lowerPath

/-- The differential of the lower segment is injective at every point, end points included. -/
theorem injective_mfderiv_lowerSegment (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) lowerSegment t) :=
  injective_mfderiv_arc _ contDiff_lowerPath t (deriv_lowerPath_ne_zero t)

/-- The lower segment is injective. -/
theorem injective_lowerSegment : Function.Injective lowerSegment := by
  intro s t hst
  have h : lowerPath s 1 = lowerPath t 1 := congrArg (fun p : EuclideanHalfSpace 2 => p.val 1) hst
  rw [lowerPath_apply_one, lowerPath_apply_one] at h
  exact Subtype.ext (by linarith)

/-- The points of the lower segment are on the boundary line. -/
theorem lowerSegment_mem_boundary (t : Icc (0 : ℝ) 1) :
    lowerSegment t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_euclideanHalfSpace_iff]
  exact lowerPath_apply_zero t

/-- The points of the lower segment other than its two ends are none of `south`, `origin` and
`north`. -/
theorem lowerSegment_notMem_triple (t : Icc (0 : ℝ) 1) (h0 : (0 : ℝ) < t) (h1 : (t : ℝ) < 1) :
    lowerSegment t ∉ ({south, origin, north} : Set (EuclideanHalfSpace 2)) := by
  have hval : (lowerSegment t).val 1 = (t : ℝ) - 1 := lowerPath_apply_one t
  rintro (h | h | h)
  · rw [h] at hval
    simp [south] at hval
    linarith
  · rw [h] at hval
    simp [origin] at hval
    linarith
  · rw [mem_singleton_iff] at h
    rw [h] at hval
    simp [north] at hval
    linarith

end Manifold.HalfPlane
