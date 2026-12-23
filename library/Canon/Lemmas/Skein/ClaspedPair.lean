/-
A teardrop clasped with an arc, in the half-plane with three marked points.
-/
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.MarkedHalfPlane

/-!
# A teardrop clasped with an arc

In the half-plane with the three marked boundary points `(0, 0)`, `(0, -1)` and `(0, 9)` take
the teardrop, the vertical band of half-width `1/4` over the closed curve
`t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` at the heights `t`, which leaves the marked point `(0, 0)`
at height `0` and comes back to it at height `1`, and the clasping arc, the vertical band of
half-width `1/10` over the curve `t ↦ (t (1 - t), 10 t - 1)` at the heights `10 t - 1/2`, which
joins the two other marked points and runs through the loop of the teardrop.

The two bands form a tangle with ends over the marked points.  The teardrop has its two ends
over one marked point, and the vertical line over that point does not meet the clasping arc.

## Main definitions and statements

* `Skein.ClaspedTeardrop.marks`: the three marked points; they are isolated
  (`Skein.ClaspedTeardrop.connectedComponentIn_marks`) and given by their coordinates
  (`Skein.ClaspedTeardrop.mem_marks_iff`).
* `Skein.ClaspedTeardrop.arc`, `Skein.ClaspedTeardrop.pair`: the clasping arc, and the tangle of
  the teardrop and the clasping arc, with their sets of points
  (`Skein.ClaspedTeardrop.arc_fst`, `Skein.ClaspedTeardrop.pair_fst`).
* `Skein.ClaspedTeardrop.mem_pair_ends_zero`, `Skein.ClaspedTeardrop.mem_pair_ends_one`,
  `Skein.ClaspedTeardrop.notMem_arc`, `Skein.ClaspedTeardrop.notMem_pair`: the two ends of the
  teardrop lie over the marked point `(0, 0)`, at the heights `0` and `1`; no point over this
  marked point lies on the clasping arc, and the point at height `1/2` lies on neither band.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.ClaspedTeardrop

/-! ### The two curves -/

/-- The second coordinate of the clasping arc. -/
def claspCoord (t : ℝ) : ℝ :=
  10 * t - 1

/-- The height of the clasping arc. -/
def claspHeight (t : ℝ) : ℝ :=
  10 * t - 1 / 2

/-- The second coordinate of the clasping arc is smooth. -/
theorem contDiff_claspCoord : ContDiff ℝ ∞ claspCoord := by
  unfold claspCoord
  fun_prop

/-- The derivative of the second coordinate of the clasping arc is `10`. -/
theorem deriv_claspCoord (t : ℝ) : deriv claspCoord t = 10 := by
  have h : HasDerivAt (fun s : ℝ => 10 * s - 1) (10 * 1) t :=
    ((hasDerivAt_id' t).const_mul 10).sub_const 1
  have e : claspCoord = fun s : ℝ => 10 * s - 1 := rfl
  rw [e, h.deriv, mul_one]

/-- The points of the vertical band over an arch: the points `((t (1 - t), g t), η t + r s)` of
the thickened half-plane with `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`. -/
theorem mem_image_verticalBand_arch (g η : ℝ → ℝ) (r : ℝ) (x : EuclideanHalfSpace 2 × ℝ) :
    x ∈ verticalBand (arch g) η r '' bandRect ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      x.1.val 0 = t * (1 - t) ∧ x.1.val 1 = g t ∧ x.2 = η t + r * s := by
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    exact ⟨t, ht, s, hs, (arch_val_zero g t).trans (max_eq_left h0), arch_val_one g t, rfl⟩
  · rintro ⟨t, ht, s, hs, e0, e1, e2⟩
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    refine ⟨(t, s), ⟨ht, hs⟩, Prod.ext ?_ e2.symm⟩
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact ((arch_val_zero g t).trans (max_eq_left h0)).trans e0.symm
    · exact (arch_val_one g t).trans e1.symm

/-- The two coordinates of a point where the teardrop curve meets the curve of the clasping
arc. -/
theorem eq_of_arch_eq {t τ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (e : arch teardropCoord t = arch claspCoord τ) :
    t * (1 - t) = τ * (1 - τ) ∧ t * (1 - t) * (1 - 2 * t) = 10 * τ - 1 := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  have h0' : 0 ≤ τ * (1 - τ) := mul_nonneg hτ.1 (by linarith [hτ.2])
  have e0 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) e
  have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [arch_val_zero, arch_val_one, max_eq_left h0, max_eq_left h0'] at e0 e1
  exact ⟨e0, e1⟩

/-- Where the teardrop curve meets the curve of the clasping arc, the heights of the two bands
differ by more than the sum `1/4 + 1/10` of their half-widths. -/
theorem lt_abs_of_arch_eq {t τ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (e : arch teardropCoord t = arch claspCoord τ) :
    1 / 4 + 1 / 10 < |t - claspHeight τ| := by
  obtain ⟨e0, e1⟩ := eq_of_arch_eq ht hτ e
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hτ0, hτ1⟩ := hτ
  have hu0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have hu1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  -- the second coordinate of the teardrop is small, so the parameter `τ` is close to `1/10`
  have hy : |t * (1 - t) * (1 - 2 * t)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg hu0]
    have h2 : |1 - 2 * t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc t * (1 - t) * |1 - 2 * t| ≤ 1 / 4 * 1 := mul_le_mul hu1 h2 (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have hτ2 : τ ≤ 1 / 8 := by linarith
  have hu2 : t * (1 - t) ≤ 1 / 8 := by nlinarith
  -- so the crossing is near one of the two ends of the teardrop
  have hcase : t < 3 / 20 ∨ 17 / 20 < t := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg (sub_nonneg.2 hcon.1) (sub_nonneg.2 hcon.2)]
  have hval : t - claspHeight τ = 3 * t ^ 2 - 2 * t ^ 3 - 1 / 2 := by
    unfold claspHeight
    linarith [e1, show t * (1 - t) * (1 - 2 * t) = t - 3 * t ^ 2 + 2 * t ^ 3 by ring]
  rw [hval]
  rcases hcase with h | h
  · rw [abs_of_neg (by nlinarith [pow_nonneg ht0 3, sq_nonneg t])]
    nlinarith [pow_nonneg ht0 3, sq_nonneg t]
  · have hv0 : 0 ≤ 1 - t := by linarith
    have hv1 : 1 - t < 3 / 20 := by linarith
    have e3 : 3 * t ^ 2 - 2 * t ^ 3 - 1 / 2 = 1 / 2 - (3 * (1 - t) ^ 2 - 2 * (1 - t) ^ 3) := by
      ring
    rw [e3, abs_of_pos (by nlinarith [pow_nonneg hv0 3, sq_nonneg (1 - t)])]
    nlinarith [pow_nonneg hv0 3, sq_nonneg (1 - t)]

/-! ### The marked points -/

/-- The three marked points `(0, 0)`, `(0, -1)` and `(0, 9)` on the boundary line of the closed
half-plane: the base point of the teardrop and the two end points of the clasping arc. -/
def marks : Set (EuclideanHalfSpace 2) :=
  {arch teardropCoord 0, arch claspCoord 0, arch claspCoord 1}

/-- The coordinates of the base point of the teardrop are `(0, 0)`. -/
theorem arch_teardropCoord_zero_val :
    (arch teardropCoord 0).val 0 = 0 ∧ (arch teardropCoord 0).val 1 = 0 := by
  simp [arch_val_zero, arch_val_one, teardropCoord]

/-- The coordinates of the first end point of the clasping arc are `(0, -1)`. -/
theorem arch_claspCoord_zero_val :
    (arch claspCoord 0).val 0 = 0 ∧ (arch claspCoord 0).val 1 = -1 := by
  simp [arch_val_zero, arch_val_one, claspCoord]

/-- The coordinates of the second end point of the clasping arc are `(0, 9)`. -/
theorem arch_claspCoord_one_val :
    (arch claspCoord 1).val 0 = 0 ∧ (arch claspCoord 1).val 1 = 9 := by
  simp only [arch_val_zero, arch_val_one, claspCoord]
  norm_num

/-- The marked points lie on the boundary line. -/
theorem val_zero_of_mem_marks {x : EuclideanHalfSpace 2} (hx : x ∈ marks) : x.val 0 = 0 := by
  rcases hx with rfl | rfl | rfl
  · exact arch_teardropCoord_zero_val.1
  · exact arch_claspCoord_zero_val.1
  · exact arch_claspCoord_one_val.1

/-- The marked points are isolated: each is a connected component of the set of marked
points. -/
theorem connectedComponentIn_marks {x : EuclideanHalfSpace 2} (hx : x ∈ marks) :
    connectedComponentIn marks x = {x} := by
  have hfin : marks.Finite := by
    unfold marks
    exact ((finite_singleton _).insert _).insert _
  ext y
  constructor
  · intro hy
    have h1 := HalfPlaneCrossing.val_one_eq_of_mem_connectedComponentIn
      (hfin.image _).countable hy
    have hy' := connectedComponentIn_subset _ _ hy
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact (val_zero_of_mem_marks hy').trans (val_zero_of_mem_marks hx).symm
    · exact h1
  · rintro rfl
    exact mem_connectedComponentIn hx

/-- The marked points are the points `(0, 0)`, `(0, -1)` and `(0, 9)` of the boundary line. -/
theorem mem_marks_iff {x : EuclideanHalfSpace 2} :
    x ∈ marks ↔ x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = -1 ∨ x.val 1 = 9) := by
  have hext : ∀ y z : EuclideanHalfSpace 2, y.val 0 = z.val 0 → y.val 1 = z.val 1 → y = z := by
    intro y z h0 h1
    apply EuclideanHalfSpace.ext
    ext i
    fin_cases i
    · exact h0
    · exact h1
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨arch_teardropCoord_zero_val.1, Or.inl arch_teardropCoord_zero_val.2⟩
    · exact ⟨arch_claspCoord_zero_val.1, Or.inr (Or.inl arch_claspCoord_zero_val.2)⟩
    · exact ⟨arch_claspCoord_one_val.1, Or.inr (Or.inr arch_claspCoord_one_val.2)⟩
  · rintro ⟨h0, h1 | h1 | h1⟩
    · exact Or.inl (hext _ _ (h0.trans arch_teardropCoord_zero_val.1.symm)
        (h1.trans arch_teardropCoord_zero_val.2.symm))
    · exact Or.inr (Or.inl (hext _ _ (h0.trans arch_claspCoord_zero_val.1.symm)
        (h1.trans arch_claspCoord_zero_val.2.symm)))
    · exact Or.inr (Or.inr (hext _ _ (h0.trans arch_claspCoord_one_val.1.symm)
        (h1.trans arch_claspCoord_one_val.2.symm)))

/-! ### The two bands -/

/-- The two curves: the teardrop curve and the curve of the clasping arc. -/
def curve : Fin 2 → ℝ → EuclideanHalfSpace 2 :=
  ![arch teardropCoord, arch claspCoord]

/-- The heights of the two curves. -/
def height : Fin 2 → ℝ → ℝ :=
  ![fun t => t, claspHeight]

/-- The half-widths of the two bands. -/
def radius : Fin 2 → ℝ :=
  ![1 / 4, 1 / 10]

/-- The two bands: the teardrop band and the band of the clasping arc. -/
def band (j : Fin 2) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  verticalBand (curve j) (height j) (radius j)

/-- The first band is the teardrop band. -/
theorem band_zero : band 0 = verticalBand (arch teardropCoord) (fun t => t) (1 / 4) := rfl

/-- The second band is the band of the clasping arc. -/
theorem band_one : band 1 = verticalBand (arch claspCoord) claspHeight (1 / 10) := rfl

/-- The points of the teardrop band. -/
theorem mem_image_band_zero (x : EuclideanHalfSpace 2 × ℝ) :
    x ∈ band 0 '' bandRect ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      x.1.val 0 = t * (1 - t) ∧ x.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ x.2 = t + 1 / 4 * s :=
  mem_image_verticalBand_arch teardropCoord (fun t => t) (1 / 4) x

/-- The points of the band of the clasping arc. -/
theorem mem_image_band_one (x : EuclideanHalfSpace 2 × ℝ) :
    x ∈ band 1 '' bandRect ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      x.1.val 0 = t * (1 - t) ∧ x.1.val 1 = 10 * t - 1 ∧ x.2 = 10 * t - 1 / 2 + 1 / 10 * s :=
  mem_image_verticalBand_arch claspCoord claspHeight (1 / 10) x

/-- The teardrop band and the band of the clasping arc parametrise a boundary tangle with ends
over the marked points. -/
theorem isTangleParam_band :
    IsTangleParam (𝓡∂ 2) marks (fun i : Fin 0 => i.elim0) band := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine isTangleParam_verticalArcs (γ := curve) (η := height) (r := radius)
    (isBandFamily_fin_zero _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · refine Fin.forall_fin_two.2 ⟨contMDiffOn_arch contDiff_teardropCoord,
      contMDiffOn_arch contDiff_claspCoord⟩
  · refine Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · refine mfderivWithin_arch_ne_zero contDiff_teardropCoord ht ?_
      by_cases e : t = 1 / 2
      · right
        rw [e, deriv_teardropCoord_half]
        norm_num
      · exact Or.inl e
    · refine mfderivWithin_arch_ne_zero contDiff_claspCoord ht (Or.inr ?_)
      rw [deriv_claspCoord]
      norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact contDiff_id.contDiffOn
    · have : ContDiff ℝ ∞ claspHeight := by
        unfold claspHeight
        fun_prop
      exact this.contDiffOn
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [radius]
  · -- crossings
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · intro t ht t' ht' e
      rcases arch_teardropCoord_eq ht ht' e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        simp only [radius, height, Matrix.cons_val_zero]
        norm_num
      · right
        simp only [radius, height, Matrix.cons_val_zero]
        norm_num
    · intro t ht τ hτ e
      right
      have := lt_abs_of_arch_eq ht hτ e
      simpa [radius, height] using this
    · intro τ hτ t ht e
      right
      have := lt_abs_of_arch_eq ht hτ e.symm
      rw [abs_sub_comm] at this
      simpa [radius, height, add_comm] using this
    · intro t ht t' ht' e
      left
      refine ⟨rfl, ?_⟩
      have e1 := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
      simp only [curve, Matrix.cons_val_one, Matrix.cons_val_zero, arch_val_one,
        claspCoord] at e1
      linarith
  · refine Fin.forall_fin_two.2 ⟨fun t ht => arch_mem_boundary_iff _ ht,
      fun t ht => arch_mem_boundary_iff _ ht⟩
  · refine Fin.forall_fin_two.2 ⟨⟨Or.inl rfl, ?_⟩, ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩
    exact Or.inl arch_teardropCoord_zero_eq_one.symm
  · -- heights of the ends
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rintro t (rfl | rfl) t' (rfl | rfl) - <;>
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | (right; simp only [radius, height, Matrix.cons_val_zero]; norm_num)
    · rintro t (rfl | rfl) t' (rfl | rfl) - <;>
        (right; simp [radius, height, claspHeight]; norm_num)
    · rintro t (rfl | rfl) t' (rfl | rfl) - <;>
        (right; simp [radius, height, claspHeight]; norm_num)
    · rintro t (rfl | rfl) t' (rfl | rfl) - <;>
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | (right; simp [radius, height, claspHeight]; norm_num)

/-! ### The two tangles -/

/-- The tangle of the teardrop and the clasping arc, with ends over the three marked points. -/
def pair : StatedTangle (𝓡∂ 2) marks Unit :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) band, bandEnds band fun _ _ => ()),
    ⟨0, 2, fun i => i.elim0, band, fun _ _ => (), isTangleParam_band, rfl, rfl⟩⟩

/-- The band of the clasping arc alone parametrises a boundary tangle with ends over the marked
points. -/
theorem isTangleParam_band_one :
    IsTangleParam (𝓡∂ 2) marks (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => band 1) :=
  isTangleParam_band.comp_injective (f := fun _ : Fin 1 => (1 : Fin 2))
    fun _ _ _ => Subsingleton.elim _ _

/-- The clasping arc alone, as a tangle with ends over the three marked points. -/
def arc : StatedTangle (𝓡∂ 2) marks Unit :=
  arcTangle isTangleParam_band_one () ()

/-- The points of the clasping arc: the band of half-width `1/10` over the curve
`t ↦ (t (1 - t), 10 t - 1)` at the heights `10 t - 1/2`. -/
theorem arc_fst : arc.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = 10 * t - 1 ∧ p.2 = 10 * t - 1 / 2 + 1 / 10 * s} := by
  ext x
  exact (arcTangle_bands isTangleParam_band_one () ()).symm ▸ mem_image_band_one x

/-- The points of the tangle of the teardrop and the clasping arc: the teardrop band, of
half-width `1/4` over the curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))` at the heights `t`, and
the points of the clasping arc. -/
theorem pair_fst : pair.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
    p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ p.2 = t + 1 / 4 * s} ∪
      arc.1.1 := by
  ext x
  rw [arc_fst]
  change x ∈ bandSystemSet (fun i : Fin 0 => i.elim0) band ↔ _
  simp only [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion,
    Fin.exists_fin_two, mem_union]
  exact or_congr (mem_image_band_zero x) (mem_image_band_one x)

/-- The lower end point of the teardrop: the point over the marked point `(0, 0)` at height `0`
is an end point of the tangle. -/
theorem mem_pair_ends_zero : (arch teardropCoord 0, (0 : ℝ)) ∈ pair.1.2 () :=
  ⟨0, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, by simp [band_zero]⟩⟩

/-- The upper end point of the teardrop: the point over the marked point `(0, 0)` at height `1`
is an end point of the tangle. -/
theorem mem_pair_ends_one : (arch teardropCoord 0, (1 : ℝ)) ∈ pair.1.2 () :=
  ⟨0, 0, ⟨by norm_num, by norm_num⟩,
    Or.inr ⟨rfl, by simp [band_zero, arch_teardropCoord_zero_eq_one]⟩⟩

/-- No point over the marked point `(0, 0)` lies on the clasping arc. -/
theorem notMem_arc (h : ℝ) : (arch teardropCoord 0, h) ∉ arc.1.1 := by
  rw [arc_fst]
  rintro ⟨t, -, s, -, e0, e1, -⟩
  rw [arch_teardropCoord_zero_val.1] at e0
  rw [arch_teardropCoord_zero_val.2] at e1
  rcases mul_eq_zero.1 e0.symm with h | h
  · rw [h] at e1
    norm_num at e1
  · have : t = 1 := by linarith
    rw [this] at e1
    norm_num at e1

/-- The point over the marked point `(0, 0)` at height `1/2`, between the two ends of the
teardrop, lies on neither band. -/
theorem notMem_pair : (arch teardropCoord 0, (1 / 2 : ℝ)) ∉ pair.1.1 := by
  rw [pair_fst]
  rintro (⟨t, -, s, hs, e0, -, e2⟩ | h)
  · rw [arch_teardropCoord_zero_val.1] at e0
    have e2' : (1 / 2 : ℝ) = t + 1 / 4 * s := e2
    rcases mul_eq_zero.1 e0.symm with h | h
    · rw [h] at e2'
      linarith [hs.2]
    · have : t = 1 := by linarith
      rw [this] at e2'
      linarith [hs.1]
  · exact notMem_arc _ h

end Skein.ClaspedTeardrop
