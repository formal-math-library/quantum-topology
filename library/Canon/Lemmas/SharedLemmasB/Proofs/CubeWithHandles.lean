/-
The cube with handles and the ball with tunnels.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.SharedLemmasB.Proofs.SpatialBody
import Canon.Lemmas.SharedLemmasB.Proofs.StandardHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology

/-!
# The cube with handles is the standard handlebody

`FiniteTypeFoundations.standardHandlebody g` is a cube with `g` solid half tubes on its top, and
`standardHandlebody g` is a ball without `g` vertical tunnels.  The half tubes are slabs of the
first which leave the cube, a ball.  So both are the handlebody of genus `g`, and the boundary
surfaces correspond.

## Main results

* `SharedLemmasB.slabsInBody_halfTube`: the half tubes are slabs of the cube with handles.
* `SharedLemmasB.exists_homeomorph_cubeWithHandles`: the handlebodies agree.
-/

noncomputable section

open Set Metric Function Topology

namespace SharedLemmasB

open FiniteTypeFoundations hiding standardHandlebody

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

variable {g : ℕ}

/-- The distance of a point of a half tube from the axis of the handle, in the stretched
coordinates. -/
def tubeRadius (w : Slab) : ℝ := 1 / 4 + (w.1 : E2) 0 / 12

/-- The half tube of handle `i`, turned from the one foot to the other. -/
def halfTube (i : Fin g) (w : Slab) : E3 :=
  handlePoint i (tubeRadius w * Real.sin (Real.pi / 2 * w.2)) ((w.1 : E2) 1 / 12)
    (tubeRadius w * Real.cos (Real.pi / 2 * w.2))

/-- A half tube keeps away from its axis. -/
theorem tubeRadius_pos (w : Slab) : 0 < tubeRadius w := by
  have h := abs_le.1 ((PiLp.norm_apply_le (w.1 : E2) 0).trans (mem_closedBall_zero_iff.1 w.1.2))
  unfold tubeRadius
  linarith [h.1]

/-- The half tubes are continuous in their places. -/
theorem continuous_halfTube (i : Fin g) : Continuous (halfTube i) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
  fin_cases l <;> simp [tubeRadius] <;> fun_prop

/-- The distance of a point of a half tube from the core of the handle. -/
theorem coreDistSq_halfTube (i : Fin g) (w : Slab) :
    coreDistSq g i (halfTube i w) = (‖(w.1 : E2)‖ / 12) ^ 2 := by
  have hn : ‖(w.1 : E2)‖ ^ 2 = (w.1 : E2) 0 ^ 2 + (w.1 : E2) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [coreDistSq, halfTube, handleCoord_handlePoint, sub_self, add_zero]
  show (√((tubeRadius w * Real.sin (Real.pi / 2 * w.2)) ^ 2 +
    (tubeRadius w * Real.cos (Real.pi / 2 * w.2)) ^ 2) - 1 / 4) ^ 2 + ((w.1 : E2) 1 / 12) ^ 2 = _
  rw [show (tubeRadius w * Real.sin (Real.pi / 2 * w.2)) ^ 2 +
      (tubeRadius w * Real.cos (Real.pi / 2 * w.2)) ^ 2 = tubeRadius w ^ 2 by
    linear_combination tubeRadius w ^ 2 * Real.sin_sq_add_cos_sq (Real.pi / 2 * w.2),
    Real.sqrt_sq (tubeRadius_pos w).le, div_pow ‖(w.1 : E2)‖, hn]
  unfold tubeRadius
  ring

/-- A half tube lies in the solid tube of its handle. -/
theorem coreDistSq_halfTube_le (i : Fin g) (w : Slab) :
    coreDistSq g i (halfTube i w) ≤ (1 / 12) ^ 2 := by
  rw [coreDistSq_halfTube]
  gcongr
  exact mem_closedBall_zero_iff.1 w.1.2

/-- A half tube stands on its feet. -/
theorem halfTube_two_nonneg (i : Fin g) (w : Slab) : 0 ≤ halfTube i w 2 :=
  mul_nonneg (tubeRadius_pos w).le (Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, w.2.2.1], by nlinarith [Real.pi_pos, w.2.2.2]⟩)

/-- A half tube meets the cube in its feet alone. -/
theorem halfTube_two_pos_iff (i : Fin g) (w : Slab) : 0 < halfTube i w 2 ↔ |(w.2 : ℝ)| < 1 := by
  show 0 < tubeRadius w * Real.cos (Real.pi / 2 * w.2) ↔ _
  rw [mul_pos_iff_of_pos_left (tubeRadius_pos w)]
  constructor
  · intro h
    refine lt_of_le_of_ne (abs_le.2 w.2.2) fun h1 => h.ne' ?_
    rcases (abs_eq zero_le_one).1 h1 with h1 | h1 <;> simp [h1]
  · intro h
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    exact Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- A half tube lies in the cube with handles. -/
theorem halfTube_mem (i : Fin g) (w : Slab) :
    halfTube i w ∈ FiniteTypeFoundations.standardHandlebody g := by
  have h := coreDistSq_halfTube_le i w
  exact ⟨(abs_zero_lt_one ((abs_handleCoord_le_of_coreDistSq_le h).trans_lt (by norm_num))).le,
    (bounds_of_coreDistSq_le h).2.2.trans (by norm_num), Or.inr ⟨halfTube_two_nonneg i w, i, h⟩⟩

/-- A point of a half tube determines the handle and its place. -/
theorem halfTube_injective {i j : Fin g} {w w' : Slab} (h : halfTube i w = halfTube j w') :
    i = j ∧ w = w' := by
  obtain rfl : i = j :=
    handle_unique (coreDistSq_halfTube_le i w) (h ▸ coreDistSq_halfTube_le j w')
  have h0 := congrArg (handleCoord g i) h
  rw [halfTube, halfTube, handleCoord_handlePoint, handleCoord_handlePoint, sub_self, add_zero,
    add_zero] at h0
  have h1 : (w.1 : E2) 1 / 12 = (w'.1 : E2) 1 / 12 := congrArg (fun q : E3 => q 1) h
  have h2 : tubeRadius w * Real.cos (Real.pi / 2 * w.2) =
      tubeRadius w' * Real.cos (Real.pi / 2 * w'.2) := congrArg (fun q : E3 => q 2) h
  have hR : tubeRadius w = tubeRadius w' := by
    refine (sq_eq_sq₀ (tubeRadius_pos w).le (tubeRadius_pos w').le).1 ?_
    linear_combination (tubeRadius w * Real.sin (Real.pi / 2 * w.2) +
        tubeRadius w' * Real.sin (Real.pi / 2 * w'.2)) * h0 +
      (tubeRadius w * Real.cos (Real.pi / 2 * w.2) +
        tubeRadius w' * Real.cos (Real.pi / 2 * w'.2)) * h2 -
      tubeRadius w ^ 2 * Real.sin_sq_add_cos_sq (Real.pi / 2 * w.2) +
      tubeRadius w' ^ 2 * Real.sin_sq_add_cos_sq (Real.pi / 2 * w'.2)
  have hs : ∀ s : Icc (-1 : ℝ) 1, Real.pi / 2 * s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun s =>
    ⟨by nlinarith [Real.pi_pos, s.2.1], by nlinarith [Real.pi_pos, s.2.2]⟩
  rw [hR] at h0
  have h3 := mul_left_cancel₀ (by positivity)
    (Real.injOn_sin (hs w.2) (hs w'.2) (mul_left_cancel₀ (tubeRadius_pos w').ne' h0))
  refine ⟨rfl, Prod.ext (Subtype.ext ?_) (Subtype.ext h3)⟩
  ext l
  unfold tubeRadius at hR
  fin_cases l
  · show (w.1 : E2) 0 = (w'.1 : E2) 0
    linarith
  · show (w.1 : E2) 1 = (w'.1 : E2) 1
    linarith

/-- The half tubes fill the solid tubes over the square. -/
theorem exists_halfTube_eq (i : Fin g) {q : E3} (hz : 0 ≤ q 2)
    (hi : coreDistSq g i q ≤ (1 / 12) ^ 2) : ∃ w, halfTube i w = q := by
  set X := handleCoord g i q with hX
  set R := √(X ^ 2 + q 2 ^ 2) with hR
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le hi).1
  have hR2 : R ^ 2 = X ^ 2 + q 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hd : (R - 1 / 4) ^ 2 + q 1 ^ 2 ≤ (1 / 12) ^ 2 := hi
  have hz1 : ‖(!₂[12 * (R - 1 / 4), 12 * q 1] : E2)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hXR : (X / R) ^ 2 + (q 2 / R) ^ 2 = 1 := by
    field_simp
    linarith
  have hXm := abs_le.1 (abs_le_of_sq_le_sq (a := X / R) (b := 1)
    (by nlinarith [sq_nonneg (q 2 / R)]) zero_le_one)
  have hθ := Real.arcsin_mem_Icc (X / R)
  have hp := Real.pi_pos
  let s : Icc (-1 : ℝ) 1 := ⟨Real.arcsin (X / R) / (Real.pi / 2),
    by rw [le_div_iff₀ (by positivity)]; linarith [hθ.1],
    by rw [div_le_iff₀ (by positivity)]; linarith [hθ.2]⟩
  have hs : Real.pi / 2 * s = Real.arcsin (X / R) := mul_div_cancel₀ _ (by positivity)
  refine ⟨(⟨_, mem_closedBall_zero_iff.2 hz1⟩, s), ?_⟩
  have hr : tubeRadius (⟨_, mem_closedBall_zero_iff.2 hz1⟩, s) = R := by
    simp only [tubeRadius, Matrix.cons_val_zero]
    ring
  rw [halfTube, hr, hs, Real.sin_arcsin hXm.1 hXm.2, Real.cos_arcsin,
    show 1 - (X / R) ^ 2 = (q 2 / R) ^ 2 by linarith, Real.sqrt_sq (by positivity),
    mul_div_cancel₀ _ hR0.ne', mul_div_cancel₀ _ hR0.ne']
  show handlePoint i X (12 * q 1 / 12) (q 2) = q
  rw [mul_div_cancel_left₀ _ (by norm_num : (12 : ℝ) ≠ 0), hX, handlePoint_handleCoord]

/-- **The half tubes are slabs of the cube with handles.** -/
theorem slabsInBody_halfTube (g : ℕ) :
    Canon.SlabsInBody (halfTube (g := g)) (FiniteTypeFoundations.standardHandlebody g)
      (frontier (FiniteTypeFoundations.standardHandlebody g)) where
  isManifold := (isTopologicalManifold_standardHandlebody g).toOther
  isCompact := isCompact_standardHandlebody g
  boundary_eq :=
    Canon.image_manifoldBoundary_eq_frontier (by simp) (isClosed_standardHandlebody g)
  isEmbedding i := ((continuous_halfTube i).isClosedEmbedding fun _ _ h =>
    (halfTube_injective h).2).isEmbedding
  range_subset i := range_subset_iff.2 (halfTube_mem i)
  mem_iff i w := by
    have h := coreDistSq_halfTube_le i w
    rw [(isClosed_standardHandlebody g).frontier_eq, Set.mem_sdiff,
      notMem_interior_standardHandlebody_iff (halfTube_mem i w), mem_modelSurface_cap]
    have hiff : coreDistSq g i (halfTube i w) = (1 / 12) ^ 2 ↔ ‖(w.1 : E2)‖ = 1 := by
      rw [coreDistSq_halfTube, sq_eq_sq₀ (by positivity) (by norm_num), div_left_inj' (by norm_num)]
    rw [← hiff]
    constructor
    · rintro ⟨-, ⟨-, -, -, ⟨-, hj⟩ | ⟨j, hj⟩⟩ | ⟨hm, -⟩ | ⟨-, -, h2⟩⟩
      · exact le_antisymm h (hj i)
      · exact handle_unique h hj.le ▸ hj
      · have h0 := abs_zero_lt_one ((abs_handleCoord_le_of_coreDistSq_le h).trans_lt (by norm_num))
        have h1 := (bounds_of_coreDistSq_le h).2.2.trans_lt (by norm_num : (1 / 12 : ℝ) < 1)
        exact absurd hm (max_lt h0 h1).ne
      · linarith [halfTube_two_nonneg i w]
    · intro he
      have hm := halfTube_mem i w
      exact ⟨hm, Or.inl ⟨hm.1, hm.2.1, halfTube_two_nonneg i w, Or.inr ⟨i, he⟩⟩⟩
  disjoint _ _ hij := disjoint_left.2 fun _ ⟨_, hw⟩ ⟨_, hw'⟩ =>
    hij (halfTube_injective (hw.trans hw'.symm)).1

/-- The half tubes leave the cube. -/
theorem slabComplement_halfTube (g : ℕ) :
    Canon.slabComplement (halfTube (g := g)) (FiniteTypeFoundations.standardHandlebody g) =
      lowerBox := by
  ext q
  constructor
  · rintro ⟨⟨h0, h1, h2 | ⟨h2, i, hi⟩⟩, hn⟩
    · exact ⟨h0, h1, h2⟩
    · obtain ⟨w, rfl⟩ := exists_halfTube_eq i h2 hi
      have h3 : halfTube i w 2 ≤ 0 := not_lt.1 fun h =>
        hn (mem_iUnion.2 ⟨i, w, (halfTube_two_pos_iff i w).1 h, rfl⟩)
      exact ⟨h0, h1, by linarith, h3⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0, h1, Or.inl h2⟩, fun hm => ?_⟩
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hm
    exact h2.2.not_gt ((halfTube_two_pos_iff i w).2 hw)

/-- **The cube with `g` handles is the standard handlebody of genus `g`**, its boundary surface to
the boundary surface. -/
theorem exists_homeomorph_cubeWithHandles (g : ℕ) :
    ∃ Φ : FiniteTypeFoundations.standardHandlebody g ≃ₜ _root_.standardHandlebody g,
      ∀ x : FiniteTypeFoundations.standardHandlebody g,
        (x : E3) ∈ frontier (FiniteTypeFoundations.standardHandlebody g) ↔
          (Φ x : E3) ∈ frontier (_root_.standardHandlebody g) := by
  have hsub : lowerBoxInterior ⊆ lowerBox := fun q hq =>
    ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
  have hne : (interior lowerBox).Nonempty := ⟨!₂[0, 0, -1],
    interior_maximal hsub isOpen_lowerBoxInterior (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp)⟩
  obtain ⟨ρ, -⟩ := Canon.exists_homeomorph_closedBall_of_convex convex_lowerBox isClosed_lowerBox
    hne isBounded_lowerBox
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_handlebody_of_slabs (slabsInBody_halfTube g)
    ((Homeomorph.setCongr (slabComplement_halfTube g)).trans ρ)
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_standardHandlebody g
  obtain ⟨R, hR⟩ := Bridge.exists_planeHomeomorph_discWithHoles g
  let Ψ : E3 ≃ₜ ℂ × ℝ := Θ.trans (R.prodCongr (Homeomorph.refl ℝ)).symm
  have hΨ : Ψ ⁻¹' Manifold3.handlebody g = _root_.standardHandlebody g := by
    ext x
    rw [← hΘ x]
    simp [Ψ, Manifold3.handlebody, Canon.standardHandlebody, ← hR]
  have hΨf : Ψ ⁻¹' frontier (Manifold3.handlebody g) = frontier (_root_.standardHandlebody g) := by
    rw [Ψ.preimage_frontier, hΨ]
  refine ⟨Φ.trans (Ψ.sets hΨ.symm).symm, fun x => ?_⟩
  rw [hΦ, ← hΨf, mem_preimage]
  show _ ↔ Ψ (Ψ.symm (Φ x : ℂ × ℝ)) ∈ _
  rw [Ψ.apply_symm_apply]

end SharedLemmasB
