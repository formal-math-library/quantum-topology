import Canon.Lemmas.Supplements.CobordismAction.CutDisjoint
import Canon.Lemmas.Supplements.CobordismAction.CutFrame
import Canon.Lemmas.Supplements.CobordismAction.CutRegion

/-!
# The strands and beads of the cut region

The strands and the beads of the cut region of a standard cell are relations between positions and
points of the strand region which have products with pictures.  Near a bead the points of a strand
are given by the radial coordinate alone.

## Main definitions

* `Supplements.strandCurve v`: the points of a strand over its heights.

## Main results

* `Supplements.isPictureRelation_cutBead`, `Supplements.isPictureRelation_cutStrand`: they have
  products with pictures.
* `Supplements.mem_verticalSpace_cutStrand_iff`: the vertical vectors of a strand.
* `Supplements.eq_zero_of_strandRegionFrame`: the framing is injective on them.
* `Supplements.exists_eq_of_strandCurve_lt`, `Supplements.strandCurve_add`: the strands near the
  beads.
-/

open CobordismSingularities HigherBord HigherFusion
open scoped ContDiff Topology

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ} {θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)}

/-! ### The beads -/

/-- A bead has no offset. -/
theorem gapVector_beadPoint (e : GapBead len) : gapVector (beadPoint e) = 0 := by
  funext i
  fin_cases i
  exacts [gapOffset_four_mul _, gapOffset_four_mul _, gapOffset_four_mul _]

/-- A bead is given by ten equations. -/
theorem exists_isLocalEquation_cutBead (e : GapBead len) :
    ∃ F : (Fin 7 → ℝ) × (Fin 3 → ℝ) → Fin 10 → ℝ, IsLocalEquation (cutBead e) (0, beadPoint e) F ∧
      ∀ u, fderiv ℝ F (0, beadPoint e) u = 0 ↔ u = 0 := by
  let L : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) ≃L[ℝ] (Fin 10 → ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp)).toContinuousLinearEquiv
  have h : HasFDerivAt (fun q => L (q - (0, beadPoint e)))
      (L : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin 10 → ℝ)) (0, beadPoint e) :=
    L.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
  refine ⟨fun q => L (q - (0, beadPoint e)), ⟨L.contDiff.comp (contDiff_id.sub contDiff_const),
    ?_, Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩, fun u => ?_⟩
  · rw [h.fderiv]
    exact L.surjective
  · ext q
    simp [cutBead, sub_eq_zero]
  · rw [h.fderiv]
    exact L.map_eq_zero_iff

/-- A bead has no vertical vectors. -/
theorem mem_verticalSpace_cutBead_iff {e : GapBead len} {s : ExtSimplex l}
    (u : (Fin 7 → ℝ) × (Fin 3 → ℝ)) :
    u ∈ verticalSpace (constantRelation l (cutBead e)) (0, beadPoint e, s) ↔ u = 0 := by
  obtain ⟨F, hF, hker⟩ := exists_isLocalEquation_cutBead e
  refine (mem_verticalSpace_constantRelation_iff hF (Set.mem_singleton _) (fun h => ?_) s u).trans
    (hker u)
  dsimp only at h
  rw [show gapOffset (beadPoint e 2) = 0 from congrFun (gapVector_beadPoint e) 2] at h
  norm_num at h

/-- A bead is a relation with products. -/
theorem isPictureRelation_cutBead (e : GapBead len) :
    IsPictureRelation (Cell.standard len) θ cutCore (constantRelation l (cutBead e)) 10 := by
  have h₀ : ∀ i, gapOffset (beadPoint e i) = 0 := congrFun (gapVector_beadPoint e)
  refine isPictureRelation_constantRelation ?_ ?_ isClosed_singleton isClosed_cutCore
    (fun y _ h => notMem_cutCore_of_inSlab h) ?_
  · rintro p rfl
    obtain ⟨F, hF, -⟩ := exists_isLocalEquation_cutBead e
    refine ⟨F, hF, fun s hs => ?_⟩
    have h₁ := one_le_gapOffset_sq hs
    dsimp only at h₁
    rw [h₀] at h₁
    norm_num at h₁
  · rw [cutBead, Set.image_singleton]
    exact Bornology.isBounded_singleton
  · rintro p rfl h
    refine absurd ?_ h
    show gapOffset (beadPoint e 0) ^ 2 + gapOffset (beadPoint e 1) ^ 2 ≤ 3 / 4
    rw [h₀, h₀]
    norm_num

/-! ### The lines through the centres -/

/-- The points of the line of a strand have no offset across it. -/
theorem gapOffset_strandPoint (v : GapStrand len) (t : ℝ) :
    gapOffset (strandPoint v t 0) = 0 ∧ gapOffset (strandPoint v t 1) = 0 :=
  ⟨gapOffset_four_mul _, gapOffset_four_mul _⟩

/-- The vector of a strand with the radial coordinate and the height of a position. -/
def strandPart : ((Fin 7 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin 7 → ℝ) × (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (![p.1 0, 0, 0, 0, 0, 0, p.1 6], p.2)
      map_add' := fun p q => by simp
      map_smul' := fun c p => by simp }

/-- The point of a strand, continued to the whole line, at the height `t` over its middle. -/
def strandCurve (v : GapStrand len) (t : ℝ) : (Fin 7 → ℝ) × (Fin 3 → ℝ) :=
  strandPart (cutPosition (strandPoint v t), regionCollapse 1 (strandPoint v t))

/-- The height over the middle of the strand of a point of the curve. -/
def strandReturn (v : GapStrand len) (p : (Fin 7 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  cutReturn (![p.1 0, -2, 1, 0, 0, 0, p.1 6], p.2) 2 - (4 * ((v.2 : ℕ) : ℝ) - 2)

/-- The height is a left inverse of the curve. -/
theorem strandReturn_strandCurve (v : GapStrand len) (t : ℝ) :
    strandReturn v (strandCurve v t) = t := by
  obtain ⟨h₀, h₁⟩ := gapOffset_strandPoint v t
  have h := cutReturn_cutPosition zero_le_one le_rfl (strandPoint v t)
  rw [cutPosition_of_gapOffset h₀ h₁] at h
  have h2 := congrFun h 2
  change cutReturn (![cutPosition (strandPoint v t) 0, -2, 1, 0, 0, 0,
    cutPosition (strandPoint v t) 6], regionCollapse 1 (strandPoint v t)) 2 - _ = _
  rw [h2]
  change 4 * ((v.2 : ℕ) : ℝ) - 2 + t - (4 * ((v.2 : ℕ) : ℝ) - 2) = t
  ring

/-- The point of the line is a smooth function of the height. -/
theorem contDiff_strandPoint (v : GapStrand len) : ContDiff ℝ ∞ (strandPoint v) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  exacts [contDiff_const, contDiff_const, contDiff_const.add contDiff_id]

/-- The curve is smooth. -/
theorem contDiff_strandCurve (v : GapStrand len) : ContDiff ℝ ∞ (strandCurve v) :=
  strandPart.contDiff.comp (contDiff_position.comp (contDiff_strandPoint v))

/-- The height is a smooth function. -/
theorem contDiff_strandReturn (v : GapStrand len) : ContDiff ℝ ∞ (strandReturn v) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) => p.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hy : ContDiff ℝ ∞ fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) =>
      ((![p.1 0, -2, 1, 0, 0, 0, p.1 6], p.2) : (Fin 7 → ℝ) × (Fin 3 → ℝ)) := by
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd
    fin_cases i
    exacts [h 0, contDiff_const, contDiff_const, contDiff_const, contDiff_const, contDiff_const,
      h 6]
  exact ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp (contDiff_cutReturn.comp hy)).sub contDiff_const

/-- The vector of the line is the one of the height. -/
theorem hasDerivAt_strandPoint (v : GapStrand len) (t : ℝ) :
    HasDerivAt (strandPoint v) (Pi.single 2 1) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const t _
  · exact hasDerivAt_const t _
  · exact (hasDerivAt_id t).const_add _

/-- The vector of the curve. -/
theorem hasDerivAt_strandCurve (v : GapStrand len) (t : ℝ) : HasDerivAt (strandCurve v)
    (strandPart (fderiv ℝ cutPosition (strandPoint v t) (Pi.single 2 1),
      fderiv ℝ (regionCollapse 1) (strandPoint v t) (Pi.single 2 1))) t := by
  have h := (contDiff_position.differentiable (by simp) (strandPoint v t)).hasFDerivAt
  rw [← fderiv_position]
  exact strandPart.hasFDerivAt.comp_hasDerivAt t (h.comp_hasDerivAt t (hasDerivAt_strandPoint v t))

/-- Away from the beads the vector of the curve is the one of the height. -/
theorem deriv_strandCurve_of_lt {v : GapStrand len} {t : ℝ}
    (h : 9 / 16 < gapOffset ((strandCurve v t).2 2) ^ 2) :
    deriv (strandCurve v) t = (0, Pi.single 2 1) := by
  have h' := h.trans_le (gapOffset_regionCollapse_le zero_le_one le_rfl (strandPoint v t))
  rw [(hasDerivAt_strandCurve v t).deriv, fderiv_cutPosition_height h',
    fderiv_regionCollapse_height h']
  refine Prod.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

/-- Before the doubling a strand has nine equations near each of its points. -/
theorem exists_isLocalEquation_strandCurve (v : GapStrand len) {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 : ℝ) 2) : ∃ F : (Fin 7 → ℝ) × (Fin 3 → ℝ) → Fin 9 → ℝ,
      IsLocalEquation (strandCurve v '' Set.Ioo (-2) 2) (strandCurve v t) F ∧
        ∀ u, fderiv ℝ F (strandCurve v t) u = 0 ↔ ∃ c : ℝ, c • deriv (strandCurve v) t = u := by
  have hr := strandReturn_strandCurve v
  obtain ⟨c, F, hc, hF, hker⟩ := exists_isLocalEquation_of_leftInverse
    (E := strandCurve v '' Set.Ioo (-2) 2) (h := fun t : Fin 1 → ℝ => strandCurve v (t 0))
    (g := fun p _ => strandReturn v p) (t := fun _ => t)
    ((contDiff_strandCurve v).comp (contDiff_apply ℝ ℝ 0))
    (contDiff_pi.2 fun _ => contDiff_strandReturn v)
    (Filter.Eventually.of_forall fun t' => funext fun i => by rw [hr, Fin.eq_zero i]) (by
      have hev := (contDiff_strandReturn v).continuous.continuousAt.eventually
        (isOpen_Ioo.mem_nhds (show strandReturn v (strandCurve v t) ∈ Set.Ioo (-2) 2 by rwa [hr]))
      filter_upwards [hev] with p hp
      constructor
      · rintro ⟨t', -, rfl⟩
        rw [hr]
      · exact fun h => ⟨_, hp, h⟩)
  obtain rfl : c = 9 := by simpa using hc
  refine ⟨F, hF, fun u => (hker u).trans ?_⟩
  have hd : ∀ w : Fin 1 → ℝ, fderiv ℝ (fun t : Fin 1 → ℝ => strandCurve v (t 0)) (fun _ => t) w =
      w 0 • deriv (strandCurve v) t := fun w => by
    have h : HasFDerivAt (fun t : Fin 1 → ℝ => strandCurve v (t 0)) _ (fun _ => t) :=
      HasFDerivAt.comp (g := strandCurve v) (fun _ => t)
        (hasDerivAt_strandCurve v t).differentiableAt.hasDerivAt.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
    rw [h.fderiv]
    rfl
  exact ⟨fun ⟨w, hw⟩ => ⟨w 0, (hd w).symm.trans hw⟩, fun ⟨c, hc⟩ => ⟨fun _ => c, (hd _).trans hc⟩⟩

/-! ### The strands near the beads -/

/-- The ends of a strand are centres of gaps. -/
theorem gapVector_strandPoint (v : GapStrand len) {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) :
    gapVector (strandPoint v σ) = 0 := by
  obtain ⟨h₀, h₁⟩ := gapOffset_strandPoint v σ
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · show gapOffset (4 * ((v.2 : ℕ) : ℝ) - 2 + σ) = 0
    rcases hσ with rfl | rfl
    · rw [sub_add_cancel]
      exact gapOffset_four_mul _
    · rw [gapOffset, show (4 * ((v.2 : ℕ) : ℝ) - 2 + -2) / 4 = (((v.2 : ℕ) - 1 : ℤ) : ℝ) by
        push_cast
        ring, round_intCast]
      push_cast
      ring

/-- Near a bead the points of a strand are given by the radial coordinate and the height. -/
theorem strandCurve_add (v : GapStrand len) {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) {r x : ℝ} (hr : r < 1)
    (hx : lowerRise r ^ 2 + x ^ 2 = 1) : strandCurve v (σ + Real.exp r / 100 * x) =
      (![r, 0, 0, 0, 0, 0, x], strandPoint v σ) := by
  have hw : ![r, -2, 0, 0, x] ∈ beadSpace := by
    have hl2 : lowerRise (-2) = -1 := by
      rw [lowerRise_eq_coneRise (by norm_num), coneRise_neg, coneRise_of_le (by norm_num)]
      norm_num
    refine ⟨?_, ?_⟩
    · simp [hl2]
    · simpa [upperRise_eq_zero (show (-2 : ℝ) ≤ 1 by norm_num)] using hx
  obtain ⟨e₁, e₂⟩ := cutPosition_add_beadMap (gapVector_strandPoint v hσ) hw hr
  have hq : strandPoint v σ + (1 / 100 : ℝ) • beadMap ![r, -2, 0, 0, x] =
      strandPoint v (σ + Real.exp r / 100 * x) := by
    ext i
    fin_cases i
    · change strandPoint v σ 0 + 1 / 100 * (_ * 0) = strandPoint v σ 0
      ring
    · change strandPoint v σ 1 + 1 / 100 * (_ * 0) = strandPoint v σ 1
      ring
    · change 4 * ((v.2 : ℕ) : ℝ) - 2 + σ + 1 / 100 * (Real.exp r * x) =
        4 * ((v.2 : ℕ) : ℝ) - 2 + (σ + Real.exp r / 100 * x)
      ring
  rw [hq] at e₁ e₂
  rw [strandCurve, e₁, e₂]
  rfl

/-- Near a bead the points of a strand lie on one side of it. -/
theorem exists_eq_of_strandCurve_lt (v : GapStrand len) {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2)
    (h : (strandCurve v t).1 0 < 1) : ∃ σ r x : ℝ, (σ = 2 ∧ x < 0 ∨ σ = -2 ∧ 0 < x) ∧ r < 1 ∧
      lowerRise r ^ 2 + x ^ 2 = 1 ∧ t = σ + Real.exp r / 100 * x := by
  obtain ⟨h₀, h₁⟩ := gapOffset_strandPoint v t
  obtain ⟨⟨-, hx⟩, -, hm, -⟩ := cutPosition_of_lt_bead (q := strandPoint v t) h
  set r := cutPosition (strandPoint v t) 0 with hr
  set x := cutPosition (strandPoint v t) 6 with hx'
  set o := gapOffset (strandPoint v t 2) with ho
  have hr1 : r < 1 := h
  have hx : lowerRise r ^ 2 + x ^ 2 = 1 := by
    have h₂ : cutPosition (strandPoint v t) 1 = -2 := congrFun (cutPosition_of_gapOffset h₀ h₁) 1
    change lowerRise r ^ 2 + upperRise (cutPosition (strandPoint v t) 1) ^ 2 + x ^ 2 = 1 at hx
    rwa [h₂, upperRise_eq_zero (by norm_num), zero_pow two_ne_zero, add_zero] at hx
  have hox : Real.exp r * x = 100 * o := congrFun hm 2
  have hx1 : |x| ≤ 1 := (sq_le_one_iff_abs_le_one x).1 (by nlinarith [sq_nonneg (lowerRise r)])
  have he : Real.exp r < 3 := (Real.exp_lt_exp.2 hr1).trans (by linarith [Real.exp_one_lt_d9])
  have hep := Real.exp_pos r
  have hob : |o| < 3 / 100 := by
    have : 100 * |o| = Real.exp r * |x| := by
      rw [← abs_of_pos hep, ← abs_mul, hox, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    nlinarith [abs_nonneg x]
  obtain ⟨ho₁, ho₂⟩ := abs_lt.1 hob
  set m : ℤ := round (strandPoint v t 2 / 4) - (v.2 : ℕ) with hm'
  have htm : t = o + 2 + 4 * (m : ℝ) := by
    rw [ho, gapOffset, hm']
    push_cast
    change t = 4 * ((v.2 : ℕ) : ℝ) - 2 + t - _ + 2 + _
    ring
  obtain ⟨ht₁, ht₂⟩ := ht
  have hm₁ : (-2 : ℤ) < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
  have hm₂ : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have ho' : Real.exp r / 100 * x = o := by linarith
  rcases (by omega : m = 0 ∨ m = -1) with h₃ | h₃
  · refine ⟨2, r, x, Or.inl ⟨rfl, ?_⟩, hr1, hx, ?_⟩
    · rw [h₃] at htm
      push_cast at htm
      by_contra! hx0
      nlinarith [mul_nonneg hep.le hx0]
    · rw [ho', htm, h₃]
      push_cast
      ring
  · refine ⟨-2, r, x, Or.inr ⟨rfl, ?_⟩, hr1, hx, ?_⟩
    · rw [h₃] at htm
      push_cast at htm
      by_contra! hx0
      nlinarith [mul_nonneg hep.le (neg_nonneg.2 hx0)]
    · rw [ho', htm, h₃]
      push_cast
      ring

/-- The points near the beads on the right side of them lie on the strand. -/
theorem add_mem_Ioo {σ r x : ℝ} (hσ : σ = 2 ∧ x < 0 ∨ σ = -2 ∧ 0 < x) (hr : r < 1)
    (hx : lowerRise r ^ 2 + x ^ 2 = 1) : σ + Real.exp r / 100 * x ∈ Set.Ioo (-2 : ℝ) 2 := by
  have he : Real.exp r < 3 := (Real.exp_lt_exp.2 hr).trans (by linarith [Real.exp_one_lt_d9])
  have hep := Real.exp_pos r
  obtain ⟨h₁, h₂⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one x).1
    (by nlinarith [sq_nonneg (lowerRise r)]))
  rcases hσ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> constructor <;> nlinarith

/-- Near the beads a strand is symmetric. -/
theorem isSymmetricNear_strandCurve (v : GapStrand len) :
    IsSymmetricNear 0 (strandCurve v '' Set.Ioo (-2) 2) := by
  have key : ∀ p ∈ strandCurve v '' Set.Ioo (-2) 2, |p.1 0| < 1 →
      reflectPosition 0 p ∈ strandCurve v '' Set.Ioo (-2) 2 := by
    rintro _ ⟨t, ht, rfl⟩ hp
    obtain ⟨σ, r, x, hσ, hr, hx, rfl⟩ := exists_eq_of_strandCurve_lt v ht (abs_lt.1 hp).2
    have hσ' : σ = 2 ∨ σ = -2 := hσ.imp And.left And.left
    rw [strandCurve_add v hσ' hr hx] at hp ⊢
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (show |r| < 1 from hp)
    rw [lowerRise_eq_zero h₁.le] at hx
    have hx' : lowerRise (-r) ^ 2 + x ^ 2 = 1 := by rwa [lowerRise_eq_zero (by linarith)]
    refine ⟨_, add_mem_Ioo hσ (by linarith) hx',
      (strandCurve_add v hσ' (by linarith) hx').trans (Prod.ext (funext fun i => ?_) rfl)⟩
    fin_cases i <;> rfl
  refine ⟨1, one_pos, fun p hp => ⟨fun h => ?_, fun h => key p h hp⟩⟩
  have := key _ h (by simpa [reflectPosition_apply] using hp)
  rwa [reflectPosition_reflectPosition] at this

/-- At the beads the radial coordinate of the curve is negative. -/
theorem strandCurve_bead (v : GapStrand len) {σ : ℝ} (hσ : σ = 2 ∨ σ = -2) :
    (strandCurve v σ).1 0 < 0 := by
  have hl : lowerRise (-2) = -1 := by
    rw [lowerRise_eq_coneRise (by norm_num), coneRise_neg, coneRise_of_le (by norm_num)]
    norm_num
  have h := strandCurve_add v hσ (r := -2) (x := 0) (by norm_num) (by rw [hl]; norm_num)
  rw [mul_zero, add_zero] at h
  rw [h]
  norm_num

/-- The points of a strand lie in the core. -/
theorem strandCurve_mem_cutCore (v : GapStrand len) (t : ℝ) : (strandCurve v t).2 ∈ cutCore := by
  refine (regionCollapse_mem_cutCore_iff zero_le_one le_rfl).2 ?_
  obtain ⟨h₀, h₁⟩ := gapOffset_strandPoint v t
  show gapOffset (strandPoint v t 0) ^ 2 + gapOffset (strandPoint v t 1) ^ 2 ≤ 3 / 4
  rw [h₀, h₁]
  norm_num

/-- The points of the double of a strand, after the reflection into the half-space. -/
theorem mem_cutStrand_iff {v : GapStrand len} {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)} : p ∈ cutStrand v ↔
    (Function.update p.1 0 |p.1 0|, p.2) ∈ strandCurve v '' Set.Icc (-2) 2 := by
  refine ⟨fun h => Set.image_mono Set.Ioo_subset_Icc_self h, fun ⟨t, ht, h⟩ => ⟨t, ?_, h⟩⟩
  have h₀ : 0 ≤ (strandCurve v t).1 0 := by
    rw [h]
    simp
  exact ⟨lt_of_le_of_ne ht.1 fun e => h₀.not_gt (strandCurve_bead v (Or.inr e.symm)),
    lt_of_le_of_ne ht.2 fun e => h₀.not_gt (strandCurve_bead v (Or.inl e))⟩

/-- The double of a strand is given by nine equations; away from the beads they do not see the
height to first order. -/
theorem exists_isLocalEquation_cutStrand {v : GapStrand len} {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ cutStrand v) : ∃ F : (Fin 7 → ℝ) × (Fin 3 → ℝ) → Fin 9 → ℝ,
      IsLocalEquation (cutStrand v) p F ∧
        (9 / 16 < gapOffset (p.2 2) ^ 2 → fderiv ℝ F p (0, Pi.single 2 1) = 0) := by
  let Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop := fun q v =>
    v = Pi.single 2 1 ∧ 9 / 16 < gapOffset (q 2) ^ 2
  obtain ⟨F, hF, hv⟩ := (isSymmetricNear_strandCurve v).exists_isLocalEquation (Q := Q)
    (fun p hp => by
      obtain ⟨t, ht, rfl⟩ := hp
      obtain ⟨F, hF, hker⟩ := exists_isLocalEquation_strandCurve v ht
      refine ⟨F, hF, ?_⟩
      rintro _ ⟨rfl, h⟩
      exact (hker _).2 ⟨1, by rw [one_smul, deriv_strandCurve_of_lt h]⟩) hp
  exact ⟨F, hF, fun h => hv _ ⟨rfl, h⟩⟩

/-- **The double of a strand has products with pictures.** -/
theorem isPictureRelation_cutStrand (v : GapStrand len) :
    IsPictureRelation (Cell.standard len) θ cutCore (constantRelation l (cutStrand v)) 9 := by
  have hK : IsCompact (strandCurve v '' Set.Icc (-2) 2) :=
    isCompact_Icc.image (contDiff_strandCurve v).continuous
  refine isPictureRelation_constantRelation (fun p hp => ?_) ?_ ?_ isClosed_cutCore
    (fun y _ h => notMem_cutCore_of_inSlab h) fun p hp hpC q hq => ?_
  · obtain ⟨F, hF, hv⟩ := exists_isLocalEquation_cutStrand hp
    exact ⟨F, hF, fun s hs => hv (by linarith [one_le_gapOffset_sq hs])⟩
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : Fin 7 → ℝ)) (r := R)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have h := (norm_fst_le _).trans (hR _ (mem_cutStrand_iff.1 hp))
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)]
    intro i
    refine le_trans ?_ ((norm_le_pi_norm _ i).trans h)
    by_cases hi : i = 0
    · subst hi
      simp
    · simp [hi]
  · have h : cutStrand v = (fun p : (Fin 7 → ℝ) × (Fin 3 → ℝ) =>
        (Function.update p.1 0 |p.1 0|, p.2)) ⁻¹' (strandCurve v '' Set.Icc (-2) 2) :=
      Set.ext fun _ => mem_cutStrand_iff
    rw [h]
    exact hK.isClosed.preimage
      ((continuous_fst.update 0 ((continuous_apply 0).comp continuous_fst).abs).prodMk
        continuous_snd)
  · obtain ⟨t, -, h⟩ := mem_cutStrand_iff.1 hp
    exact absurd (show p.2 ∈ cutCore from congrArg Prod.snd h ▸ strandCurve_mem_cutCore v t) hpC

/-- Away from the beads the vector of the height is vertical. -/
theorem height_mem_verticalSpace_cutStrand {v : GapStrand len} {p : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hp : p ∈ cutStrand v) (h : 9 / 16 < gapOffset (p.2 2) ^ 2) (s : ExtSimplex l) :
    (0, Pi.single 2 1) ∈ verticalSpace (constantRelation l (cutStrand v)) (p.1, p.2, s) := by
  obtain ⟨F, hF, hv⟩ := exists_isLocalEquation_cutStrand hp
  exact (mem_verticalSpace_constantRelation_iff hF hp (fun _ => hv h) s _).2 (hv h)

/-- In the half-space the vertical vectors of a strand are the multiples of the vector of its
curve. -/
theorem mem_verticalSpace_cutStrand_iff {v : GapStrand len} {t : ℝ} (ht : t ∈ Set.Ioo (-2 : ℝ) 2)
    (h₀ : 0 ≤ (strandCurve v t).1 0) {s : ExtSimplex l} (u : (Fin 7 → ℝ) × (Fin 3 → ℝ)) :
    u ∈ verticalSpace (constantRelation l (cutStrand v))
      ((strandCurve v t).1, (strandCurve v t).2, s) ↔ ∃ c : ℝ, c • deriv (strandCurve v) t = u := by
  obtain ⟨F, hF, hker⟩ := exists_isLocalEquation_strandCurve v ht
  have hev := (isSymmetricNear_strandCurve v).eventually_mem_iff h₀
  exact (mem_verticalSpace_constantRelation_iff (isLocalEquation_congr (T := cutStrand v) hF hev)
    (hev.self_of_nhds.2 ⟨t, ht, rfl⟩) (fun h => (hker _).2 ⟨1, by
      rw [one_smul, deriv_strandCurve_of_lt (by linarith)]⟩) s u).trans (hker u)

/-- The framing of a strand does not vanish at the vector of its curve. -/
theorem strandRegionFrame_deriv_ne_zero (v : GapStrand len) (t : ℝ) :
    strandRegionFrame (strandCurve v t).1 (strandCurve v t).2 (deriv (strandCurve v) t) ≠ 0 := by
  intro h
  have hp : HasDerivAt (fun t => cutPosition (strandPoint v t))
      (fderiv ℝ cutPosition (strandPoint v t) (Pi.single 2 1)) t :=
    (contDiff_cutPosition.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_strandPoint v t)
  have hF : HasDerivAt (fun t => regionCollapse 1 (strandPoint v t))
      (fderiv ℝ (regionCollapse 1) (strandPoint v t) (Pi.single 2 1)) t :=
    ((contDiff_regionCollapse.comp (contDiff_prodMk_right (1 : ℝ))).differentiable (by simp)
      _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_strandPoint v t)
  have hc := fun t => cutPosition_of_gapOffset (gapOffset_strandPoint v t).1
    (gapOffset_strandPoint v t).2
  have h₃ : cutPosition (strandPoint v t) 3 = 0 := congrFun (hc t) 3
  have h₄ : cutPosition (strandPoint v t) 4 = 0 := congrFun (hc t) 4
  have hp₃ := (hasDerivAt_pi.1 hp 3).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => congrFun (hc t) 3))
  have hp₄ := (hasDerivAt_pi.1 hp 4).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => congrFun (hc t) 4))
  have hF₀ := (hasDerivAt_pi.1 hF 0).unique ((hasDerivAt_const t _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => show _ = strandPoint v 0 0 by
      show strandPoint v t 0 - 1 * (_ * gapOffset (strandPoint v t 0)) = strandPoint v 0 0
      rw [(gapOffset_strandPoint v t).1, mul_zero, mul_zero, sub_zero]
      rfl))
  have hF₁ := (hasDerivAt_pi.1 hF 1).unique ((hasDerivAt_const t _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => show _ = strandPoint v 0 1 by
      show strandPoint v t 1 - 1 * (_ * gapOffset (strandPoint v t 1)) = strandPoint v 0 1
      rw [(gapOffset_strandPoint v t).2, mul_zero, mul_zero, sub_zero]
      rfl))
  rw [(hasDerivAt_strandCurve v t).deriv] at h
  have he := eq_zero_of_cutFrame (q := strandPoint v t) (u := Pi.single 2 1) (by
    ext d
    fin_cases d
    · simp [cutFrame, h₃, hp₃, hF₀]
    · simp [cutFrame, h₄, hp₄, hF₁]
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0) h)
  simpa using congrFun he 2

/-- **The framing of a strand is injective** on its vertical vectors in the half-space. -/
theorem eq_zero_of_strandRegionFrame {v : GapStrand len} {p : Total 7 3 l}
    (hp : p ∈ constantRelation l (cutStrand v)) (h₀ : 0 ≤ p.1 0) {u : (Fin 7 → ℝ) × (Fin 3 → ℝ)}
    (hu : u ∈ verticalSpace (constantRelation l (cutStrand v)) p)
    (h : strandRegionFrame p.1 p.2.1 u = 0) : u = 0 := by
  obtain ⟨y, q, s⟩ := p
  obtain ⟨t, ht, hq⟩ := ((isSymmetricNear_strandCurve v).eventually_mem_iff (p := (y, q))
    h₀).self_of_nhds.1 hp
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
  obtain ⟨c, rfl⟩ := (mem_verticalSpace_cutStrand_iff ht h₀ u).1 hu
  rw [map_smul, smul_eq_zero] at h
  rw [h.resolve_right (strandRegionFrame_deriv_ne_zero v t), zero_smul]

end Supplements
