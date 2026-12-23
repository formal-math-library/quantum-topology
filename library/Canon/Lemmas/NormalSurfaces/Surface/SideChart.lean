/-
Charts of a union of polygons along their sides.
-/
import Canon.Lemmas.NormalSurfaces.Surface.Carrier
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Charts along sides

A polygon with `n` sides is read near its side `k` by the exponential
`z ↦ exp (2πi (k + z) / n)` on the strip `0 < Re z < 1`: the real segment goes linearly onto the
open side and the upper half strip onto a sector of the disc.  Two glued sides of a union of
polygons read the two halves of the strip, and this is a chart of the union; a side whose partner
is outside the union gives a boundary chart.

## Main definitions and results

* `NormalSurfaces.sideExp`: the exponential of a side.
* `NormalSurfaces.exists_sideChart`: the chart across two glued sides, with its two halves.
* `NormalSurfaces.point_mem_boundary_of_free`: a side without partner lies in the boundary.
-/

open Set Metric Topology Surface Complex
open scoped Real ComplexConjugate

namespace NormalSurfaces

/-- The strip over the open unit segment. -/
def strip : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1}

/-- The strip is open. -/
theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

/-- The exponential that reads a polygon with `n` sides along its side `k`. -/
noncomputable def sideExp (n k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (((2 * π / n : ℝ) : ℂ) * I * ((k : ℂ) + z))

/-- Real parameters give the side. -/
theorem sideExp_ofReal (n k : ℕ) (t : ℝ) : sideExp n k t = rim n (k + t) := by
  rw [rim, Circle.coe_exp, sideExp]
  congr 1
  push_cast
  ring

/-- The norm. -/
theorem norm_sideExp (n k : ℕ) (z : ℂ) : ‖sideExp n k z‖ = Real.exp (-(2 * π / n * z.im)) := by
  rw [sideExp, norm_exp]
  congr 1
  simp [mul_re, mul_im]

/-- The upper half plane goes into the disc, and only it. -/
theorem sideExp_mem_closedBall {n : ℕ} (hn : n ≠ 0) {k : ℕ} {z : ℂ} :
    sideExp n k z ∈ closedBall (0 : ℂ) 1 ↔ 0 ≤ z.im := by
  have hn' : (0 : ℝ) < 2 * π / n := div_pos Real.two_pi_pos (by exact_mod_cast hn.bot_lt)
  rw [mem_closedBall_zero_iff, norm_sideExp, Real.exp_le_one_iff, neg_nonpos]
  exact ⟨fun h => nonneg_of_mul_nonneg_right h hn', fun h => mul_nonneg hn'.le h⟩

/-- The open upper half plane goes into the open disc, and only it. -/
theorem sideExp_mem_ball {n : ℕ} (hn : n ≠ 0) {k : ℕ} {z : ℂ} :
    sideExp n k z ∈ ball (0 : ℂ) 1 ↔ 0 < z.im := by
  have hn' : (0 : ℝ) < 2 * π / n := div_pos Real.two_pi_pos (by exact_mod_cast hn.bot_lt)
  rw [mem_ball_zero_iff, norm_sideExp, Real.exp_lt_one_iff, neg_lt_zero]
  exact ⟨fun h => pos_of_mul_pos_right h hn'.le, fun h => mul_pos hn' h⟩

/-- The exponentials of the sides are injective on the strip, all together. -/
theorem sideExp_inj {n k l : ℕ} (hk : k < n) (hl : l < n) {z w : ℂ} (hz : z ∈ strip)
    (hw : w ∈ strip) (h : sideExp n k z = sideExp n l w) : k = l ∧ z = w := by
  have hn : n ≠ 0 := by omega
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  have hπ : ((2 * π / n : ℝ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 (div_ne_zero Real.two_pi_pos.ne' (Nat.cast_ne_zero.2 hn)))
        I_ne_zero
  have hm' : (k : ℂ) + z = l + w + (m : ℂ) * n := by
    refine mul_left_cancel₀ hπ (hm.trans ?_)
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    push_cast
    field_simp
  have hre : (k : ℝ) + z.re = l + w.re + m * n := by simpa using congrArg Complex.re hm'
  have hm0 : m = 0 := by
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hl' : (l : ℝ) + 1 ≤ n := by exact_mod_cast hl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn.bot_lt
    rcases lt_trichotomy m 0 with h0 | h0 | h0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      nlinarith [hz.1, hw.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · exact h0
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
      nlinarith [hz.2, hw.1, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  subst hm0
  obtain rfl : k = l := by
    rcases lt_trichotomy k l with h0 | h0 | h0
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h0
      simp only [Int.cast_zero, zero_mul, add_zero] at hre
      linarith [hz.2, hw.1]
    · exact h0
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h0
      simp only [Int.cast_zero, zero_mul, add_zero] at hre
      linarith [hz.1, hw.2]
  exact ⟨rfl, by simpa using hm'⟩

/-- The exponential is continuous. -/
theorem continuous_sideExp (n k : ℕ) : Continuous (sideExp n k) :=
  continuous_exp.comp (by fun_prop)

/-- The exponential is open. -/
theorem isOpenMap_sideExp {n : ℕ} (hn : n ≠ 0) (k : ℕ) : IsOpenMap (sideExp n k) :=
  have hπ : ((2 * π / n : ℝ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 (div_ne_zero Real.two_pi_pos.ne' (Nat.cast_ne_zero.2 hn)))
        I_ne_zero
  isOpenMap_exp.comp ((Homeomorph.mulLeft₀ _ hπ).isOpenMap.comp
    (Homeomorph.addLeft (k : ℂ)).isOpenMap)

/-- The homeomorphism of the plane that carries the lower half strip to the upper and restricts to
`turnParam` on the segment. -/
noncomputable def turnPlane : Bool → ℂ ≃ₜ ℂ
  | true => (Homeomorph.neg ℂ).trans (Homeomorph.addLeft 1)
  | false => conjCLE.toHomeomorph

/-- On the reversed side it is a half turn about the middle. -/
theorem turnPlane_true_apply (z : ℂ) : turnPlane true z = 1 - z := by
  simp [turnPlane, sub_eq_add_neg]

/-- On the kept side it is the conjugation. -/
theorem turnPlane_false_apply (z : ℂ) : turnPlane false z = conj z :=
  rfl

/-- It reverses the imaginary part. -/
theorem im_turnPlane (b : Bool) (z : ℂ) : (turnPlane b z).im = -z.im := by
  cases b <;> simp [turnPlane_true_apply, turnPlane_false_apply]

/-- It keeps the strip. -/
theorem turnPlane_mem_strip {b : Bool} {z : ℂ} : turnPlane b z ∈ strip ↔ z ∈ strip := by
  cases b <;> simp [turnPlane_true_apply, turnPlane_false_apply, strip, and_comm]

/-- On the segment it is `turnParam`. -/
theorem turnPlane_ofReal (b : Bool) (t : ℝ) : turnPlane b t = (turnParam b t : ℝ) := by
  cases b <;> simp [turnPlane_true_apply, turnPlane_false_apply, turnParam]

variable {X : Type} [TopologicalSpace X] {ι : Type} {P : PolygonPresentation X ι}
  {κ : Set ι}

/-- A polygon has some sides. -/
theorem sides_ne_zero (P : PolygonPresentation X ι) (i : ι) : P.sides i ≠ 0 := by
  have := P.two_le i
  omega

/-- A point of the union lies on a side in the segment, or is inside a polygon. -/
theorem carrierPolygon_eq_point (s : P.Side) (hs : s.1 ∈ κ) {z : ℂ} (hz : z.im = 0) :
    (carrierPolygon P κ ⟨s.1, hs⟩ (sideExp (P.sides s.1) s.2 z) : X) = P.point s z.re := by
  rw [show z = (z.re : ℂ) from Complex.ext (by simp) (by simp [hz]), sideExp_ofReal,
    coe_carrierPolygon _ (rim_mem_closedBall _ _), PolygonPresentation.point]
  simp

/-- The two halves agree on the segment. -/
theorem carrierPolygon_turn_eq (s : P.Side) (hs : s.1 ∈ κ) (hp : (P.partner s).1 ∈ κ) {z : ℂ}
    (hz : z ∈ strip) (him : z.im = 0) :
    carrierPolygon P κ ⟨s.1, hs⟩ (sideExp (P.sides s.1) s.2 z) =
      carrierPolygon P κ ⟨(P.partner s).1, hp⟩
        (sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z)) := by
  have hre : turnPlane (P.flipped s) z = (turnParam (P.flipped s) z.re : ℝ) := by
    rw [← turnPlane_ofReal]
    exact congrArg _ (Complex.ext (by simp) (by simp [him]))
  apply Subtype.ext
  rw [carrierPolygon_eq_point s hs him, carrierPolygon_eq_point _ hp (by simp [hre]), hre,
    ofReal_re]
  exact P.point_partner s ⟨hz.1.le, hz.2.le⟩

variable [Finite ι] [T2Space X]

omit [Finite ι] [T2Space X] in
/-- What has the image of a point read along a side is that point or its mate across the side. -/
theorem eq_of_map_eq_sideExp (s : P.Side) {z : ℂ} (hz : z ∈ strip) (him : 0 ≤ z.im) {j : ι}
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1)
    (h : P.map j w = P.map s.1 (sideExp (P.sides s.1) s.2 z)) :
    (j = s.1 ∧ w = sideExp (P.sides s.1) s.2 z) ∨
      (z.im = 0 ∧ j = (P.partner s).1 ∧
        w = sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z)) := by
  rcases him.eq_or_lt with h0 | h0
  · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
    have ht : z.re ∈ Ioo (0 : ℝ) 1 := hz
    rw [hzr, sideExp_ofReal] at h
    rcases P.side_inj s _ ht j w hw h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [hzr, sideExp_ofReal, h2]⟩
    · exact Or.inr ⟨h0.symm, h1, by rw [hzr, turnPlane_ofReal, sideExp_ofReal, h2]⟩
  · exact Or.inl (P.interior_inj _ _ ((sideExp_mem_ball (sides_ne_zero P _)).2 h0) j w hw h)

omit [Finite ι] [T2Space X] in
/-- A map that reads the two polygons at a side on the two halves of the strip is injective
there. -/
theorem injOn_strip_of_halves (s : P.Side) {H : ℂ → carrier P κ}
    (hval : ∀ z ∈ strip, 0 ≤ z.im → (H z : X) = P.map s.1 (sideExp (P.sides s.1) s.2 z))
    (hval' : ∀ z ∈ strip, z.im ≤ 0 → (H z : X) = P.map (P.partner s).1
      (sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z))) :
    InjOn H strip := by
  classical
  have hn := sides_ne_zero P
  have hexp : ∀ {z w : ℂ}, z ∈ strip → w ∈ strip →
      sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z) =
        sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) w) → z = w :=
    fun {z w} hz hw h => (turnPlane _).injective
      (sideExp_inj (P.partner s).2.2 (P.partner s).2.2 (turnPlane_mem_strip.2 hz)
        (turnPlane_mem_strip.2 hw) h).2
  have hcross : ∀ {z w : ℂ}, z ∈ strip → w ∈ strip → (P.partner s).1 = s.1 →
      sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) w) =
        sideExp (P.sides s.1) s.2 z → False := by
    intro z w hz hw hi he
    refine P.partner_ne s ?_
    generalize hq : P.partner s = q at hi he
    obtain ⟨i, k⟩ := s
    obtain ⟨j, l⟩ := q
    subst hi
    exact congrArg (Sigma.mk _) (Fin.ext (sideExp_inj l.2 k.2 (turnPlane_mem_strip.2 hw) hz he).1)
  have key : ∀ z ∈ strip, ∀ w ∈ strip, 0 ≤ z.im → H z = H w → z = w := by
    intro z hz w hw him h
    have h' := congrArg Subtype.val h
    rw [hval z hz him] at h'
    by_cases hwi : 0 ≤ w.im
    · rw [hval w hw hwi] at h'
      rcases eq_of_map_eq_sideExp s hz him ((sideExp_mem_closedBall (hn _)).2 hwi) h'.symm with
        ⟨-, h2⟩ | ⟨-, h1, h2⟩
      · exact (sideExp_inj s.2.2 s.2.2 hw hz h2).2.symm
      · exact (hcross hw hz h1.symm h2.symm).elim
    · rw [hval' w hw (not_le.1 hwi).le] at h'
      rcases eq_of_map_eq_sideExp s hz him ((sideExp_mem_closedBall (hn _)).2
          (by rw [im_turnPlane]; linarith [not_le.1 hwi])) h'.symm with ⟨h1, h2⟩ | ⟨-, -, h2⟩
      · exact (hcross hz hw h1 h2).elim
      · exact (hexp hw hz h2).symm
  intro z hz w hw h
  by_cases hzi : 0 ≤ z.im
  · exact key z hz w hw hzi h
  by_cases hwi : 0 ≤ w.im
  · exact (key w hw z hz hwi h.symm).symm
  have h' := congrArg Subtype.val h
  rw [hval' z hz (not_le.1 hzi).le, hval' w hw (not_le.1 hwi).le] at h'
  have hb : sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z) ∈
      ball (0 : ℂ) 1 :=
    (sideExp_mem_ball (hn _)).2 (by rw [im_turnPlane]; linarith [not_le.1 hzi])
  exact (hexp hw hz (P.interior_inj _ _ hb _ _ ((sideExp_mem_closedBall (hn _)).2
    (by rw [im_turnPlane]; linarith [not_le.1 hwi])) h'.symm).2).symm

/-- **The chart across a glued side.** -/
theorem exists_sideChart (s : P.Side) (hs : s.1 ∈ κ) (hp : (P.partner s).1 ∈ κ) :
    ∃ e : OpenPartialHomeomorph ℂ (carrier P κ), e.source = strip ∧
      (∀ z ∈ strip, 0 ≤ z.im →
        e z = carrierPolygon P κ ⟨s.1, hs⟩ (sideExp (P.sides s.1) s.2 z)) ∧
      ∀ z ∈ strip, z.im ≤ 0 → e z = carrierPolygon P κ ⟨(P.partner s).1, hp⟩
        (sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z)) := by
  classical
  set G : ℂ → carrier P κ := fun z => carrierPolygon P κ ⟨s.1, hs⟩ (sideExp (P.sides s.1) s.2 z)
    with hG
  set G' : ℂ → carrier P κ := fun z => carrierPolygon P κ ⟨(P.partner s).1, hp⟩
    (sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z)) with hG'
  set H : ℂ → carrier P κ := fun z => if 0 ≤ z.im then G z else G' z with hH
  have hn := sides_ne_zero P
  have hup : ∀ z ∈ strip, 0 ≤ z.im → H z = G z := fun z _ h => if_pos h
  have hlo : ∀ z ∈ strip, z.im ≤ 0 → H z = G' z := fun z hz h => by
    rcases h.eq_or_lt with h0 | h0
    · rw [hup z hz h0.ge]
      exact carrierPolygon_turn_eq s hs hp hz h0
    · exact if_neg (not_le.2 h0)
  have hval : ∀ z ∈ strip, 0 ≤ z.im →
      (H z : X) = P.map s.1 (sideExp (P.sides s.1) s.2 z) := fun z hz h => by
    rw [hup z hz h, hG, coe_carrierPolygon _ ((sideExp_mem_closedBall (hn _)).2 h)]
  have hval' : ∀ z ∈ strip, z.im ≤ 0 → (H z : X) = P.map (P.partner s).1
      (sideExp (P.sides (P.partner s).1) (P.partner s).2 (turnPlane (P.flipped s) z)) :=
    fun z hz h => by
      rw [hlo z hz h, hG', coe_carrierPolygon _ ((sideExp_mem_closedBall (hn _)).2
        (by rw [im_turnPlane]; linarith))]
  have hinj : InjOn H strip := injOn_strip_of_halves s hval hval'
  -- continuity
  have hcG : ContinuousOn G {z | 0 ≤ z.im} :=
    (continuousOn_carrierPolygon _).comp (continuous_sideExp _ _).continuousOn
      fun z hz => (sideExp_mem_closedBall (hn _)).2 hz
  have hcG' : ContinuousOn G' {z | z.im ≤ 0} :=
    (continuousOn_carrierPolygon _).comp
      ((continuous_sideExp _ _).comp (turnPlane _).continuous).continuousOn
      fun z hz => (sideExp_mem_closedBall (hn _)).2 (by
        rw [im_turnPlane]; simp only [mem_ofPred_eq] at hz; linarith)
  have hcH : ContinuousOn H strip := by
    have h1 : ContinuousOn H (strip ∩ {z | 0 ≤ z.im}) :=
      (hcG.mono inter_subset_right).congr fun z hz => hup z hz.1 hz.2
    have h2 : ContinuousOn H (strip ∩ {z | z.im ≤ 0}) :=
      (hcG'.mono inter_subset_right).congr fun z hz => hlo z hz.1 hz.2
    intro z hz
    have h12 : strip = strip ∩ {z | 0 ≤ z.im} ∪ strip ∩ {z | z.im ≤ 0} := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun w _ => le_total 0 w.im).symm
    rw [h12]
    by_cases hu : 0 ≤ z.im
    · by_cases hl : z.im ≤ 0
      · exact (h1 z ⟨hz, hu⟩).union (h2 z ⟨hz, hl⟩)
      · exact (h1 z ⟨hz, hu⟩).union ((continuousWithinAt_of_notMem_closure fun h => hl
          ((isClosed_le continuous_im continuous_const).closure_subset_iff.2 inter_subset_right h)))
    · exact (continuousWithinAt_of_notMem_closure fun h => hu
          ((isClosed_le continuous_const continuous_im).closure_subset_iff.2 inter_subset_right h))
        |>.union (h2 z ⟨hz, (not_le.1 hu).le⟩)
  -- openness
  have hopen : ∀ V ⊆ strip, IsOpen V → IsOpen (H '' V) := by
    intro V hV hVo
    refine isOpen_of_preimages fun i => ⟨
      (if i.1 = s.1 then sideExp (P.sides s.1) s.2 '' V else ∅) ∪
      (if i.1 = (P.partner s).1 then sideExp (P.sides (P.partner s).1) (P.partner s).2 ''
        (turnPlane (P.flipped s) '' V) else ∅), ?_, fun w hw => ⟨?_, ?_⟩⟩
    · refine IsOpen.union ?_ ?_ <;> split_ifs
      · exact isOpenMap_sideExp (hn _) _ _ hVo
      · exact isOpen_empty
      · exact isOpenMap_sideExp (hn _) _ _ ((turnPlane _).isOpenMap _ hVo)
      · exact isOpen_empty
    · rintro ⟨z, hz, h⟩
      have h' := congrArg Subtype.val h
      rw [coe_carrierPolygon _ hw] at h'
      by_cases him : 0 ≤ z.im
      · rw [hval z (hV hz) him] at h'
        rcases eq_of_map_eq_sideExp s (hV hz) him hw h'.symm with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
        · exact Or.inl (by rw [if_pos h1]; exact ⟨z, hz, h2.symm⟩)
        · exact Or.inr (by rw [if_pos h1]; exact ⟨_, ⟨z, hz, rfl⟩, h2.symm⟩)
      · rw [hval' z (hV hz) (not_le.1 him).le] at h'
        obtain ⟨h1, h2⟩ := P.interior_inj _ _ ((sideExp_mem_ball (hn _)).2
          (by rw [im_turnPlane]; linarith [not_le.1 him])) i.1 w hw h'.symm
        exact Or.inr (by rw [if_pos h1]; exact ⟨_, ⟨z, hz, rfl⟩, h2.symm⟩)
    · rintro (h | h)
      · split_ifs at h with hi
        swap; · exact absurd h (notMem_empty w)
        obtain ⟨z, hz, rfl⟩ := h
        refine ⟨z, hz, ?_⟩
        rw [hup z (hV hz) ((sideExp_mem_closedBall (hn _)).1 hw),
          show i = ⟨s.1, hs⟩ from Subtype.ext hi]
      · split_ifs at h with hi
        swap; · exact absurd h (notMem_empty w)
        obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h
        refine ⟨z, hz, ?_⟩
        have := (sideExp_mem_closedBall (hn _)).1 hw
        rw [im_turnPlane] at this
        rw [hlo z (hV hz) (by linarith),
          show i = ⟨(P.partner s).1, hp⟩ from Subtype.ext hi]
  have hmap : IsOpenMap (strip.domRestrict H) := fun U hU => by
    rw [domRestrict_eq, image_comp]
    exact hopen _ (Subtype.coe_image_subset _ _) (isOpen_strip.isOpenMap_subtype_val _ hU)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hcH hmap isOpen_strip,
    rfl, hup, hlo⟩

/-- **A side without partner in the union lies in the boundary.** -/
theorem point_mem_boundary_of_free (s : P.Side) (hs : s.1 ∈ κ) (hp : (P.partner s).1 ∉ κ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    carrierPolygon P κ ⟨s.1, hs⟩ (rim (P.sides s.1) (s.2 + t)) ∈
      TopManifold.boundary 2 (carrier P κ) := by
  classical
  have hn := sides_ne_zero P
  let c : EuclideanHalfSpace 2 → ℂ := fun y => Complex.equivRealProdCLM.symm (y.1 1, y.1 0)
  have hc_re : ∀ y, (c y).re = y.1 1 := fun y => rfl
  have hc_im : ∀ y, (c y).im = y.1 0 := fun y => rfl
  have hcc : Continuous c := Complex.equivRealProdCLM.symm.continuous.comp
    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).prodMk
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
  have hci : Function.Injective c := fun y y' h => by
    refine EuclideanHalfSpace.ext y y' ?_
    ext j
    fin_cases j
    · exact (hc_im y).symm.trans ((congrArg Complex.im h).trans (hc_im y'))
    · exact (hc_re y).symm.trans ((congrArg Complex.re h).trans (hc_re y'))
  set W : Set (EuclideanHalfSpace 2) := c ⁻¹' strip
  set H : EuclideanHalfSpace 2 → carrier P κ :=
    fun y => carrierPolygon P κ ⟨s.1, hs⟩ (sideExp (P.sides s.1) s.2 (c y))
  have hdisc : ∀ y, sideExp (P.sides s.1) s.2 (c y) ∈ closedBall (0 : ℂ) 1 := fun y =>
    (sideExp_mem_closedBall (hn _)).2 (by rw [hc_im]; exact y.2)
  have hfib : ∀ y ∈ W, ∀ i : κ, ∀ w ∈ closedBall (0 : ℂ) 1, carrierPolygon P κ i w = H y →
      i.1 = s.1 ∧ w = sideExp (P.sides s.1) s.2 (c y) := by
    intro y hy i w hw h
    have h' := congrArg Subtype.val h
    rw [coe_carrierPolygon _ hw, coe_carrierPolygon _ (hdisc y)] at h'
    rcases eq_of_map_eq_sideExp s hy (by rw [hc_im]; exact y.2) hw h' with h'' | ⟨-, h1, -⟩
    · exact h''
    · exact (hp (h1 ▸ i.2)).elim
  have hinj : InjOn H W := fun y hy y' hy' h =>
    hci (sideExp_inj s.2.2 s.2.2 hy hy' (hfib y' hy' _ _ (hdisc y) h).2).2
  have hcH : ContinuousOn H W := ((continuousOn_carrierPolygon _).comp_continuous
    ((continuous_sideExp _ _).comp hcc) hdisc).continuousOn
  have hWo : IsOpen W := isOpen_strip.preimage hcc
  have hopen : ∀ V ⊆ W, IsOpen V → IsOpen (H '' V) := by
    intro V hV hVo
    obtain ⟨V₀, hV₀, rfl⟩ := isOpen_induced_iff.1 hVo
    let d : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => !₂[z.im, z.re]
    have hdc : Continuous d :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop)
    have hdy : ∀ y, d (c y) = y.1 := fun y => by
      ext j
      fin_cases j
      · exact hc_im y
      · exact hc_re y
    refine isOpen_of_preimages fun i => ⟨if i.1 = s.1 then
      sideExp (P.sides s.1) s.2 '' (d ⁻¹' V₀ ∩ strip) else ∅, ?_, fun w hw => ⟨?_, ?_⟩⟩
    · split_ifs
      · exact isOpenMap_sideExp (hn _) _ _ ((hV₀.preimage hdc).inter isOpen_strip)
      · exact isOpen_empty
    · rintro ⟨y, hy, h⟩
      obtain ⟨h1, rfl⟩ := hfib y (hV hy) i w hw h.symm
      rw [if_pos h1]
      refine ⟨c y, ⟨?_, hV hy⟩, rfl⟩
      rw [mem_preimage, hdy]
      exact hy
    · intro h
      split_ifs at h with hi
      swap; · exact absurd h (notMem_empty w)
      obtain ⟨z, ⟨hz, hzs⟩, rfl⟩ := h
      have him := (sideExp_mem_closedBall (hn _)).1 hw
      refine ⟨⟨d z, by simpa [d] using him⟩, hz, ?_⟩
      change carrierPolygon P κ ⟨s.1, hs⟩ (sideExp _ _ (c ⟨d z, _⟩)) = _
      rw [show c ⟨d z, _⟩ = z from Complex.ext rfl rfl, show i = ⟨s.1, hs⟩ from Subtype.ext hi]
  have hmap : IsOpenMap (W.domRestrict H) := fun U hU => by
    rw [domRestrict_eq, image_comp]
    exact hopen _ (Subtype.coe_image_subset _ _) (hWo.isOpenMap_subtype_val _ hU)
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv hcH hmap hWo
  let y : EuclideanHalfSpace 2 := ⟨!₂[0, t], by simp⟩
  have hy : y ∈ W := by
    change 0 < (c y).re ∧ (c y).re < 1
    exact ht
  have hyv : H y = carrierPolygon P κ ⟨s.1, hs⟩ (rim (P.sides s.1) (s.2 + t)) := by
    rw [← sideExp_ofReal]
    exact congrArg (fun z => carrierPolygon P κ ⟨s.1, hs⟩ (sideExp (P.sides s.1) s.2 z))
      (Complex.ext rfl rfl)
  refine ⟨e.symm, ?_, ?_⟩
  · rw [← hyv]
    exact mem_image_of_mem H hy
  · rw [← hyv, show H y = e y from rfl, e.left_inv hy]
    rfl

end NormalSurfaces
