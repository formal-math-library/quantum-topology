/-
The banded graph of two loops and a stick in the plane without two points.
-/
import Canon.Lemmas.Skein.RingGraph
import Canon.Lemmas.Skein.TwicePuncturedPlane
import Canon.Skein.StripGraph

/-!
# Two loops and a stick

The rectangle `[-5, 5] × [0, 3]` without two triangular holes is cut into five pieces: a cell
over each hole, a strip under each hole, and the middle.  This is a banded graph with two
vertices, two loops and a stick, in the plane without a point in each hole.

## Main results

* `Skein.LollipopTwoGraph.graph`: the banded graph.
* `Skein.LollipopTwoGraph.support_graph`: its discs and strips make the rectangle without the
  holes.
-/

open scoped Manifold ContDiff
open Set Skein.TwicePuncturedPlane
open Skein.RingGraph (sign)

noncomputable section

namespace Skein.LollipopTwoGraph

/-- The height of the lower boundary of a cell, by the distance to the middle. -/
def tent (u : ℝ) : ℝ := max 0 (2 - |u - 3|)

/-- The tent is no higher than `2`. -/
theorem tent_le_two (u : ℝ) : tent u ≤ 2 :=
  max_le zero_le_two (by linarith [abs_nonneg (u - 3)])

/-- The cell over a hole, on the left or on the right. -/
def cell (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | sign b * x 0 ∈ Icc (1 / 2 : ℝ) 5 ∧ x 1 ∈ Icc (tent (sign b * x 0)) 3}

/-- The square of a sign. -/
theorem sign_mul_sign (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

/-- The first coordinate of a centre, seen from the middle. -/
theorem sign_mul_centre (b : Bool) : sign b * centre b 0 = 3 ∧ centre b 1 = 4 / 3 := by
  cases b <;> simp [TwicePuncturedPlane.centre, sign]

/-- The hole, seen from the middle. -/
theorem mem_hole_iff_sign (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ hole b ↔ 1 < x 1 ∧ x 1 < 2 - |sign b * x 0 - 3| := by
  have : |x 0 - if b then 3 else -3| = |sign b * x 0 - 3| := by
    cases b
    · rw [← abs_neg (sign false * x 0 - 3)]
      congr 1
      simp [sign]
      ring
    · simp [sign]
  rw [mem_hole_iff, this]

/-- The straightening of a cell into a box. -/
def straighten (b : Bool) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[sign b * x 0, (x 1 - tent (sign b * x 0)) / (3 - tent (sign b * x 0))]
  invFun x := !₂[sign b * x 0, tent (x 0) + x 1 * (3 - tent (x 0))]
  left_inv x := by
    have h : 3 - tent (sign b * x 0) ≠ 0 := by linarith [tent_le_two (sign b * x 0)]
    ext i
    fin_cases i
    · simp [← mul_assoc, sign_mul_sign]
    · simp [div_mul_cancel₀ _ h]
  right_inv x := by
    have h : 3 - tent (x 0) ≠ 0 := by linarith [tent_le_two (x 0)]
    ext i
    fin_cases i
    · simp [← mul_assoc, sign_mul_sign]
    · simp [← mul_assoc, sign_mul_sign, mul_div_assoc, div_self h]
  continuous_toFun := by
    have ht : Continuous tent := by unfold tent; fun_prop
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · simp; fun_prop
    · simp
      exact Continuous.div (by fun_prop) (by fun_prop) fun x => by
        linarith [tent_le_two (sign b * x 0)]
  continuous_invFun := by
    have ht : Continuous tent := by unfold tent; fun_prop
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- A cell is a closed disc. -/
theorem cell_homeomorph (b : Bool) :
    Nonempty (cell b ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨e⟩ := LadderGraph.box_homeomorph (a₀ := 1 / 2) (a₁ := 5) (b₀ := 0) (b₁ := 1)
    (by norm_num) one_pos
  have h : straighten b '' cell b = LadderGraph.box (1 / 2) 5 0 1 := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    have h0 : sign b * (sign b * x 0) = x 0 := by rw [← mul_assoc, sign_mul_sign, one_mul]
    have hpos : 0 < 3 - tent (x 0) := by linarith [tent_le_two (x 0)]
    simp [straighten, cell, LadderGraph.box, h0]
    intro _ _
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith
  exact ⟨((straighten b).image _).trans ((Homeomorph.setCongr h).trans e)⟩

/-- The cells lie in the region. -/
theorem cell_subset_region (b : Bool) : cell b ⊆ region := fun x hx => by
  obtain ⟨⟨h₁, h₂⟩, h₃, -⟩ := hx
  have hne : ∀ c, x ≠ centre c := fun c he => by
    obtain ⟨c₀, c₁⟩ := sign_mul_centre c
    subst he
    cases b <;> cases c <;>
      first
        | (norm_num [sign, TwicePuncturedPlane.centre] at h₁; done)
        | norm_num [sign, tent, TwicePuncturedPlane.centre] at h₃
  exact mem_region_iff.2 ⟨hne false, hne true⟩

/-- The height across a loop. -/
def height (s : ℝ) : ℝ := (1 + s) / 2 + (1 - s ^ 2) / 5

/-- The heights stay below the centres of the holes. -/
theorem height_le (s : ℝ) : height s ≤ 81 / 80 := by
  rw [height]; nlinarith [sq_nonneg (4 * s - 5)]

/-- The height is injective between `-1` and `1`. -/
theorem height_injOn : InjOn height (Icc (-1) 1) := fun s hs s' hs' h => by
  have : (s - s') * (5 / 2 - (s + s')) = 0 := by
    simp only [height] at h; linear_combination 5 * h
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith [hs.2, hs'.2]

/-- The heights of the parameters in `[-1, 1]` are those between `0` and `1`. -/
theorem image_height : height '' Icc (-1) 1 = Icc 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, ⟨h₁, h₂⟩, rfl⟩
    constructor <;> rw [height] <;> nlinarith
  · have hc : Continuous height := by unfold height; fun_prop
    simpa [height] using intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn

/-- A loop in the plane: the trapezoid under a hole. -/
def loopPlane (b : Bool) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (sign b * (3 + (2 * q.1 - 1) * (2 - height q.2))) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    height q.2 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The coordinates on a loop. -/
theorem loopPlane_apply (b : Bool) (q : ℝ × ℝ) :
    sign b * loopPlane b q 0 = 3 + (2 * q.1 - 1) * (2 - height q.2) ∧
      loopPlane b q 1 = height q.2 := by
  simp [loopPlane, ← mul_assoc, sign_mul_sign]

/-- The stick in the plane: the middle of the rectangle. -/
def stickPlane (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (RingGraph.radius (2 * q.1 - 1) - 2) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (3 * (1 + q.2) / 2) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- The coordinates on the stick. -/
theorem stickPlane_apply (q : ℝ × ℝ) :
    stickPlane q 0 = RingGraph.radius (2 * q.1 - 1) - 2 ∧
      stickPlane q 1 = 3 * (1 + q.2) / 2 := by
  simp [stickPlane]

/-- The loop in the region. -/
def loopStrip (b : Bool) (q : ℝ × ℝ) : region :=
  ⟨loopPlane b q, by
    have h : ∀ c, loopPlane b q ≠ centre c := fun c he => by
      have := (loopPlane_apply b q).2
      rw [he, (sign_mul_centre c).2] at this
      linarith [height_le q.2]
    exact mem_region_iff.2 ⟨h false, h true⟩⟩

/-- The stick in the region. -/
def stick (q : ℝ × ℝ) : region :=
  ⟨stickPlane q, by
    have h : ∀ c, stickPlane q ≠ centre c := fun c he => by
      have := (stickPlane_apply q).1
      rw [he] at this
      obtain ⟨h₁, h₂⟩ := RingGraph.radius_mem_Ioo (2 * q.1 - 1)
      cases c <;> simp [TwicePuncturedPlane.centre] at this <;> linarith
    exact mem_region_iff.2 ⟨h false, h true⟩⟩

/-- The three strips: the two loops and the stick. -/
def strip : Fin 3 → ℝ × ℝ → region
  | 0 => loopStrip false
  | 1 => loopStrip true
  | 2 => stick

/-- A map to the region which is an immersion in the plane is an immersion. -/
theorem mfderivWithin_injective_of_val {f : ℝ × ℝ → region}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hinj : Function.Injective (fderiv ℝ (fun p => (f p : EuclideanSpace ℝ (Fin 2))) q)) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
    ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q := (hf q).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : region → _) (f q) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [mfderivWithin_eq_mfderiv hu hd]
  refine Function.Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : region → _) _) ?_
  rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp q hval hd]
  show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun p => (f p).1) q)
  rw [mfderiv_eq_fderiv]
  exact hinj

/-- The loops are smooth. -/
theorem contMDiff_loopStrip (b : Bool) : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (loopStrip b) := by
  have h : ContDiff ℝ ∞ (loopPlane b) := by unfold loopPlane height; fun_prop
  exact fun q =>
    (ContMDiffWithinAt.subtypeVal_comp_iff region (loopStrip b) univ q).1 (h.contMDiff q)

/-- The stick is smooth. -/
theorem contMDiff_stick : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ stick := by
  have h : ContDiff ℝ ∞ stickPlane := by
    have hr : ContDiff ℝ ∞ RingGraph.radius :=
      contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
    exact (((hr.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)).sub
      contDiff_const).smul contDiff_const).add (((contDiff_const.mul
        (contDiff_const.add contDiff_snd)).div_const 2).smul contDiff_const)
  exact fun q => (ContMDiffWithinAt.subtypeVal_comp_iff region stick univ q).1 (h.contMDiff q)

/-- The loops are immersed. -/
theorem mfderivWithin_loopStrip_injective (b : Bool) :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (loopStrip b) (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  intro q hq
  refine mfderivWithin_injective_of_val (contMDiff_loopStrip b) hq ?_
  show Function.Injective (fderiv ℝ (loopPlane b) q)
  have hh : HasDerivAt height (1 / 2 - 2 / 5 * q.2) q.2 := by
    unfold height
    convert! (((hasDerivAt_id q.2).const_add 1).div_const 2).add
      (((hasDerivAt_pow 2 q.2).const_sub 1).div_const 5) using 1
    simp; ring
  have hy := hh.comp_hasFDerivAt q (hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hx := ((((hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 2).sub_const
    1).mul (hy.const_sub 2)).const_add 3 |>.const_mul (sign b)
  have hder : fderiv ℝ (loopPlane b) q = _ :=
    ((hx.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hy.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))).fderiv
  rw [hder]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
  have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
  simp at e₀ e₁
  have h' : (1 / 2 : ℝ) - 2 / 5 * q.2 ≠ 0 := by linarith [hq.2.2]
  have hpos : 2 - height q.2 ≠ 0 := by linarith [height_le q.2]
  have hv2 : v.2 = 0 := by rcases e₁ with h | h <;> [exact absurd (by linarith) h'; exact h]
  have hs : sign b ≠ 0 := by cases b <;> simp [sign]
  refine Prod.ext ?_ hv2
  simp [hv2, hs, hpos] at e₀
  exact e₀

/-- The stick is immersed. -/
theorem mfderivWithin_stick_injective :
    ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) stick (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  intro q hq
  refine mfderivWithin_injective_of_val contMDiff_stick hq ?_
  show Function.Injective (fderiv ℝ stickPlane q)
  have hr : HasDerivAt RingGraph.radius (2 / Real.pi * (1 / (1 + (2 * q.1 - 1) ^ 2)))
      (2 * q.1 - 1) := ((Real.hasDerivAt_arctan _).const_mul (2 / Real.pi)).const_add 2
  have hx := (hr.comp_hasFDerivAt q
    (((hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul 2).sub_const 1)).sub_const 2
  have hy := (((hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_add
    (1 : ℝ)).const_mul 3).mul_const (2 : ℝ)⁻¹
  have hder : fderiv ℝ stickPlane q = _ :=
    ((hx.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hy.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))).fderiv
  rw [hder]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
  have e₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
  simp at e₀ e₁
  have hk : 2 / Real.pi * (1 / (1 + (2 * q.1 - 1) ^ 2)) ≠ 0 := by positivity
  refine Prod.ext ?_ e₁
  simpa [hk, Real.pi_ne_zero,
    show (1 + (2 * q.1 - 1) ^ 2) ≠ 0 by positivity] using e₀

/-- On the square a loop lies on its side, outside the middle. -/
theorem one_le_loop (b : Bool) {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    1 ≤ sign b * loopPlane b q 0 ∧ sign b * loopPlane b q 0 ≤ 5 := by
  obtain ⟨h₁, h₂⟩ := image_height ▸ mem_image_of_mem height hq.2
  rw [(loopPlane_apply b q).1]
  constructor <;> nlinarith [hq.1.1, hq.1.2]

/-- On the square the stick stays in the middle. -/
theorem abs_stick_le {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    |stickPlane q 0| ≤ 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := RingGraph.image_radius ▸
    mem_image_of_mem RingGraph.radius (show 2 * q.1 - 1 ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
  rw [(stickPlane_apply q).1, abs_le]
  constructor <;> linarith

/-- Two points of strips are equal only with equal edges and parameters. -/
theorem strip_eq {e e' : Fin 3} {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : strip e q = strip e' q') : e = e' ∧ q = q' := by
  have hl : ∀ b, loopPlane b q = loopPlane b q' → q = q' := fun b hb => by
    have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hb
    have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => sign b * x 0) hb
    simp only [(loopPlane_apply b q).1, (loopPlane_apply b q').1] at h₀
    simp only [(loopPlane_apply b q).2, (loopPlane_apply b q').2] at h₁
    have hs := height_injOn hq.2 hq'.2 h₁
    rw [hs] at h₀
    have hpos : 2 - height q'.2 ≠ 0 := by linarith [height_le q'.2]
    exact Prod.ext (by linarith [mul_right_cancel₀ hpos (add_left_cancel h₀)]) hs
  have hm : stickPlane q = stickPlane q' → q = q' := fun hb => by
    have h₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hb
    have h₀ := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hb
    simp only [(stickPlane_apply q).1, (stickPlane_apply q').1] at h₀
    simp only [(stickPlane_apply q).2, (stickPlane_apply q').2] at h₁
    have := RingGraph.radius_strictMono.injective (sub_left_injective h₀)
    exact Prod.ext (by linarith) (by linarith)
  have hv : (strip e q : EuclideanSpace ℝ (Fin 2)) = strip e' q' := congrArg Subtype.val h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
  have a₁ := one_le_loop false hq
  have a₂ := one_le_loop true hq
  have a₃ := abs_le.1 (abs_stick_le hq)
  have c₁ := one_le_loop false hq'
  have c₂ := one_le_loop true hq'
  have c₃ := abs_le.1 (abs_stick_le hq')
  simp [sign] at a₁ a₂ c₁ c₂
  fin_cases e <;> fin_cases e' <;>
    first
      | exact ⟨rfl, hl _ hv⟩
      | exact ⟨rfl, hm hv⟩
      | (simp [strip, loopStrip, stick] at h0; linarith)

/-- A loop meets a cell exactly in its two ends, and only the cell on its side. -/
theorem loop_inter_cell (b c : Bool) :
    loopStrip b '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ((↑) ⁻¹' cell c) =
      {x | b = c ∧ ∃ e : Bool, ∃ s ∈ Icc (-1 : ℝ) 1,
        loopStrip b (if e then 1 else 0, s) = x} := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hx⟩
    obtain ⟨⟨hu₁, hu₂⟩, hy, -⟩ : loopPlane b q ∈ cell c := hx
    have hbc : b = c := by
      by_contra hne
      have := one_le_loop b hq
      cases b <;> cases c <;> simp [sign] at hne this hu₁ <;> linarith
    subst hbc
    refine ⟨rfl, ?_⟩
    rw [(loopPlane_apply b q).1, (loopPlane_apply b q).2] at hy
    have hy' : 2 - |(2 * q.1 - 1) * (2 - height q.2)| ≤ height q.2 := by
      simpa [tent] using (max_le_iff.1 hy).2
    have hpos : 0 < 2 - height q.2 := by linarith [height_le q.2]
    rw [abs_mul, abs_of_pos hpos] at hy'
    have habs : 1 ≤ |2 * q.1 - 1| := by
      by_contra hlt
      nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) hpos]
    rcases le_abs.1 habs with h | h
    · exact ⟨true, q.2, hq.2, congrArg _ (Prod.ext (by simp; linarith [hq.1.2]) rfl)⟩
    · exact ⟨false, q.2, hq.2, congrArg _ (Prod.ext (by simp; linarith [hq.1.1]) rfl)⟩
  · rintro ⟨rfl, e, s, hs, rfl⟩
    have hq : ((if e then 1 else 0 : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨by cases e <;> simp, hs⟩
    refine ⟨mem_image_of_mem _ hq, ?_⟩
    obtain ⟨h₁, h₂⟩ := image_height ▸ mem_image_of_mem height hs
    have hu := one_le_loop b hq
    refine ⟨⟨le_trans (by norm_num) hu.1, hu.2⟩, ?_⟩
    show loopPlane b _ 1 ∈ Icc (tent (sign b * loopPlane b _ 0)) 3
    rw [(loopPlane_apply b _).1, (loopPlane_apply b _).2]
    refine ⟨max_le h₁ ?_, by linarith⟩
    have : |(2 * (if e then 1 else 0 : ℝ) - 1) * (2 - height s)| = 2 - height s := by
      rw [abs_mul, abs_of_pos (show 0 < 2 - height s by linarith)]
      cases e <;> norm_num
    dsimp only
    rw [add_sub_cancel_left, this]
    linarith

/-- The stick meets each cell exactly in its end there. -/
theorem stick_inter_cell (c : Bool) :
    stick '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ ((↑) ⁻¹' cell c) =
      {x | ∃ s ∈ Icc (-1 : ℝ) 1, stick (if c then 1 else 0, s) = x} := by
  have hend : RingGraph.radius 1 = 5 / 2 ∧ RingGraph.radius (-1) = 3 / 2 := by
    simp [RingGraph.radius, Real.arctan_one, Real.arctan_neg]
    constructor <;> field_simp <;> ring
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hx⟩
    obtain ⟨⟨hu, -⟩, -⟩ : stickPlane q ∈ cell c := hx
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_stick_le hq)
    refine ⟨q.2, hq.2, congrArg _ (Prod.ext ?_ rfl)⟩
    have h := (stickPlane_apply q).1
    cases c <;> simp [sign] at hu ⊢
    · have := RingGraph.radius_strictMono.injective
        (show RingGraph.radius (2 * q.1 - 1) = RingGraph.radius (-1) by linarith [hend.2])
      linarith
    · have := RingGraph.radius_strictMono.injective
        (show RingGraph.radius (2 * q.1 - 1) = RingGraph.radius 1 by linarith [hend.1])
      linarith
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mem_image_of_mem _ ⟨by cases c <;> simp, hs⟩, ?_⟩
    show stickPlane _ ∈ cell c
    have hu : sign c * stickPlane (if c then 1 else 0, s) 0 = 1 / 2 := by
      rw [(stickPlane_apply _).1]
      cases c <;> norm_num [sign, hend.1, hend.2]
    refine ⟨by rw [hu]; norm_num, ?_⟩
    rw [hu, (stickPlane_apply _).2]
    exact ⟨by norm_num [tent]; linarith [hs.1], by linarith [hs.2]⟩

/-- The banded graph of two loops and a stick. -/
def graph : StripGraph region 2 3 where
  ends e b := if e = 0 ∨ (e = 2 ∧ b = false) then 0 else 1
  disc v := (↑) ⁻¹' cell (decide (v = 1))
  strip := strip
  valence_le := by decide
  disc_homeomorph v := by
    obtain ⟨e⟩ := cell_homeomorph (decide (v = 1))
    have hr : cell (decide (v = 1)) ⊆ range ((↑) : region → EuclideanSpace ℝ (Fin 2)) :=
      fun x hx => ⟨⟨x, cell_subset_region _ hx⟩, rfl⟩
    exact ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset hr))).trans e⟩
  disjoint_disc v w h := by
    rw [Set.disjoint_left]
    intro x hx hx'
    fin_cases v <;> fin_cases w <;> simp [cell, sign] at h hx hx' <;>
      linarith [hx.1.1, hx'.1.1]
  contMDiffOn_strip e := by
    fin_cases e
    · exact (contMDiff_loopStrip false).contMDiffOn
    · exact (contMDiff_loopStrip true).contMDiffOn
    · exact contMDiff_stick.contMDiffOn
  mfderivWithin_strip_injective e := by
    fin_cases e
    · exact mfderivWithin_loopStrip_injective false
    · exact mfderivWithin_loopStrip_injective true
    · exact mfderivWithin_stick_injective
  strip_injective _ _ _ hq _ hq' h := strip_eq hq hq' h
  strip_inter_disc e v := by
    fin_cases e <;> simp only [strip] <;>
      (first | rw [loop_inter_cell] | rw [stick_inter_cell]) <;> fin_cases v <;> simp

/-- The discs and strips make the rectangle without the holes. -/
theorem support_graph : graph.support = (↑) ⁻¹' holed := by
  have hsupp : ∀ x : region, x ∈ graph.support ↔ (∃ b, x.1 ∈ cell b) ∨
      (∃ b, ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, loopPlane b q = x.1) ∨
      ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, stickPlane q = x.1 := fun x => by
    constructor
    · rintro (hd | hs)
      · obtain ⟨v, hv⟩ := mem_iUnion.1 hd
        exact Or.inl ⟨_, hv⟩
      · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 hs
        fin_cases e
        · exact Or.inr (Or.inl ⟨false, q, hq, rfl⟩)
        · exact Or.inr (Or.inl ⟨true, q, hq, rfl⟩)
        · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)
    · rintro (⟨b, hb⟩ | ⟨b, q, hq, hp⟩ | ⟨q, hq, hp⟩)
      · exact Or.inl (mem_iUnion.2 ⟨if b then 1 else 0, by cases b <;> simpa [graph] using hb⟩)
      · cases b
        · exact Or.inr (mem_iUnion.2 ⟨0, q, hq, Subtype.ext hp⟩)
        · exact Or.inr (mem_iUnion.2 ⟨1, q, hq, Subtype.ext hp⟩)
      · exact Or.inr (mem_iUnion.2 ⟨2, q, hq, Subtype.ext hp⟩)
  ext x
  rw [hsupp, mem_preimage, holed, mem_sdiff, mem_union, mem_hole_iff_sign, mem_hole_iff_sign]
  have hL := abs_nonneg (sign false * x.1 0 - 3)
  have hR := abs_nonneg (sign true * x.1 0 - 3)
  have hL' := le_abs_self (sign false * x.1 0 - 3)
  have hR' := le_abs_self (sign true * x.1 0 - 3)
  have hL'' := neg_le_abs (sign false * x.1 0 - 3)
  have hR'' := neg_le_abs (sign true * x.1 0 - 3)
  simp only [sign, if_true, if_false, Bool.false_eq_true] at hL hR hL' hR' hL'' hR'' ⊢
  constructor
  · rintro (⟨b, ⟨hu₁, hu₂⟩, hy, hy'⟩ | ⟨b, q, hq, hp⟩ | ⟨q, hq, hp⟩)
    · have hy₀ := (le_max_left _ _).trans hy
      have hy₁ := (le_max_right _ _).trans hy
      cases b <;> simp [sign] at hu₁ hu₂ hy₁ hy₀ <;>
        refine ⟨⟨⟨?_, ?_⟩, hy₀, hy'⟩, ?_⟩ <;>
        first | linarith | (rintro (⟨_, _⟩ | ⟨_, _⟩) <;> simp at * <;> linarith)
    · obtain ⟨h₁, h₂⟩ := one_le_loop b hq
      obtain ⟨h₃, h₄⟩ := image_height ▸ mem_image_of_mem height hq.2
      rw [← (loopPlane_apply b q).2, hp] at h₃ h₄
      rw [hp] at h₁ h₂
      cases b <;> simp [sign] at h₁ h₂ <;>
        refine ⟨⟨⟨?_, ?_⟩, h₃, by linarith⟩, ?_⟩ <;>
        first | linarith | (rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith)
    · have h₀ := abs_le.1 (abs_stick_le hq)
      have h₁ := (stickPlane_apply q).2
      rw [hp] at h₀ h₁
      refine ⟨⟨⟨by linarith, by linarith⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩, ?_⟩
      rintro (⟨_, _⟩ | ⟨_, _⟩) <;> simp at * <;> linarith
  · rintro ⟨⟨⟨x₁, x₂⟩, y₁, y₂⟩, hh⟩
    by_cases hm : |x.1 0| ≤ 1 / 2
    · obtain ⟨r, hr, hrx⟩ : x.1 0 + 2 ∈ RingGraph.radius '' Icc (-1) 1 := by
        rw [RingGraph.image_radius]
        exact ⟨by linarith [(abs_le.1 hm).1], by linarith [(abs_le.1 hm).2]⟩
      refine Or.inr (Or.inr ⟨((r + 1) / 2, 2 * x.1 1 / 3 - 1),
        ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩)
      ext i
      fin_cases i
      · simp [stickPlane, show 2 * ((r + 1) / 2) - 1 = r by ring, hrx]
      · simp [stickPlane]; ring
    · obtain ⟨b, hb⟩ : ∃ b, 1 / 2 < sign b * x.1 0 := by
        rcases lt_abs.1 (not_le.1 hm) with h | h
        · exact ⟨true, by simpa [sign] using h⟩
        · exact ⟨false, by simpa [sign] using h⟩
      have hb5 : sign b * x.1 0 ≤ 5 := by cases b <;> simp [sign] <;> linarith
      rcases le_or_gt (tent (sign b * x.1 0)) (x.1 1) with ht | ht
      · exact Or.inl ⟨b, ⟨hb.le, hb5⟩, ht, y₂⟩
      · have hd : x.1 1 < 2 - |sign b * x.1 0 - 3| := (lt_max_iff.1 ht).resolve_left (by linarith)
        have hy : x.1 1 ≤ 1 := by
          by_contra hy
          cases b <;> simp [sign] at hd
          · exact hh (Or.inl ⟨not_le.1 hy, by simpa using hd⟩)
          · exact hh (Or.inr ⟨not_le.1 hy, by simpa using hd⟩)
        obtain ⟨s, hs, hsy⟩ : x.1 1 ∈ height '' Icc (-1) 1 := by
          rw [image_height]; exact ⟨y₁, hy⟩
        obtain ⟨d₁, d₂⟩ := abs_lt.1 (show |sign b * x.1 0 - 3| < 2 - x.1 1 by linarith)
        have hpos : 0 < 2 - x.1 1 := by linarith
        refine Or.inr (Or.inl ⟨b, ((1 + (sign b * x.1 0 - 3) / (2 - x.1 1)) / 2, s),
          ⟨⟨?_, ?_⟩, hs⟩, ?_⟩)
        · have := (le_div_iff₀ hpos).2 (show -1 * (2 - x.1 1) ≤ sign b * x.1 0 - 3 by linarith)
          linarith
        · have := (div_le_one hpos).2 (show sign b * x.1 0 - 3 ≤ 2 - x.1 1 by linarith)
          linarith
        · ext i
          fin_cases i
          · simp [loopPlane, hsy]
            field_simp
            ring_nf
            rw [show sign b ^ 2 = 1 by rw [sq, sign_mul_sign]]
            ring
          · simp [loopPlane, hsy]

end Skein.LollipopTwoGraph
