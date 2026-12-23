/-
The word of the tangle of the cut drawing of a coupon.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponTail
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlanarTangle

/-!
# The word of the cut drawing of a coupon

When the drawing of a coupon is cut along its tail, the legs below the coupon turn back down to
their feet and the legs above it are shifted down to theirs, all in the plane of the centres. The
height is critical only at the tops of the turns, which have pairwise different heights, the
outer turns being higher. So the tangle of the cut diagram reads as a word of caps, and the cap of
the `k`-th leg has the `k` legs before it on its left.

* `RibbonDiagramB.inCentrePlane_couponCutting`: the cut diagram lies in the plane of the centres.
* `RibbonDiagramB.exists_isMorseWord_couponCutting`: the word of its tangle.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous.WordCat
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- Off the middle of a turn the height is not critical. -/
theorem deriv_turnCurve_snd_ne_zero {d h τ : ℝ} (hd : 0 < d) (hτ : τ ≠ h) :
    (2 * smoothStep (-d) d (τ - h) - 1) +
      (τ - h) * (2 * deriv (smoothStep (-d) d) (τ - h)) ≠ 0 := by
  have hs := deriv_smoothStep_nonneg (show -d < d by linarith) (τ - h)
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · have := smoothStep_lt_half_of_neg hd (show τ - h < 0 by linarith)
    nlinarith
  · have := half_lt_smoothStep_of_pos hd (show 0 < τ - h by linarith)
    nlinarith

/-- The second derivative of the height at the middle of a turn. -/
theorem hasDerivAt_deriv_turnCurve_snd (d h : ℝ) :
    HasDerivAt (fun τ => -((2 * smoothStep (-d) d (τ - h) - 1) +
        (τ - h) * (2 * deriv (smoothStep (-d) d) (τ - h))))
      (-(4 * deriv (smoothStep (-d) d) 0)) h := by
  have hS : ContDiff ℝ ∞ (smoothStep (-d) d) := contDiff_smoothStep _ _
  have hθ : HasDerivAt (fun τ : ℝ => τ - h) 1 h := (hasDerivAt_id h).sub_const h
  have h1 : HasDerivAt (fun τ => smoothStep (-d) d (τ - h))
      (deriv (smoothStep (-d) d) (h - h) * 1) h :=
    ((hS.differentiable (by simp) _).hasDerivAt).comp h hθ
  have h2 : HasDerivAt (fun τ => deriv (smoothStep (-d) d) (τ - h))
      (deriv (deriv (smoothStep (-d) d)) (h - h) * 1) h :=
    ((((contDiff_infty_iff_deriv.1 hS).2).differentiable (by simp) _).hasDerivAt).comp h hθ
  refine ((((h1.const_mul 2).sub_const 1).fun_add (hθ.fun_mul (h2.const_mul
      2))).fun_neg).congr_deriv ?_
  simp only [sub_self, zero_mul, mul_one, add_zero, one_mul]
  ring

end RibbonGraphB

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)

/-- The height in the cube of the top of the turn of a leg. -/
def couponApexHeight (ℓ : (couponDrawing f).graph.Leg) : ℝ :=
  (1 + (couponTails f).turnHeight ℓ) / 3

/-- The tops of the turns lie between the heights `1 / 3` and `4 / 9`. -/
theorem couponApexHeight_mem (c : Fin (couponDrawing f).graph.coupons)
    (i : Fin ((couponDrawing f).graph.legs c false).length) :
    couponApexHeight f ⟨c, false, i⟩ ∈ Ioo (1 / 3 : ℝ) (4 / 9) := by
  have h1 := (couponTails f).le_turnHeight i
  have h2 := (couponTails f).turnHeight_lt i
  have hd := (couponTails f c).turnSize_pos
  unfold couponApexHeight
  constructor <;> linarith

/-- A point of a leg after it has reached the coupon, on a cut ribbon. -/
def IsContPoint (r : Fin (couponDrawing f).graph.ribbons) (s : ℝ)
    (ℓ : (couponDrawing f).graph.Leg) (t : ℝ) : Prop :=
  0 < t ∧ t ≤ (couponTails f).lead ℓ ∧ ((couponDrawing f).graph.legEnd ℓ).1 = r ∧
    (couponTails f).cutParam r s = level (!ℓ.top) + outward (!ℓ.top) * t ∧
      (couponTails f).cutStrand (couponWindow (X := X) / 8) r s = couponChart ((couponTails
          f).legCurve ℓ t) ∧
        ((deriv ((couponTails f).cutStrand (couponWindow (X := X) / 8) r) s).2.2 = 0 ↔
          ℓ.top = false ∧ t = (couponTails f).turnHeight ℓ)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The window is small against the leads. -/
theorem couponWindow_eighth : 0 < (couponWindow (X := X) / 8) ∧ 2 * (couponWindow (X := X) / 8) ≤
    couponWindow (X := X) := by
  have hw := (couponWindow_mem (X := X))
  exact ⟨by linarith [hw.1], by linarith [hw.1]⟩

/-- The velocity of the height along the continuation of a leg vanishes only at the top of a
turn. -/
theorem deriv_couponTails_cont_eq_zero_iff (ℓ : (couponDrawing f).graph.Leg) (t : ℝ) :
    (deriv ((couponTails f).cont ℓ) t).2.2 = 0 ↔
      ℓ.top = false ∧ t = (couponTails f).turnHeight ℓ := by
  have hd : DifferentiableAt ℝ ((couponTails f).cont ℓ) t :=
    ((couponTails f).contDiff_cont ℓ).differentiable (by simp) t
  rw [TangleB.Curve.deriv_snd_snd hd]
  have e : (fun τ => ((couponTails f).cont ℓ τ).2.2) =
      fun τ => crownHeight ((couponTails f).legCurve ℓ τ).2 := by
    funext τ
    rw [couponTails_cont, couponChart_apply]
  rw [e]
  obtain ⟨c, top, i⟩ := ℓ
  cases top
  · have hd' : 0 < (couponTails f c).turnSize := (couponTails f c).turnSize_pos
    have h1 : HasDerivAt (fun τ => ((couponTails f).legCurve ⟨c, false, i⟩ τ).2)
        (-((2 * smoothStep (-(couponTails f c).turnSize) (couponTails f c).turnSize
              (t - (couponTails f).turnHeight ⟨c, false, i⟩) - 1) +
          (t - (couponTails f).turnHeight ⟨c, false, i⟩) *
            (2 * deriv (smoothStep (-(couponTails f c).turnSize) (couponTails f c).turnSize)
              (t - (couponTails f).turnHeight ⟨c, false, i⟩)))) t := by
      simp only [Diagram.TailSystem.legCurve, Bool.false_eq_true, if_false]
      exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_turnCurve (couponTails f c).turnSize
          ((couponDrawing f).legX ⟨c, false, i⟩) ((couponTails f).legColumn ⟨c, false, i⟩)
          ((couponTails f).turnHeight ⟨c, false, i⟩) t)
    have h2 : HasDerivAt
        (fun τ => crownHeight ((couponTails f).legCurve ⟨c, false, i⟩ τ).2) _ t :=
      (hasDerivAt_crownHeight _).comp t h1
    rw [h2.deriv]
    simp only [mul_eq_zero, (crownRise_pos _).ne', false_or, neg_eq_zero, true_and]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      exact deriv_turnCurve_snd_ne_zero hd' hne h
    · rw [h, sub_self, zero_mul, add_zero]
      have := smoothStep_midpoint
        (show -(couponTails f c).turnSize < (couponTails f c).turnSize by linarith)
      norm_num at this
      rw [this]
      norm_num
  · have h1 : HasDerivAt (fun τ => ((couponTails f).legCurve ⟨c, true, i⟩ τ).2) (-1 : ℝ) t := by
      simp only [Diagram.TailSystem.legCurve, if_true]
      simpa [shiftCurve] using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt
        (fun τ => crownHeight ((couponTails f).legCurve ⟨c, true, i⟩ τ).2) _ t :=
      (hasDerivAt_crownHeight _).comp t h1
    rw [h2.deriv]
    simp [(crownRise_pos _).ne']

/-- **The points of the cut drawing**: off the continuations of the legs the height is not
critical and not between `1 / 3` and `2 / 3`; the others are points of continuations. -/
theorem cutStrand_couponTails_cases (r : Fin (couponDrawing f).graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).1 = 1 / 2 ∧
      0 < ((couponTails f).cutFraming (couponWindow (X := X) / 8) r s).1) ∧
    ((((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).2.2 ∉ Ioo (1 / 3 : ℝ) (2 / 3) ∧
        (deriv ((couponTails f).cutStrand (couponWindow (X := X) / 8) r) s).2.2 ≠ 0) ∨
      ∃ ℓ t, IsContPoint f r s ℓ t) := by
  obtain ⟨h0, h1⟩ := couponWindow_eighth (X := X)
  have hu := (couponTails f).cutParam_mem r hs
  have hk := (couponTails f).cutScale_pos r
  rcases (couponTails f).cutPath_cases r hu with h2 | ⟨ℓ, rfl, t, ht, hpar⟩
  · obtain ⟨ℓ, rfl⟩ := couponDrawing_exists_leg f r
    have hp : (couponTails f).cutStrand (couponWindow (X := X) / 8) ((couponDrawing f).graph.legEnd
        ℓ).1 s =
        leg ℓ.top ((couponDrawing f).legX ℓ)
          ((couponTails f).cutParam ((couponDrawing f).graph.legEnd ℓ).1 s) := by
      rw [Diagram.TailSystem.cutStrand, (couponTails f).cutPath_eq_strand h0 _
        (by linarith [h2.1]) (by linarith [h2.2]), (couponDrawing_leg f ℓ).2]
    have hf : (couponTails f).cutFraming (couponWindow (X := X) / 8) ((couponDrawing
        f).graph.legEnd ℓ).1 s =
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
      rw [Diagram.TailSystem.cutFraming, (couponTails f).cutFramePath_eq_framing h0 _
        (by linarith [h2.1]) (by linarith [h2.2])]
      rfl
    rw [hp, hf, leg_apply]
    refine ⟨⟨rfl, one_pos⟩, Or.inl ⟨?_, ?_⟩⟩
    · intro hz
      rcases Bool.eq_false_or_eq_true ℓ.top with htop | htop <;>
        simp only [htop, if_true, Bool.false_eq_true, if_false] at hz <;>
        linarith [hz.1, hz.2, h2.1, h2.2]
    · rw [Diagram.TailSystem.deriv_cutStrand, (couponTails f).deriv_cutPath_of_mem h0 _ h2,
        (couponDrawing_leg f ℓ).2, deriv_leg]
      simp only [Prod.smul_snd, smul_eq_mul]
      exact mul_ne_zero hk.ne' (by norm_num)
  · have hsp := couponTails_splice (f := f) h0 h1 ℓ ht.1.le
    have hp : (couponTails f).cutStrand (couponWindow (X := X) / 8) ((couponDrawing f).graph.legEnd
        ℓ).1 s =
        couponChart ((couponTails f).legCurve ℓ t) := by
      rw [Diagram.TailSystem.cutStrand, hpar,
        (couponTails f).cutPath_eq_splice h0 ℓ (by linarith [ht.1]), hsp, couponTails_cont]
    obtain ⟨a, ha, he⟩ := couponTails_spliceFrame_pos (f := f) (couponWindow (X := X) / 8) ℓ t
    have hf : (couponTails f).cutFraming (couponWindow (X := X) / 8) ((couponDrawing
        f).graph.legEnd ℓ).1 s =
        (a, 0, 0) := by
      rw [Diagram.TailSystem.cutFraming, hpar,
        (couponTails f).cutFramePath_eq_spliceFrame h0 ℓ (by linarith [ht.1]), he]
    refine ⟨⟨by rw [hp, couponChart_apply], by rw [hf]; exact ha⟩,
      Or.inr ⟨ℓ, t, ht.1, ht.2, rfl, by rw [hpar, (couponDrawing_leg f ℓ).1], hp, ?_⟩⟩
    rw [Diagram.TailSystem.deriv_cutStrand, hpar,
      (couponTails f).deriv_cutPath_leg h0 ℓ (by linarith [ht.1]),
      Filter.EventuallyEq.deriv_eq (f := (couponTails f).cont ℓ)
        (by filter_upwards [Ioi_mem_nhds ht.1] with x hx
            exact couponTails_splice h0 h1 ℓ (le_of_lt hx))]
    simp only [Prod.smul_snd, smul_eq_mul, mul_eq_zero, hk.ne', outward_ne_zero, false_or]
    exact deriv_couponTails_cont_eq_zero_iff f ℓ t

/-- **The cut drawing of a coupon lies in the plane of the centres.** -/
theorem inCentrePlane_couponCutting : (couponCutting f).diagram.InCentrePlane :=
  fun r _ hs => (cutStrand_couponTails_cases f r hs).1

/-- The points of the cut drawing at the height of the top of a turn: of the continuation of that
leg only the top, of the outer turns the two columns, of the inner turns nothing, and of the
legs above the coupon the columns. -/
theorem eq_of_isContPoint_of_height_eq {r : Fin (couponDrawing f).graph.ribbons} {s : ℝ}
    {ℓ : (couponDrawing f).graph.Leg} {t : ℝ} (h : IsContPoint f r s ℓ t)
    (c : Fin (couponDrawing f).graph.coupons)
    (k : Fin ((couponDrawing f).graph.legs c false).length)
    (hz : ((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).2.2 = couponApexHeight f ⟨c,
        false, k⟩) :
    ∃ q : ℝ, ((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).2.1 = 1 / 4 + q / 2 ∧
      ((ℓ = ⟨c, false, k⟩ ∧ t = (couponTails f).turnHeight ℓ ∧
          q = ((couponDrawing f).legX ℓ + (couponTails f).legColumn ℓ) / 2) ∨
        (∃ i, i < k ∧ ℓ = ⟨c, false, i⟩ ∧
          ((t = (couponTails f).turnHeight ⟨c, false, k⟩ ∧ q = (couponDrawing f).legX ℓ) ∨
            q = (couponTails f).legColumn ℓ)) ∨
        ∃ j, ℓ = ⟨c, true, j⟩ ∧ q = (couponTails f).legColumn ℓ) := by
  obtain ⟨-, -, -, -, hp, -⟩ := h
  have hk1 := (couponTails f).le_turnHeight k
  have hk2 := (couponTails f).turnHeight_lt k
  have hd : 0 < (couponTails f c).turnSize := (couponTails f c).turnSize_pos
  rw [hp, couponChart_apply] at hz
  unfold couponApexHeight at hz
  have hq2 : ((couponTails f).legCurve ℓ t).2 = (couponTails f).turnHeight ⟨c, false, k⟩ := by
    refine strictMono_crownHeight.injective (hz.trans ?_)
    rw [crownHeight_of_ge (by linarith)]
    ring
  refine ⟨((couponTails f).legCurve ℓ t).1, ?_, ?_⟩
  · rw [hp, couponChart_of_ge (by rw [hq2]; linarith)]
    rfl
  obtain ⟨c', top, i⟩ := ℓ
  obtain rfl : c' = c := couponDrawing_coupon_eq f c' c
  cases top
  · simp only [Diagram.TailSystem.legCurve, Bool.false_eq_true, if_false] at hq2 ⊢
    rcases lt_trichotomy i k with hik | rfl | hik
    · have hh := (couponTails f).turnHeight_add_le hik
      refine Or.inr (Or.inl ⟨i, hik, rfl, ?_⟩)
      rcases turnCurve_of_snd_le (x := (couponDrawing f).legX ⟨c', false, i⟩)
          (p := (couponTails f).legColumn ⟨c', false, i⟩) hd
          (show (turnCurve _ _ _ _ t).2 ≤ _ by rw [hq2]; linarith) with h3 | h3
      · rw [turnCurve_of_le hd h3] at hq2 ⊢
        exact Or.inl ⟨hq2, rfl⟩
      · rw [turnCurve_of_ge hd h3]
        exact Or.inr rfl
    · have ht : t = (couponTails f).turnHeight ⟨c', false, i⟩ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h3 | h3
        · have h4 := turnCurve_snd_lt_of_le (x := (couponDrawing f).legX ⟨c', false, i⟩)
            (p := (couponTails f).legColumn ⟨c', false, i⟩) hd h3 le_rfl
          rw [hq2] at h4
          simp only [turnCurve, sub_self, zero_mul, sub_zero] at h4
          exact absurd h4 (lt_irrefl _)
        · have h4 := turnCurve_snd_lt_of_ge (x := (couponDrawing f).legX ⟨c', false, i⟩)
            (p := (couponTails f).legColumn ⟨c', false, i⟩) hd h3 le_rfl
          rw [hq2] at h4
          simp only [turnCurve, sub_self, zero_mul, sub_zero] at h4
          exact absurd h4 (lt_irrefl _)
      refine Or.inl ⟨rfl, ht, ?_⟩
      have hm := smoothStep_midpoint
        (show -(couponTails f c').turnSize < (couponTails f c').turnSize by linarith)
      simp only [neg_add_cancel, zero_div] at hm
      simp only [turnCurve, ht, sub_self, hm]
      ring
    · have hh := (couponTails f).turnHeight_add_le hik
      have h4 := turnCurve_snd_le (x := (couponDrawing f).legX ⟨c', false, i⟩)
        (p := (couponTails f).legColumn ⟨c', false, i⟩)
        (h := (couponTails f).turnHeight ⟨c', false, i⟩) (τ := t) hd
      rw [hq2] at h4
      linarith
  · simp only [Diagram.TailSystem.legCurve, if_true] at hq2 ⊢
    rw [shiftCurve_snd] at hq2
    rw [shiftCurve_of_ge (by linarith)]
    exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)

/-! ### The tangle -/

/-- The cut drawing of a coupon has no coupon. -/
theorem couponCutting_coupons : (couponCutting f).diagram.graph.coupons = 0 :=
  (couponCutting f).isCut.coupons_eq_zero

/-- The bottom of the cut drawing of a coupon is centred. -/
theorem isCentred_couponCutting_bottom : (couponCutting f).bottom.IsCentred :=
  (couponCutting f).isCut.isCentred (isCentred_boundary X)

/-- The tangle of the cut drawing of a coupon. -/
def couponTangle : TangleB (couponCutting f).diagram.graph.numArcs
    (couponCutting f).diagram.graph.numCircles :=
  ((couponCutting f).diagram.tangle (couponCutting_coupons f) (isCentred_couponCutting_bottom f)
    (isCentred_boundary Y)).toTangleB

/-- The cut drawing of a coupon has no annular ribbon. -/
theorem couponCutting_annular (r : Fin (couponCutting f).diagram.graph.ribbons) :
    (couponCutting f).diagram.graph.annular r = false :=
  rfl

/-- The point of the tangle over the parameter `s` of a cut ribbon, with its velocity. -/
def couponJet (r : Fin (couponDrawing f).graph.ribbons) (s : ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (toBox ((couponTails f).cutStrand (couponWindow (X := X) / 8) r s),
    outward (!(couponDrawing f).graph.dir r) •
      toBoxL (deriv ((couponTails f).cutStrand (couponWindow (X := X) / 8) r) s))

/-- The points of the tangle with their velocities are those of the cut ribbons. -/
theorem mem_couponTangle_jets_iff {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (couponTangle f).jets ↔ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, j = couponJet f r s := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · refine ⟨((couponCutting f).diagram.graph.arcEquiv i).1, _, dirParam_mem_Icc ht,
        Prod.ext rfl ?_⟩
      exact (couponCutting f).diagram.deriv_course _ _
    · exact (Diagram.InCentrePlane.isEmpty_circles (D := (couponCutting f).diagram)
        (couponCutting_annular f)).elim k
  · rintro ⟨r, s, hs, rfl⟩
    refine Or.inl ⟨(couponCutting f).diagram.graph.arcEquiv.symm ⟨r, rfl⟩,
      dirParam (!(couponDrawing f).graph.dir r) s, dirParam_mem_Icc hs, ?_⟩
    show couponJet f r s = ((couponCutting f).diagram.course
        ((couponCutting f).diagram.graph.arcEquiv
          ((couponCutting f).diagram.graph.arcEquiv.symm ⟨r, rfl⟩)).1
        (dirParam (!(couponDrawing f).graph.dir r) s), deriv ((couponCutting f).diagram.course
        ((couponCutting f).diagram.graph.arcEquiv
          ((couponCutting f).diagram.graph.arcEquiv.symm ⟨r, rfl⟩)).1)
        (dirParam (!(couponDrawing f).graph.dir r) s))
    rw [Equiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · show _ = toBox ((couponTails f).cutStrand (couponWindow (X := X) / 8) r (dirParam
        (!(couponDrawing f).graph.dir r)
        (dirParam (!(couponDrawing f).graph.dir r) s)))
      rw [dirParam_dirParam]
      rfl
    · refine Eq.trans ?_ ((couponCutting f).diagram.deriv_course r _).symm
      show _ = outward (!(couponDrawing f).graph.dir r) • toBoxL (deriv
        ((couponTails f).cutStrand (couponWindow (X := X) / 8) r) (dirParam (!(couponDrawing
            f).graph.dir r)
          (dirParam (!(couponDrawing f).graph.dir r) s)))
      rw [dirParam_dirParam]
      rfl

/-- The height of a point of the tangle is not critical unless it is the top of a turn. -/
theorem couponTangle_snd_snd_ne_zero {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (couponTangle f).jets)
    (hz : ∀ c i, j.1.2.2 ≠ couponApexHeight f ⟨c, false, i⟩) : j.2.2.2 ≠ 0 := by
  obtain ⟨r, s, hs, rfl⟩ := (mem_couponTangle_jets_iff f).1 hj
  show outward _ * (deriv ((couponTails f).cutStrand (couponWindow (X := X) / 8) r) s).2.2 ≠ 0
  refine mul_ne_zero (outward_ne_zero _) fun h0 => ?_
  rcases (cutStrand_couponTails_cases f r hs).2 with ⟨-, h⟩ | ⟨ℓ, t, -, -, -, -, hp, hiff⟩
  · exact h h0
  obtain ⟨htop, ht⟩ := hiff.1 h0
  obtain ⟨c, top, i⟩ := ℓ
  simp only at htop
  subst htop
  refine hz c i ?_
  show ((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).2.2 = _
  have hh := (couponTails f).le_turnHeight i
  have hd := (couponTails f c).turnSize_pos
  rw [hp, couponChart_apply, Diagram.TailSystem.legCurve, if_neg Bool.false_ne_true, ht]
  simp only [turnCurve, sub_self, zero_mul, sub_zero]
  rw [crownHeight_of_ge (by linarith)]
  unfold couponApexHeight
  ring

/-- The tops of the outer turns are higher. -/
theorem couponApexHeight_lt {c : Fin (couponDrawing f).graph.coupons}
    {i j : Fin ((couponDrawing f).graph.legs c false).length} (h : i < j) :
    couponApexHeight f ⟨c, false, j⟩ < couponApexHeight f ⟨c, false, i⟩ := by
  have h1 := (couponTails f).turnHeight_add_le h
  have hd := (couponTails f c).turnSize_pos
  unfold couponApexHeight
  linarith

/-- The cut ribbon of a leg below the coupon passes the height of the top of each turn inside
its own. -/
theorem exists_cutParam_eq {c : Fin (couponDrawing f).graph.coupons}
    (i : Fin ((couponDrawing f).graph.legs c false).length) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ (couponTails f).lead ⟨c, false, i⟩) :
    ∃ s ∈ Icc (0 : ℝ) 1, (couponTails f).cutParam
      ((couponDrawing f).graph.legEnd ⟨c, false, i⟩).1 s = 1 + t := by
  set r := ((couponDrawing f).graph.legEnd ⟨c, false, i⟩).1 with hr
  have he : (couponTails f).endLead (r, true) = (couponTails f).lead ⟨c, false, i⟩ := by
    have h2 := (couponDrawing_leg f ⟨c, false, i⟩).1
    rw [← (couponTails f).endLead_legEnd ⟨c, false, i⟩, hr]
    congr 1
    exact Prod.ext rfl h2.symm
  have hk := (couponTails f).cutScale_pos r
  have hf := (couponTails f).endLead_nonneg (r, false)
  refine ⟨(1 + t + (couponTails f).endLead (r, false)) / (couponTails f).cutScale r,
    ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_le_one hk]
    unfold Diagram.TailSystem.cutScale
    linarith
  · rw [(couponTails f).cutParam_eq r false]
    simp only [level, outward, Bool.false_eq_true, if_false, sub_zero]
    rw [mul_div_cancel₀ _ hk.ne']
    ring

variable {f}

/-- The top of a turn is a turning point of the diagram of the tangle. -/
theorem exists_isTurn_couponTangle {c : Fin (couponDrawing f).graph.coupons}
    (k : Fin ((couponDrawing f).graph.legs c false).length) :
    ∃ b, (couponTangle f).IsTurn (1 / 4 + (((couponDrawing f).legX ⟨c, false, k⟩ +
      (couponTails f).legColumn ⟨c, false, k⟩) / 2) / 2, couponApexHeight f ⟨c, false, k⟩)
      true b := by
  obtain ⟨h0, h1⟩ := couponWindow_eighth (X := X)
  have hd := (couponTails f c).turnSize_pos
  have hh := (couponTails f).le_turnHeight k
  have hh' := (couponTails f).turnHeight_lt k
  have hlead : (couponTails f).turnHeight ⟨c, false, k⟩ ≤ (couponTails f).lead ⟨c, false, k⟩ := by
    rw [Diagram.TailSystem.lead, couponTails_legSpeed, div_one]
    show _ ≤ (if false then _ else 2 * _ + (1 / 3 : ℝ))
    simp only [Bool.false_eq_true, if_false]
    linarith
  obtain ⟨s, hs, hpar⟩ := exists_cutParam_eq f k (by linarith) hlead
  set ℓ : (couponDrawing f).graph.Leg := ⟨c, false, k⟩ with hℓ
  set r := ((couponDrawing f).graph.legEnd ℓ).1 with hr
  have hend : ((couponDrawing f).graph.legEnd ℓ).2 = true := (couponDrawing_leg f ℓ).1
  -- the cut ribbon near the top of the turn
  have hev : ∀ᶠ x in 𝓝 s, ((couponTails f).cutStrand (couponWindow (X := X) / 8) r x).2.2 = 1 / 3 +
      1 / 3 *
      (turnCurve (couponTails f c).turnSize ((couponDrawing f).legX ℓ)
        ((couponTails f).legColumn ℓ) ((couponTails f).turnHeight ℓ)
        ((couponTails f).cutParam r x - 1)).2 := by
    have hc : Continuous fun x => (turnCurve (couponTails f c).turnSize
        ((couponDrawing f).legX ℓ) ((couponTails f).legColumn ℓ) ((couponTails f).turnHeight ℓ)
        ((couponTails f).cutParam r x - 1)).2 :=
      continuous_snd.comp (((contDiff_turnCurve _ _ contDiff_const contDiff_const
        contDiff_id).continuous).comp
          (((couponTails f).contDiff_cutParam r).continuous.sub continuous_const))
    have e1 : ∀ᶠ x in 𝓝 s, 0 < (couponTails f).cutParam r x - 1 := by
      refine (((couponTails f).contDiff_cutParam r).continuous.sub
        continuous_const).continuousAt.eventually (lt_mem_nhds ?_)
      show 0 < (couponTails f).cutParam r s - 1
      rw [hpar]
      linarith
    have e2 : ∀ᶠ x in 𝓝 s, (0 : ℝ) < (turnCurve (couponTails f c).turnSize
        ((couponDrawing f).legX ℓ) ((couponTails f).legColumn ℓ) ((couponTails f).turnHeight ℓ)
        ((couponTails f).cutParam r x - 1)).2 := by
      refine hc.continuousAt.eventually (lt_mem_nhds ?_)
      beta_reduce
      rw [hpar]
      simp only [turnCurve, add_sub_cancel_left, hℓ, sub_self, zero_mul, sub_zero]
      linarith
    filter_upwards [e1, e2] with x hx hx'
    have hx0 : (couponTails f).cutParam r x = level ((couponDrawing f).graph.legEnd ℓ).2 +
        outward ((couponDrawing f).graph.legEnd ℓ).2 * ((couponTails f).cutParam r x - 1) := by
      rw [hend]
      simp [level, outward]
    rw [Diagram.TailSystem.cutStrand, hx0, (couponTails f).cutPath_eq_splice h0 ℓ (by linarith),
      couponTails_splice h0 h1 ℓ hx.le, couponTails_cont, couponChart_apply, ← hx0,
      Diagram.TailSystem.legCurve, if_neg Bool.false_ne_true, crownHeight_of_ge (by linarith)]
  -- the second derivative of the height
  set d := !(couponDrawing f).graph.dir r with hdir
  set a := (couponTails f).cutScale r * outward d with ha
  have hφ : ∀ x, HasDerivAt (fun x => (couponTails f).cutParam r (dirParam d x) - 1) a x := by
    intro x
    exact (((couponTails f).hasDerivAt_cutParam r _).comp x (hasDerivAt_dirParam d x)).sub_const 1
  set F : ℝ → ℝ := fun x => 1 / 3 + 1 / 3 * (turnCurve (couponTails f c).turnSize
      ((couponDrawing f).legX ℓ) ((couponTails f).legColumn ℓ) ((couponTails f).turnHeight ℓ)
      ((couponTails f).cutParam r (dirParam d x) - 1)).2 with hF
  set G : ℝ → ℝ := fun τ => -((2 * smoothStep (-(couponTails f c).turnSize)
      (couponTails f c).turnSize (τ - (couponTails f).turnHeight ℓ) - 1) +
    (τ - (couponTails f).turnHeight ℓ) * (2 * deriv (smoothStep (-(couponTails f c).turnSize)
      (couponTails f c).turnSize) (τ - (couponTails f).turnHeight ℓ))) with hG
  have hF' : deriv F = fun x =>
      1 / 3 * (G ((couponTails f).cutParam r (dirParam d x) - 1) * a) := by
    funext x
    have h2 : HasDerivAt (fun τ => (turnCurve (couponTails f c).turnSize
        ((couponDrawing f).legX ℓ) ((couponTails f).legColumn ℓ)
        ((couponTails f).turnHeight ℓ) τ).2)
        (G ((couponTails f).cutParam r (dirParam d x) - 1))
        ((couponTails f).cutParam r (dirParam d x) - 1) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
        (hasDerivAt_turnCurve (couponTails f c).turnSize ((couponDrawing f).legX ℓ)
          ((couponTails f).legColumn ℓ) ((couponTails f).turnHeight ℓ) _)
    have h3 := h2.comp x (hφ x)
    exact ((h3.const_mul (1 / 3 : ℝ)).const_add (1 / 3)).deriv
  have hFF : deriv (deriv F) (dirParam d s) < 0 := by
    rw [hF']
    have h2 : HasDerivAt G (-(4 * deriv (smoothStep (-(couponTails f c).turnSize)
        (couponTails f c).turnSize) 0))
        ((couponTails f).cutParam r (dirParam d (dirParam d s)) - 1) := by
      rw [dirParam_dirParam, hpar, add_sub_cancel_left]
      exact hasDerivAt_deriv_turnCurve_snd _ _
    have h3 : HasDerivAt
        (fun x => 1 / 3 * (G ((couponTails f).cutParam r (dirParam d x) - 1) * a))
        (1 / 3 * (-(4 * deriv (smoothStep (-(couponTails f c).turnSize)
          (couponTails f c).turnSize) 0) * a * a)) (dirParam d s) :=
      ((h2.comp (dirParam d s) (hφ _)).mul_const a).const_mul (1 / 3 : ℝ)
    rw [h3.deriv]
    have hp := deriv_smoothStep_midpoint_pos
      (show -(couponTails f c).turnSize < (couponTails f c).turnSize by linarith)
    simp only [neg_add_cancel, zero_div] at hp
    have hane : a ≠ 0 := mul_ne_zero ((couponTails f).cutScale_pos r).ne' (outward_ne_zero _)
    nlinarith [mul_self_pos.2 hane]
  have hz0 : ((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).2.2 = couponApexHeight f ℓ
      := by
    rw [hev.self_of_nhds, hpar]
    simp only [turnCurve, add_sub_cancel_left, sub_self, zero_mul, sub_zero]
    unfold couponApexHeight
    ring
  obtain ⟨ℓ', t', hcp⟩ : ∃ ℓ' t', IsContPoint f r s ℓ' t' := by
    rcases (cutStrand_couponTails_cases f r hs).2 with ⟨hne, -⟩ | h
    · refine absurd ?_ hne
      rw [hz0]
      have := couponApexHeight_mem f c k
      exact ⟨this.1, by linarith [this.2]⟩
    · exact h
  have hcp' := hcp
  obtain ⟨ht0, -, hr', hpar', hp', hiff⟩ := hcp'
  obtain ⟨q, hq, hcases⟩ := eq_of_isContPoint_of_height_eq f hcp c k hz0
  -- on the ribbon of the turn only the top has this height
  have hℓ' : ℓ' = ℓ ∧ t' = (couponTails f).turnHeight ℓ := by
    have hend' := (couponDrawing_leg f ℓ').1
    by_cases htop : ℓ'.top = true
    · exfalso
      rw [htop] at hpar'
      simp only [Bool.not_true, level, outward, Bool.false_eq_true, if_false] at hpar'
      rw [hpar] at hpar'
      linarith
    · simp only [Bool.not_eq_true] at htop
      have hsame : ℓ' = ℓ := (couponDrawing f).graph.legEnd_injective
        (Prod.ext hr' (by rw [hend', hend, htop]; rfl))
      subst hsame
      refine ⟨rfl, ?_⟩
      rw [htop, hpar] at hpar'
      simp only [Bool.not_false, level, outward, if_true] at hpar'
      linarith
  obtain ⟨rfl, rfl⟩ := hℓ'
  have hq' : q = ((couponDrawing f).legX ℓ + (couponTails f).legColumn ℓ) / 2 := by
    rcases hcases with ⟨-, -, h⟩ | ⟨i, hi, h, -⟩ | ⟨j, h, -⟩
    · exact h
    · exact absurd (hℓ.symm.trans h) (by simp [hi.ne'])
    · exact absurd (hℓ.symm.trans h) (by simp)
  refine ⟨decide (0 < (deriv ((couponCutting f).diagram.course r) (dirParam d s)).1),
    Sum.inl ((couponCutting f).diagram.graph.arcEquiv.symm ⟨r, rfl⟩), dirParam d s,
    dirParam_mem_Icc hs, ?_⟩
  have hcomp : (couponTangle f).comp
      (Sum.inl ((couponCutting f).diagram.graph.arcEquiv.symm ⟨r, rfl⟩)) =
      (couponCutting f).diagram.course r := by
    show (couponCutting f).diagram.course ((couponCutting f).diagram.graph.arcEquiv
      ((couponCutting f).diagram.graph.arcEquiv.symm ⟨r, rfl⟩)).1 = _
    rw [Equiv.apply_symm_apply]
  have hpt : (couponCutting f).diagram.course r (dirParam d s) =
      toBox ((couponTails f).cutStrand (couponWindow (X := X) / 8) r s) := by
    show toBox ((couponTails f).cutStrand (couponWindow (X := X) / 8) r (dirParam d (dirParam d
        s))) = _
    rw [dirParam_dirParam]
  have hvz : (deriv ((couponCutting f).diagram.course r) (dirParam d s)).2.2 = 0 := by
    refine (congrArg (fun v => v.2.2) ((couponCutting f).diagram.deriv_course r _)).trans ?_
    show outward d * (deriv ((couponTails f).cutStrand (couponWindow (X := X) / 8) r) (dirParam d
        (dirParam d s))).2.2 = 0
    rw [dirParam_dirParam, hiff.2 ⟨rfl, rfl⟩, mul_zero]
  simp only [hcomp]
  refine ⟨?_, hvz, ?_, ?_, by simp, fun j hj hp => ?_⟩
  · rw [hpt]
    show (((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).2.1, ((couponTails
        f).cutStrand (couponWindow (X := X) / 8) r s).2.2) = _
    rw [hq, hq', hz0]
  · rw [if_pos trivial]
    have hFev : (fun τ => ((couponCutting f).diagram.course r τ).2.2) =ᶠ[𝓝 (dirParam d s)] F := by
      have hc' : Filter.Tendsto (dirParam d) (𝓝 (dirParam d s)) (𝓝 s) := by
        have := ((contDiff_dirParam d).continuous.continuousAt (x := dirParam d s)).tendsto
        rwa [dirParam_dirParam] at this
      filter_upwards [hc'.eventually hev] with x hx
      exact hx
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hFev.deriv).deriv_eq]
    exact hFF
  · exact ((inCentrePlane_couponCutting f).deriv_course_ne_zero' r (dirParam_mem_Icc hs)
      ).resolve_right (not_not.2 hvz)
  · rw [hpt]
    obtain ⟨r', s', hs', rfl⟩ := (mem_couponTangle_jets_iff f).1 hj
    have hy : ((couponTails f).cutStrand (couponWindow (X := X) / 8) r' s').2.1 =
        1 / 4 + (((couponDrawing f).legX ℓ + (couponTails f).legColumn ℓ) / 2) / 2 :=
      congrArg Prod.fst hp
    have hz' : ((couponTails f).cutStrand (couponWindow (X := X) / 8) r' s').2.2 = couponApexHeight
        f ℓ :=
      congrArg Prod.snd hp
    show toBox ((couponTails f).cutStrand (couponWindow (X := X) / 8) r' s') = _
    have hx := ((cutStrand_couponTails_cases f r' hs').1).1
    have hx' := ((cutStrand_couponTails_cases f r hs).1).1
    unfold toBox
    rw [hy, hz', hx, hx', hq, hq', hz0]

variable (f)

/-- **The word of the cut drawing of a coupon**: caps, the cap of the `k`-th leg below the coupon
with `k` strands on its left, from the last leg to the first. -/
theorem exists_isMorseWord_couponCutting (c : Fin (couponDrawing f).graph.coupons) :
    ∃ W : List (Slab TangleB.RibbonCat.sig), (couponTangle f).IsMorseWord W ∧
      List.Forall₂ (fun k s => s.left.length = k ∧ ∃ b, s.gen = Gen.cap b)
        (List.range ((couponDrawing f).graph.legs c false).length).reverse W := by
  have hcube : ∀ k : Fin ((couponDrawing f).graph.legs c false).length,
      ∃ sl : Slab TangleB.RibbonCat.sig, sl.left.length = k ∧ (∃ b, sl.gen = Gen.cap b) ∧
        (couponTangle f).IsLayerAt 0 (couponTangle f).width
          (couponApexHeight f ⟨c, false, k⟩) sl := by
    intro k
    set z := couponApexHeight f ⟨c, false, k⟩ with hzdef
    set xm := 1 / 4 + (((couponDrawing f).legX ⟨c, false, k⟩ +
      (couponTails f).legColumn ⟨c, false, k⟩) / 2) / 2 with hxm
    obtain ⟨b, hturn⟩ := exists_isTurn_couponTangle (f := f) k
    have hzk := couponApexHeight_mem f c k
    have hhk := (couponTails f).le_turnHeight k
    have hd := (couponTails f c).turnSize_pos
    have hxp : (couponDrawing f).legX ⟨c, false, k⟩ < (couponTails f).legColumn ⟨c, false, k⟩ :=
      (couponTails f).legX_lt_legColumn k rfl
    have hcol : (1 / 4 : ℝ) + 0 / 2 < xm ∧ xm < 1 := by
      have h1 := (couponDrawing f).legX_mem_Ioo ⟨c, false, k⟩
      have h2 := (couponTails f).legColumn_mem ⟨c, false, k⟩
      have h3 := ((couponDrawing f).tailColumn_spec c).2.2.1
      have h4 : (couponTails f).legColumn ⟨c, false, k⟩ < 1 := by
        have : (couponTails f).legColumn ⟨c, false, k⟩ ≤
            (couponDrawing f).tailColumn c + (couponDrawing f).tailGap c := h2.2.le
        linarith
      constructor <;> simp only [hxm] <;> linarith [h1.1, h1.2]
    -- the points at this height on the left of the top
    have hsi : ∀ i : Fin k.1, ∃ s ∈ Icc (0 : ℝ) 1, (couponTails f).cutParam
        ((couponDrawing f).graph.legEnd ⟨c, false, i.castLE k.2.le⟩).1 s =
          1 + (couponTails f).turnHeight ⟨c, false, k⟩ := by
      intro i
      refine exists_cutParam_eq f _ (by linarith) ?_
      have hlt := (couponTails f).turnHeight_add_le (c := c) (i := i.castLE k.2.le) (j := k) i.2
      rw [Diagram.TailSystem.lead, couponTails_legSpeed, div_one]
      show _ ≤ (if false then _ else 2 * _ + (1 / 3 : ℝ))
      simp only [Bool.false_eq_true, if_false]
      linarith
    choose si hsiI hsiP using hsi
    set pj : Fin k.1 → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun i =>
      couponJet f ((couponDrawing f).graph.legEnd ⟨c, false, i.castLE k.2.le⟩).1 (si i) with hpj
    -- where they are
    have hpjy : ∀ i : Fin k.1, (pj i).1.1 =
        1 / 4 + (couponDrawing f).legX ⟨c, false, i.castLE k.2.le⟩ / 2 ∧ (pj i).1.2.2 = z := by
      intro i
      obtain ⟨h0, h1⟩ := couponWindow_eighth (X := X)
      have hlt := (couponTails f).turnHeight_add_le (c := c) (i := i.castLE k.2.le) (j := k) i.2
      have hend := (couponDrawing_leg f ⟨c, false, i.castLE k.2.le⟩).1
      have hp : (couponTails f).cutStrand (couponWindow (X := X) / 8)
          ((couponDrawing f).graph.legEnd ⟨c, false, i.castLE k.2.le⟩).1 (si i) =
          square ((couponDrawing f).legX ⟨c, false, i.castLE k.2.le⟩,
            (couponTails f).turnHeight ⟨c, false, k⟩) := by
        have hx0 : (couponTails f).cutParam
            ((couponDrawing f).graph.legEnd ⟨c, false, i.castLE k.2.le⟩).1 (si i) =
            level ((couponDrawing f).graph.legEnd ⟨c, false, i.castLE k.2.le⟩).2 +
              outward ((couponDrawing f).graph.legEnd ⟨c, false, i.castLE k.2.le⟩).2 *
                (couponTails f).turnHeight ⟨c, false, k⟩ := by
          rw [hsiP, hend]
          simp [level, outward]
        rw [Diagram.TailSystem.cutStrand, hx0,
          (couponTails f).cutPath_eq_splice h0 _ (by linarith),
          couponTails_splice h0 h1 _ (by linarith), couponTails_cont,
          Diagram.TailSystem.legCurve, if_neg Bool.false_ne_true,
          turnCurve_of_le hd (by linarith), couponChart_of_ge (by show _ ≤ (_ : ℝ); linarith)]
      constructor
      · show ((couponTails f).cutStrand (couponWindow (X := X) / 8) _ (si i)).2.1 = _
        rw [hp]
        rfl
      · show ((couponTails f).cutStrand (couponWindow (X := X) / 8) _ (si i)).2.2 = _
        rw [hp, hzdef]
        show 1 / 3 + _ / 3 = _
        unfold couponApexHeight
        ring
    -- the other points at this height are to the right
    have hclass : ∀ j ∈ (couponTangle f).jets, j.1.2.2 = z → j.1.1 ≠ xm →
        (j.1.1 < xm → ∃ i, j = pj i) ∧ j.2.2.2 ≠ 0 := by
      intro j hj hz hne
      obtain ⟨r, s, hs, rfl⟩ := (mem_couponTangle_jets_iff f).1 hj
      have hz' : ((couponTails f).cutStrand (couponWindow (X := X) / 8) r s).2.2 = z := hz
      obtain ⟨ℓ, t, hcp⟩ : ∃ ℓ t, IsContPoint f r s ℓ t := by
        rcases (cutStrand_couponTails_cases f r hs).2 with ⟨hnot, -⟩ | h
        · refine absurd ?_ hnot
          rw [hz']
          exact ⟨hzk.1, by linarith [hzk.2]⟩
        · exact h
      obtain ⟨q, hq, hcases⟩ := eq_of_isContPoint_of_height_eq f hcp c k hz'
      have hcp' := hcp
      obtain ⟨-, -, hr, hpar, hp, hiff⟩ := hcp'
      have hy : (couponJet f r s).1.1 = 1 / 4 + q / 2 := hq
      have hreg : (∀ h : ℓ = ⟨c, false, k⟩, t ≠ (couponTails f).turnHeight ℓ) →
          (couponJet f r s).2.2.2 ≠ 0 := by
        intro hnot
        show outward _ * (deriv ((couponTails f).cutStrand (couponWindow (X := X) / 8) r) s).2.2 ≠ 0
        refine mul_ne_zero (outward_ne_zero _) fun h0 => ?_
        obtain ⟨htop, ht⟩ := hiff.1 h0
        obtain ⟨c', top, i⟩ := ℓ
        simp only at htop
        subst htop
        obtain rfl : c' = c := couponDrawing_coupon_eq f c' c
        rcases eq_or_ne i k with rfl | hik
        · exact hnot rfl ht
        · rw [hp, couponChart_apply, Diagram.TailSystem.legCurve, if_neg Bool.false_ne_true, ht]
            at hz'
          simp only [turnCurve, sub_self, zero_mul, sub_zero] at hz'
          have hh := (couponTails f).le_turnHeight i
          rw [crownHeight_of_ge (by linarith)] at hz'
          simp only [hzdef, couponApexHeight] at hz'
          rcases lt_or_gt_of_ne hik with h | h
          · linarith [(couponTails f).turnHeight_add_le h]
          · linarith [(couponTails f).turnHeight_add_le h]
      rcases hcases with ⟨rfl, -, hqm⟩ | ⟨i, hik, rfl, hqi⟩ | ⟨j', rfl, hqj⟩
      · exact absurd (by rw [hy, hqm]) hne
      · refine ⟨fun hlt => ?_, hreg fun h => absurd h (by simp [hik.ne])⟩
        rcases hqi with ⟨ht, -⟩ | hqc
        · refine ⟨⟨i.1, hik⟩, ?_⟩
          have hi : (⟨i.1, hik⟩ : Fin k.1).castLE k.2.le = i := rfl
          simp only [Bool.not_false, level, outward, if_true, one_mul] at hpar
          have hs' : s = si ⟨i.1, hik⟩ := by
            refine (couponTails f).cutParam_injective r ?_
            have := hsiP ⟨i.1, hik⟩
            rw [hi, hr] at this
            rw [hpar, ht, this]
          simp only [hpj, hi, hr, ← hs']
        · exfalso
          rw [hy, hqc] at hlt
          have h2 := (couponTails f).legColumn_bottom_lt hik
          simp only [hxm] at hlt
          linarith
      · refine ⟨fun hlt => ?_, hreg fun h => absurd h (by simp)⟩
        exfalso
        rw [hy, hqj] at hlt
        have h2 := (couponTails f).legColumn_bottom_lt_top k j'
        simp only [hxm] at hlt
        linarith
    have hleft : (couponTangle f).IsStrandWord 0 xm z
        (TangleB.jetSigns ((List.finRange k.1).map pj)) := by
      refine ⟨_, fun j => ⟨?_, ?_⟩, ?_, ?_, rfl⟩
      · intro hj
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
        have hmem : pj i ∈ (couponTangle f).jets :=
          (mem_couponTangle_jets_iff f).2 ⟨_, si i, hsiI i, rfl⟩
        obtain ⟨h1, h2⟩ := hpjy i
        have hx := (couponDrawing f).legX_mem_Ioo ⟨c, false, i.castLE k.2.le⟩
        have hlt : (couponDrawing f).legX ⟨c, false, i.castLE k.2.le⟩ <
            (couponDrawing f).legX ⟨c, false, k⟩ := (couponDrawing f).legX_lt_legX i.2
        refine ⟨hmem, h2, by rw [h1]; linarith [hx.1], ?_⟩
        rw [h1, hxm]
        linarith
      · rintro ⟨hj, hz, -, hlt⟩
        obtain ⟨i, rfl⟩ := (hclass j hj hz hlt.ne).1 hlt
        exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
      · refine List.Pairwise.map _ ?_ (List.pairwise_lt_finRange _)
        intro i i' hii
        rw [(hpjy i).1, (hpjy i').1]
        have : (couponDrawing f).legX ⟨c, false, i.castLE k.2.le⟩ <
            (couponDrawing f).legX ⟨c, false, i'.castLE k.2.le⟩ :=
          (couponDrawing f).legX_lt_legX hii
        linarith
      · intro j hj
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hj
        have hmem : pj i ∈ (couponTangle f).jets :=
          (mem_couponTangle_jets_iff f).2 ⟨_, si i, hsiI i, rfl⟩
        refine (hclass _ hmem (hpjy i).2 ?_).2
        have hlt : (couponDrawing f).legX ⟨c, false, i.castLE k.2.le⟩ <
            (couponDrawing f).legX ⟨c, false, k⟩ := (couponDrawing f).legX_lt_legX i.2
        rw [(hpjy i).1, hxm]
        linarith
    have hfin : {j | j ∈ (couponTangle f).jets ∧ j.1.2.2 = z}.Finite := by
      refine TangleB.finite_jets_height_eq_of_nondegenerate _ fun κ t ht hκ h0 => ?_
      obtain ⟨κ', t', ht', hp', -, h2', -, -, halone⟩ := hturn
      have hj : (TangleB.comp (couponTangle f) κ t, deriv ((couponTangle f).comp κ) t) ∈
          (couponTangle f).jets := (couponTangle f).mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩
      have hx : ((couponTangle f).comp κ t).1 = xm := by
        by_contra hne
        exact (hclass _ hj hκ hne).2 h0
      have he : (couponTangle f).comp κ t = (couponTangle f).comp κ' t' :=
        halone _ hj (Prod.ext hx hκ)
      obtain ⟨rfl, rfl⟩ : κ = κ' ∧ t = t' := by
        rcases κ with i | i
        · rcases κ' with i' | i'
          · obtain ⟨h1, h2⟩ := (couponTangle f).arc_injective i i' t ht t' ht' he
            exact ⟨by rw [h1], h2⟩
          · exact (Diagram.InCentrePlane.isEmpty_circles (D := (couponCutting f).diagram)
              (couponCutting_annular f)).elim i'
        · exact (Diagram.InCentrePlane.isEmpty_circles (D := (couponCutting f).diagram)
            (couponCutting_annular f)).elim i
      rw [if_pos rfl] at h2'
      exact h2'.ne
    obtain ⟨R, hR⟩ := (couponTangle f).exists_isStrandWord_of_alone (x₀ := xm)
      (x₁ := (couponTangle f).width) hfin fun j hj =>
        ⟨(hclass j hj.1 hj.2.1 hj.2.2.1.ne').2, fun j' hj' hp =>
          TangleB.eq_of_proj_eq_of_depth_eq hp
            (((inCentrePlane_couponCutting f).jets_snd_fst (couponCutting_coupons f)
              (isCentred_couponCutting_bottom f) (isCentred_boundary Y) (couponCutting_annular f)
              hj').trans ((inCentrePlane_couponCutting f).jets_snd_fst (couponCutting_coupons f)
              (isCentred_couponCutting_bottom f) (isCentred_boundary Y) (couponCutting_annular f)
              hj.1).symm)⟩
    refine ⟨⟨TangleB.jetSigns ((List.finRange k.1).map pj), Gen.cap b, R⟩, ?_, ⟨b, rfl⟩,
      (couponTangle f).isClearLevel_zero_width z, xm, ?_, ?_, hturn, hleft, hR⟩
    · simp [TangleB.jetSigns]
    · linarith [hcol.1]
    · show xm < 1
      exact hcol.2
  choose sl hlen hcap hlayer using hcube
  refine ⟨(List.finRange _).reverse.map sl, ⟨(List.finRange _).reverse.map
    fun k => couponApexHeight f ⟨c, false, k⟩, (List.finRange _).reverse.map fun k => [sl k],
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (List.pairwise_lt_finRange _).imp fun h => couponApexHeight_lt f h
  · intro z hz
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
    have := couponApexHeight_mem f c k
    exact ⟨by linarith [this.1], show _ < (1 : ℝ) by linarith [this.2]⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun k _ => Or.inl ⟨by simp, sl k, hlayer k, rfl⟩
  · rw [List.flatten_eq_flatMap, List.flatMap_map, List.map_eq_flatMap]
    rfl
  · intro z _ hz
    refine ⟨(inCentrePlane_couponCutting f).exists_isLevelWord (couponCutting_coupons f)
      (isCentred_couponCutting_bottom f) (isCentred_boundary Y) (couponCutting_annular f)
      fun j hj hjz => couponTangle_snd_snd_ne_zero f hj fun c' i he => hz ?_, by simp⟩
    obtain rfl : c' = c := couponDrawing_coupon_eq f c' c
    exact List.mem_map.2 ⟨i, List.mem_reverse.2 (List.mem_finRange i), he.symm.trans hjz⟩
  · rw [List.forall₂_map_right_iff, ← List.map_coe_finRange_eq_range, ← List.map_reverse,
      List.forall₂_map_left_iff, List.forall₂_same]
    exact fun k _ => ⟨hlen k, hcap k⟩

end RibbonDiagramB

end
