/-
The classes of Whitney triangles of the finger move in genus one.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.MultiplicitiesDetermine
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.Count
import Canon.Lemmas.FloerAnalysis.TRI.DomainLocallyConstant

/-!
# The classes of triangles of the finger move

Every Whitney triangle of the meridian, the longitude and its finger lifts to the plane, and the
number of turns that its side on the longitude makes determines its class.  The basepoint has
multiplicity zero in each class, the two bigons of the longitude and the finger have opposite
multiplicities on the far sides.  So one class alone has no negative multiplicity.

## Main results

* `FurtherNotions.GenusOneTriangles.exists_isLift`: the lifts.
* `FurtherNotions.GenusOneTriangles.IsLift.mk_eq_mk`: the classes that they determine.
* `FurtherNotions.GenusOneTriangles.isTriangleMultiplicity_point`,
  `FurtherNotions.GenusOneTriangles.IsLift.multiplicities`: the multiplicities.
* `FurtherNotions.GenusOneTriangles.eq_of_multiplicities_nonneg`: one class without negative ones.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open HeegaardFloer.TorusDisk
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle

noncomputable section

namespace FurtherNotions.GenusOneTriangles

/-- A disc in the first symmetric product of the torus. -/
abbrev Disc := C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)

/-- The triangles of the finger move. -/
abbrev IsTriangle (u : Disc) : Prop :=
  IsWhitneyTriangle (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
    (torus (range ∘ finger)) xCorner thetaCorner vCorner u

/-- The classes of these triangles. -/
abbrev FingerClass := TriangleClass (torus (range ∘ lowerCircle)) (torus (range ∘ upperCircle))
  (torus (range ∘ finger)) xCorner thetaCorner vCorner

/-- The map `w` lifts the triangle `u` to the plane, its sides lie on the lines of the three circles
and the side on the longitude starts `k` turns above the first crossing. -/
structure IsLift (u : Disc) (w : C(closedBall (0 : ℂ) 1, ℂ)) (k : ℤ) : Prop where
  proj_eq (z : closedBall (0 : ℂ) 1) : AngleTorus.proj (w z) = coord (u z)
  right (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → (w z).im = π
  lower (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → (w z).re = π
  upper (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
    (w z).re = π + Real.cos (w z).im
  start (z : closedBall (0 : ℂ) 1) : (z : ℂ) = -1 → (w z).im = π / 2 + k * (2 * π)

/-- Every triangle has a lift. -/
theorem exists_isLift {u : Disc} (hu : IsTriangle u) : ∃ w k, IsLift u w k := by
  obtain ⟨hx, hy, -, hr, hl, hup⟩ := hu
  have hcI : (circlePt (-(π / 2)) : ℂ) = -Complex.I := coe_circlePt_neg_pi_div_two
  obtain ⟨w, hw0, hw⟩ := TorusDisk.exists_lift
    ⟨fun ζ => coord (u ζ), contMDiff_coord.continuous.comp u.continuous⟩ (circlePt (-(π / 2)))
    ⟨π, π⟩ (by
      show _ = coord (u _)
      rw [hx _ hcI, xCorner, coord_single]
      rfl)
  replace hw : ∀ ζ, AngleTorus.proj (w ζ) = coord (u ζ) := hw
  let re' : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re, by fun_prop⟩
  let im' : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).im, by fun_prop⟩
  let cv : C(closedBall (0 : ℂ) 1, ℝ) := ⟨fun ζ => (w ζ).re - Real.cos (w ζ).im, by fun_prop⟩
  have sideA : ∀ t ∈ Icc (-(π / 2)) (π / 2), Circle.exp (im' (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hr (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht))
    exact ((congrArg Prod.snd (hb.trans (hw _).symm)).symm :)
  have sideB : ∀ t ∈ Icc π (3 * π / 2), Circle.exp (re' (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hl (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2])) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])))
    exact ((congrArg Prod.fst (hb.trans (hw _).symm)).symm :)
  have sideC : ∀ t ∈ Icc (π / 2) π, Circle.exp (cv (circlePt t)) = Circle.exp π := by
    intro t ht
    obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 (hup (circlePt t) (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2))
    obtain rfl : b = Circle.exp (w (circlePt t)).im :=
      congrArg Prod.snd (hb.trans (hw _).symm)
    have e : Circle.exp (fingerHeight 1 _) = Circle.exp (w (circlePt t)).re :=
      congrArg Prod.fst (hb.trans (hw _).symm)
    rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at e
    show Circle.exp ((w (circlePt t)).re - Real.cos (w (circlePt t)).im) = _
    rw [Circle.exp_sub, ← e, ← Circle.exp_sub, add_sub_cancel_right]
  have hπ := Real.pi_pos
  have h1 : (circlePt π : ℂ) = -1 := Complex.exp_pi_mul_I
  have hre1 : (w (circlePt π)).re = π := by
    have := apply_circlePt_eq re' sideB ⟨le_rfl, by linarith⟩
      (t' := 3 * π / 2) ⟨by linarith, le_rfl⟩
    rw [circlePt_three_pi_div_two] at this
    exact this.trans (congrArg Complex.re hw0)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (w (circlePt π)).im = π / 2 + k * (2 * π) := by
    refine Circle.exp_eq_exp.1 ?_
    have := (hw (circlePt π)).trans (by rw [hy _ h1, thetaCorner, coord_single])
    exact congrArg Prod.snd this
  refine ⟨w, k, hw, fun z hz hre => ?_, fun z hz hre him => ?_, fun z hz hre him => ?_,
    fun z hz => ?_⟩
  · obtain ⟨t, ht, e⟩ := (mem_halfArc hz).1 hre
    rw [show z = circlePt t from Subtype.ext e.symm]
    exact (apply_circlePt_eq im' sideA ht (t' := -(π / 2)) ⟨le_rfl, by linarith⟩).trans
      (congrArg Complex.im hw0)
  · obtain ⟨t, ht, e⟩ := (mem_quarterArcs hz hre).1 him
    rw [show z = circlePt t from e.symm]
    exact (apply_circlePt_eq re' sideB ht (t' := π) ⟨le_rfl, by linarith⟩).trans hre1
  · obtain ⟨t, ht, e⟩ := (mem_quarterArcs hz hre).2 him
    rw [show z = circlePt t from e.symm]
    have hc : (w (circlePt π)).re - Real.cos (w (circlePt π)).im = π := by
      rw [hk, Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two, sub_zero, hre1]
    have : (w (circlePt t)).re - Real.cos (w (circlePt t)).im = π :=
      (apply_circlePt_eq cv sideC ht (t' := π) ⟨by linarith, le_rfl⟩).trans hc
    linarith
  · rw [show z = circlePt π from Subtype.ext (hz.trans h1.symm)]
    exact hk

/-- The map of the plane moved into the strip of the finger. -/
def clampStrip (w : ℂ) : ℂ := ⟨max (π - 1) (min (π + 1) w.re), w.im⟩

theorem continuous_clampStrip : Continuous clampStrip := by
  have h : clampStrip = fun w : ℂ =>
      ((max (π - 1) (min (π + 1) w.re) : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp [clampStrip]
  rw [h]
  fun_prop

theorem clampStrip_eq_self {w : ℂ} (h : w.re ∈ Icc (π - 1) (π + 1)) : clampStrip w = w :=
  Complex.ext (by rw [clampStrip, min_eq_right h.2, max_eq_right h.1]) rfl

/-- Where the lift is not right of the imaginary axis it lies in the strip of the finger. -/
theorem IsLift.mem_strip {u : Disc} {w : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ} (h : IsLift u w k)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) (hre : (z : ℂ).re ≤ 0) :
    (w z).re ∈ Icc (π - 1) (π + 1) := by
  rcases le_total (z : ℂ).im 0 with him | him
  · rw [h.lower z hz hre him]
    constructor <;> linarith
  · rw [h.upper z hz hre him]
    constructor <;> linarith [Real.neg_one_le_cos (w z).im, Real.cos_le_one (w z).im]

/-- **The basepoint has multiplicity zero** in every class. -/
theorem isTriangleMultiplicity_point {u : Disc} (hu : IsTriangle u) :
    IsTriangleMultiplicity point (Quot.mk _ ⟨u, hu⟩ : FingerClass) 0 := by
  obtain ⟨w, k, hw⟩ := exists_isLift hu
  have hc : Continuous single :=
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun _ => continuous_id)
  let F : unitInterval × closedBall (0 : ℂ) 1 → ℂ := fun p =>
    AffineMap.lineMap (w p.2) (clampStrip (w p.2)) (p.1 : ℝ)
  have hF : Continuous F := by
    have := continuous_clampStrip
    unfold F
    fun_prop
  have him : ∀ p : unitInterval × closedBall (0 : ℂ) 1, (F p).im = (w p.2).im := fun p => by
    simp [F, AffineMap.lineMap_apply, clampStrip]
  let U : C(unitInterval × closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ⟨fun p => single (AngleTorus.proj (F p)), hc.comp (AngleTorus.continuous_proj.comp hF)⟩
  have hfix : ∀ (s : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      U (s, z) = u z := fun s z hz hre => by
    show single (AngleTorus.proj (F (s, z))) = u z
    rw [show F (s, z) = w z by simp [F, clampStrip_eq_self (hw.mem_strip hz hre)], hw.proj_eq,
      single_coord]
  have hU : ∀ s : unitInterval, IsTriangle (U.curry s) := fun s => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
      fun z hz hre h => ?_, fun z hz hre h => ?_⟩
    · exact (hfix s z (by simp [hz]) (by simp [hz])).trans (h1 z hz)
    · exact (hfix s z (by simp [hz]) (by simp [hz])).trans (h2 z hz)
    · exact (hfix s z (by simp [hz]) (by simp [hz])).trans (h3 z hz)
    · refine (mem_torus_iff _ _).2 ?_
      show coord (single (AngleTorus.proj (F (s, z)))) ∈ _
      rw [coord_single, proj_right ((him (s, z)).trans (hw.right z hz hre))]
      exact mem_range_self _
    · exact (hfix s z hz hre).symm ▸ h5 z hz hre h
    · exact (hfix s z hz hre).symm ▸ h6 z hz hre h
  have h0 : U.curry 0 = u := ContinuousMap.ext fun z => by
    show single (AngleTorus.proj (F (0, z))) = u z
    rw [show F (0, z) = w z by simp [F], hw.proj_eq, single_coord]
  have H : ContinuousMap.HomotopicWith u (U.curry 1) IsTriangle :=
    ⟨{ toFun := U
       map_zero_left := fun z => congrArg (fun v : Disc => v z) h0
       map_one_left := fun _ => rfl
       prop' := fun s => hU s }⟩
  refine ⟨U.curry 1, hU 1, (Quot.sound H).symm, ∅, fun _ => 0,
    fun z hz => iff_of_false ?_ (Finset.notMem_empty z), by simp, by simp⟩
  rintro ⟨q, hq, j, hj⟩
  rw [show diskExtension (U.curry 1) z = U (1, ⟨z, hz⟩) from dif_pos hz] at hq
  have h1 : q j = AngleTorus.proj (F (1, ⟨z, hz⟩)) := congrFun (TorusModel.mk_injective hq) j
  rw [hj, show F (1, ⟨z, hz⟩) = clampStrip (w ⟨z, hz⟩) by simp [F]] at h1
  have hlow : π - 1 ≤ (clampStrip (w ⟨z, hz⟩)).re := le_max_left _ _
  have hupp : (clampStrip (w ⟨z, hz⟩)).re ≤ π + 1 :=
    max_le (by linarith) (min_le_left _ _)
  have := eq_of_exp_eq (a := (clampStrip (w ⟨z, hz⟩)).re) (b := 0) (by
    rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
    (((congrArg (fun p : AngleTorus => p.1) h1).symm).trans Circle.exp_zero.symm)
  linarith [Real.pi_gt_three]

/-! ### The sides -/

/-- The angles of the sides of a lifted triangle on their circles. -/
def sideAngles (w : C(closedBall (0 : ℂ) 1, ℂ)) : ℕ → Fin 1 → ℝ → ℝ
  | 0, _, t => (w (circlePt t)).re
  | _, _, t => (w (circlePt t)).im

/-- They are boundary lifts of the triangle. -/
theorem IsLift.isBoundaryLift {u : Disc} {w : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ}
    (h : IsLift u w k) : ∀ i < 3, IsBoundaryLift
      (Polygon.triangleFamilies lowerCircle upperCircle finger i) u (Polygon.triangleTimes i)
      (Polygon.triangleTimes (i + 1)) (sideAngles w i) := by
  have hre : Continuous fun t => (w (circlePt t)).re :=
    Complex.continuous_re.comp (w.continuous.comp continuous_circlePt)
  have him : Continuous fun t => (w (circlePt t)).im :=
    Complex.continuous_im.comp (w.continuous.comp continuous_circlePt)
  have key : ∀ t : ℝ, diskExtension u (Complex.exp (t * Complex.I)) =
      SymmetricProductSpace.mk fun _ => AngleTorus.proj (w (circlePt t)) := fun t => by
    rw [h.proj_eq, show diskExtension u (Complex.exp (t * Complex.I)) = u (circlePt t) from
      dif_pos (mem_closedBall_zero_iff.2 (norm_circlePt t).le)]
    exact (single_coord _).symm
  intro i hi
  match i, hi with
  | 0, _ =>
    refine ⟨fun _ => hre.continuousOn, fun t ht => ?_⟩
    rw [key, proj_right (h.right _ (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht))]
    exact congrArg _ (funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]; rfl)
  | 1, _ =>
    refine ⟨fun _ => him.continuousOn, fun t ht => ?_⟩
    have ht1 : π / 2 ≤ t := ht.1
    have ht2 : t ≤ π := ht.2
    rw [key, proj_upper (h.upper _ (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht1 (by linarith [Real.pi_pos])) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) ht2))]
    exact congrArg _ (funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]; rfl)
  | 2, _ =>
    refine ⟨fun _ => him.continuousOn, fun t ht => ?_⟩
    have ht1 : π ≤ t := ht.1
    have ht2 : t ≤ 3 * π / 2 := ht.2
    rw [key, proj_lower (h.lower _ (norm_circlePt t) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos])
        (by linarith)) (by
      rw [coe_circlePt, Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))]
    exact congrArg _ (funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]; rfl)

/-- The ends of the sides. -/
theorem IsLift.ends {u : Disc} {w : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ} (h : IsLift u w k) :
    (w (circlePt (-(π / 2)))).re = π ∧ (w (circlePt (π / 2))).re = π - 1 ∧
      (w (circlePt (π / 2))).im = π ∧ (w (circlePt π)).im = π / 2 + k * (2 * π) ∧
      (w (circlePt (3 * π / 2))).im = π := by
  have h1 := coe_circlePt_neg_pi_div_two
  have h2 := coe_circlePt_pi_div_two
  have hi := h.right (circlePt (π / 2)) (norm_circlePt _) (by rw [h2]; simp)
  refine ⟨h.lower _ (norm_circlePt _) (by rw [h1]; simp) (by rw [h1]; simp), ?_, hi,
    h.start _ Complex.exp_pi_mul_I, ?_⟩
  · rw [h.upper _ (norm_circlePt _) (by rw [h2]; simp) (by rw [h2]; simp), hi, Real.cos_pi]
    ring
  · rw [circlePt_three_pi_div_two]
    exact h.right _ (norm_circlePt _) (by rw [h1]; simp)

/-- **Triangles with equally many turns have one class.** -/
theorem IsLift.mk_eq_mk {u u' : Disc} {w w' : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ}
    (h : IsLift u w k) (h' : IsLift u' w' k) (hu : IsTriangle u) (hu' : IsTriangle u') :
    (Quot.mk _ ⟨u, hu⟩ : FingerClass) = Quot.mk _ ⟨u', hu'⟩ := by
  obtain ⟨u₁, hu₁, hh, hbd⟩ := FurtherTheory.exists_homotopicWith_eq_on_circle isCurveFamily_lower
    isCurveFamily_upper isCurveFamily_finger hu hu' h.isBoundaryLift h'.isBoundaryLift
    fun i hi _ => by
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.ends
      obtain ⟨b1, b2, b3, b4, b5⟩ := h'.ends
      match i, hi with
      | 0, _ => exact congrArg₂ (· - ·) (a2.trans b2.symm) (a1.trans b1.symm)
      | 1, _ => exact congrArg₂ (· - ·) (a4.trans b4.symm) (a3.trans b3.symm)
      | 2, _ => exact congrArg₂ (· - ·) (a5.trans b5.symm) (a4.trans b4.symm)
  refine (Quot.sound hh : _ = Quot.mk _ ⟨u₁, hu₁⟩).trans
    (FurtherTheory.triangleClass_eq_of_homotopicRel hu₁ hu'
      (FurtherTheory.homotopicRel_of_differenceDisk (h := hbd)
        (DomainDetermines.homotopicRel_const_of_genus_one Surface.isOfType_torus rfl _
          fun z hz => FurtherTheory.differenceDisk_of_norm_eq_one hz)))

/-! ### The multiplicities -/

/-- The point of the plane lies over no point of the three circles. -/
def IsOff (w : ℂ) : Prop :=
  Circle.exp w.im ≠ Circle.exp π ∧ Circle.exp w.re ≠ Circle.exp π ∧
    Circle.exp w.re ≠ Circle.exp (π + Real.cos w.im)

/-- Such a point projects to one off the circles. -/
theorem IsOff.notMem {w : ℂ} (h : IsOff w) : (∀ j, AngleTorus.proj w ∉ range (lowerCircle j)) ∧
    (∀ j, AngleTorus.proj w ∉ range (upperCircle j)) ∧
      ∀ j, AngleTorus.proj w ∉ range (finger j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rintro ⟨u, hu⟩
    exact h.1 (congrArg (fun p : AngleTorus => p.2) hu).symm
  · rintro ⟨u, hu⟩
    exact h.2.1 (congrArg (fun p : AngleTorus => p.1) hu).symm
  · rintro ⟨u, hu⟩
    obtain rfl : u = Circle.exp w.im := congrArg (fun p : AngleTorus => p.2) hu
    refine h.2.2 ((congrArg (fun p : AngleTorus => p.1) hu).symm.trans ?_)
    show Circle.exp (fingerHeight 1 _) = _
    rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The multiplicities agree at the points under a convex set off the lines of the circles. -/
theorem isTriangleMultiplicity_of_convex {C : Set ℂ} (hC : Convex ℝ C) (hoff : ∀ w ∈ C, IsOff w)
    {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) {n : ℤ} {ψ : FingerClass}
    (h : IsTriangleMultiplicity (AngleTorus.proj a) ψ n) :
    IsTriangleMultiplicity (AngleTorus.proj b) ψ n := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  have hoff' := fun w hw => (hoff w hw).notMem
  refine (isTriangleMultiplicity_mk_iff (hoff' b hb).1 (hoff' b hb).2.1 (hoff' b hb).2.2 hu).2 ?_
  refine HasDiscWinding.of_isPreconnected SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension u)
    (hC.isPreconnected.image _ AngleTorus.continuous_proj.continuousOn) ?_
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
    ((isTriangleMultiplicity_mk_iff (hoff' a ha).1 (hoff' a ha).2.1 (hoff' a ha).2.2 hu).1 h)
  rintro _ ⟨w, hw, rfl⟩
  exact (triangle_boundary_off (hoff' w hw).1 (hoff' w hw).2.1 (hoff' w hw).2.2 hu).2

/-- The points beside the longitude. -/
theorem sidePoint_upper (θ ε : ℝ) :
    sidePoint (upperCircle 0) θ ε = AngleTorus.proj ⟨π - ε, θ⟩ := by
  have hv : velocity (upperCircle 0) (Circle.exp θ) = Complex.I := AngleTorus.deriv_chartAt_snd _ _
  have h0 : ∀ p : AngleTorus, chartAt ℂ p p = 0 := fun p => by
    show AngleTorus.chart p p = 0
    rw [AngleTorus.chart_apply]
    simp [AngleTorus.angleChart]
  rw [sidePoint, hv, h0, zero_add]
  show (AngleTorus.chart _).symm _ = _
  rw [AngleTorus.chart_symm_apply]
  refine Prod.ext ?_ ?_
  · show Circle.exp π * Circle.exp _ = Circle.exp _
    rw [← Circle.exp_add]
    congr 1
    simp [sub_eq_add_neg]
  · show Circle.exp θ * Circle.exp _ = Circle.exp _
    rw [← Circle.exp_add]
    congr 1
    simp

/-- **The jump across the longitude** counts the turns of the side. -/
theorem IsLift.eventually_sub_eq {u : Disc} {w : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ}
    (h : IsLift u w k) (hu : IsTriangle u) {θ : ℝ} (h1 : Circle.exp θ ≠ Circle.exp π)
    (h2 : Circle.exp π ≠ Circle.exp (π + Real.cos θ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n m : ℤ, IsOff ⟨π - ε, θ⟩ → IsOff ⟨π + ε, θ⟩ →
      IsTriangleMultiplicity (AngleTorus.proj ⟨π - ε, θ⟩) (Quot.mk _ ⟨u, hu⟩ : FingerClass) n →
      IsTriangleMultiplicity (AngleTorus.proj ⟨π + ε, θ⟩) (Quot.mk _ ⟨u, hu⟩ : FingerClass) m →
      n - m = crossCount θ (π / 2 + k * (2 * π)) π := by
  classical
  set ψ : FingerClass := Quot.mk _ ⟨u, hu⟩
  choose! f hf using fun (p : AngleTorus) (ha : ∀ j, p ∉ range (lowerCircle j))
    (hb : ∀ j, p ∉ range (upperCircle j)) (hc : ∀ j, p ∉ range (finger j)) =>
      (existsUnique_isTriangleMultiplicity ha hb hc ψ).exists
  have huniq : ∀ {w : ℂ} (_ : IsOff w) {n : ℤ}, IsTriangleMultiplicity (AngleTorus.proj w) ψ n →
      n = f (AngleTorus.proj w) := fun {w} hw {n} hn =>
    (existsUnique_isTriangleMultiplicity hw.notMem.1 hw.notMem.2.1 hw.notMem.2.2 ψ).unique hn
      (hf _ hw.notMem.1 hw.notMem.2.1 hw.notMem.2.2)
  have hoff : ∀ i < 3, i ≠ 2 → ∀ j, upperCircle 0 (Circle.exp θ) ∉
      range (Polygon.triangleFamilies lowerCircle upperCircle finger i j) := by
    intro i hi hne j
    match i, hi with
    | 0, _ =>
      rintro ⟨s, hs⟩
      exact h1 (congrArg (fun p : AngleTorus => p.2) hs).symm
    | 1, _ =>
      rintro ⟨s, hs⟩
      obtain rfl : s = Circle.exp θ := congrArg (fun p : AngleTorus => p.2) hs
      refine h2 ((congrArg (fun p : AngleTorus => p.1) hs).symm.trans ?_)
      show Circle.exp (fingerHeight 1 _) = _
      rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    | 2, _ => exact absurd rfl hne
  have hj := hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le
    Polygon.triangleTimes_three (fun i hi => match i, hi with
      | 0, _ => isCurveFamily_lower
      | 1, _ => isCurveFamily_finger
      | 2, _ => isCurveFamily_upper) h.isBoundaryLift
    (fun p hp => (isTriangleMultiplicity_mk_iff (hp 0 (by omega)) (hp 2 (by omega))
      (hp 1 (by omega)) hu).1 (hf p (hp 0 (by omega)) (hp 2 (by omega)) (hp 1 (by omega))))
    (show 2 < 3 by omega) 0 θ hoff
  have e1 : sideAngles w 2 0 (Polygon.triangleTimes 2) = π / 2 + k * (2 * π) := h.ends.2.2.2.1
  have e2 : sideAngles w 2 0 (Polygon.triangleTimes (2 + 1)) = π := h.ends.2.2.2.2
  rw [e1, e2] at hj
  filter_upwards [hj] with ε hε n m hn hm hn' hm'
  rw [huniq hn hn', huniq hm hm', ← hε]
  show _ = f (sidePoint (upperCircle 0) θ ε) - f (sidePoint (upperCircle 0) θ (-ε))
  rw [sidePoint_upper, sidePoint_upper, sub_neg_eq_add]

/-- A point between the finger and the longitude, beyond the meridian. -/
def leftPoint : AngleTorus := AngleTorus.proj ⟨π - 1 / 4, 5 * π / 4⟩

/-- A point between the longitude and the finger on the other side. -/
def rightPoint : AngleTorus := AngleTorus.proj ⟨π + 1 / 4, 0⟩

/-- A point of the plane over none of the circles, by bounds for its coordinates. -/
theorem isOff_of_bounds {w : ℂ} (hre : w.re ∈ Icc 0 (2 * π))
    (him : w.im ∈ Icc (-(π / 2)) (3 * π / 2)) (h1 : w.im ≠ π) (h2 : w.re ≠ π)
    (h3 : w.re ≠ π + Real.cos w.im) : IsOff w := by
  have hc := Real.neg_one_le_cos w.im
  have hc' := Real.cos_le_one w.im
  have hπ := Real.pi_gt_three
  refine ⟨fun h => h1 (eq_of_exp_eq ?_ h), fun h => h2 (eq_of_exp_eq ?_ h),
    fun h => h3 (eq_of_exp_eq ?_ h)⟩ <;> rw [abs_lt] <;> constructor <;>
      linarith [hre.1, hre.2, him.1, him.2]

/-- The passages of the side on the longitude. -/
theorem crossCount_turns (k : ℤ) :
    crossCount (5 * π / 4) (π / 2 + k * (2 * π)) π = -k ∧
      crossCount 0 (π / 2 + k * (2 * π)) π = -k := by
  have hπ := Real.pi_ne_zero
  constructor
  · rw [crossCount, show (π - 5 * π / 4) / (2 * π) = -(1 / 8 : ℝ) by field_simp; ring,
      show (π / 2 + k * (2 * π) - 5 * π / 4) / (2 * π) = -(3 / 8 : ℝ) + k by field_simp; ring,
      Int.floor_add_intCast, show ⌊-(1 / 8 : ℝ)⌋ = -1 by norm_num,
      show ⌊-(3 / 8 : ℝ)⌋ = -1 by norm_num]
    ring
  · rw [crossCount, show (π - 0) / (2 * π) = (1 / 2 : ℝ) by field_simp; ring,
      show (π / 2 + k * (2 * π) - 0) / (2 * π) = (1 / 4 : ℝ) + k by field_simp; ring,
      Int.floor_add_intCast, show ⌊(1 / 2 : ℝ)⌋ = 0 by norm_num,
      show ⌊(1 / 4 : ℝ)⌋ = 0 by norm_num]
    ring

/-- The finger at the height of the first point. -/
theorem cos_five_pi_div_four_lt : Real.cos (5 * π / 4) < -(1 / 2) := by
  rw [show 5 * π / 4 = π / 4 + π by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  have : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- **The multiplicities of a class** are given by its turns. -/
theorem IsLift.multiplicities {u : Disc} {w : C(closedBall (0 : ℂ) 1, ℂ)} {k : ℤ}
    (h : IsLift u w k) (hu : IsTriangle u) :
    IsTriangleMultiplicity leftPoint (Quot.mk _ ⟨u, hu⟩ : FingerClass) (-k) ∧
      IsTriangleMultiplicity rightPoint (Quot.mk _ ⟨u, hu⟩ : FingerClass) k := by
  have hπ := Real.pi_gt_three
  have h54 := cos_five_pi_div_four_lt
  have hex : ∀ {w : ℂ}, IsOff w →
      ∃ n, IsTriangleMultiplicity (AngleTorus.proj w) (Quot.mk _ ⟨u, hu⟩ : FingerClass) n :=
    fun hw => (existsUnique_isTriangleMultiplicity hw.notMem.1 hw.notMem.2.1 hw.notMem.2.2 _).exists
  have h0 := isTriangleMultiplicity_point hu
  have hbox : ∀ a b c d : ℝ, Convex ℝ {w : ℂ | w.re ∈ Icc a b ∧ w.im ∈ Icc c d} := fun a b c d =>
    ((convex_Icc a b).affine_preimage (Complex.reLm.toAffineMap)).inter
      ((convex_Icc c d).affine_preimage (Complex.imLm.toAffineMap))
  constructor
  · obtain ⟨ε, hε, h0ε, hε1⟩ := ((h.eventually_sub_eq hu (θ := 5 * π / 4) (fun e => by
      have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) e
      linarith) (fun e => by
      have := eq_of_exp_eq (by
        rw [abs_lt]; constructor <;> linarith [Real.neg_one_le_cos (5 * π / 4)]) e
      linarith)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
    have hl : ∀ w ∈ {w : ℂ | w.re ∈ Icc (π - 1 / 4) (π - ε) ∧ w.im ∈ Icc (5 * π / 4) (5 * π / 4)},
        IsOff w := by
      rintro w ⟨⟨a1, a2⟩, a3, a4⟩
      obtain e : w.im = 5 * π / 4 := le_antisymm a4 a3
      exact isOff_of_bounds ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by rw [e]; intro; linarith) (by intro; linarith) (by rw [e]; intro; linarith)
    have hr : ∀ w ∈ {w : ℂ | w.re ∈ Icc (π + ε) (2 * π) ∧ w.im ∈ Icc (5 * π / 4) (3 * π / 2)},
        IsOff w := by
      rintro w ⟨⟨a1, a2⟩, a3, a4⟩
      have hc : Real.cos w.im ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      exact isOff_of_bounds ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by intro; linarith) (by intro; linarith) (by intro; linarith)
    have m1 : (⟨π - ε, 5 * π / 4⟩ : ℂ) ∈ {w : ℂ | w.re ∈ Icc (π - 1 / 4) (π - ε) ∧
        w.im ∈ Icc (5 * π / 4) (5 * π / 4)} := ⟨⟨by linarith, le_rfl⟩, le_rfl, le_rfl⟩
    have m2 : (⟨π + ε, 5 * π / 4⟩ : ℂ) ∈ {w : ℂ | w.re ∈ Icc (π + ε) (2 * π) ∧
        w.im ∈ Icc (5 * π / 4) (3 * π / 2)} := ⟨⟨le_rfl, by linarith⟩, le_rfl, by linarith⟩
    obtain ⟨n, hn⟩ := hex (hl _ m1)
    have hp : point = AngleTorus.proj ⟨2 * π, 3 * π / 2⟩ := by
      refine Prod.ext Circle.exp_two_pi.symm ?_
      show Circle.exp (-(π / 2)) = Circle.exp (3 * π / 2)
      rw [show 3 * π / 2 = -(π / 2) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have hm := isTriangleMultiplicity_of_convex (hbox _ _ _ _) hr
      (a := ⟨2 * π, 3 * π / 2⟩) ⟨⟨by linarith, le_rfl⟩, by linarith, le_rfl⟩ m2 (hp ▸ h0)
    have e := hε n 0 (hl _ m1) (hr _ m2) hn hm
    rw [sub_zero, (crossCount_turns k).1] at e
    rw [← e]
    exact isTriangleMultiplicity_of_convex (hbox _ _ _ _) hl m1
      (b := ⟨π - 1 / 4, 5 * π / 4⟩) ⟨⟨le_rfl, by linarith⟩, le_rfl, le_rfl⟩ hn
  · obtain ⟨ε, hε, h0ε, hε1⟩ := ((h.eventually_sub_eq hu (θ := 0) (fun e => by
      have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) e
      linarith) (fun e => by
      rw [Real.cos_zero] at e
      have := eq_of_exp_eq (by rw [abs_lt]; constructor <;> linarith) e
      linarith)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
    have hr : ∀ w ∈ {w : ℂ | w.re ∈ Icc (π + ε) (π + 1 / 4) ∧ w.im ∈ Icc (0 : ℝ) 0},
        IsOff w := by
      rintro w ⟨⟨a1, a2⟩, a3, a4⟩
      obtain e : w.im = 0 := le_antisymm a4 a3
      exact isOff_of_bounds ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by rw [e]; intro; linarith) (by intro; linarith)
        (by rw [e, Real.cos_zero]; intro; linarith)
    have hl : ∀ w ∈ {w : ℂ | w.re ∈ Icc 0 (π - ε) ∧ w.im ∈ Icc (-(π / 2)) 0}, IsOff w := by
      rintro w ⟨⟨a1, a2⟩, a3, a4⟩
      have hc : 0 ≤ Real.cos w.im := Real.cos_nonneg_of_mem_Icc ⟨a3, by linarith⟩
      exact isOff_of_bounds ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by intro; linarith) (by intro; linarith) (by intro; linarith)
    have m1 : (⟨π - ε, 0⟩ : ℂ) ∈ {w : ℂ | w.re ∈ Icc 0 (π - ε) ∧ w.im ∈ Icc (-(π / 2)) 0} :=
      ⟨⟨by show 0 ≤ π - ε; linarith, le_rfl⟩, by show -(π / 2) ≤ 0; linarith, le_rfl⟩
    have m2 : (⟨π + ε, 0⟩ : ℂ) ∈ {w : ℂ | w.re ∈ Icc (π + ε) (π + 1 / 4) ∧
        w.im ∈ Icc (0 : ℝ) 0} := ⟨⟨le_rfl, by show π + ε ≤ _; linarith⟩, le_rfl, le_rfl⟩
    obtain ⟨n, hn⟩ := hex (hr _ m2)
    have hp : point = AngleTorus.proj ⟨0, -(π / 2)⟩ := Prod.ext Circle.exp_zero.symm rfl
    have hm := isTriangleMultiplicity_of_convex (hbox _ _ _ _) hl
      (a := ⟨0, -(π / 2)⟩) ⟨⟨le_rfl, by show 0 ≤ π - ε; linarith⟩, le_rfl, by
        show -(π / 2) ≤ 0; linarith⟩ m1 (hp ▸ h0)
    have e := hε 0 n (hl _ m1) (hr _ m2) hm hn
    rw [zero_sub, (crossCount_turns k).2, neg_inj] at e
    rw [← e]
    exact isTriangleMultiplicity_of_convex (hbox _ _ _ _) hr m2
      (b := ⟨π + 1 / 4, 0⟩) ⟨⟨by show π + ε ≤ _; linarith, le_rfl⟩, le_rfl, le_rfl⟩ hn

/-- The basepoint and the two points between the longitude and the finger. -/
def markedPoints : Set AngleTorus := {point, leftPoint, rightPoint}

/-- They are off the circles. -/
theorem notMem_of_mem_markedPoints {p : AngleTorus} (hp : p ∈ markedPoints) (k : Fin 1) :
    p ∉ range (lowerCircle k) ∧ p ∉ range (upperCircle k) ∧ p ∉ range (finger k) := by
  have hπ := Real.pi_gt_three
  have h54 := cos_five_pi_div_four_lt
  have key : ∀ {w : ℂ}, IsOff w → AngleTorus.proj w ∉ range (lowerCircle k) ∧
      AngleTorus.proj w ∉ range (upperCircle k) ∧ AngleTorus.proj w ∉ range (finger k) := fun h =>
    ⟨h.notMem.1 k, h.notMem.2.1 k, h.notMem.2.2 k⟩
  rcases hp with rfl | rfl | rfl
  · exact point_notMem k
  · exact key (isOff_of_bounds ⟨by show 0 ≤ π - 1 / 4; linarith, by show π - 1 / 4 ≤ _; linarith⟩
      ⟨by show _ ≤ 5 * π / 4; linarith, by show 5 * π / 4 ≤ _; linarith⟩
      (fun h : 5 * π / 4 = π => by linarith) (fun h : π - 1 / 4 = π => by linarith)
      fun h : π - 1 / 4 = π + Real.cos (5 * π / 4) => by linarith)
  · exact key (isOff_of_bounds ⟨by show 0 ≤ π + 1 / 4; linarith, by show π + 1 / 4 ≤ _; linarith⟩
      ⟨by show _ ≤ (0 : ℝ); linarith, by show (0 : ℝ) ≤ _; linarith⟩
      (fun h : (0 : ℝ) = π => by linarith) (fun h : π + 1 / 4 = π => by linarith)
      fun h : π + 1 / 4 = π + Real.cos 0 => by rw [Real.cos_zero] at h; linarith)

/-- **One class alone has no negative multiplicity** at these points, and it vanishes there. -/
theorem eq_of_multiplicities_nonneg {ψ ψ' : FingerClass}
    (h : ∀ p ∈ markedPoints, ∀ m, IsTriangleMultiplicity p ψ m → 0 ≤ m)
    (h' : ∀ p ∈ markedPoints, ∀ m, IsTriangleMultiplicity p ψ' m → 0 ≤ m) :
    ψ = ψ' ∧ ∀ p ∈ markedPoints, IsTriangleMultiplicity p ψ 0 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨w, k, hw⟩ := exists_isLift hu
  obtain ⟨w', k', hw'⟩ := exists_isLift hu'
  obtain ⟨a, b⟩ := hw.multiplicities hu
  obtain ⟨a', b'⟩ := hw'.multiplicities hu'
  have hl : leftPoint ∈ markedPoints := Or.inr (Or.inl rfl)
  have hr : rightPoint ∈ markedPoints := Or.inr (Or.inr rfl)
  have e : k = 0 := by
    have := h _ hl _ a
    have := h _ hr _ b
    omega
  have e' : k' = 0 := by
    have := h' _ hl _ a'
    have := h' _ hr _ b'
    omega
  subst e e'
  refine ⟨hw.mk_eq_mk hw' hu hu', ?_⟩
  rintro p (rfl | rfl | rfl)
  exacts [isTriangleMultiplicity_point hu, a, b]

/-! ### The regions -/

/-- Where two circles have a connected complement one point meets every region. -/
theorem meetsEveryRegion_of_isPreconnected {a b : Fin 1 → Circle → AngleTorus} {P : Set AngleTorus}
    (h : IsPreconnected (univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b)))
    {q : AngleTorus} (hq : q ∈ P) (ha : ∀ j, q ∉ range (a j)) (hb : ∀ j, q ∉ range (b j)) :
    MeetsEveryRegion (range ∘ a) (range ∘ b) P := fun x hx => by
  have e : (⋃ k, (range ∘ a) k ∪ (range ∘ b) k)ᶜ =
      univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b) := by
    rw [iUnion_union_distrib, compl_eq_univ_sdiff]
    rfl
  refine ⟨q, hq, ?_⟩
  have hx' : x ∈ (⋃ k, (range ∘ a) k ∪ (range ∘ b) k)ᶜ := hx
  rw [e] at hx' ⊢
  refine h.subset_connectedComponentIn hx' subset_rfl ⟨trivial, ?_⟩
  rintro (hm | hm)
  · exact (mem_iUnion.1 hm).elim ha
  · exact (mem_iUnion.1 hm).elim hb

end FurtherNotions.GenusOneTriangles

end
