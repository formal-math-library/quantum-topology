import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.ContractibleLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.LevelImages
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.LoopIsotopies

/-!
# The diagonal loop on the level

The diagonal loop encloses `(-2, -1)` and `(0, 1)`, seen from the centre of the band. Sheared along
the horizontals it goes to a loop that the straightening fixes, and then to one that encloses the
half ring `1 ≤ r ≤ 3` on the left. On the level this is a loop of one cell off the central square.

## Main results

* `Canon.PretzelTwoThree.exists_isCellLoop_diagonalLoop`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (planeManifoldOrientation)
open Skein.FourPuncturedSphere (ellipsePoint contDiff_ellipsePoint periodic_ellipsePoint
  ellipsePoint_injective deriv_ellipsePoint_ne diagonalLoop)
open Canon.PlatModel (IsPlaneLoop skein_eq_of_planeFamily)

/-- The plane sheared along the horizontals by a function of the height. -/
def heightShear (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + g p.2, p.2)

lemma isPlaneLoop_heightShear {W : TopologicalSpace.Opens (ℝ × ℝ)} {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1)
    (hinj : ∀ s t, f s = f t → ∃ m : ℤ, t = s + m) (himm : ∀ t, deriv f t ≠ 0)
    (hm : ∀ t, heightShear g (f t) ∈ W) : IsPlaneLoop W fun t => heightShear g (f t) := by
  refine ⟨(hf.fst.add (hg.comp hf.snd)).prodMk hf.snd, hm, fun t => congrArg _ (hper t),
    fun s t e => ?_, fun t e => ?_⟩
  · simp only [heightShear, Prod.mk.injEq] at e
    exact hinj s t (Prod.ext (by rw [e.2] at e; exact add_right_cancel e.1) e.2)
  · have h := (hf.differentiable (by simp) t).hasDerivAt
    have h1 : HasDerivAt (fun t => (f t).1) (deriv f t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have h2 : HasDerivAt (fun t => (f t).2) (deriv f t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
    have hd : HasDerivAt (fun t => heightShear g (f t)) _ t :=
      (h1.add ((hg.differentiable (by simp) _).hasDerivAt.comp t h2)).prodMk h2
    rw [hd.deriv, Prod.mk_eq_zero] at e
    exact himm t (Prod.ext (by simpa [e.2] using e.1) e.2)

/-- An ellipse misses a point whose coordinates in its two semi-diameters are not of norm one. -/
lemma ellipsePoint_ne {O U V p : ℝ × ℝ}
    (h : ((p.1 - O.1) * V.2 - (p.2 - O.2) * V.1) ^ 2 +
      (U.1 * (p.2 - O.2) - U.2 * (p.1 - O.1)) ^ 2 ≠ (U.1 * V.2 - U.2 * V.1) ^ 2) (t : ℝ) :
    ellipsePoint O U V t ≠ p := fun e => by
  subst e
  refine h ?_
  simp only [ellipsePoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (U.1 * V.2 - U.2 * V.1) ^ 2 * sin_sq_add_cos_sq (2 * π * t)

/-- The shift that pulls the left side of the origin past the band. -/
def wideShift (y : ℝ) : ℝ := -4 * (step (-7 / 5) (-23 / 20) y - step (3 / 4) (19 / 20) y)

/-- The shift that pulls only the origin past the loop. -/
def thinShift (y : ℝ) : ℝ := -(13 / 2) * (step (-1 / 2) (-1 / 4) y - step (1 / 4) (1 / 2) y)

lemma contDiff_wideShift : ContDiff ℝ ∞ wideShift :=
  contDiff_const.mul ((contDiff_step _ _).sub (contDiff_step _ _))

lemma contDiff_thinShift : ContDiff ℝ ∞ thinShift :=
  contDiff_const.mul ((contDiff_step _ _).sub (contDiff_step _ _))

lemma wideShift_of_mem {y : ℝ} (h₁ : -23 / 20 ≤ y) (h₂ : y ≤ 3 / 4) : wideShift y = -4 := by
  rw [wideShift, step_of_ge (by norm_num) h₁, step_of_le (by norm_num) h₂]; norm_num

lemma wideShift_of_far {y : ℝ} (h : y ≤ -7 / 5 ∨ 19 / 20 ≤ y) : wideShift y = 0 := by
  rcases h with h | h
  · rw [wideShift, step_of_le (by norm_num) h, step_of_le (by norm_num) (by linarith)]; norm_num
  · rw [wideShift, step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) h]; norm_num

lemma wideShift_bounds (y : ℝ) : wideShift y ∈ Icc (-4 : ℝ) 0 := by
  rw [wideShift]
  have a := step_le_one (-7 / 5) (-23 / 20) y
  have a' := step_nonneg (-7 / 5) (-23 / 20) y
  have b := step_le_one (3 / 4) (19 / 20) y
  have b' := step_nonneg (3 / 4) (19 / 20) y
  refine ⟨by linarith, ?_⟩
  rcases le_total y (3 / 4) with h | h
  · rw [step_of_le (a := 3 / 4) (b := 19 / 20) (by norm_num) h]; linarith
  · rw [step_of_ge (a := -7 / 5) (b := -23 / 20) (by norm_num) (by linarith)]; linarith

lemma thinShift_zero : thinShift 0 = -(13 / 2) := by
  rw [thinShift, step_of_ge (by norm_num) (by norm_num), step_of_le (by norm_num) (by norm_num)]
  norm_num

lemma thinShift_of_far {y : ℝ} (h : 1 / 2 ≤ |y|) : thinShift y = 0 := by
  rcases le_abs.1 h with h | h
  · rw [thinShift, step_of_ge (by norm_num) (by linarith), step_of_ge (by norm_num) h]; norm_num
  · rw [thinShift, step_of_le (by norm_num) (by linarith), step_of_le (by norm_num) (by linarith)]
    norm_num

lemma thinShift_bounds (y : ℝ) : thinShift y ∈ Icc (-(13 / 2) : ℝ) 0 := by
  rw [thinShift]
  have a := step_le_one (-1 / 2) (-1 / 4) y
  have b' := step_nonneg (1 / 4) (1 / 2) y
  have b := step_le_one (1 / 4) (1 / 2) y
  have a' := step_nonneg (-1 / 2) (-1 / 4) y
  refine ⟨by linarith, ?_⟩
  rcases le_total y (1 / 4) with h | h
  · rw [step_of_le (a := 1 / 4) (b := 1 / 2) (by norm_num) h]; linarith
  · rw [step_of_ge (a := -1 / 2) (b := -1 / 4) (by norm_num) (by linarith)]; linarith

/-- From the diagonal loop to the loop that the straightening fixes. -/
def wideningLoop (s t : ℝ) : ℝ × ℝ :=
  heightShear (fun y => s * wideShift y) (ellipsePoint (-1 + s, -(12 / 5) * s)
    (39 / 10 * s, -(1 / 2) * (1 - s)) (5 / 4 * (1 - s), 5 / 4 + 49 / 20 * s) t)

lemma isPlaneLoop_wideningLoop {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop centredPlane (wideningLoop s) := by
  obtain ⟨h0, h1⟩ := hs
  have hp := mul_nonneg h0 (sub_nonneg.2 h1)
  have hdet : 39 / 10 * s * (5 / 4 + 49 / 20 * s) -
      -(1 / 2) * (1 - s) * (5 / 4 * (1 - s)) ≠ 0 := by
    refine ne_of_gt ?_
    nlinarith
  refine isPlaneLoop_heightShear (contDiff_const.mul contDiff_wideShift)
    (contDiff_ellipsePoint _ _ _) (periodic_ellipsePoint _ _ _) (ellipsePoint_injective hdet)
    (deriv_ellipsePoint_ne hdet) fun t => mem_centredPlane.2 ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  all_goals
    simp only [heightShear, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    rw [e₂] at e₁
  · rw [wideShift_of_mem (by norm_num) (by norm_num)] at e₁
    refine ellipsePoint_ne (p := (-2 + 4 * s, -1)) (ne_of_lt ?_) t (Prod.ext ?_ e₂)
    · simp only
      nlinarith [mul_nonneg hp hp, mul_nonneg hp h0, mul_nonneg hp (sub_nonneg.2 h1),
        pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (2 * s - 1)]
    · show _ = _
      linarith
  · rw [wideShift_of_mem (by norm_num) (by norm_num)] at e₁
    refine ellipsePoint_ne (p := (4 * s, -1)) (ne_of_gt ?_) t (Prod.ext ?_ e₂)
    · simp only
      nlinarith [mul_nonneg hp hp, mul_nonneg hp h0, mul_nonneg hp (sub_nonneg.2 h1),
        pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (2 * s - 1)]
    · show _ = _
      linarith
  · rw [wideShift_of_far (.inr (by norm_num))] at e₁
    refine ellipsePoint_ne (p := (0, 1)) (ne_of_lt ?_) t (Prod.ext ?_ e₂)
    · simp only
      nlinarith [mul_nonneg hp hp, mul_nonneg hp h0, mul_nonneg hp (sub_nonneg.2 h1),
        pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg (2 * s - 1)]
    · show _ = _
      linarith

/-- The straightening fixes the widened loop. -/
lemma straighten_wideningLoop_one (t : ℝ) :
    straighten (1, 1) (wideningLoop 1 t) = wideningLoop 1 t := by
  have e := ellipsePoint_axes 0 (-(12 / 5)) (39 / 10) (37 / 10) t
  have hw : wideningLoop 1 t =
      heightShear wideShift (ellipsePoint (0, -(12 / 5)) (39 / 10, 0) (0, 37 / 10) t) := by
    norm_num [wideningLoop]
  rw [hw]
  generalize ellipsePoint ((0 : ℝ), -(12 / 5 : ℝ)) (39 / 10, 0) (0, 37 / 10) t = q at e ⊢
  obtain ⟨X, y⟩ := q
  simp only [heightShear, sub_zero] at e ⊢
  have hb := wideShift_bounds y
  refine straighten_of_far _ ?_ ?_ ?_
  · by_contra! h
    obtain ⟨h₁, h₂, h₃⟩ := h
    rw [wideShift_of_mem (by linarith) (by linarith)] at h₁
    nlinarith
  · by_contra! h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have ha : -(1 / 20) < X + wideShift y + 2 := by nlinarith
    have ha' : X + wideShift y + 2 < 1 / 20 := by nlinarith
    have hX : X ^ 2 ≤ (41 / 20) ^ 2 := by nlinarith [hb.1, hb.2]
    have hy : (y + 12 / 5) ^ 2 ≤ (31 / 10) ^ 2 := by nlinarith
    nlinarith
  · by_contra! h
    obtain ⟨h₁, h₂, h₃⟩ := h
    have hy : y + 3 < 1 / 20 := by nlinarith
    have hy' : -(1 / 20) < y + 3 := by nlinarith
    rw [wideShift_of_far (.inl (by linarith))] at h₂ h₃
    nlinarith

/-- From the widened loop to the loop round the left half ring. -/
def ringingLoop (s t : ℝ) : ℝ × ℝ :=
  heightShear (fun y => (1 - s) * wideShift y + s * thinShift y)
    (ellipsePoint (0, -(12 / 5) * (1 - s)) (39 / 10 + 21 / 10 * s, 0) (0, 37 / 10 + 3 / 10 * s) t)

lemma isPlaneLoop_ringingLoop {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop polarPlane (ringingLoop s) := by
  obtain ⟨h0, h1⟩ := hs
  have hdet : (39 / 10 + 21 / 10 * s) * (37 / 10 + 3 / 10 * s) - 0 * 0 ≠ 0 := by
    refine ne_of_gt ?_
    nlinarith
  have hA : ∀ {x y : ℝ}, (x ^ 2 * (37 / 10 + 3 / 10 * s) ^ 2 +
      (39 / 10 + 21 / 10 * s) ^ 2 * (y + 12 / 5 * (1 - s)) ^ 2 ≠
      (39 / 10 + 21 / 10 * s) ^ 2 * (37 / 10 + 3 / 10 * s) ^ 2) → ∀ t,
      ellipsePoint (0, -(12 / 5) * (1 - s)) (39 / 10 + 21 / 10 * s, 0) (0, 37 / 10 + 3 / 10 * s) t
        ≠ (x, y) := fun h => ellipsePoint_ne (p := (_, _)) (by
          simp only [mul_zero, sub_zero]
          exact fun e => h (by linear_combination e))
  refine isPlaneLoop_heightShear ((contDiff_const.mul contDiff_wideShift).add
      (contDiff_const.mul contDiff_thinShift)) (contDiff_ellipsePoint _ _ _)
    (periodic_ellipsePoint _ _ _) (ellipsePoint_injective hdet) (deriv_ellipsePoint_ne hdet)
    fun t => mem_polarPlane.2 ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  all_goals
    simp only [heightShear, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    rw [e₂] at e₁
  · rw [wideShift_of_mem (by norm_num) (by norm_num), thinShift_zero] at e₁
    refine hA (x := 4 + 5 / 2 * s) (y := 0) (ne_of_gt ?_) t (Prod.ext (by simp only; linarith) e₂)
    have hlt : (39 / 10 + 21 / 10 * s) ^ 2 < (4 + 5 / 2 * s) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have hb : (0 : ℝ) < (37 / 10 + 3 / 10 * s) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_right hlt hb,
      mul_nonneg (sq_nonneg (39 / 10 + 21 / 10 * s)) (sq_nonneg (0 + 12 / 5 * (1 - s)))]
  · rw [wideShift_of_far (.inr (by norm_num)), thinShift_of_far (by norm_num)] at e₁
    refine hA (x := 0) (y := 1) (ne_of_lt ?_) t (Prod.ext (by simp only; linarith) e₂)
    have hlt : (1 + 12 / 5 * (1 - s)) ^ 2 < (37 / 10 + 3 / 10 * s) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have hb : (0 : ℝ) < (39 / 10 + 21 / 10 * s) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hb]
  · rw [wideShift_of_far (.inl (by norm_num)), thinShift_of_far (by norm_num)] at e₁
    refine hA (x := 0) (y := -3) (ne_of_lt ?_) t (Prod.ext (by simp only; linarith) e₂)
    have hlt : (-3 + 12 / 5 * (1 - s)) ^ 2 < (37 / 10 + 3 / 10 * s) ^ 2 := by nlinarith
    have hb : (0 : ℝ) < (39 / 10 + 21 / 10 * s) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hb]

/-- The loop round the half ring misses the nonnegative first axis and the half ring itself. -/
lemma ringingLoop_one_avoids (t : ℝ) :
    ((ringingLoop 1 t).2 = 0 → (ringingLoop 1 t).1 < 0) ∧
      ((ringingLoop 1 t).1 ≤ 0 →
        (ringingLoop 1 t).1 ^ 2 + (ringingLoop 1 t).2 ^ 2 ∉ Ioo (1 : ℝ) 9) := by
  have e := ellipsePoint_axes 0 0 6 4 t
  have hw : ringingLoop 1 t = heightShear thinShift (ellipsePoint (0, 0) (6, 0) (0, 4) t) := by
    norm_num [ringingLoop]
  rw [hw]
  generalize ellipsePoint ((0 : ℝ), (0 : ℝ)) (6, 0) (0, 4) t = q at e ⊢
  obtain ⟨X, y⟩ := q
  simp only [heightShear, sub_zero] at e ⊢
  refine ⟨fun hy => ?_, fun hx h => ?_⟩
  · rw [hy, thinShift_zero]
    nlinarith
  · have hb := thinShift_bounds y
    rcases le_or_gt (1 / 2) |y| with hy | hy
    · rw [thinShift_of_far hy] at hx h
      nlinarith [h.1, h.2, sq_nonneg y]
    · have hy' : y ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs y, abs_nonneg y]
      have h1 : X + thinShift y ≤ -(4 / 5) := by nlinarith [h.1]
      have h2 : -3 ≤ X + thinShift y := by nlinarith [h.2]
      have hX : X ^ 2 ≤ (57 / 10) ^ 2 := by nlinarith [hb.1, hb.2]
      nlinarith

/-- The polar angles cut along the nonnegative first axis. -/
def turnedAngles (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 - Complex.arg (-Complex.equivRealProdCLM.symm p) / (2 * π),
    radialAngle (p.1 ^ 2 + p.2 ^ 2))

lemma levelPoint_turnedAngles {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    levelPoint (turnedAngles p) = polarTorus p := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    ((Complex.arg_neg_coe_angle (symm_ne_zero hp)).trans (Real.Angle.coe_add _ _).symm)
  refine levelPoint_eq_iff.2 ⟨-k, 0, Prod.ext ?_ (by simp [turnedAngles, polarAngles])⟩
  simp only [turnedAngles, polarAngles, Prod.fst_add]
  push_cast
  field_simp
  linarith

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- On the level the diagonal loop is a loop of one cell off the central square. -/
theorem exists_isCellLoop_diagonalLoop :
    ∃ b, ∃ hb : IsCellLoop b, ∀ (R : Type*) [CommRing R] (A : Rˣ),
      levelHom R A (diagonalLoop.skein Skein.FourPuncturedSphere.orientation R A) =
        hb.isLevelLoop.curve.skein levelOrientation R A := by
  set f := ringingLoop 1
  have hf : IsPlaneLoop polarPlane f := isPlaneLoop_ringingLoop ⟨zero_le_one, le_rfl⟩
  have hne : ∀ t, f t ≠ (0, 0) := fun t => (mem_polarPlane.1 (hf.mem t)).1
  have hslit : ∀ t, -Complex.equivRealProdCLM.symm (f t) ∈ Complex.slitPlane := fun t => by
    rcases eq_or_ne (f t).2 0 with h | h
    · exact .inl (by simpa using (ringingLoop_one_avoids t).1 h)
    · exact .inr (by simpa using h)
  set b := fun t => turnedAngles (f t) with hb'
  have hsm : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.2 fun t => by
    have he := (Complex.equivRealProdCLM.symm.contDiff.comp hf.smooth).neg.contDiffAt (x := t)
    have ha : ContDiffAt ℝ ∞
        (fun t => Complex.arg (-Complex.equivRealProdCLM.symm (f t))) t := by
      simpa [comp_def, Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp t
        (((Complex.contDiffAt_log (hslit t)).restrict_scalars ℝ).comp t he)
    exact (contDiffAt_const.sub (ha.div_const _)).prodMk
      (ContDiffAt.comp (g := radialAngle) (f := fun t => (f t).1 ^ 2 + (f t).2 ^ 2) t
        (contDiffAt_radialAngle (sq_add_sq_pos (hne t)).le)
        ((hf.smooth.fst.pow 2).add (hf.smooth.snd.pow 2)).contDiffAt)
  have hlp : ∀ t, levelPoint (b t) = polarTorus (f t) := fun t => levelPoint_turnedAngles (hne t)
  have hargs : ∀ t, Complex.arg (-Complex.equivRealProdCLM.symm (f t)) ∈ Ioo (-π) π := fun t =>
    ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.slitPlane_arg_ne_pi (hslit t))⟩
  have hb : IsCellLoop b := by
    refine ⟨hsm, fun t => congrArg turnedAngles (hf.periodic t), fun s t e => ?_, fun t =>
      deriv_lift_ne_zero hf.smooth hsm hlp (hne t) (hf.immersion t),
      fun t => ?_, fun t => radialAngle_mem (sq_add_sq_pos (hne t)), fun t hw hu => ?_,
      fun t e => (mem_polarPlane.1 (hf.mem t)).2.1 (eq_of_polarTorus_eq (hne t) (by simp)
        ((hlp t).symm.trans ((congrArg levelPoint e).trans polarTorus_one.symm))),
      fun t e => (mem_polarPlane.1 (hf.mem t)).2.2 (eq_of_polarTorus_eq (hne t) (by simp)
        ((hlp t).symm.trans ((congrArg levelPoint e).trans polarTorus_neg_three.symm)))⟩
    · exact hf.injective s t (eq_of_polarTorus_eq (hne s) (hne t)
        ((hlp s).symm.trans ((congrArg levelPoint e).trans (hlp t))))
    · obtain ⟨a, b⟩ := hargs t
      simp only [hb', turnedAngles]
      constructor <;> field_simp <;> linarith
    · simp only [hb', turnedAngles] at hw hu
      have hr : (f t).1 ^ 2 + (f t).2 ^ 2 ∈ Ioo (1 : ℝ) 9 := by
        have h := sq_add_sq_pos (hne t)
        rw [radialAngle] at hw
        obtain ⟨w₁, w₂⟩ := hw
        rw [lt_div_iff₀ (by linarith)] at w₁
        rw [div_lt_iff₀ (by linarith)] at w₂
        constructor <;> linarith
      refine (ringingLoop_one_avoids t).2 ?_ hr
      have hle : |Complex.arg (-Complex.equivRealProdCLM.symm (f t))| ≤ π / 2 := by
        obtain ⟨u₁, u₂⟩ := hu
        field_simp at u₁ u₂
        exact abs_le.2 ⟨by linarith, by linarith⟩
      simpa using Complex.abs_arg_le_pi_div_two_iff.1 hle
  refine ⟨b, hb, fun R _ A => ?_⟩
  have h0 := isPlaneLoop_straighten (isPlaneLoop_wideningLoop ⟨le_rfl, zero_le_one⟩)
  have h1 := isPlaneLoop_straighten (isPlaneLoop_wideningLoop ⟨zero_le_one, le_rfl⟩)
  rw [levelHom, AlgHom.comp_apply, straightenHom_skein _ h0 ?_]
  · rw [show h0.curve.skein (planeManifoldOrientation.restrict polarPlane) R A =
        h1.curve.skein (planeManifoldOrientation.restrict polarPlane) R A from
      skein_eq_of_planeFamily _ R A (fun s t => straighten (1, 1) (wideningLoop s t))
        ((contDiff_straighten_apply _).comp ?_)
        (fun s hs => isPlaneLoop_straighten (isPlaneLoop_wideningLoop hs)) rfl rfl,
      skein_eq_of_planeFamily (γ := h1.curve) (δ := hf.curve) _ R A ringingLoop ?_
        (fun s hs => isPlaneLoop_ringingLoop hs) ?_ rfl]
    · exact polarHom_skein hf hb.isLevelLoop (congrArg range (funext fun t => (hlp t).symm))
    · have hg := contDiff_wideShift
      have hk := contDiff_thinShift
      unfold ringingLoop heightShear ellipsePoint
      fun_prop
    · refine congrArg range (funext fun t => ?_)
      show straighten (1, 1) (wideningLoop 1 t) = ringingLoop 0 t
      rw [straighten_wideningLoop_one]
      norm_num [wideningLoop, ringingLoop, heightShear]
    · have hg := contDiff_wideShift
      unfold wideningLoop heightShear ellipsePoint
      fun_prop
  · have e : ∀ t, wideningLoop 0 t =
        ellipsePoint (0 : ℝ × ℝ) (5 / 4, 5 / 4) (0, 1 / 2) (t + -(1 / 4)) - (1, 0) := fun t => by
      simp only [wideningLoop, heightShear, ellipsePoint, zero_mul, add_zero,
        show 2 * π * (t + -(1 / 4)) = 2 * π * t - π / 2 by ring, cos_sub_pi_div_two,
        sin_sub_pi_div_two]
      norm_num [Prod.ext_iff]
      constructor <;> ring
    simp only [e]
    exact ((Equiv.addRight (-(1 / 4 : ℝ))).surjective.range_comp
      fun t => straighten (1, 1) ((diagonalLoop t : ℝ × ℝ) - (1, 0))).symm

end Canon.PretzelTwoThree

end
