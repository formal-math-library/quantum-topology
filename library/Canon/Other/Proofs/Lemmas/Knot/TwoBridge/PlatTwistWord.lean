import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatModel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The twist word of a continued fraction and its motion

A continued fraction gives a product of half twists about the centres `(0, -1)` and `(1, 0)`, in
turn, preceded by a quarter turn when its length is odd: the zero tangle has nested cups. Turning
the twists on one after the other, each in a band of heights below zero, is a motion of the plane
from the first map to the product, and a vertical stretch and a change of coordinates then put the
plat of the product in position for a vertical projection.

## Main definitions

* `Canon.PlatModel.twistWord`
* `Canon.PlatModel.wordMotion`
* `Canon.PlatModel.pictureMap`
-/

noncomputable section

open scoped ContDiff Manifold
open Real Set

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The turn of the plane about `c` through the angle `θ` times the cut-off of a half twist. -/
def twistTurn (c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := θ * twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2)
  (c.1 + (cos a * (p.1 - c.1) - sin a * (p.2 - c.2)),
    c.2 + (sin a * (p.1 - c.1) + cos a * (p.2 - c.2)))

lemma planeTwist_eq_twistTurn (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) :
    planeTwist c k p = twistTurn c (k * π) p := rfl

lemma contDiff_twistTurn (c : ℝ × ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => twistTurn c x.1 x.2 := by
  have h : ContDiff ℝ ∞ twistCutoff :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  unfold twistTurn
  fun_prop

lemma twistTurn_radius (c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) :
    ((twistTurn c θ p).1 - c.1) ^ 2 + ((twistTurn c θ p).2 - c.2) ^ 2 =
      (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by
  simp only [twistTurn, add_sub_cancel_left]
  linear_combination ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) *
    Real.sin_sq_add_cos_sq (θ * twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2))

lemma twistTurn_twistTurn (c : ℝ × ℝ) (θ θ' : ℝ) (p : ℝ × ℝ) :
    twistTurn c θ (twistTurn c θ' p) = twistTurn c (θ + θ') p := by
  have h := twistTurn_radius c θ' p
  conv_lhs => rw [twistTurn]
  simp only [h]
  simp only [twistTurn, add_mul, cos_add, sin_add, add_sub_cancel_left, Prod.mk.injEq]
  constructor <;> ring

@[simp] lemma twistTurn_zero (c p : ℝ × ℝ) : twistTurn c 0 p = p := by simp [twistTurn]

/-- The quarter turn `(x, y) ↦ (-y, x)` of the plane. -/
def quarterTurn : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (-p.2, p.1)).contMDiff
  contMDiff_invFun := (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2, -p.1)).contMDiff

@[simp] lemma quarterTurn_apply (p : ℝ × ℝ) : quarterTurn p = (-p.2, p.1) := rfl

/-- The first map of a word: the identity below the infinity tangle, the quarter turn below the
zero tangle. -/
def baseTurn : Bool → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)
  | true => Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) _ ∞
  | false => quarterTurn

/-- The centre of the half twists of a horizontal or vertical band. -/
def bandCentre (h : Bool) : ℝ × ℝ := if h then (0, -1) else (1, 0)

/-- The exponent of the half twist that draws a band of `a` crossings. -/
def bandPower (h : Bool) (a : ℤ) : ℤ := if h then -a else a

/-- The product of half twists of a continued fraction, the recursion being that of the rational
tangles. -/
def twistWord : Bool → List ℤ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)
  | h, [] => baseTurn h
  | h, a :: l => (twistWord (!h) l).trans (planeTwist (bandCentre h) (bandPower h a))

/-- Whether the first map of a word is the identity, that is, whether its innermost band is
horizontal. -/
def wordBase : Bool → List ℤ → Bool
  | h, [] => h
  | h, _ :: l => wordBase (!h) l

/-- The bottom of the band of heights of the entry with `n` entries after it. -/
def bandBottom (n : ℕ) : ℝ := -(1 / 5) * (1 / 2) ^ n

lemma bandBottom_neg (n : ℕ) : bandBottom n < 0 := by
  unfold bandBottom
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith

lemma bandBottom_lt_succ (n : ℕ) : bandBottom n < bandBottom (n + 1) := by
  unfold bandBottom
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [pow_succ]
  linarith

lemma monotone_bandBottom : Monotone bandBottom :=
  monotone_nat_of_le_succ fun n => (bandBottom_lt_succ n).le

/-- The progress of the twist of a band at a height: zero below the band and one above it. -/
def bandPhase (n : ℕ) (z : ℝ) : ℝ :=
  smoothTransition ((z - bandBottom n) / (bandBottom (n + 1) - bandBottom n))

lemma contDiff_bandPhase (n : ℕ) : ContDiff ℝ ∞ (bandPhase n) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma bandPhase_of_le {n : ℕ} {z : ℝ} (h : z ≤ bandBottom n) : bandPhase n z = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [bandBottom_lt_succ n]))

lemma bandPhase_of_ge {n : ℕ} {z : ℝ} (h : bandBottom (n + 1) ≤ z) : bandPhase n z = 1 :=
  smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by linarith [bandBottom_lt_succ n])]; linarith)

/-- The angle through which the band of an entry has turned at a height. -/
def bandAngle (h : Bool) (a : ℤ) (n : ℕ) (z : ℝ) : ℝ := bandPower h a * π * bandPhase n z

/-- The motion of the plane that turns the half twists on, band after band. -/
def wordMotion : Bool → List ℤ → ℝ → ℝ × ℝ → ℝ × ℝ
  | h, [], _, p => baseTurn h p
  | h, a :: l, z, p =>
    twistTurn (bandCentre h) (bandAngle h a l.length z) (wordMotion (!h) l z p)

/-- The inverse motion. -/
def wordMotionInv : Bool → List ℤ → ℝ → ℝ × ℝ → ℝ × ℝ
  | h, [], _, p => (baseTurn h).symm p
  | h, a :: l, z, p =>
    wordMotionInv (!h) l z (twistTurn (bandCentre h) (-bandAngle h a l.length z) p)

lemma wordMotionInv_wordMotion :
    ∀ (h : Bool) (l : List ℤ) (z : ℝ) (p : ℝ × ℝ),
      wordMotionInv h l z (wordMotion h l z p) = p
  | h, [], _, p => (baseTurn h).symm_apply_apply p
  | h, a :: l, z, p => by
    rw [wordMotionInv, wordMotion, twistTurn_twistTurn, neg_add_cancel, twistTurn_zero,
      wordMotionInv_wordMotion]

lemma wordMotion_wordMotionInv :
    ∀ (h : Bool) (l : List ℤ) (z : ℝ) (p : ℝ × ℝ),
      wordMotion h l z (wordMotionInv h l z p) = p
  | h, [], _, p => (baseTurn h).apply_symm_apply p
  | h, a :: l, z, p => by
    rw [wordMotionInv, wordMotion, wordMotion_wordMotionInv, twistTurn_twistTurn, add_neg_cancel,
      twistTurn_zero]

lemma contDiff_bandAngle (h : Bool) (a : ℤ) (n : ℕ) : ContDiff ℝ ∞ (bandAngle h a n) :=
  contDiff_const.mul (contDiff_bandPhase n)

lemma contDiff_wordMotion (h : Bool) (l : List ℤ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => wordMotion h l x.1 x.2 := by
  induction l generalizing h with
  | nil =>
    simp only [wordMotion]
    exact (baseTurn h).contDiff.comp contDiff_snd
  | cons a l ih =>
    simp only [wordMotion]
    exact (contDiff_twistTurn (bandCentre h)).comp
      (f := fun x : ℝ × ℝ × ℝ => (bandAngle h a l.length x.1, wordMotion (!h) l x.1 x.2))
      (((contDiff_bandAngle h a l.length).comp contDiff_fst).prodMk (ih !h))

lemma contDiff_wordMotionInv (h : Bool) (l : List ℤ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => wordMotionInv h l x.1 x.2 := by
  induction l generalizing h with
  | nil =>
    simp only [wordMotionInv]
    exact (baseTurn h).symm.contDiff.comp contDiff_snd
  | cons a l ih =>
    simp only [wordMotionInv]
    exact (ih !h).comp
      (f := fun x : ℝ × ℝ × ℝ =>
        (x.1, twistTurn (bandCentre h) (-bandAngle h a l.length x.1) x.2))
      (contDiff_fst.prodMk ((contDiff_twistTurn (bandCentre h)).comp
        (f := fun x : ℝ × ℝ × ℝ => (-bandAngle h a l.length x.1, x.2))
        ((((contDiff_bandAngle h a l.length).neg).comp contDiff_fst).prodMk contDiff_snd)))

/-- Above all the bands the motion has reached the word. -/
lemma wordMotion_of_ge : ∀ (h : Bool) (l : List ℤ) {z : ℝ}, bandBottom l.length ≤ z →
    ∀ p, wordMotion h l z p = twistWord h l p
  | h, [], _, _, p => rfl
  | h, a :: l, z, hz, p => by
    rw [wordMotion, wordMotion_of_ge (!h) l ((monotone_bandBottom (Nat.le_succ _)).trans hz) p,
      bandAngle, bandPhase_of_ge hz, mul_one, ← planeTwist_eq_twistTurn]
    rfl

/-- Below all the bands the motion is the first map. -/
lemma exists_wordMotion_eq_baseTurn : ∀ (h : Bool) (l : List ℤ),
    ∃ h', ∀ z ≤ bandBottom 0, ∀ p, wordMotion h l z p = baseTurn h' p
  | h, [] => ⟨h, fun _ _ _ => rfl⟩
  | h, a :: l => by
    obtain ⟨h', hh'⟩ := exists_wordMotion_eq_baseTurn (!h) l
    refine ⟨h', fun z hz p => ?_⟩
    rw [wordMotion, hh' z hz, bandAngle,
      bandPhase_of_le (hz.trans (monotone_bandBottom (Nat.zero_le _))), mul_zero, twistTurn_zero]

lemma baseTurn_image (h : Bool) : baseTurn h '' endPoints = endPoints := by
  cases h
  · ext p
    refine ⟨?_, fun hp => ⟨(p.2, -p.1), ?_, by simp [baseTurn]⟩⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨by simpa [baseTurn] using hq.2, hq.1⟩
    · exact ⟨hp.2, by simpa using hp.1⟩
  · exact image_id _

lemma planeTwist_band_image (h : Bool) (k : ℤ) :
    planeTwist (bandCentre h) k '' endPoints = endPoints := by
  cases h
  exacts [planeTwist_vertical_image k, planeTwist_horizontal_image k]

/-- The word permutes the four points. -/
theorem twistWord_image : ∀ (h : Bool) (l : List ℤ), twistWord h l '' endPoints = endPoints
  | h, [] => baseTurn_image h
  | h, a :: l => by
    simp only [twistWord, Diffeomorph.coe_trans, image_comp, twistWord_image, planeTwist_band_image]

/-- The word has positive Jacobian determinant. -/
theorem det_fderiv_twistWord_pos (h : Bool) (l : List ℤ) (p : ℝ × ℝ) :
    0 < (fderiv ℝ (twistWord h l) p).det := by
  obtain ⟨h', hh'⟩ := exists_wordMotion_eq_baseTurn h l
  set F : ℝ × ℝ × ℝ → ℝ × ℝ := fun x => wordMotion h l x.1 x.2
  have hF : ContDiff ℝ ∞ F := contDiff_wordMotion h l
  let A : ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun z =>
    (fderiv ℝ F (z, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  have hA : ∀ z, HasFDerivAt (wordMotion h l z) (A z) p := fun z =>
    ((hF.differentiable (by simp)) (z, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right z p)
  have hne : ∀ z, (A z).det ≠ 0 := fun z h0 => by
    have hG : DifferentiableAt ℝ (wordMotionInv h l z) (wordMotion h l z p) :=
      ((contDiff_wordMotionInv h l).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) _
    have hid := (hG.hasFDerivAt.comp p (hA z)).unique ((hasFDerivAt_id p).congr_of_eventuallyEq
      (.of_forall fun q => wordMotionInv_wordMotion h l z q))
    have := congrArg ContinuousLinearMap.det hid
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at this
    rw [ContinuousLinearMap.det] at h0
    simp [h0] at this
  have hdet : Continuous fun z => (A z).det :=
    ContinuousLinearMap.continuous_det.comp
      (((hF.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_comp
        continuous_const)
  have hbot : 0 < (A (bandBottom 0)).det := by
    have e : HasFDerivAt (baseTurn h') (A (bandBottom 0)) p := by
      have := hA (bandBottom 0)
      rwa [show wordMotion h l (bandBottom 0) = baseTurn h' from
        funext fun q => hh' _ le_rfl q] at this
    cases h'
    · rw [e.unique ((hasFDerivAt_snd.neg).prodMk hasFDerivAt_fst)]
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
        Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    · rw [e.unique (hasFDerivAt_id p)]
      simp [ContinuousLinearMap.det]
  have e : fderiv ℝ (twistWord h l) p = A 0 := by
    have := hA 0
    rw [show wordMotion h l 0 = twistWord h l from
      funext fun q => wordMotion_of_ge h l (bandBottom_neg _).le q] at this
    exact this.fderiv
  rw [e]
  by_contra hcon
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc' (bandBottom_neg 0).le hdet.continuousOn
    ⟨not_lt.1 hcon, hbot.le⟩
  exact hne z hz

/-- The factor of the vertical stretch on the circle `y = ± 1`: the circle in `y = -1` is made
shallower. -/
def cupDepth (y : ℝ) : ℝ := 1 + 2 * y / (1 + y ^ 2) / 10

lemma cupDepth_mem (y : ℝ) : cupDepth y ∈ Icc (9 / 10 : ℝ) (11 / 10) := by
  have h : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have h1 : 2 * y / (1 + y ^ 2) ≤ 1 := by rw [div_le_one h]; nlinarith [sq_nonneg (y - 1)]
  have h2 : -1 ≤ 2 * y / (1 + y ^ 2) := by rw [le_div_iff₀ h]; nlinarith [sq_nonneg (y + 1)]
  constructor <;> unfold cupDepth <;> linarith

lemma cupDepth_pos (y : ℝ) : 0 < cupDepth y := by linarith [(cupDepth_mem y).1]

lemma contDiff_cupDepth : ContDiff ℝ ∞ cupDepth := by
  unfold cupDepth
  exact contDiff_const.add (((contDiff_const.mul contDiff_id).div
    (by fun_prop) fun y => by positivity).div_const _)

/-- The stretch of the verticals by the depth of the circle that they belong to below the
plane. -/
def depthFactor (h : Bool) (l : List ℤ) (p : ℝ × ℝ) : ℝ := cupDepth ((twistWord h l).symm p).2

lemma contDiff_depthFactor (h : Bool) (l : List ℤ) : ContDiff ℝ ∞ (depthFactor h l) :=
  contDiff_cupDepth.comp ((twistWord h l).symm.contDiff.snd)

/-- The height of a point after the vertical stretch. -/
def pictureHeight (h : Bool) (l : List ℤ) (q : E) : ℝ := q 2 * depthFactor h l (q 0, q 1)

/-- The plane point of a point after the motion has been undone. -/
def picturePoint (h : Bool) (l : List ℤ) (q : E) : ℝ × ℝ :=
  wordMotion h l (pictureHeight h l q) ((twistWord h l).symm (q 0, q 1))

/-- The view `(x, y, z) ↦ (-y e^{-x/4}, z, -x)`, of a point of the plane at a height. -/
def sideView (p : ℝ × ℝ) (z : ℝ) : E := !₂[-p.2 * exp (-p.1 / 4), z, -p.1]

/-- The point of the plane that has a view. -/
def sideUnview (r : E) : ℝ × ℝ := (-r 2, -r 0 * exp (-r 2 / 4))

@[simp] lemma sideUnview_sideView (p : ℝ × ℝ) (z : ℝ) : sideUnview (sideView p z) = p := by
  simp [sideUnview, sideView, mul_assoc, ← exp_add]
  rw [show -p.1 / 4 + p.1 / 4 = 0 by ring, exp_zero, mul_one]

@[simp] lemma sideView_apply_one (p : ℝ × ℝ) (z : ℝ) : sideView p z 1 = z := rfl

@[simp] lemma sideView_sideUnview (r : E) : sideView (sideUnview r) (r 1) = r := by
  ext i
  fin_cases i <;> simp [sideUnview, sideView, mul_assoc, ← exp_add]
  rw [show -r 2 / 4 + r 2 / 4 = 0 by ring, exp_zero, mul_one]

lemma contDiff_sideView : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => sideView x.1 x.2 := by
  unfold sideView
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

lemma contDiff_sideUnview : ContDiff ℝ ∞ sideUnview := by unfold sideUnview; fun_prop

/-- The coordinates in which the plat of a word is in position for the vertical projection: the
vertical stretch, the motion down to the word, and the view from the side. -/
def pictureMap (h : Bool) (l : List ℤ) : E ≃ₘ[ℝ] E where
  toFun q := sideView (picturePoint h l q) (pictureHeight h l q)
  invFun r :=
    let p := twistWord h l (wordMotionInv h l (r 1) (sideUnview r))
    !₂[p.1, p.2, r 1 / depthFactor h l p]
  left_inv q := by
    have hd : depthFactor h l (q 0, q 1) ≠ 0 := (cupDepth_pos _).ne'
    ext i
    fin_cases i <;> simp [picturePoint, pictureHeight, wordMotionInv_wordMotion, hd]
  right_inv r := by
    set u := wordMotionInv h l (r 1) (sideUnview r) with hu
    have hd : depthFactor h l (twistWord h l u) ≠ 0 := (cupDepth_pos _).ne'
    have hm : wordMotion h l (r 1) u = sideUnview r := by rw [hu, wordMotion_wordMotionInv]
    simp [picturePoint, pictureHeight, hd, hm, ← hu]
  contMDiff_toFun := by
    have h₁ := contDiff_depthFactor h l
    have h₂ : ContDiff ℝ ∞ fun q : E => pictureHeight h l q := by unfold pictureHeight; fun_prop
    have h₃ : ContDiff ℝ ∞ fun q : E => picturePoint h l q :=
      (contDiff_wordMotion h l).comp (f := fun q : E =>
        (pictureHeight h l q, (twistWord h l).symm (q 0, q 1)))
        (h₂.prodMk ((twistWord h l).symm.contDiff.comp (by fun_prop)))
    exact (contDiff_sideView.comp (h₃.prodMk h₂)).contMDiff
  contMDiff_invFun := by
    have hp : ContDiff ℝ ∞ fun r : E =>
        twistWord h l (wordMotionInv h l (r 1) (sideUnview r)) :=
      (twistWord h l).contDiff.comp ((contDiff_wordMotionInv h l).comp
        (f := fun r : E => (r 1, sideUnview r))
        ((show ContDiff ℝ ∞ fun r : E => r 1 by fun_prop).prodMk contDiff_sideUnview))
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp
    · exact hp.fst
    · exact hp.snd
    · exact ((show ContDiff ℝ ∞ fun r : E => r 1 by fun_prop)).div
        ((contDiff_depthFactor h l).comp hp) fun r => (cupDepth_pos _).ne'

lemma pictureMap_apply (h : Bool) (l : List ℤ) (q : E) :
    pictureMap h l q = sideView (picturePoint h l q) (pictureHeight h l q) := rfl

/-- Above the bands the motion is undone by the word. -/
lemma picturePoint_of_ge (h : Bool) (l : List ℤ) {q : E}
    (hq : bandBottom l.length ≤ pictureHeight h l q) : picturePoint h l q = (q 0, q 1) := by
  rw [picturePoint, wordMotion_of_ge h l hq, Diffeomorph.apply_symm_apply]

/-- At the origin the picture coordinates keep the orientation. -/
theorem det_fderiv_pictureMap_pos (h : Bool) (l : List ℤ) :
    0 < (fderiv ℝ (pictureMap h l) (0 : E)).det := by
  set g := depthFactor h l (0, 0)
  have hg : 0 < g := cupDepth_pos _
  have hc : ∀ i, HasFDerivAt (fun q : E => q i) (EuclideanSpace.proj (𝕜 := ℝ) i) (0 : E) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  set B := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![0, -1, 0; 0, 0, g; -1, 0, 0] with hB
  have hB' : ∀ (v : E) (i : Fin 3), B v i =
      (!![0, -1, 0; 0, 0, g; -1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVec v.ofLp i :=
    fun v i => by rw [hB, Matrix.ofLp_toEuclideanCLM]
  have hH : HasFDerivAt (fun q : E => !₂[-q 1 * exp (-q 0 / 4),
      q 2 * depthFactor h l (q 0, q 1), -q 0]) B (0 : E) := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((hc 1).neg.mul (((hc 0).neg.mul_const (4 : ℝ)⁻¹).exp)).congr_fderiv ?_
      ext v
      simp [hB', dotProduct, Fin.sum_univ_three]
    · refine ((hc 2).mul ((((contDiff_depthFactor h l).differentiable (by simp)) _).hasFDerivAt.comp
        (0 : E) ((hc 0).prodMk (hc 1)))).congr_fderiv ?_
      ext v
      simp [hB', g, dotProduct, Fin.sum_univ_three]
    · refine (hc 0).neg.congr_fderiv ?_
      ext v
      simp [hB', dotProduct, Fin.sum_univ_three]
  have hnear : ∀ᶠ q in nhds (0 : E), bandBottom l.length < pictureHeight h l q := by
    have := (contDiff_depthFactor h l).continuous
    refine (isOpen_lt continuous_const (by unfold pictureHeight; fun_prop)).mem_nhds ?_
    simpa [pictureHeight] using bandBottom_neg l.length
  rw [(hH.congr_of_eventuallyEq (f₁ := pictureMap h l) ?_).fderiv, hB, ContinuousLinearMap.det,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin,
    LinearMap.det_toLin, Matrix.det_fin_three]
  · simpa using hg
  · filter_upwards [hnear] with q hq
    rw [pictureMap_apply, picturePoint_of_ge h l hq.le]
    rfl

end Canon.PlatModel

end
