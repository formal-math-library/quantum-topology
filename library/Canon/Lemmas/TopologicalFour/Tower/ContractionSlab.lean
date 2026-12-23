/-
The tube of the model sphere inside the slab over the torus.
-/
import Canon.Lemmas.TopologicalFour.Tower.ContractionModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The tube of the model sphere over the torus

A point of the model sphere and a normal parameter `r` go to a point of the torus times a height.
Where the height is at least `3 ε` this is the parallel copy at fibre coordinate `± (1 - r)` of
the first cap, read through the half-angle tangent, at `-3 ε` and below it is that of the second
cap at `± (1 + r)`, and near `(-1, 0, 0)` it is the torus pushed to height `- r`.

## Main results

* `TopologicalFour.Contraction.slab_deriv_injective`: the tube is immersed along the sphere.
* `TopologicalFour.Contraction.exists_collarRadius`: a flat neighbourhood exists.
-/

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace TopologicalFour.Contraction

variable {ε η : ℝ}

/-- The sign of a number, one at zero. -/
def side (t : ℝ) : ℝ := if t < 0 then -1 else 1

/-- The point of the sphere in a given direction. -/
def direction (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (√(x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2))⁻¹ • x

/-- The cutoff of the first cap. -/
def cutA (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := smoothTransition ((height ε x - 5 / 2 * ε) / (ε / 2))

/-- The cutoff of the second cap. -/
def cutB (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := smoothTransition ((-height ε x - 5 / 2 * ε) / (ε / 2))

/-- The cutoff of the flat neighbourhood of `(-1, 0, 0)`. -/
def cutC (η : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  smoothTransition ((η - ((x.1 + 1) ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2)) / (η / 2))

/-- The turn of the direction of `v`. -/
def turnV (ε η : ℝ) (x : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  r * (1 - cutA ε x - cutB ε x - cutC η x) *
      (cos (angle ε (ratio ε x.2)) * x.2.2 / Complex.normSq (modelV ε x)) +
    cutB ε x * (side x.2.2 * (2 * arctan (1 + r) - π / 2))

/-- The turn of the direction of `u`. -/
def turnU (ε η : ℝ) (x : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  r * (1 - cutA ε x - cutB ε x - cutC η x) *
      (-(sin (angle ε (ratio ε x.2)) * x.2.1) / Complex.normSq (modelU ε x)) +
    cutA ε x * (side x.2.1 * (2 * arctan (1 - r) - π / 2))

/-- The change of height. -/
def rise (ε η : ℝ) (x : ℝ × ℝ × ℝ) (r : ℝ) : ℝ :=
  r * ((1 - cutA ε x - cutB ε x - cutC η x) *
      (4 * cos (angle ε (ratio ε x.2)) * sin (angle ε (ratio ε x.2)) * x.1) - cutC η x)

/-- The tube of the model sphere in the torus times the height line. -/
def slab (ε η : ℝ) (x : ℝ × ℝ × ℝ) (r : ℝ) : (ℂ × ℂ) × ℝ :=
  ((modelV ε x / ‖modelV ε x‖ * Complex.exp (turnV ε η x r * Complex.I),
      modelU ε x / ‖modelU ε x‖ * Complex.exp (turnU ε η x r * Complex.I)),
    height ε x + rise ε η x r)

/-- A point of the torus at a height, as a point of the unit sphere. -/
def lift (z : (ℂ × ℂ) × ℝ) : ℂ × ℂ :=
  ((√((1 + z.2) / 2) : ℂ) * z.1.2, (√((1 - z.2) / 2) : ℂ) * z.1.1)

/-- The model point of a direction. -/
def sphereMap (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  (modelU ε (direction x), modelV ε (direction x))

/-- The normal of the collar neighbourhood: downwards in the torus coordinates. -/
def collarNormal (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  (-(1 / (4 * Complex.normSq (modelU ε x))) • modelU ε x,
    (1 / (4 * Complex.normSq (modelV ε x))) • modelV ε x)

/-- The collar cutoff is admissible: small, and its normal points to the positive side. -/
def IsCollarRadius (ε η : ℝ) : Prop :=
  0 < η ∧ ∀ x ∈ unitSphere, cutC η x ≠ 0 → height ε x = 0 ∧
    0 < fderiv ℝ (transversal ε) (modelU ε x, modelV ε x) (collarNormal ε x)

/-- The squared sign is one. -/
theorem side_mul_self (t : ℝ) : side t * side t = 1 := by unfold side; split_ifs <;> norm_num

/-- A number times its sign is its absolute value. -/
theorem side_mul (t : ℝ) : side t * t = |t| := by
  unfold side; split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.1 h), one_mul]

/-- Directions of points of the sphere are the points. -/
theorem direction_of_mem {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) : direction x = x := by
  simp [direction, show x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 from hx]

/-- The ratio is smooth where its denominator is positive. -/
theorem contDiffAt_ratio {p : ℝ × ℝ} (h : 0 < denom ε p) : ContDiffAt ℝ ∞ (ratio ε) p := by
  refine ContDiffAt.div (by fun_prop) ?_ h.ne'
  unfold denom
  exact (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 - p.1 ^ 2 - p.2 ^ 2) p).add
    (contDiffAt_const.mul (smoothTransition.contDiff.contDiffAt.comp p (by fun_prop)))

/-- The angle is smooth in the point. -/
theorem contDiffAt_angle_ratio (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {p : ℝ × ℝ} (h : 0 < denom ε p) :
    ContDiffAt ℝ ∞ (fun p => angle ε (ratio ε p)) p :=
  (contDiff_angle hε hε').contDiffAt.comp p (contDiffAt_ratio h)

/-- The left inverse and the transversal function are smooth at points of the model. -/
theorem contDiffAt_retract (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {w : ℂ × ℂ}
    (h : 0 < denom ε (w.1.im, w.2.im)) :
    ContDiffAt ℝ ∞ (retract ε) w ∧ ContDiffAt ℝ ∞ (transversal ε) w := by
  have hi : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (w.1.im, w.2.im)) w :=
    ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd)).contDiffAt
  have hθ : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => angle ε (ratio ε (w.1.im, w.2.im))) w :=
    ContDiffAt.comp (g := fun p => angle ε (ratio ε p)) w (contDiffAt_angle_ratio hε hε' h) hi
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => w.1.re) w :=
    (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => w.2.re) w :=
    (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
  exact ⟨((hθ.cos.mul h1).add (hθ.sin.mul h2)).prodMk hi, (hθ.sin.mul h1).sub (hθ.cos.mul h2)⟩

/-- A complex number with smooth parts is smooth. -/
theorem contDiffAt_complexMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x : E} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (⟨f y, g y⟩ : ℂ)) x :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hf.prodMk hg)

/-- The model is smooth near the sphere. -/
theorem contDiffAt_model (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) :
    ContDiffAt ℝ ∞ (modelU ε) x ∧ ContDiffAt ℝ ∞ (modelV ε) x ∧
      ContDiffAt ℝ ∞ (height ε) x := by
  have hθ : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => angle ε (ratio ε x.2)) x :=
    (contDiffAt_angle_ratio hε hε' (denom_pos hε hx)).comp x contDiffAt_snd
  have hu : ContDiffAt ℝ ∞ (modelU ε) x :=
    contDiffAt_complexMk (hθ.cos.mul contDiffAt_fst) (by fun_prop)
  have hv : ContDiffAt ℝ ∞ (modelV ε) x :=
    contDiffAt_complexMk (hθ.sin.mul contDiffAt_fst) (by fun_prop)
  refine ⟨hu, hv, ?_⟩
  have e : height ε = fun y => ‖modelU ε y‖ ^ 2 - ‖modelV ε y‖ ^ 2 := by
    funext y; simp [height, Complex.normSq_eq_norm_sq]
  rw [e]
  exact (hu.norm_sq ℝ).sub (hv.norm_sq ℝ)

/-- The direction is smooth away from the origin. -/
theorem contDiffAt_direction {x : ℝ × ℝ × ℝ} (hx : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ direction x :=
  ((by fun_prop : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℝ => x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) x).sqrt
    hx).inv (by positivity) |>.smul contDiffAt_id

/-- The differential of the direction fixes the tangent vectors of the sphere. -/
theorem fderiv_direction {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) {h : ℝ × ℝ × ℝ}
    (hh : x.1 * h.1 + x.2.1 * h.2.1 + x.2.2 * h.2.2 = 0) : fderiv ℝ direction x h = h := by
  have hx1 : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 := hx
  have hd : HasDerivAt (fun t : ℝ => direction (x + t • h)) (fderiv ℝ direction x h) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      ((contDiffAt_direction (by rw [hx1]; norm_num)).differentiableAt (by simp)).hasFDerivAt
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x) (by simp)
  have hN : HasDerivAt (fun t : ℝ => (x + t • h).1 ^ 2 + (x + t • h).2.1 ^ 2 + (x + t • h).2.2 ^ 2)
      0 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const h.1).const_add x.1).pow 2).add
      ((((hasDerivAt_id (0 : ℝ)).mul_const h.2.1).const_add x.2.1).pow 2) |>.add
      ((((hasDerivAt_id (0 : ℝ)).mul_const h.2.2).const_add x.2.2).pow 2)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp only [id_eq, zero_mul, add_zero]
      push_cast
      linear_combination 2 * hh
    · simp [id]
  have hL := ((hN.sqrt (by simp [hx1])).inv (by simp [hx1])).smul
    (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x)
  exact hd.unique ((hL.congr_deriv (by simp [hx1])).congr_of_eventuallyEq
    (Eventually.of_forall fun t => rfl))

/-- A point of the slab has nonzero coordinates. -/
theorem model_ne_zero {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) (h : |height ε x| < 1) :
    modelU ε x ≠ 0 ∧ modelV ε x ≠ 0 ∧ ‖modelU ε x‖ = √((1 + height ε x) / 2) ∧
      ‖modelV ε x‖ = √((1 - height ε x) / 2) := by
  have hsum := (normSq_modelU_add_modelV (ε := ε) x).trans hx
  have hh := abs_lt.1 h
  simp only [height] at hh
  refine ⟨fun e => ?_, fun e => ?_, ?_, ?_⟩
  · rw [e, map_zero] at hsum hh; linarith
  · rw [e, map_zero] at hsum hh; linarith
  · rw [Complex.norm_def]; congr 1; simp only [height]; linarith
  · rw [Complex.norm_def]; congr 1; simp only [height]; linarith

/-- The sign is locally constant away from zero. -/
theorem eventually_side_eq {t : ℝ} (ht : t ≠ 0) : ∀ᶠ s in 𝓝 t, side s = side t := by
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [gt_mem_nhds h] with s hs; simp [side, hs, h]
  · filter_upwards [lt_mem_nhds h] with s hs; simp [side, not_lt.2 hs.le, not_lt.2 h.le]

/-- Above the slab the second coordinate of the point is nonzero. -/
theorem ne_zero_of_height_gt (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : 2 * ε < height ε x) : x.2.1 ≠ 0 := fun e => by
  have hu := (model_of_height_gt hε hε' hx h).1
  rw [height, hu, e] at h
  simp only [Complex.normSq_apply] at h
  nlinarith [mul_self_nonneg (modelV ε x).re, mul_self_nonneg (modelV ε x).im]

/-- Below the slab the third coordinate of the point is nonzero. -/
theorem ne_zero_of_height_lt (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : height ε x < -(2 * ε)) : x.2.2 ≠ 0 := fun e => by
  have hv := (model_of_height_lt hε hε' hx h).2.1
  rw [height, hv, e] at h
  simp only [Complex.normSq_apply] at h
  nlinarith [mul_self_nonneg (modelU ε x).re, mul_self_nonneg (modelU ε x).im]

/-- A cutoff times a locally constant sign is smooth. -/
theorem contDiffAt_cut_mul_side {f g : ℝ × ℝ × ℝ → ℝ} {x : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContinuousAt g x) (h : g x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, f y = 0) :
    ContDiffAt ℝ ∞ (fun y => f y * side (g y)) x := by
  rcases h with h | h
  · exact (hf.mul (contDiffAt_const (c := side (g x)))).congr_of_eventuallyEq
      ((hg.eventually (eventually_side_eq h)).mono fun y hy => by simp only [hy])
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (h.mono fun y hy => by simp [hy])

/-- **The slab tube is smooth** in the point and the normal parameter. -/
theorem contDiffAt_slab (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : |height ε x| < 1) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => slab ε η p.1 p.2) (x, r) := by
  obtain ⟨hu, hv, hs⟩ := contDiffAt_model hε hε' hx
  obtain ⟨hu0, hv0, -, -⟩ := model_ne_zero hx h
  have hθ : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => angle ε (ratio ε y.2)) x :=
    (contDiffAt_angle_ratio hε hε' (denom_pos hε hx)).comp x contDiffAt_snd
  have hA : ContDiffAt ℝ ∞ (cutA ε) x :=
    smoothTransition.contDiff.contDiffAt.comp x ((hs.sub contDiffAt_const).div_const _)
  have hB : ContDiffAt ℝ ∞ (cutB ε) x :=
    smoothTransition.contDiff.contDiffAt.comp x ((hs.neg.sub contDiffAt_const).div_const _)
  have hC : ContDiffAt ℝ ∞ (cutC η) x :=
    smoothTransition.contDiff.contDiffAt.comp x (by fun_prop)
  have hsA : ContDiffAt ℝ ∞ (fun y => cutA ε y * side y.2.1) x := by
    refine contDiffAt_cut_mul_side hA (by fun_prop) ?_
    rcases lt_or_ge (2 * ε) (height ε x) with h2 | h2
    · exact Or.inl (ne_zero_of_height_gt hε hε' hx h2)
    · exact Or.inr ((hs.continuousAt.eventually (gt_mem_nhds
        (show height ε x < 5 / 2 * ε by linarith))).mono fun y hy =>
          smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hsB : ContDiffAt ℝ ∞ (fun y => cutB ε y * side y.2.2) x := by
    refine contDiffAt_cut_mul_side hB (by fun_prop) ?_
    rcases lt_or_ge (height ε x) (-(2 * ε)) with h2 | h2
    · exact Or.inl (ne_zero_of_height_lt hε hε' hx h2)
    · exact Or.inr ((hs.continuousAt.eventually (lt_mem_nhds
        (show -(5 / 2 * ε) < height ε x by linarith))).mono fun y hy =>
          smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have p1 : ∀ {g : ℝ × ℝ × ℝ → ℝ}, ContDiffAt ℝ ∞ g x →
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => g p.1) (x, r) := fun hg =>
    hg.comp (x, r) contDiffAt_fst
  have nu : ContDiffAt ℝ ∞ (fun y => Complex.normSq (modelU ε y)) x := by
    simpa [Complex.normSq_eq_norm_sq] using hu.norm_sq ℝ
  have nv : ContDiffAt ℝ ∞ (fun y => Complex.normSq (modelV ε y)) x := by
    simpa [Complex.normSq_eq_norm_sq] using hv.norm_sq ℝ
  have nu0 : Complex.normSq (modelU ε x) ≠ 0 := fun e => hu0 (Complex.normSq_eq_zero.1 e)
  have nv0 : Complex.normSq (modelV ε x) ≠ 0 := fun e => hv0 (Complex.normSq_eq_zero.1 e)
  have hrest : ContDiffAt ℝ ∞ (fun y => 1 - cutA ε y - cutB ε y - cutC η y) x :=
    ((contDiffAt_const.sub hA).sub hB).sub hC
  have hr : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => p.2) (x, r) := contDiffAt_snd
  have htV : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => turnV ε η p.1 p.2) (x, r) := by
    simp only [turnV, ← mul_assoc]
    exact ((hr.mul (p1 hrest)).mul (p1 ((hθ.cos.mul contDiffAt_snd.snd).div nv nv0))).add
      ((p1 hsB).mul (((contDiffAt_const (c := (2 : ℝ))).mul
        ((contDiff_arctan (n := ∞)).contDiffAt.comp (x, r) (contDiffAt_const.add hr))).sub
          contDiffAt_const))
  have htU : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => turnU ε η p.1 p.2) (x, r) := by
    simp only [turnU, ← mul_assoc]
    exact ((hr.mul (p1 hrest)).mul (p1 (((hθ.sin.mul contDiffAt_snd.fst).neg).div nu nu0))).add
      ((p1 hsA).mul (((contDiffAt_const (c := (2 : ℝ))).mul
        ((contDiff_arctan (n := ∞)).contDiffAt.comp (x, r) (contDiffAt_const.sub hr))).sub
          contDiffAt_const))
  have hrise : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => rise ε η p.1 p.2) (x, r) :=
    hr.mul (p1 ((hrest.mul (((contDiffAt_const.mul hθ.cos).mul hθ.sin).mul contDiffAt_fst)).sub hC))
  have unit : ∀ {g : ℝ × ℝ × ℝ → ℂ}, ContDiffAt ℝ ∞ g x → g x ≠ 0 →
      ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => g p.1 / (‖g p.1‖ : ℂ)) (x, r) := fun {g} hg h0 =>
    have hg' : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × ℝ => g p.1) (x, r) :=
      hg.comp (x, r) contDiffAt_fst
    by
      simp only [div_eq_mul_inv]
      exact hg'.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp (x, r) (hg'.norm ℝ h0)).inv
        (show ((‖g x‖ : ℝ) : ℂ) ≠ 0 by simpa using h0))
  have turn : ∀ {t : (ℝ × ℝ × ℝ) × ℝ → ℝ}, ContDiffAt ℝ ∞ t (x, r) →
      ContDiffAt ℝ ∞ (fun p => Complex.exp (t p * Complex.I)) (x, r) := fun ht =>
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (x, r) ht).mul contDiffAt_const).cexp
  exact (((unit hv hv0).mul (turn htV)).prodMk ((unit hu hu0).mul (turn htU))).prodMk
    ((p1 hs).add hrise)

/-- Arc tangents and signs: half of the turn. -/
theorem arctan_side_mul (t s : ℝ) : arctan (side t * s) = side t * arctan s := by
  unfold side; split_ifs <;> simp [arctan_neg]

/-- The cutoffs at height at least `3 ε`. -/
theorem cut_of_height_ge (hε : 0 < ε) {x : ℝ × ℝ × ℝ} (h : 3 * ε ≤ height ε x) :
    cutA ε x = 1 ∧ cutB ε x = 0 :=
  ⟨smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))⟩

/-- The cutoffs at height at most `-3 ε`. -/
theorem cut_of_height_le (hε : 0 < ε) {x : ℝ × ℝ × ℝ} (h : height ε x ≤ -(3 * ε)) :
    cutA ε x = 0 ∧ cutB ε x = 1 :=
  ⟨smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))⟩

/-- Off the slab the collar cutoff vanishes. -/
theorem IsCollarRadius.cutC_eq_zero (hη : IsCollarRadius ε η) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : height ε x ≠ 0) : cutC η x = 0 :=
  by_contra fun hc => h (hη.2 x hx hc).1

/-- An imaginary number over its length is a turn by a right angle. -/
theorem imaginary_div_norm {b : ℝ} (hb : b ≠ 0) :
    (⟨0, b⟩ : ℂ) / (‖(⟨0, b⟩ : ℂ)‖ : ℂ) = Complex.exp ((side b * (π / 2) : ℝ) * Complex.I) := by
  have e : (⟨0, b⟩ : ℂ) = (b : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases lt_or_gt_of_ne hb with h | h
  · rw [abs_of_neg h]
    have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    simp only [side, if_pos h, neg_mul, one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_neg, Complex.ofReal_zero, Complex.ofReal_one, zero_add]
    field_simp
  · rw [abs_of_pos h]
    simp [side, not_lt.2 h.le, hb]

/-- **The first cap.**  At height at least `3 ε` the slab tube is a parallel copy of the first cap
read through the half-angle tangent. -/
theorem slab_of_height_ge (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hη : IsCollarRadius ε η)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) (h : 3 * ε ≤ height ε x) (r : ℝ) :
    slab ε η x r = (((⟨x.1, x.2.2⟩ : ℂ) / (‖(⟨x.1, x.2.2⟩ : ℂ)‖ : ℂ),
      Complex.exp ((2 * arctan (side x.2.1 * (1 - r)) : ℝ) * Complex.I)),
      1 - 2 * Complex.normSq ⟨x.1, x.2.2⟩) := by
  obtain ⟨hu, hv, -⟩ := model_of_height_gt hε hε' hx (by linarith)
  obtain ⟨hA, hB⟩ := cut_of_height_ge hε h
  have hC := hη.cutC_eq_zero hx (by linarith)
  have hb := ne_zero_of_height_gt hε hε' hx (by linarith)
  have hs := (normSq_modelU_add_modelV (ε := ε) x).trans hx
  rw [hv] at hs
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [slab, turnV, hA, hB, hC, hv]
  · simp only [slab, turnU, hA, hB, hC, hu, imaginary_div_norm hb, ← Complex.exp_add,
      arctan_side_mul]
    congr 1
    push_cast
    ring
  · simp only [slab, rise, hA, hB, hC, height, hv]
    linarith

/-- **The second cap.**  At height at most `-3 ε` the slab tube is a parallel copy of the second
cap. -/
theorem slab_of_height_le (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hη : IsCollarRadius ε η)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) (h : height ε x ≤ -(3 * ε)) (r : ℝ) :
    slab ε η x r = ((Complex.exp ((2 * arctan (side x.2.2 * (1 + r)) : ℝ) * Complex.I),
      (⟨x.1, x.2.1⟩ : ℂ) / (‖(⟨x.1, x.2.1⟩ : ℂ)‖ : ℂ)),
      2 * Complex.normSq ⟨x.1, x.2.1⟩ - 1) := by
  obtain ⟨hu, hv, -⟩ := model_of_height_lt hε hε' hx (by linarith)
  obtain ⟨hA, hB⟩ := cut_of_height_le hε h
  have hC := hη.cutC_eq_zero hx (by linarith)
  have hc := ne_zero_of_height_lt hε hε' hx (by linarith)
  have hs := (normSq_modelU_add_modelV (ε := ε) x).trans hx
  rw [hu] at hs
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only [slab, turnV, hA, hB, hC, hv, imaginary_div_norm hc, ← Complex.exp_add,
      arctan_side_mul]
    congr 1
    push_cast
    ring
  · simp [slab, turnU, hA, hB, hC, hu]
  · simp only [slab, rise, hA, hB, hC, height, hu]
    linarith

/-- On the sphere the slab tube starts at the model. -/
theorem lift_slab_zero {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) (h : |height ε x| < 1) :
    lift (slab ε η x 0) = (modelU ε x, modelV ε x) := by
  obtain ⟨hu, hv, eu, ev⟩ := model_ne_zero hx h
  have t0 : 2 * (π / 4) - π / 2 = 0 := by ring
  simp only [lift, slab, rise, turnU, turnV, add_zero, sub_zero, arctan_one, t0, mul_zero, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, ← eu, ← ev]
  exact Prod.ext (mul_div_cancel₀ _ (by simpa using hu)) (mul_div_cancel₀ _ (by simpa using hv))

/-- The base normal: perpendicular to the model in the unit sphere. -/
def baseNormal (ε : ℝ) (x : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  ((sin (angle ε (ratio ε x.2)) : ℂ), -(cos (angle ε (ratio ε x.2)) : ℂ))

/-- The normal of the slab tube along the sphere. -/
def slabNormal (ε η : ℝ) (x : ℝ × ℝ × ℝ) : ℂ × ℂ :=
  (1 - cutA ε x - cutB ε x - cutC η x) • baseNormal ε x +
    (-(cutA ε x * side x.2.1)) • (Complex.I * modelU ε x, (0 : ℂ)) +
    (cutB ε x * side x.2.2) • ((0 : ℂ), Complex.I * modelV ε x) +
    cutC η x • collarNormal ε x

/-- The velocity of a point of length `√((1 + sgn s) / 2)` turned by an angle. -/
theorem hasDerivAt_scaled_turn {w : ℂ} {sgn s : ℝ} {R T : ℝ → ℝ} {R' T' : ℝ}
    (hw : w ≠ 0) (hnorm : ‖w‖ = √((1 + sgn * s) / 2)) (hR : HasDerivAt R R' 0) (hR0 : R 0 = s)
    (hT : HasDerivAt T T' 0) (hT0 : T 0 = 0) :
    HasDerivAt (fun r => (√((1 + sgn * R r) / 2) : ℂ) *
      (w / (‖w‖ : ℂ) * Complex.exp (T r * Complex.I)))
      ((Complex.I * w) * (T' : ℂ) + w * ((sgn * R' / (4 * Complex.normSq w) : ℝ) : ℂ)) 0 := by
  have hpos : 0 < (1 + sgn * s) / 2 := Real.sqrt_pos.1 (hnorm ▸ norm_pos_iff.2 hw)
  have h1 : HasDerivAt (fun r => √((1 + sgn * R r) / 2)) (sgn * R' / 2 / (2 * ‖w‖)) 0 := by
    have h' := (((hR.const_mul sgn).const_add 1).div_const 2).sqrt (by rw [hR0]; exact hpos.ne')
    simp only [hR0, ← hnorm] at h'
    exact h'
  have h2 := (hT.ofReal_comp.mul_const Complex.I).cexp
  have h3 := h1.ofReal_comp.mul (h2.const_mul (w / (‖w‖ : ℂ)))
  refine h3.congr_deriv ?_
  have hne : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  simp only [hT0, hR0, ← hnorm, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.normSq_eq_norm_sq]
  push_cast
  field_simp
  ring

/-- The velocities of the turns and of the height along the sphere. -/
theorem hasDerivAt_turns (x : ℝ × ℝ × ℝ) :
    HasDerivAt (turnV ε η x) ((1 - cutA ε x - cutB ε x - cutC η x) *
        (cos (angle ε (ratio ε x.2)) * x.2.2 / Complex.normSq (modelV ε x)) +
      cutB ε x * side x.2.2) 0 ∧
    HasDerivAt (turnU ε η x) ((1 - cutA ε x - cutB ε x - cutC η x) *
        (-(sin (angle ε (ratio ε x.2)) * x.2.1) / Complex.normSq (modelU ε x)) -
      cutA ε x * side x.2.1) 0 ∧
    HasDerivAt (rise ε η x) ((1 - cutA ε x - cutB ε x - cutC η x) *
      (4 * cos (angle ε (ratio ε x.2)) * sin (angle ε (ratio ε x.2)) * x.1) - cutC η x) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id (0 : ℝ)).mul_const (1 - cutA ε x - cutB ε x - cutC η x)).mul_const
      (cos (angle ε (ratio ε x.2)) * x.2.2 / Complex.normSq (modelV ε x))).add
      ((((((hasDerivAt_id (0 : ℝ)).const_add 1).arctan).const_mul 2).sub_const (π / 2)).const_mul
        (side x.2.2) |>.const_mul (cutB ε x))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)
    simp only [id_eq, add_zero]; norm_num
  · have h := (((hasDerivAt_id (0 : ℝ)).mul_const (1 - cutA ε x - cutB ε x - cutC η x)).mul_const
      (-(sin (angle ε (ratio ε x.2)) * x.2.1) / Complex.normSq (modelU ε x))).add
      ((((((hasDerivAt_id (0 : ℝ)).const_sub 1).arctan).const_mul 2).sub_const (π / 2)).const_mul
        (side x.2.1) |>.const_mul (cutA ε x))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)
    simp only [id_eq, sub_zero]; norm_num; ring
  · refine (((hasDerivAt_id (0 : ℝ)).mul_const _).congr_deriv (one_mul _)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => rfl)

/-- The velocity of the slab tube along the sphere. -/
theorem hasDerivAt_lift_slab {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) (h : |height ε x| < 1) :
    HasDerivAt (fun r => lift (slab ε η x r)) (slabNormal ε η x) 0 := by
  obtain ⟨hu, hv, eu, ev⟩ := model_ne_zero hx h
  obtain ⟨dV, dU, dS⟩ := hasDerivAt_turns (ε := ε) (η := η) x
  have z0 : turnV ε η x 0 = 0 ∧ turnU ε η x 0 = 0 ∧ rise ε η x 0 = 0 := by
    have t0 : 2 * (π / 4) - π / 2 = 0 := by ring
    simp [turnV, turnU, rise, t0]
  have h0 : height ε x + rise ε η x 0 = height ε x := by rw [z0.2.2, add_zero]
  have hU := hasDerivAt_scaled_turn (sgn := 1) (s := height ε x) hu (by rw [one_mul]; exact eu)
    (dS.const_add (height ε x)) h0 dU z0.2.1
  have hV := hasDerivAt_scaled_turn (sgn := -1) (s := height ε x) hv
    (by rw [neg_one_mul, ← sub_eq_add_neg]; exact ev) (dS.const_add (height ε x)) h0 dV z0.1
  refine ((HasDerivAt.prodMk hU hV).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun r => by simp [lift, slab, sub_eq_add_neg])
  simp only [slabNormal, baseNormal, collarNormal]
  have nu : (Complex.normSq (modelU ε x) : ℂ) ≠ 0 := by simpa using hu
  have nv : (Complex.normSq (modelV ε x) : ℂ) ≠ 0 := by simpa using hv
  -- the base velocities give the base normal
  have bu : Complex.I * modelU ε x *
      ((-(sin (angle ε (ratio ε x.2)) * x.2.1) / Complex.normSq (modelU ε x) : ℝ) : ℂ) +
      modelU ε x * ((4 * cos (angle ε (ratio ε x.2)) * sin (angle ε (ratio ε x.2)) * x.1 /
        (4 * Complex.normSq (modelU ε x)) : ℝ) : ℂ) = (sin (angle ε (ratio ε x.2)) : ℂ) := by
    have e : modelU ε x *
        (((cos (angle ε (ratio ε x.2)) * x.1 : ℝ) : ℂ) - Complex.I * (x.2.1 : ℂ)) =
        (Complex.normSq (modelU ε x) : ℂ) := by
      rw [← Complex.mul_conj]
      congr 1
      apply Complex.ext <;> simp [modelU, Complex.cos_ofReal_re]
    push_cast at e ⊢
    field_simp
    linear_combination Complex.sin (angle ε (ratio ε x.2) : ℂ) * e
  have bv : Complex.I * modelV ε x *
      ((cos (angle ε (ratio ε x.2)) * x.2.2 / Complex.normSq (modelV ε x) : ℝ) : ℂ) +
      modelV ε x * ((-(4 * cos (angle ε (ratio ε x.2)) * sin (angle ε (ratio ε x.2)) * x.1) /
        (4 * Complex.normSq (modelV ε x)) : ℝ) : ℂ) = -(cos (angle ε (ratio ε x.2)) : ℂ) := by
    have e : modelV ε x *
        (((sin (angle ε (ratio ε x.2)) * x.1 : ℝ) : ℂ) - Complex.I * (x.2.2 : ℂ)) =
        (Complex.normSq (modelV ε x) : ℂ) := by
      rw [← Complex.mul_conj]
      congr 1
      apply Complex.ext <;> simp [modelV, Complex.sin_ofReal_re]
    push_cast at e ⊢
    field_simp
    linear_combination -Complex.cos (angle ε (ratio ε x.2) : ℂ) * e
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, ← bu]
    push_cast
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul, ← bv]
    push_cast
    field_simp
    ring

/-- Along lines with constant imaginary parts the transversal function is linear. -/
theorem fderiv_transversal_of_real (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {w : ℂ × ℂ}
    (h : 0 < denom ε (w.1.im, w.2.im)) {δ : ℂ × ℂ} (h1 : δ.1.im = 0) (h2 : δ.2.im = 0) :
    fderiv ℝ (transversal ε) w δ = sin (angle ε (ratio ε (w.1.im, w.2.im))) * δ.1.re -
      cos (angle ε (ratio ε (w.1.im, w.2.im))) * δ.2.re := by
  have hd : HasDerivAt (fun t : ℝ => transversal ε (w + t • δ)) (fderiv ℝ (transversal ε) w δ) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0
      ((contDiffAt_retract hε hε' h).2.differentiableAt (by simp)).hasFDerivAt
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add w) (by simp)
  refine hd.unique ?_
  have hl := ((((hasDerivAt_id (0 : ℝ)).mul_const δ.1.re).const_add w.1.re).const_mul
      (sin (angle ε (ratio ε (w.1.im, w.2.im))))).sub
    ((((hasDerivAt_id (0 : ℝ)).mul_const δ.2.re).const_add w.2.re).const_mul
      (cos (angle ε (ratio ε (w.1.im, w.2.im)))))
  refine (hl.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [transversal, h1, h2, id]

/-- Where the angle is locally a right angle the transversal function is the real part of `u`. -/
theorem fderiv_transversal_of_lt (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {w : ℂ × ℂ}
    (hd : 0 < denom ε (w.1.im, w.2.im)) (h : ratio ε (w.1.im, w.2.im) < -1) (δ : ℂ × ℂ) :
    fderiv ℝ (transversal ε) w δ = δ.1.re := by
  have hc : ContinuousAt (fun w : ℂ × ℂ => ratio ε (w.1.im, w.2.im)) w :=
    ContinuousAt.comp (g := ratio ε) (contDiffAt_ratio hd).continuousAt (by fun_prop)
  have he : transversal ε =ᶠ[𝓝 w] fun w => w.1.re := by
    filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    simp [transversal, angle_of_le hε (by linarith) (show ratio ε (y.1.im, y.2.im) ≤ -(1 - ε / 2) by
      linarith)]
  rw [he.fderiv_eq,
    show (fun w : ℂ × ℂ => w.1.re) = ⇑(Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) from rfl,
    ContinuousLinearMap.fderiv]
  rfl

/-- Where the angle is locally zero the transversal function is minus the real part of `v`. -/
theorem fderiv_transversal_of_gt (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {w : ℂ × ℂ}
    (hd : 0 < denom ε (w.1.im, w.2.im)) (h : 1 < ratio ε (w.1.im, w.2.im)) (δ : ℂ × ℂ) :
    fderiv ℝ (transversal ε) w δ = -δ.2.re := by
  have hc : ContinuousAt (fun w : ℂ × ℂ => ratio ε (w.1.im, w.2.im)) w :=
    ContinuousAt.comp (g := ratio ε) (contDiffAt_ratio hd).continuousAt (by fun_prop)
  have he : transversal ε =ᶠ[𝓝 w] fun w => -w.2.re := by
    filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    simp [transversal, angle_of_ge hε (by linarith) (show 1 - ε / 2 ≤ ratio ε (y.1.im, y.2.im) by
      linarith)]
  rw [he.fderiv_eq,
    show (fun w : ℂ × ℂ => -w.2.re) =
      ⇑(-(Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) from rfl,
    ContinuousLinearMap.fderiv]
  rfl

/-- The slab normal points to the positive side of the model. -/
theorem fderiv_transversal_slabNormal_pos (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hη : IsCollarRadius ε η) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) :
    0 < fderiv ℝ (transversal ε) (modelU ε x, modelV ε x) (slabNormal ε η x) := by
  have hw : 0 < denom ε ((modelU ε x, modelV ε x).1.im, (modelU ε x, modelV ε x).2.im) :=
    denom_pos hε hx
  have hb1 : fderiv ℝ (transversal ε) (modelU ε x, modelV ε x) (baseNormal ε x) = 1 := by
    rw [fderiv_transversal_of_real hε hε' hw (by simp [baseNormal]) (by simp [baseNormal])]
    simp only [baseNormal, modelU, modelV, Prod.mk.eta, Complex.ofReal_re, Complex.neg_re]
    linear_combination sin_sq_add_cos_sq (angle ε (ratio ε x.2))
  have hA0 : 0 ≤ cutA ε x ∧ cutA ε x ≤ 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hB0 : 0 ≤ cutB ε x ∧ cutB ε x ≤ 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hC0 : 0 ≤ cutC η x ∧ cutC η x ≤ 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have gA : cutA ε x ≠ 0 → 2 * ε < height ε x := fun hA => by
    by_contra! hle
    exact hA (smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have gB : cutB ε x ≠ 0 → height ε x < -(2 * ε) := fun hB => by
    by_contra! hle
    exact hB (smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  simp only [slabNormal, map_add, map_smul, smul_eq_mul, hb1, mul_one]
  by_cases hA : cutA ε x = 0
  swap
  · obtain ⟨hu, -, hk⟩ := model_of_height_gt hε hε' hx (gA hA)
    have hB : cutB ε x = 0 := by_contra fun h => by linarith [gA hA, gB h]
    have hC : cutC η x = 0 := hη.cutC_eq_zero hx (by linarith [gA hA])
    rw [fderiv_transversal_of_lt hε hε' hw (by exact hk)]
    simp only [hB, hC, zero_mul, add_zero, sub_zero]
    rw [show (Complex.I * modelU ε x).re = -x.2.1 by simp [hu]]
    have hpos : 0 < |x.2.1| := abs_pos.2 (ne_zero_of_height_gt hε hε' hx (gA hA))
    rw [← side_mul] at hpos
    rcases hA0.2.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [hA0.1]
  by_cases hB : cutB ε x = 0
  swap
  · obtain ⟨-, hv, hk⟩ := model_of_height_lt hε hε' hx (gB hB)
    have hC : cutC η x = 0 := hη.cutC_eq_zero hx (by linarith [gB hB])
    rw [fderiv_transversal_of_gt hε hε' hw (by exact hk)
      (((0 : ℂ), Complex.I * modelV ε x))]
    simp only [hA, hC, zero_mul, neg_zero, add_zero, sub_zero]
    rw [show (Complex.I * modelV ε x).re = -x.2.2 by simp [hv]]
    have hpos : 0 < |x.2.2| := abs_pos.2 (ne_zero_of_height_lt hε hε' hx (gB hB))
    rw [← side_mul] at hpos
    rcases hB0.2.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [hB0.1]
  simp only [hA, hB, zero_mul, neg_zero, add_zero, sub_zero]
  by_cases hC : cutC η x = 0
  · simp [hC]
  · have hp := (hη.2 x hx hC).2
    rcases hC0.2.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [hC0.1]

/-- **A collar radius exists**, as small as one likes. -/
theorem exists_collarRadius (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η, η < δ ∧ IsCollarRadius ε η := by
  set p : ℝ × ℝ × ℝ := (-1, 0, 0) with hp
  have hpS : p ∈ unitSphere := by simp [unitSphere, hp]
  obtain ⟨hu, hv, hs⟩ := contDiffAt_model hε hε' hpS
  have hh0 : height ε p = 0 := height_eq_zero hε hε' hpS (by simp [hp])
  obtain ⟨hu0, hv0, -, -⟩ := model_ne_zero hpS (by rw [hh0]; simp)
  have hw : 0 < denom ε ((modelU ε p, modelV ε p).1.im, (modelU ε p, modelV ε p).2.im) :=
    denom_pos hε hpS
  have hcn : ContinuousAt (fun x => collarNormal ε x) p :=
    (((continuousAt_const.div (continuousAt_const.mul
        (Complex.continuous_normSq.continuousAt.comp hu.continuousAt))
      (by simpa using hu0)).neg).smul hu.continuousAt).prodMk
    ((continuousAt_const.div (continuousAt_const.mul
        (Complex.continuous_normSq.continuousAt.comp hv.continuousAt))
      (by simpa using hv0)).smul hv.continuousAt)
  have hcont : ContinuousAt
      (fun x => fderiv ℝ (transversal ε) (modelU ε x, modelV ε x) (collarNormal ε x)) p :=
    (ContinuousAt.comp (g := fderiv ℝ (transversal ε)) (f := fun x => (modelU ε x, modelV ε x))
      ((contDiffAt_retract hε hε' hw).2.fderiv_right (m := 0) (by simp)).continuousAt
      (hu.continuousAt.prodMk hv.continuousAt)).clm_apply hcn
  have hk : angle ε (ratio ε p.2) = π / 4 := by
    rw [show ratio ε p.2 = 0 by simp [ratio, hp],
      angle_of_abs_le hε (by linarith) (by simp; linarith), arccos_zero]
    ring
  have hval : 0 < fderiv ℝ (transversal ε) (modelU ε p, modelV ε p) (collarNormal ε p) := by
    rw [fderiv_transversal_of_real hε hε' hw (by simp [collarNormal, modelU, hp])
      (by simp [collarNormal, modelV, hp])]
    simp only [hp] at hk ⊢
    simp only [collarNormal, modelU, modelV, hk, cos_pi_div_four, sin_pi_div_four,
      Complex.real_smul, Complex.normSq_mk]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_neg,
      mul_one]
    norm_num
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hval))
  obtain ⟨η, hη0, hη1⟩ := exists_between (lt_min (lt_min hδ (pow_pos hd 2))
    (show (0 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨⟨hηδ, hηd⟩, hη8⟩ := (lt_min_iff.1 hη1).imp lt_min_iff.1 id
  refine ⟨η, hηδ, hη0, fun x hx hc => ?_⟩
  have hlt : (x.1 + 1) ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 < η := by
    by_contra! hle
    exact hc (smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  refine ⟨height_eq_zero hε hε' hx (by nlinarith [sq_nonneg (x.1 + 1)]), hball ?_⟩
  have hmax : ∀ t : ℝ, t ^ 2 < η → |t| < d := fun t ht =>
    abs_lt_of_sq_lt_sq (ht.trans hηd) hd.le
  simp only [Prod.dist_eq, Real.dist_eq, hp, max_lt_iff, sub_neg_eq_add, sub_zero]
  exact ⟨hmax _ (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2]),
    hmax _ (by nlinarith [sq_nonneg (x.1 + 1), sq_nonneg x.2.2]),
    hmax _ (by nlinarith [sq_nonneg (x.1 + 1), sq_nonneg x.2.1])⟩

/-- Near `(-1, 0, 0)` the slab tube is the torus pushed down. -/
theorem slab_of_cutC (hη : IsCollarRadius ε η) (hε : 0 < ε) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : cutC η x = 1) (r : ℝ) :
    slab ε η x r = ((modelV ε x / (‖modelV ε x‖ : ℂ), modelU ε x / (‖modelU ε x‖ : ℂ)), -r) := by
  have h0 : height ε x = 0 := (hη.2 x hx (by rw [h]; exact one_ne_zero)).1
  have hA : cutA ε x = 0 := smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by rw [h0]; linarith) (by linarith))
  have hB : cutB ε x = 0 := smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by rw [h0]; linarith) (by linarith))
  simp [slab, turnU, turnV, rise, h, hA, hB, h0]

/-- The slab tube read at the direction of a point. -/
def slabTube (ε η : ℝ) (p : (ℝ × ℝ × ℝ) × ℝ) : (ℂ × ℂ) × ℝ := slab ε η (direction p.1) p.2

/-- The slab tube is smooth along the sphere. -/
theorem contDiffAt_slabTube (hε : 0 < ε) (hε' : ε ≤ 1 / 2) {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere)
    (h : |height ε x| < 1) : ContDiffAt ℝ ∞ (slabTube ε η) (x, 0) :=
  ContDiffAt.comp (g := fun p : (ℝ × ℝ × ℝ) × ℝ => slab ε η p.1 p.2)
    (f := fun p : (ℝ × ℝ × ℝ) × ℝ => (direction p.1, p.2)) (x, (0 : ℝ))
    (by simpa [direction_of_mem hx] using contDiffAt_slab hε hε' hx h 0)
    ((ContDiffAt.comp (g := direction) (x, (0 : ℝ)) (contDiffAt_direction (show
      x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 ≠ 0 from
        (show x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 from hx) ▸ one_ne_zero)) contDiffAt_fst
      ).prodMk contDiffAt_snd)

/-- **The slab tube is immersed along the sphere.** -/
theorem slab_deriv_injective (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hη : IsCollarRadius ε η)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ unitSphere) (hh : |height ε x| < 1) {h : ℝ × ℝ × ℝ} {dr : ℝ}
    (ht : x.1 * h.1 + x.2.1 * h.2.1 + x.2.2 * h.2.2 = 0)
    (h0 : fderiv ℝ (slabTube ε η) (x, 0) (h, dr) = 0) : h = 0 ∧ dr = 0 := by
  have hx1 : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2 = 1 := hx
  have hdir : ContDiffAt ℝ ∞ direction x := contDiffAt_direction (by rw [hx1]; norm_num)
  have hslab := contDiffAt_slabTube (η := η) hε hε' hx hh
  have hS : slabTube ε η (x, 0) = slab ε η x 0 := by simp [slabTube, direction_of_mem hx]
  have hz : (slab ε η x 0).2 = height ε x := by simp [slab, rise]
  have hlift : DifferentiableAt ℝ lift (slabTube ε η (x, 0)) := by
    have hh' := abs_lt.1 hh
    rw [hS]
    unfold lift
    refine ((Complex.ofRealCLM.differentiableAt.comp _ (DifferentiableAt.sqrt (by fun_prop) ?_)).mul
      (by fun_prop)).prodMk ((Complex.ofRealCLM.differentiableAt.comp _
        (DifferentiableAt.sqrt (by fun_prop) ?_)).mul (by fun_prop))
    · rw [hz]; linarith
    · rw [hz]; linarith
  have hQd := hlift.hasFDerivAt.comp (x, (0 : ℝ))
    (hslab.differentiableAt (by simp)).hasFDerivAt
  set Q : (ℝ × ℝ × ℝ) × ℝ → ℂ × ℂ := fun p => lift (slabTube ε η p) with hQ
  have hQ0 : fderiv ℝ Q (x, 0) (h, dr) = 0 := by
    rw [show fderiv ℝ Q (x, 0) = _ from hQd.fderiv]
    simp [h0]
  have hQf : HasFDerivAt Q (fderiv ℝ Q (x, 0)) (x, 0) := by
    rw [show fderiv ℝ Q (x, 0) = _ from hQd.fderiv]
    exact hQd
  -- along the normal parameter
  have hn : fderiv ℝ Q (x, 0) (0, 1) = slabNormal ε η x := by
    have h1 : HasDerivAt (fun r : ℝ => Q (x, r)) (fderiv ℝ Q (x, 0) (0, 1)) 0 :=
      hQf.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ)))
    exact h1.unique ((hasDerivAt_lift_slab hx hh).congr_of_eventuallyEq
      (Eventually.of_forall fun r => by simp [hQ, slabTube, direction_of_mem hx]))
  -- along the sphere
  have hev : ∀ᶠ y in 𝓝 x, Q (y, 0) = sphereMap ε y := by
    have hc : ContinuousAt (fun y => |height ε (direction y)|) x :=
      (((contDiffAt_model hε hε' hx).2.2.continuousAt).comp_of_eq hdir.continuousAt
        (direction_of_mem hx)).abs
    have hne : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 x, 0 < y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 :=
      (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ => y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2).continuousAt
        |>.eventually (lt_mem_nhds (by simp only; rw [hx1]; norm_num))
    filter_upwards [hne,
      hc.eventually (gt_mem_nhds (by simp only; rwa [direction_of_mem hx]))] with y hy hy'
    have hdy : direction y ∈ unitSphere := by
      show _ = _
      simp only [direction, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, inv_pow,
        sq_sqrt hy.le, ← mul_add]
      exact inv_mul_cancel₀ hy.ne'
    exact lift_slab_zero hdy hy'
  have hσ : HasFDerivAt (fun y => sphereMap ε y)
      ((fderiv ℝ Q (x, 0)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ)) x :=
    (HasFDerivAt.comp (g := Q) x hQf (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℝ))
      ).congr_of_eventuallyEq (hev.mono fun y hy => show sphereMap ε y = Q (y, 0) from hy.symm)
  have hval : sphereMap ε x = (modelU ε x, modelV ε x) := by
    simp [sphereMap, direction_of_mem hx]
  obtain ⟨hP, hT⟩ := contDiffAt_retract (ε := ε) hε hε' (w := (modelU ε x, modelV ε x))
    (denom_pos hε hx)
  have hsplit : fderiv ℝ Q (x, 0) (h, dr) =
      fderiv ℝ Q (x, 0) (h, 0) + dr • slabNormal ε η x := by
    rw [← hn, ← map_smul, ← map_add]
    simp
  -- the transversal function vanishes on the sphere
  have hTh : fderiv ℝ (transversal ε) (modelU ε x, modelV ε x) (fderiv ℝ Q (x, 0) (h, 0)) = 0 := by
    have h1 := HasFDerivAt.comp x (g := transversal ε)
      (by rw [hval]; exact (hT.differentiableAt (by simp)).hasFDerivAt) hσ
    have h2 : HasFDerivAt (transversal ε ∘ fun y => sphereMap ε y)
        (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (Eventually.of_forall fun y => transversal_model _)
    exact DFunLike.congr_fun (h1.unique h2) h
  have hdr : dr = 0 := by
    have h1 := congrArg (fderiv ℝ (transversal ε) (modelU ε x, modelV ε x)) (hsplit ▸ hQ0)
    rw [map_add, map_smul, hTh, zero_add, map_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (fderiv_transversal_slabNormal_pos hε hε' hη hx).ne'
  refine ⟨?_, hdr⟩
  rw [hdr, zero_smul, add_zero] at hsplit
  have h1 := HasFDerivAt.comp x (g := retract ε)
    (by rw [hval]; exact (hP.differentiableAt (by simp)).hasFDerivAt) hσ
  have h2 : HasFDerivAt (retract ε ∘ fun y => sphereMap ε y) (fderiv ℝ direction x) x :=
    (hdir.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => retract_model _)
  have h3 := DFunLike.congr_fun (h1.unique h2) h
  rw [hdr] at hQ0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hQ0, map_zero,
    fderiv_direction hx ht] at h3
  exact h3.symm

end TopologicalFour.Contraction
