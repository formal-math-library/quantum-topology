/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.Lemmas.FloerAnalysis.SpinCFour.FlatHalfSpace
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Manifold3.Contact

/-!
# A contact form on punctured space whose plane field has Euler class two

With `q = (3 z² - x² - y²) / 4` the vector `A = q (x, y, z) + z (-y, x, 0)` is zero only at the
origin and the form `⟪A, ·⟫` is contact on `ℝ³ ∖ 0`.  On the unit sphere `A` points outwards at
the poles and inwards along the equator.  Read on the two hemispheres, the spinor lifts of `A`
differ on the equator by a factor that turns once, those of `-A` by one that turns once in the
other direction, so `A` and `-A` are no homologous fields.

## Main results

* `Manifold3.TwistedContact.isContactForm_twistedForm`: the form is positive contact.
* `Manifold3.TwistedContact.mk_ne_mk_neg`: the classes of `A` and `-A` differ.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold PoleDegree EulerVect Manifold3.RadialForm ComplexConjugate
open FloerAnalysis.FlatHalfSpace (boundarySpace atlas_boundarySpace
  isRelativeVectorField_boundarySpace)

noncomputable section

namespace Manifold3.TwistedContact

/-- The function `(3 z² - x² - y²) / 4`. -/
def weight (p : Space3) : ℝ := (3 * p 2 ^ 2 - p 0 ^ 2 - p 1 ^ 2) / 4

/-- The vector `q (x, y, z) + z (-y, x, 0)`. -/
def field (p : Space3) : Space3 := weight p • p + p 2 • !₂[-p 1, p 0, 0]

/-- The coordinates of the vector. -/
theorem field_apply (p : Space3) : field p 0 = weight p * p 0 - p 2 * p 1 ∧
    field p 1 = weight p * p 1 + p 2 * p 0 ∧ field p 2 = weight p * p 2 := by
  simp [field]
  ring

/-- The vector vanishes at the origin alone. -/
theorem field_ne_zero {p : Space3} (hp : p ≠ 0) : field p ≠ 0 := by
  intro h
  obtain ⟨e0, e1, e2⟩ := field_apply p
  simp only [h, PiLp.zero_apply] at e0 e1 e2
  have h0 : (weight p ^ 2 + p 2 ^ 2) * p 0 = 0 := by
    linear_combination -weight p * e0 - p 2 * e1
  have h1 : (weight p ^ 2 + p 2 ^ 2) * p 1 = 0 := by
    linear_combination -weight p * e1 + p 2 * e0
  have hs : weight p ^ 2 + p 2 ^ 2 = 0 → p = 0 := fun hs => by
    have hq : weight p ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (p 2)]) (sq_nonneg _)
    have hz : p 2 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (weight p)]) (sq_nonneg _)
    rw [sq_eq_zero_iff] at hq hz
    rw [weight, hz] at hq
    have hx : p 0 = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
    have hy : p 1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
    ext i
    fin_cases i <;> assumption
  rcases mul_eq_zero.1 h0 with h' | hx
  · exact hp (hs h')
  rcases mul_eq_zero.1 h1 with h' | hy
  · exact hp (hs h')
  rcases mul_eq_zero.1 e2.symm with hq | hz
  · rw [weight, hx, hy] at hq
    refine hp (hs ?_)
    have hz : p 2 = 0 := sq_eq_zero_iff.1 (by linarith)
    simp [weight, hx, hy, hz]
  · exact hp (by ext i; fin_cases i <;> assumption)

/-- The vector depends continuously on the point. -/
theorem continuous_field : Continuous field := by
  unfold field weight
  fun_prop

/-! ### The form -/

/-- The form `⟪A, ·⟫` of three-space. -/
def ambientForm : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  RadialForm.form fun i p => field p i

/-- It is smooth. -/
theorem isSmoothForm_ambientForm : IsSmoothForm 𝓘(ℝ, Space3) (M := Space3) ambientForm := by
  refine (isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  show ContDiff ℝ ∞ fun q : Space3 => ∑ i, field q i • dx i
  refine ContDiff.sum fun i _ => ContDiff.smul (f := fun q : Space3 => field q i)
    (g := fun _ : Space3 => dx i) ?_ contDiff_const
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, (field_apply _).1,
    (field_apply _).2.1, (field_apply _).2.2, weight] <;> fun_prop

/-- Its exterior derivative is the area form of the vector
`(-x - 2 y z, -y + 2 x z, 2 z)`. -/
theorem extDeriv_ambientForm (p u v : Space3) :
    Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) ambientForm p ![u, v] =
      (-p 0 - 2 * p 1 * p 2) * (u 1 * v 2 - u 2 * v 1) +
        (-p 1 + 2 * p 0 * p 2) * (u 2 * v 0 - u 0 * v 2) +
        2 * p 2 * (u 0 * v 1 - u 1 * v 0) := by
  have hx : ∀ i : Fin 3, HasFDerivAt (fun p : Space3 => p i)
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) p :=
    fun i => (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hq : HasFDerivAt weight _ p :=
    (((((hx 2).pow 2).const_mul 3).fun_sub ((hx 0).pow 2)).fun_sub ((hx 1).pow 2)).mul_const
      (1 / 4 : ℝ) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => by simp [weight]; ring)
  have hc0 := ((hq.mul (hx 0)).fun_sub ((hx 2).mul (hx 1))).smul_const (dx 0)
  have hc1 := ((hq.mul (hx 1)).fun_add ((hx 2).mul (hx 0))).smul_const (dx 1)
  have hc2 := (hq.mul (hx 2)).smul_const (dx 2)
  have h : HasFDerivAt ambientForm _ p :=
    ((hc0.fun_add hc1).fun_add hc2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp [ambientForm, RadialForm.form, Fin.sum_univ_three, (field_apply y).1,
        (field_apply y).2.1, (field_apply y).2.2])
  have hd : Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) ambientForm p ![u, v] =
      _root_.extDeriv ambientForm p ![u, v] :=
    congrArg (fun η : Space3 [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
      (congrFun (extDeriv_self (E := Space3) (V := ℝ) (k := 1) ambientForm) p)
  rw [hd, ← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, h.fderiv]
  simp [dx_apply, weight]
  ring

/-- The product of the form and its derivative. -/
theorem wedge_ambientForm (p u v w : Space3) :
    wedgeOne 𝓘(ℝ, Space3) (M := Space3) (ContinuousLinearMap.mul ℝ ℝ) ambientForm
        (Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) ambientForm) p ![u, v, w] =
      (6 * p 2 ^ 4 + 3 * p 2 ^ 2 * (p 0 ^ 2 + p 1 ^ 2) + (p 0 ^ 2 + p 1 ^ 2) ^ 2) / 4 *
        (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
          u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  refine (wedgeOne_apply_two (I := 𝓘(ℝ, Space3)) (M := Space3) (ContinuousLinearMap.mul ℝ ℝ)
    ambientForm (Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) ambientForm) p u v w).trans ?_
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_ambientForm p u v, extDeriv_ambientForm p u w, extDeriv_ambientForm p v w]
  have hα : ∀ y : Space3, (ambientForm p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) ![y] =
      field p 0 * y 0 + field p 1 * y 1 + field p 2 * y 2 := fun y => form_apply _ p y
  erw [hα u, hα v, hα w]
  rw [(field_apply p).1, (field_apply p).2.1, (field_apply p).2.2, weight]
  ring

/-- The standard orientation of punctured space. -/
def orientation : Manifold.Orientation (𝓡 3) boundarySpace :=
  orientationOfAtlasEq atlas_boundarySpace ((Orientation.euclidean 3).toFun 0)

/-- The form on punctured space. -/
def twistedForm (y : boundarySpace) : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  ambientForm y.1

/-- The value of the form. -/
theorem twistedForm_apply (y : boundarySpace) (v : Space3) : twistedForm y (fun _ => v) =
    field y.1 0 * v 0 + field y.1 1 * v 1 + field y.1 2 * v 2 := by
  refine Eq.trans ?_ (RadialForm.form_apply (fun i p => field p i) y.1 v)
  exact congrArg (ambientForm y.1) (funext fun i => by fin_cases i; rfl)

/-- It is the restriction of the form of three-space. -/
theorem twistedForm_eq_pullback :
    twistedForm = pullback (𝓡 3) 𝓘(ℝ, Space3) (Subtype.val : boundarySpace → Space3) ambientForm := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (ambientForm y.1)
    (funext fun i => (DFunLike.congr_fun (mfderiv_of_atlas_eq atlas_boundarySpace y) (v i)).symm)

/-- **The form is positive contact.** -/
theorem isContactForm_twistedForm : IsContactForm orientation twistedForm := by
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, Space3) ∞ (Subtype.val : boundarySpace → Space3) :=
    contMDiff_of_atlas_eq atlas_boundarySpace ∞
  rw [twistedForm_eq_pullback]
  refine ⟨isSmoothForm_ambientForm.pullback hi, fun y b hb => ?_⟩
  rw [extDeriv_pullback isSmoothForm_ambientForm hi]
  refine lt_of_lt_of_eq ?_ (congrArg
    (fun η : TangentSpace (𝓡 3) y [⋀^Fin 3]→L[ℝ] ℝ =>
      η fun i => b (finCongr finrank_euclideanSpace_fin.symm i))
    (congrFun (pullback_wedgeOne (I := 𝓡 3) (I' := 𝓘(ℝ, Space3)) (Subtype.val : boundarySpace → Space3)
      (ContinuousLinearMap.mul ℝ ℝ) ambientForm
      (Manifold.extDeriv 𝓘(ℝ, Space3) (M := Space3) ambientForm)) y))
  let B : Basis (Fin (finrank ℝ Space3)) ℝ Space3 := b
  have hdet := (orientation_eq_euclidean_iff B (0 : Space3)).1 hb
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply] at hdet
  have hv : (fun i => B (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![B (finCongr finrank_euclideanSpace_fin.symm 0),
        B (finCongr finrank_euclideanSpace_fin.symm 1),
        B (finCongr finrank_euclideanSpace_fin.symm 2)] := by
    funext i; fin_cases i <;> rfl
  refine lt_of_lt_of_eq ?_ ((congrArg (DFunLike.coe _) ((funext fun i =>
    DFunLike.congr_fun (mfderiv_of_atlas_eq atlas_boundarySpace y)
      (B (finCongr finrank_euclideanSpace_fin.symm i))).trans hv)).trans
        (wedge_ambientForm y.1 _ _ _)).symm
  refine mul_pos ?_ (lt_of_lt_of_eq hdet (by ring))
  rcases eq_or_ne (y.1 2) 0 with hz | hz
  · have : 0 < y.1 0 ^ 2 + y.1 1 ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun h => y.2 (?_ : y.1 = 0)
      have h0 : y.1 0 = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
      have h1 : y.1 1 = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
      ext i
      fin_cases i <;> assumption
    rw [hz]
    positivity
  · positivity

/-- The form is positive on the vector. -/
theorem twistedForm_field_pos (y : boundarySpace) : 0 < twistedForm y fun _ => field y.1 := by
  rw [twistedForm_apply]
  have h : field y.1 0 * field y.1 0 + field y.1 1 * field y.1 1 + field y.1 2 * field y.1 2 =
      ‖field y.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [← sq]
  rw [h]
  exact pow_pos (norm_pos_iff.2 (field_ne_zero y.2)) 2

/-- The vector is a relative vector field of punctured space. -/
theorem isRelativeVectorField_field :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (M := boundarySpace) fun y => field y.1 :=
  isRelativeVectorField_boundarySpace (continuous_field.comp continuous_subtype_val)
    fun y => field_ne_zero y.2

/-- So is the opposite vector. -/
theorem isRelativeVectorField_neg_field :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (M := boundarySpace) fun y => -field y.1 :=
  isRelativeVectorField_boundarySpace (continuous_field.comp continuous_subtype_val).neg
    fun y => neg_ne_zero.2 (field_ne_zero y.2)

/-! ### The two classes -/

/-- The height of the unit sphere over a point of the disc. -/
def height (ζ : ℂ) : ℝ := Real.sqrt (1 - ‖ζ‖ ^ 2)

/-- The point of a closed hemisphere over a point of the disc. -/
def place (e : ℝ) : C(ℂ, boundarySpace) :=
  ⟨fun ζ => ⟨!₂[ζ.re, ζ.im, if 0 < e then height ζ else -height ζ], fun h => by
    have h' : (!₂[ζ.re, ζ.im, if 0 < e then height ζ else -height ζ] : Space3) = 0 := h
    have h0 := congrArg (fun v : Space3 => v 0) h'
    have h1 := congrArg (fun v : Space3 => v 1) h'
    have h2 := congrArg (fun v : Space3 => v 2) h'
    simp at h0 h1 h2
    have hz : ζ = 0 := Complex.ext h0 h1
    subst hz
    split_ifs at h2 <;> simp [height] at h2⟩,
    Continuous.subtype_mk (by split_ifs <;> unfold height <;> fun_prop) _⟩

/-- A vector of three-space as a height and a complex number. -/
def split (v : Space3) : ℝ × ℂ := (v 2, (v 0 : ℂ) + (v 1 : ℂ) * Complex.I)

/-- The splitting is continuous. -/
theorem continuous_split : Continuous split := by
  unfold split
  fun_prop

/-- Only zero splits into zero. -/
theorem split_ne_zero {v : Space3} (hv : v ≠ 0) : split v ≠ 0 := fun h => hv <| by
  obtain ⟨h2, hc⟩ := Prod.mk_eq_zero.1 h
  have h0 := congrArg Complex.re hc
  have h1 := congrArg Complex.im hc
  simp at h0 h1
  ext i
  fin_cases i <;> assumption

/-- The reading of the field on a hemisphere. -/
def reading (e : ℝ) (ζ : ℂ) : ℝ × ℂ := split (field (place e ζ).1)

/-- The reading, computed on the disc. -/
theorem reading_eq (e : ℝ) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    reading e ζ = ((height ζ ^ 2 - 1 / 4) * (if 0 < e then height ζ else -height ζ),
      ζ * (((height ζ ^ 2 - 1 / 4 : ℝ) : ℂ) +
        ((if 0 < e then height ζ else -height ζ : ℝ) : ℂ) * Complex.I)) := by
  have hh : height ζ ^ 2 = 1 - (ζ.re ^ 2 + ζ.im ^ 2) := by
    have h1 := mem_closedBall_zero_iff.1 hζ
    rw [height, Real.sq_sqrt (by nlinarith [norm_nonneg ζ]), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  obtain ⟨e0, e1, e2⟩ := field_apply (place e ζ).1
  have hw : weight (place e ζ).1 = height ζ ^ 2 - 1 / 4 := by
    by_cases he : 0 < e <;> simp [place, weight, he] <;> linarith
  have hp : (place e ζ).1 0 = ζ.re ∧ (place e ζ).1 1 = ζ.im ∧
      (place e ζ).1 2 = if 0 < e then height ζ else -height ζ := by simp [place]
  simp only [reading, split, e0, e1, e2, hw, hp.1, hp.2.1, hp.2.2]
  generalize height ζ ^ 2 - 1 / 4 = q
  generalize (if 0 < e then height ζ else -height ζ) = w
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp <;> ring

/-- A vector with a positive or a non-vanishing second part is not at the negative pole. -/
theorem len_add_pos {v : ℝ × ℂ} (h : v.2 ≠ 0 ∨ 0 < v.1) : 0 < len v + v.1 := by
  have hl : 0 ≤ len v := Real.sqrt_nonneg _
  rcases h with h | h
  · refine lt_of_le_of_ne ?_ (not_south_of_snd_ne_zero h).symm
    nlinarith [len_sq v, sq_nonneg ‖v.2‖]
  · linarith

/-- The reading of the upper hemisphere never points down, that of the lower one never up. -/
theorem reading_poles {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    0 < len (reading 1 ζ) + (reading 1 ζ).1 ∧ 0 < len (-reading (-1) ζ) + (-reading (-1) ζ).1 := by
  have key : ∀ e : ℝ, (reading e ζ).2 ≠ 0 ∨ (reading e ζ).1 = if 0 < e then 3 / 4 else -(3 / 4) := by
    intro e
    rw [reading_eq e hζ]
    rcases eq_or_ne ζ 0 with rfl | h0
    · right
      simp only [height, norm_zero]
      split_ifs <;> norm_num
    · left
      refine mul_ne_zero h0 fun h => ?_
      have h2 := congrArg Complex.im h
      have h1 := congrArg Complex.re h
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at h2
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im] at h1
      split_ifs at h2 <;> simp_all
  constructor
  · refine len_add_pos ((key 1).imp_right fun h => ?_)
    rw [h]
    norm_num
  · refine len_add_pos ((key (-1)).imp (fun h => by simpa using h) fun h => ?_)
    simp only [Prod.fst_neg, h]
    norm_num

/-- The lift of a vector off the negative pole. -/
theorem isSpinor_lift {v : ℝ × ℂ} (h : 0 < len v + v.1) :
    IsSpinor v (project v (1, 0)) ∧ project v (1, 0) ≠ 0 :=
  ⟨isSpinor_project _ _, fun e => h.ne' <| by
    have := congrArg Prod.fst e
    simpa [project, ← Complex.ofReal_add] using this⟩

/-- The lift of a vector off the positive pole. -/
theorem isSpinor_lift' {v : ℝ × ℂ} (h : 0 < len (-v) + (-v).1) :
    IsSpinor v (project v (0, 1)) ∧ project v (0, 1) ≠ 0 :=
  ⟨isSpinor_project _ _, fun e => h.ne' <| by
    have := congrArg Prod.snd e
    simpa [project, len, ← Complex.ofReal_sub, ← sub_eq_add_neg] using this⟩

/-- The projection is continuous along a continuous map. -/
theorem continuousOn_project {f : ℂ → ℝ × ℂ} (hf : ContinuousOn f (closedBall 0 1)) (s : ℂ × ℂ) :
    ContinuousOn (fun ζ => project (f ζ) s) (closedBall 0 1) := by
  have hl : ContinuousOn (fun ζ => len (f ζ)) (closedBall 0 1) :=
    continuous_len.comp_continuousOn hf
  exact (((Complex.continuous_ofReal.comp_continuousOn (hl.add hf.fst)).mul
    continuousOn_const).add
    ((Complex.continuous_conj.comp_continuousOn hf.snd).mul continuousOn_const)).prodMk
    ((hf.snd.mul continuousOn_const).add
      ((Complex.continuous_ofReal.comp_continuousOn (hl.sub hf.fst)).mul continuousOn_const))

/-- The reading on the equator. -/
theorem reading_rim (e : ℝ) (θ : ℝ) : reading e (rim θ) = (0, -rim θ / 4) := by
  have h : height (rim θ) = 0 := by simp [height, norm_rim]
  rw [reading_eq e (rim_mem θ), h]
  refine Prod.ext (by simp) ?_
  simp
  ring

/-- **The classes of `A` and `-A` differ.** -/
theorem mk_ne_mk_neg : VectorFieldClass.mk _ isRelativeVectorField_field ≠
    VectorFieldClass.mk _ isRelativeVectorField_neg_field := by
  intro heq
  let x₀ : boundarySpace := ⟨(2 : ℝ) • EuclideanSpace.single 2 1, by simp [boundarySpace]⟩
  obtain ⟨F, hF, hF0, hF01⟩ := Quotient.exact heq x₀
  have : PreconnectedSpace boundarySpace := Subtype.preconnectedSpace
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0).isConnected.isPreconnected
  have hp : ∀ e ζ, place e ζ ∈ connectedComponent x₀ \ {x₀} := fun e ζ => by
    refine ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, fun h => ?_⟩
    have h2 := congrArg (fun y : boundarySpace => y.1 2) (mem_singleton_iff.1 h)
    have h1 : height ζ ≤ 1 := by
      rw [height, Real.sqrt_le_one]
      nlinarith
    have h3 : 0 ≤ height ζ := Real.sqrt_nonneg _
    simp [place, x₀] at h2
    split_ifs at h2 <;> linarith
  let f : ℝ → ℝ × ℂ → ℝ × ℂ := fun e p => split (F p.1 (place e p.2))
  have hcoord : Continuous fun v : TangentBundle (𝓡 3) boundarySpace => (v.2 : Space3) := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    have h := (FiberBundle.continuousAt_totalSpace (F := Space3)
      (fun w : TangentBundle (𝓡 3) boundarySpace => w) (x₀ := v)).1 continuousAt_id
    refine h.2.congr ?_
    filter_upwards [(FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
      (chart_source_mem_nhds Space3 v.proj)] with w hw
    exact tangentCoordChange_of_atlas_eq (I := 𝓡 3) atlas_boundarySpace hw w.2
  have hf : ∀ e, ContinuousOn (f e) (Icc 0 1 ×ˢ closedBall 0 1) := fun e =>
    (continuous_split.comp hcoord).comp_continuousOn (hF.comp (f := fun p : ℝ × ℂ => (p.1, place e p.2))
      (continuous_fst.prodMk ((place e).continuous.comp continuous_snd)).continuousOn
      fun p hp' => ⟨hp'.1, hp e p.2⟩)
  have hf0 : ∀ e, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1, f e x ≠ 0 := fun e x hx =>
    split_ne_zero (hF0 _ hx.1 _ (hp e x.2)).1
  obtain ⟨S, hS, hSx⟩ := exists_spinor (f 1) (hf 1) (hf0 1)
  obtain ⟨S', hS', hSx'⟩ := exists_spinor (f (-1)) (hf (-1)) (hf0 (-1))
  have hrim : ∀ θ, place (-1) (rim θ) = place 1 (rim θ) := fun θ => Subtype.ext <| by
    simp [place, height, norm_rim]
  obtain ⟨k, hk⟩ := exists_winds_spinorFactor hS hS' hSx hSx'
    (fun t ht θ => hf0 1 _ ⟨ht, rim_mem θ⟩) fun t _ θ => congrArg (fun y : boundarySpace => split (F t y)) (hrim θ)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ ζ ∈ closedBall (0 : ℂ) 1,
      (t, ζ) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 := fun ht ζ hζ => ⟨ht, hζ⟩
  have hsl : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ T : ℝ × ℂ → ℂ × ℂ,
      ContinuousOn T (Icc 0 1 ×ˢ closedBall 0 1) →
      ContinuousOn (fun ζ => T (t, ζ)) (closedBall 0 1) := fun ht _ hT =>
    hT.comp (Continuous.continuousOn (by fun_prop)) fun ζ hζ => ⟨ht, hζ⟩
  have hr : ∀ e, ContinuousOn (reading e) (closedBall 0 1) := fun e =>
    (continuous_split.comp (continuous_field.comp
      (continuous_subtype_val.comp (place e).continuous))).continuousOn
  have e0 : ∀ e ζ, f e (0, ζ) = reading e ζ := fun e ζ => congrArg split (hF01 _ (hp e ζ)).1
  have e1 : ∀ e ζ, f e (1, ζ) = -reading e ζ := fun e ζ => by
    refine (congrArg split (hF01 _ (hp e ζ)).2).trans ?_
    refine Prod.ext (by simp [reading, split]) ?_
    simp [reading, split]
    ring
  -- at the beginning the factor turns once backwards
  have w0 : k = -1 := by
    refine (hk 0 h00).unique ?_
    refine winds_spinorFactor_change (f := fun ζ => f 1 (0, ζ)) (f' := fun ζ => f (-1) (0, ζ))
      (a := fun ζ => project (reading 1 ζ) (1, 0)) (a' := fun ζ => project (reading (-1) ζ) (0, 1))
      (b := fun ζ => S (0, ζ)) (b' := fun ζ => S' (0, ζ))
      (fun ζ hζ => hf0 1 _ (hin h00 ζ hζ)) (fun ζ hζ => hf0 (-1) _ (hin h00 ζ hζ))
      (continuousOn_project (hr 1) _) (continuousOn_project (hr (-1)) _) (hsl h00 S hS)
      (hsl h00 S' hS') (fun ζ hζ => by simp only [e0]; exact isSpinor_lift (reading_poles hζ).1)
      (fun ζ hζ => by simp only [e0]; exact isSpinor_lift' (reading_poles hζ).2)
      (fun ζ hζ => hSx _ (hin h00 ζ hζ)) (fun ζ hζ => hSx' _ (hin h00 ζ hζ))
      (fun θ => congrArg (fun y : boundarySpace => split (F _ y)) (hrim θ)) ?_
    have h := (winds_of_ne_zero (g := fun _ => (-1 : ℂ)) continuousOn_const
      fun _ _ => by norm_num).mul winds_rim.conj
    obtain ⟨ℓ, hℓ, he, hn⟩ := h
    refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, by simpa using hn⟩
    simp only [reading_rim]
    set v : ℝ × ℂ := (0, -rim θ / 4)
    have hl : len v = 1 / 4 := by
      simp [v, len, norm_rim, Real.sqrt_sq]
    have hcr : conj (rim θ) * rim θ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rim]
      norm_num
    have hs : project v (1, 0) ≠ 0 := (isSpinor_lift (by rw [hl]; simp [v])).2
    rw [show project v (0, 1) = (-conj (rim θ) * (project v (1, 0)).1,
      -conj (rim θ) * (project v (1, 0)).2) from ?_, spinorFactor_mul hs]
    · simp
    · simp only [project, hl]
      refine Prod.ext ?_ ?_ <;> simp [v, map_ofNat]
      · ring
      · linear_combination (-(1 : ℂ) / 4) * hcr
  -- at the end it turns once forwards
  have w1 : k = 1 := by
    refine (hk 1 h11).unique ?_
    refine winds_spinorFactor_change (f := fun ζ => f 1 (1, ζ)) (f' := fun ζ => f (-1) (1, ζ))
      (a := fun ζ => project (-reading 1 ζ) (0, 1))
      (a' := fun ζ => project (-reading (-1) ζ) (1, 0))
      (b := fun ζ => S (1, ζ)) (b' := fun ζ => S' (1, ζ))
      (fun ζ hζ => hf0 1 _ (hin h11 ζ hζ)) (fun ζ hζ => hf0 (-1) _ (hin h11 ζ hζ))
      (continuousOn_project (hr 1).neg _) (continuousOn_project (hr (-1)).neg _) (hsl h11 S hS)
      (hsl h11 S' hS')
      (fun ζ hζ => by
        simp only [e1]
        exact isSpinor_lift' (by rw [neg_neg]; exact (reading_poles hζ).1))
      (fun ζ hζ => by simp only [e1]; exact isSpinor_lift (reading_poles hζ).2)
      (fun ζ hζ => hSx _ (hin h11 ζ hζ)) (fun ζ hζ => hSx' _ (hin h11 ζ hζ))
      (fun θ => congrArg (fun y : boundarySpace => split (F _ y)) (hrim θ)) ?_
    obtain ⟨ℓ, hℓ, he, hn⟩ := winds_rim
    refine ⟨ℓ, hℓ, fun θ => (he θ).trans ?_, hn⟩
    simp only [reading_rim]
    set v : ℝ × ℂ := -(0, -rim θ / 4)
    have hl : len v = 1 / 4 := by
      simp [v, len, norm_rim, Real.sqrt_sq]
    have hcr : conj (rim θ) * rim θ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rim]
      norm_num
    have hs : project v (0, 1) ≠ 0 :=
      (isSpinor_lift' (v := v) (by
        have : len (-v) = 1 / 4 := by simpa [len] using hl
        rw [this]; simp [v])).2
    rw [show project v (1, 0) = (rim θ * (project v (0, 1)).1,
      rim θ * (project v (0, 1)).2) from ?_, spinorFactor_mul hs]
    simp only [project, hl]
    refine Prod.ext ?_ ?_ <;> simp [v, map_ofNat]
    · linear_combination (-(1 : ℂ) / 4) * hcr
    · ring
  omega

end Manifold3.TwistedContact
