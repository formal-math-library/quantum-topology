import Canon.Other.Proofs.Knot.Tangle.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Examples of tangles

A smooth bump, tangles with one arc built from a bump (a bulge, isotopic to the straight strand,
and a curl), and tangles made of one ellipse in the slab.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The derivative of a coordinate is the coordinate of the derivative. -/
lemma deriv_coord {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (j : Fin 3) : deriv (fun u => f u j) t = deriv f t j :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv

/-- A curve with a coordinate of non-zero derivative has non-zero velocity. -/
lemma deriv_ne_zero_of_coord {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) {j : Fin 3} (h : deriv (fun u => f u j) t ≠ 0) :
    deriv f t ≠ 0 := fun h0 => h (by simp [deriv_coord hf, h0])

/-- A smooth bump on the line: `1` at zero, positive exactly on `(-1/4, 1/4)`. -/
def tangleBump (u : ℝ) : ℝ := expNegInvGlue (1 / 16 - u ^ 2) / expNegInvGlue (1 / 16)

lemma contDiff_tangleBump : ContDiff ℝ ∞ tangleBump := by
  unfold tangleBump
  exact (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _

@[simp] lemma tangleBump_zero : tangleBump 0 = 1 := by
  simp [tangleBump]

@[simp] lemma tangleBump_neg (u : ℝ) : tangleBump (-u) = tangleBump u := by simp [tangleBump]

lemma tangleBump_eq_zero {u : ℝ} (h : 1 / 4 ≤ |u|) : tangleBump u = 0 := by
  have : (1 / 4 : ℝ) ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ (by norm_num) h 2
  rw [tangleBump, expNegInvGlue.zero_of_nonpos (by linarith : (1 / 16 : ℝ) - u ^ 2 ≤ 0), zero_div]

lemma tangleBump_nonneg (u : ℝ) : 0 ≤ tangleBump u :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma tangleBump_pos {u : ℝ} (h : |u| < 1 / 4) : 0 < tangleBump u := by
  refine div_pos (expNegInvGlue.pos_of_pos ?_) (expNegInvGlue.pos_of_pos (by norm_num))
  have : u ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs u]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  linarith

lemma tangleBump_le_one (u : ℝ) : tangleBump u ≤ 1 := by
  rw [tangleBump, div_le_one (expNegInvGlue.pos_of_pos (by norm_num))]
  exact expNegInvGlue.monotone (by nlinarith [sq_nonneg u])

/-- The derivative of the bump vanishes only at zero and outside its support. -/
lemma hasDerivAt_tangleBump {u : ℝ} (h : |u| < 1 / 4) :
    HasDerivAt tangleBump (-2 * u / (1 / 16 - u ^ 2) ^ 2 * tangleBump u) u := by
  have hu : u ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs u]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
  have hpos : 0 < 1 / 16 - u ^ 2 := by linarith
  have e : tangleBump =ᶠ[nhds u]
      fun x => Real.exp (-(1 / 16 - x ^ 2)⁻¹) / expNegInvGlue (1 / 16) := by
    have hc : ContinuousAt (fun x : ℝ => 1 / 16 - x ^ 2) u := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds hpos)] with x hx
    rw [tangleBump, expNegInvGlue, if_neg (not_le.2 hx)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have d1 : HasDerivAt (fun x : ℝ => 1 / 16 - x ^ 2) (-(2 * u)) u := by
    simpa using ((hasDerivAt_id u).fun_pow 2).const_sub (1 / 16 : ℝ)
  refine (((d1.inv hpos.ne').neg.exp).div_const _).congr_deriv ?_
  rw [e.eq_of_nhds]
  simp only [Pi.inv_apply, Pi.neg_apply]
  field_simp

lemma tangleBump_strictAnti {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (ha' : a < 1 / 4) :
    tangleBump b < tangleBump a := by
  rcases le_or_gt (1 / 4) b with hb | hb
  · rw [tangleBump_eq_zero (hb.trans (le_abs_self b))]
    exact tangleBump_pos (abs_lt.2 ⟨by linarith, ha'⟩)
  · refine (strictAntiOn_of_deriv_neg (convex_Icc a b)
      contDiff_tangleBump.continuous.continuousOn (fun x hx => ?_)) (Set.left_mem_Icc.2 hab.le)
      (Set.right_mem_Icc.2 hab.le) hab
    rw [interior_Icc] at hx
    have hx' : |x| < 1 / 4 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [(hasDerivAt_tangleBump hx').deriv]
    have hsq : x ^ 2 < 1 / 16 := by nlinarith [hx.1, hx.2]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith [hx.1])
      (pow_pos (by linarith) 2)) (tangleBump_pos hx')

/-- Two values of the bump are equal only at opposite or equal parameters inside the support. -/
lemma tangleBump_inj {a b : ℝ} (h : tangleBump a = tangleBump b) :
    a = b ∨ a = -b ∨ (1 / 4 ≤ |a| ∧ 1 / 4 ≤ |b|) := by
  have even : ∀ x, tangleBump |x| = tangleBump x := fun x => by
    rcases abs_choice x with e | e <;> simp [e]
  rw [← even a, ← even b] at h
  by_cases hab : |a| = |b|
  · rcases abs_eq_abs.1 hab with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · refine Or.inr (Or.inr ?_)
    rcases lt_or_gt_of_ne hab with hl | hl
    · by_contra hn
      have ha : |a| < 1 / 4 := by
        by_contra ha
        exact hn ⟨not_lt.1 ha, (not_lt.1 ha).trans hl.le⟩
      exact (tangleBump_strictAnti (abs_nonneg a) hl ha).ne h.symm
    · by_contra hn
      have hb : |b| < 1 / 4 := by
        by_contra hb
        exact hn ⟨(not_lt.1 hb).trans hl.le, not_lt.1 hb⟩
      exact (tangleBump_strictAnti (abs_nonneg b) hl hb).ne h

/-- A point where the bump vanishes is a minimum, so the derivative vanishes there. -/
lemma deriv_tangleBump_of_eq_zero {u : ℝ} (h : tangleBump u = 0) : deriv tangleBump u = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => h ▸ tangleBump_nonneg x)

lemma deriv_tangleBump {u : ℝ} (h : |u| < 1 / 4) :
    deriv tangleBump u = -2 * u / (1 / 16 - u ^ 2) ^ 2 * tangleBump u :=
  (hasDerivAt_tangleBump h).deriv

lemma deriv_tangleBump_ne_zero {u : ℝ} (h : |u| < 1 / 4) (h0 : u ≠ 0) :
    deriv tangleBump u ≠ 0 := by
  rw [deriv_tangleBump h]
  have : 0 < 1 / 16 - u ^ 2 := by
    have : u ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs u]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    linarith
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) h0) (pow_ne_zero _ this.ne'))
    (tangleBump_pos h).ne'

lemma deriv_tangleBump_neg (u : ℝ) : deriv tangleBump (-u) = -deriv tangleBump u := by
  have h : (fun x => tangleBump (-x)) = tangleBump := funext tangleBump_neg
  have h' := deriv_comp_neg (f := tangleBump) (x := u)
  rw [h] at h'
  linarith

/-- The height of the curl over the middle of the slab. -/
def curlHeight (u : ℝ) : ℝ := u * (1 - 2 * tangleBump u)

lemma hasDerivAt_curlHeight (u : ℝ) :
    HasDerivAt curlHeight (1 - 2 * tangleBump u - 2 * u * deriv tangleBump u) u := by
  have hb : HasDerivAt tangleBump (deriv tangleBump u) u :=
    (contDiff_tangleBump.differentiable (by simp) u).hasDerivAt
  exact ((hasDerivAt_id' u).fun_mul ((hb.const_mul 2).const_sub 1)).congr_deriv (by ring)

lemma curl_velocity_ne_zero (u : ℝ) :
    deriv tangleBump u ≠ 0 ∨ deriv curlHeight u ≠ 0 := by
  rw [(hasDerivAt_curlHeight u).deriv]
  rcases le_or_gt (1 / 4) |u| with h | h
  · right
    rw [tangleBump_eq_zero h, deriv_tangleBump_of_eq_zero (tangleBump_eq_zero h)]
    norm_num
  · rcases eq_or_ne u 0 with rfl | h0
    · right; norm_num
    · exact Or.inl (deriv_tangleBump_ne_zero h h0)

/-- The curve of the curl: two parameters have one shadow only if they are opposite, at half the
height of the bump. -/
lemma curl_shadow_inj {u v : ℝ} (h₁ : tangleBump u = tangleBump v)
    (h₂ : curlHeight u = curlHeight v) : u = v ∨ (v = -u ∧ u ≠ 0 ∧ tangleBump u = 1 / 2) := by
  rcases tangleBump_inj h₁ with h | rfl | ⟨ha, hb⟩
  · exact Or.inl h
  · rcases eq_or_ne v 0 with rfl | h0
    · exact Or.inl (by simp)
    · refine Or.inr ⟨by ring, by simpa using h0, ?_⟩
      simp only [curlHeight, tangleBump_neg] at h₂
      have : v * (1 - 2 * tangleBump v) = 0 := by linarith
      rw [tangleBump_neg]
      linarith [(mul_eq_zero.1 this).resolve_left h0]
  · simp only [curlHeight, tangleBump_eq_zero ha, tangleBump_eq_zero hb] at h₂
    exact Or.inl (by linarith)

lemma exists_tangleBump_eq_half : ∃ u₀ ∈ Set.Ioo (0 : ℝ) (1 / 4), tangleBump u₀ = 1 / 2 := by
  have := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 4)
    contDiff_tangleBump.continuous.continuousOn
  exact this (by
    rw [tangleBump_zero, tangleBump_eq_zero (by norm_num [abs_of_nonneg] : (1 : ℝ) / 4 ≤ |1 / 4|)]
    norm_num)

namespace Tangle

/-- A tangle with one arc, given by a curve that is `(1, 0, ·)` outside the middle half. -/
def ofArc (f : ℝ → EuclideanSpace ℝ (Fin 3)) (hs : ContDiff ℝ ∞ f)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv f t ≠ 0) (hinj : Set.InjOn f (Set.Icc 0 1))
    (hslab : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t 2 ∈ Set.Ioo (0 : ℝ) 1)
    (h₀ : f 0 = !₂[1, 0, 0]) (h₁ : f 1 = !₂[1, 0, 1])
    (hv : ∀ t : ℝ, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → f t 0 = 1 ∧ f t 1 = 0) : Tangle 1 1 where
  numArcs := 1
  numCircles := 0
  arc _ := f
  circle i := i.elim0
  contDiff_arc _ := hs
  contDiff_circle i := i.elim0
  periodic_circle i := i.elim0
  deriv_arc_ne_zero _ := hd
  deriv_circle_ne_zero i := i.elim0
  injOn := by
    rintro ⟨a | a, u⟩ hu ⟨b | b, v⟩ hv' huv
    · exact Prod.ext (by simp [Subsingleton.elim a b]) (hinj hu hv' huv)
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0
  arc_mem_slab _ := hslab
  circle_mem_slab i := i.elim0
  endpoint :=
    { toFun := fun p => if p.2 = 0 then Sum.inl 0 else Sum.inr 0
      invFun := Sum.elim (fun _ => (0, 0)) (fun _ => (0, 1))
      left_inv := fun p => by
        obtain ⟨i, b⟩ := p
        fin_cases b <;> simp [Subsingleton.elim i 0]
      right_inv := fun p => by rcases p with i | i <;> simp [Subsingleton.elim i 0] }
  arc_endpoint i b := by fin_cases b <;> simp [tangleBoundaryPoint, h₀, h₁]
  vertical_near_endpoint i b := by
    refine ⟨1 / 4, by norm_num, fun t ht hd => ?_⟩
    fin_cases b <;> simp at hd ⊢
    · have h := hv t (Or.inl (by linarith [(abs_lt.1 hd).2]))
      simp [h.1, h.2, h₀]
    · have h := hv t (Or.inr (by linarith [(abs_lt.1 hd).1]))
      simp [h.1, h.2, h₁]

/-- The vertical segment pushed sideways in the `x`-direction by at most `a` in its middle. -/
def bulge (a : ℝ) : Tangle 1 1 :=
  ofArc (fun t => !₂[1 + a * tangleBump (t - 1 / 2), 0, t])
    (by
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp
      · exact contDiff_const.add (contDiff_const.mul
          (contDiff_tangleBump.comp (contDiff_id.sub contDiff_const)))
      · fun_prop
      · fun_prop)
    (fun t _ => by
      refine deriv_ne_zero_of_coord (j := 2) ?_ (by simp)
      refine (contDiff_euclidean.2 fun j => ?_ : ContDiff ℝ 1 _).differentiable one_ne_zero t
      fin_cases j <;> simp
      · exact contDiff_const.add (contDiff_const.mul
          ((contDiff_tangleBump.of_le (by simp)).comp (contDiff_id.sub contDiff_const)))
      · fun_prop
      · fun_prop)
    (fun s _ t _ h => by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h)
    (fun t ht => by simpa using ht)
    (by simp [tangleBump_eq_zero (u := -2⁻¹) (by norm_num [abs_of_nonneg])])
    (by simp [tangleBump_eq_zero (u := 1 - 2⁻¹) (by norm_num [abs_of_nonneg])])
    (fun t ht => by
      have : (1 : ℝ) / 4 ≤ |t - 1 / 2| := by
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      refine ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val]
      rw [tangleBump_eq_zero this]
      ring)

/-- The curve of a vertical strand with one curl. -/
def curlCurve (s : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + tangleBump (t - 1 / 2) / 8, s * (tangleBump (t - 1 / 2) * (t - 1 / 2)),
    1 / 2 + curlHeight (t - 1 / 2)]

lemma contDiff_curlCurve (s : ℝ) : ContDiff ℝ ∞ (curlCurve s) := by
  have hb : ContDiff ℝ ∞ fun t : ℝ => tangleBump (t - 1 / 2) :=
    contDiff_tangleBump.comp (contDiff_id.sub contDiff_const)
  have hu : ContDiff ℝ ∞ fun t : ℝ => t - 1 / 2 := contDiff_id.sub contDiff_const
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact contDiff_const.add (hb.div_const 8)
  · exact contDiff_const.mul (hb.mul hu)
  · exact contDiff_const.add (hu.mul (contDiff_const.sub (contDiff_const.mul hb)))

lemma deriv_curlCurve_x (s t : ℝ) :
    deriv (fun u => curlCurve s u 0) t = deriv tangleBump (t - 1 / 2) / 8 := by
  simp only [curlCurve, Matrix.cons_val]
  rw [deriv_const_add, deriv_div_const, deriv_comp_sub_const]

lemma deriv_curlCurve_z (s t : ℝ) :
    deriv (fun u => curlCurve s u 2) t = deriv curlHeight (t - 1 / 2) := by
  simp only [curlCurve, Matrix.cons_val]
  rw [deriv_const_add, deriv_comp_sub_const]

/-- A vertical strand with one curl in the middle; the sign of `s` says which branch is over. -/
def curl (s : ℝ) (hs : s ≠ 0) : Tangle 1 1 :=
  ofArc (curlCurve s) (contDiff_curlCurve s)
    (fun t _ => by
      have hd := (contDiff_curlCurve s).differentiable (by simp) t
      rcases curl_velocity_ne_zero (t - 1 / 2) with h | h
      · exact deriv_ne_zero_of_coord (j := 0) hd (by rw [deriv_curlCurve_x]; simpa using h)
      · exact deriv_ne_zero_of_coord (j := 2) hd (by rw [deriv_curlCurve_z]; exact h))
    (fun a _ b _ h => by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simp only [curlCurve, Matrix.cons_val, add_right_inj] at h0 h1 h2
      rcases curl_shadow_inj (by linarith) h2 with e | ⟨e, e0, ehalf⟩
      · linarith
      · rw [e, tangleBump_neg, ehalf] at h1
        exact absurd (by linarith [mul_left_cancel₀ hs h1] : a - 1 / 2 = 0) e0)
    (fun t ht => by
      have hb0 := tangleBump_nonneg (t - 1 / 2)
      have hb1 := tangleBump_le_one (t - 1 / 2)
      have hh : |curlHeight (t - 1 / 2)| ≤ |t - 1 / 2| := by
        rw [curlHeight, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      have hu : |t - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have := abs_lt.1 (lt_of_le_of_lt hh hu)
      simp only [curlCurve, Matrix.cons_val, Set.mem_Ioo]
      constructor <;> linarith)
    (by simp [curlCurve, curlHeight, tangleBump_eq_zero (u := -2⁻¹) (by norm_num [abs_of_nonneg])])
    (by
      simp [curlCurve, curlHeight,
        tangleBump_eq_zero (u := 1 - 2⁻¹) (by norm_num [abs_of_nonneg])])
    (fun t ht => by
      have : (1 : ℝ) / 4 ≤ |t - 1 / 2| := by
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      refine ⟨?_, ?_⟩ <;> simp only [curlCurve, Matrix.cons_val]
      · rw [tangleBump_eq_zero this]; ring
      · rw [tangleBump_eq_zero this]; ring)

/-- A tangle made of one ellipse `(c + a cos, b sin, 1/2 + r sin)` in the slab. -/
def ellipse (c a b r : ℝ) (ha : a ≠ 0) (hbr : b ≠ 0 ∨ r ≠ 0) (hr : |r| < 1 / 2) : Tangle 0 0 :=
  ofLink
    { numComponents := 1
      curve := fun _ t => !₂[c + a * Real.cos (2 * Real.pi * t), b * Real.sin (2 * Real.pi * t),
        1 / 2 + r * Real.sin (2 * Real.pi * t)]
      smooth := fun _ => by
        refine contDiff_euclidean.2 fun j => ?_
        fin_cases j <;> simp <;> fun_prop
      periodic := fun _ t => by
        ext j
        fin_cases j <;> simp [mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
      deriv_ne_zero := fun _ t => by
        have hs : DifferentiableAt ℝ (fun t => (!₂[c + a * Real.cos (2 * Real.pi * t),
            b * Real.sin (2 * Real.pi * t), 1 / 2 + r * Real.sin (2 * Real.pi * t)] :
            EuclideanSpace ℝ (Fin 3))) t :=
          ((contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop : ContDiff ℝ 1
            _)).differentiable one_ne_zero t
        have hθ : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        by_cases h0 : Real.sin (2 * Real.pi * t) = 0
        · have hcos : Real.cos (2 * Real.pi * t) ≠ 0 := fun hc => by
            simpa [h0, hc] using Real.sin_sq_add_cos_sq (2 * Real.pi * t)
          rcases hbr with h | h
          · refine deriv_ne_zero_of_coord (j := 1) hs ?_
            simp [(hθ.sin.const_mul b).deriv, h, hcos, Real.pi_ne_zero]
          · refine deriv_ne_zero_of_coord (j := 2) hs ?_
            simp [hθ.sin.deriv, h, hcos, Real.pi_ne_zero]
        · refine deriv_ne_zero_of_coord (j := 0) hs ?_
          simp [((hθ.cos.const_mul a).const_add c).deriv, ha, h0, Real.pi_ne_zero]
      eq_imp := fun i j s t hst => by
        refine ⟨Subsingleton.elim i j, ?_⟩
        have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hst
        have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hst
        simp [ha] at h0 h1 h2
        have hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
          rcases hbr with h | h
          · simpa [h] using h1
          · simpa [h] using h2
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
          (Real.Angle.cos_sin_inj h0 hsin :
            ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle))
        refine ⟨-k, ?_⟩
        push_cast
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        linear_combination -hk }
    (fun _ t => by
      have h : |r * Real.sin (2 * Real.pi * t)| < 1 / 2 := by
        rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one _)) hr
      simp only [Matrix.cons_val]
      exact ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩)

/-- A vertical strand whose height stands still in the middle, where it moves away from the eye. -/
def stallCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1, tangleBump (t - 1 / 2) * (t - 1 / 2),
    1 / 2 + (t - 1 / 2) * (1 - tangleBump (t - 1 / 2))]

lemma hasDerivAt_stallHeight (u : ℝ) :
    HasDerivAt (fun x => x * (1 - tangleBump x))
      (1 - tangleBump u - u * deriv tangleBump u) u := by
  have hb : HasDerivAt tangleBump (deriv tangleBump u) u :=
    (contDiff_tangleBump.differentiable (by simp) u).hasDerivAt
  exact ((hasDerivAt_id' u).fun_mul (hb.const_sub 1)).congr_deriv (by ring)

lemma stallHeight_deriv_pos {u : ℝ} (h0 : u ≠ 0) : 0 < 1 - tangleBump u - u * deriv tangleBump u := by
  rcases le_or_gt (1 / 4) |u| with h | h
  · rw [tangleBump_eq_zero h, deriv_tangleBump_of_eq_zero (tangleBump_eq_zero h)]
    norm_num
  · have hlt : tangleBump u < 1 := by
      have := tangleBump_strictAnti le_rfl (abs_pos.2 h0) (by norm_num)
      rw [tangleBump_zero] at this
      rcases abs_choice u with e | e <;> simpa [e] using this
    have : u * deriv tangleBump u ≤ 0 := by
      rw [deriv_tangleBump h,
        show u * (-2 * u / (1 / 16 - u ^ 2) ^ 2 * tangleBump u) =
          -(2 * u ^ 2 / (1 / 16 - u ^ 2) ^ 2 * tangleBump u) by ring, neg_nonpos]
      exact mul_nonneg (by positivity) (tangleBump_nonneg u)
    linarith

lemma strictMono_stallHeight : StrictMono fun x => x * (1 - tangleBump x) := by
  have hc : Continuous fun x => x * (1 - tangleBump x) :=
    continuous_id.mul (continuous_const.sub contDiff_tangleBump.continuous)
  have h₁ : StrictMonoOn (fun x => x * (1 - tangleBump x)) (Set.Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hc.continuousOn fun x hx => by
      rw [interior_Iic] at hx
      rw [(hasDerivAt_stallHeight x).deriv]
      exact stallHeight_deriv_pos (ne_of_lt hx)
  have h₂ : StrictMonoOn (fun x => x * (1 - tangleBump x)) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_stallHeight x).deriv]
      exact stallHeight_deriv_pos (ne_of_gt hx)
  intro x y hxy
  rcases le_total y 0 with hy | hy
  · exact h₁ (hxy.le.trans hy) hy hxy
  · rcases le_total 0 x with hx | hx
    · exact h₂ hx hy hxy
    · rcases hx.lt_or_eq with hx' | hx'
      · exact lt_of_lt_of_le (h₁ hx Set.self_mem_Iic hx') (h₂.monotoneOn Set.self_mem_Ici hy hy)
      · exact h₂ (hx'.ge) hy hxy

lemma contDiff_stallCurve : ContDiff ℝ ∞ stallCurve := by
  have hu : ContDiff ℝ ∞ fun t : ℝ => t - 1 / 2 := contDiff_id.sub contDiff_const
  have hb : ContDiff ℝ ∞ fun t : ℝ => tangleBump (t - 1 / 2) := contDiff_tangleBump.comp hu
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact contDiff_const
  · exact hb.mul hu
  · exact contDiff_const.add (hu.mul (contDiff_const.sub hb))

lemma deriv_stallCurve_z (t : ℝ) : deriv (fun u => stallCurve u 2) t =
    1 - tangleBump (t - 1 / 2) - (t - 1 / 2) * deriv tangleBump (t - 1 / 2) := by
  simp only [stallCurve, Matrix.cons_val]
  rw [deriv_const_add,
    deriv_comp_sub_const (f := fun x => x * (1 - tangleBump x)), (hasDerivAt_stallHeight _).deriv]

/-- A tangle of one embedded arc whose projection is injective but has a stationary point. -/
def stall : Tangle 1 1 :=
  ofArc stallCurve contDiff_stallCurve
    (fun t _ => by
      have hd := contDiff_stallCurve.differentiable (by simp) t
      by_cases h0 : t - 1 / 2 = 0
      · refine deriv_ne_zero_of_coord (j := 1) hd ?_
        have hb : HasDerivAt tangleBump 0 (t - 1 / 2) := by
          rw [h0]
          simpa using hasDerivAt_tangleBump (u := 0) (by norm_num)
        have h1 : HasDerivAt (fun u => tangleBump (u - 1 / 2) * (u - 1 / 2))
            (0 * (t - 1 / 2) + tangleBump (t - 1 / 2) * 1) t :=
          (hb.comp_sub_const t (1 / 2)).fun_mul ((hasDerivAt_id' t).sub_const _)
        simp only [stallCurve, Matrix.cons_val]
        rw [h1.deriv, h0]
        simp
      · refine deriv_ne_zero_of_coord (j := 2) hd ?_
        rw [deriv_stallCurve_z]
        exact (stallHeight_deriv_pos h0).ne')
    (fun a _ b _ h => by
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      simp only [stallCurve, Matrix.cons_val, add_right_inj] at h2
      linarith [strictMono_stallHeight.injective h2])
    (fun t ht => by
      have hb0 := tangleBump_nonneg (t - 1 / 2)
      have hb1 := tangleBump_le_one (t - 1 / 2)
      have hh : |(t - 1 / 2) * (1 - tangleBump (t - 1 / 2))| ≤ |t - 1 / 2| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
      have hu : |t - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have := abs_lt.1 (lt_of_le_of_lt hh hu)
      simp only [stallCurve, Matrix.cons_val, Set.mem_Ioo]
      constructor <;> linarith)
    (by simp [stallCurve, tangleBump_eq_zero (u := -2⁻¹) (by norm_num [abs_of_nonneg])])
    (by simp [stallCurve, tangleBump_eq_zero (u := 1 - 2⁻¹) (by norm_num [abs_of_nonneg])])
    (fun t ht => by
      have : (1 : ℝ) / 4 ≤ |t - 1 / 2| := by
        rcases ht with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      refine ⟨?_, ?_⟩ <;> simp only [stallCurve, Matrix.cons_val]
      rw [tangleBump_eq_zero this]
      ring)

/-- Three circles in the planes `y = 0, 1, 2` whose projections pass through `(0, 1/2)` in three
directions. -/
def threeCircles : Tangle 0 0 :=
  ofLink
    { numComponents := 3
      curve := fun i t => !₂[(Real.cos ((i : ℝ) * (Real.pi / 3)) + Real.cos (2 * Real.pi * t)) / 5,
        (i : ℝ), 1 / 2 + (Real.sin ((i : ℝ) * (Real.pi / 3)) + Real.sin (2 * Real.pi * t)) / 5]
      smooth := fun i => contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
      periodic := fun i t => by
        ext j
        fin_cases j <;> simp [mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
      deriv_ne_zero := fun i t => by
        have hd : DifferentiableAt ℝ (fun t => (!₂[(Real.cos ((i : ℝ) * (Real.pi / 3)) +
            Real.cos (2 * Real.pi * t)) / 5, (i : ℝ), 1 / 2 + (Real.sin ((i : ℝ) * (Real.pi / 3)) +
            Real.sin (2 * Real.pi * t)) / 5] : EuclideanSpace ℝ (Fin 3))) t :=
          (contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop : ContDiff ℝ 1
            _).differentiable one_ne_zero t
        have hθ : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        by_cases h0 : Real.sin (2 * Real.pi * t) = 0
        · have hcos : Real.cos (2 * Real.pi * t) ≠ 0 := fun hc => by
            simpa [h0, hc] using Real.sin_sq_add_cos_sq (2 * Real.pi * t)
          refine deriv_ne_zero_of_coord (j := 2) hd ?_
          simp [hθ.sin.deriv, hcos, Real.pi_ne_zero]
        · refine deriv_ne_zero_of_coord (j := 0) hd ?_
          simp [hθ.cos.deriv, h0, Real.pi_ne_zero]
      eq_imp := fun i j s t hst => by
        have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hst
        have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hst
        simp [Fin.val_inj] at h0 h1 h2
        subst h1
        simp at h0 h2
        refine ⟨rfl, ?_⟩
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
          (Real.Angle.cos_sin_inj h0 h2 :
            ((2 * Real.pi * s : ℝ) : Real.Angle) = ((2 * Real.pi * t : ℝ) : Real.Angle))
        refine ⟨-k, ?_⟩
        push_cast
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        linear_combination -hk }
    (fun i t => by
      simp only [Matrix.cons_val, Set.mem_Ioo]
      constructor <;>
        linarith [Real.neg_one_le_sin ((i : ℝ) * (Real.pi / 3)),
          Real.sin_le_one ((i : ℝ) * (Real.pi / 3)), Real.neg_one_le_sin (2 * Real.pi * t),
          Real.sin_le_one (2 * Real.pi * t)])

/-- The isotopy that pushes the middle of the slab sideways. -/
def sidewaysPush (a : ℝ) : AmbientIsotopy where
  toFun t x := !₂[x 0 + t * (a * tangleBump (x 2 - 1 / 2)), x 1, x 2]
  invFun t x := !₂[x 0 - t * (a * tangleBump (x 2 - 1 / 2)), x 1, x 2]
  smooth := by
    have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp
    · exact (hc 0).add (contDiff_fst.mul (contDiff_const.mul
        (contDiff_tangleBump.comp ((hc 2).sub contDiff_const))))
    · exact hc 1
    · exact hc 2
  smooth_inv := by
    have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp
    · exact (hc 0).sub (contDiff_fst.mul (contDiff_const.mul
        (contDiff_tangleBump.comp ((hc 2).sub contDiff_const))))
    · exact hc 1
    · exact hc 2
  left_inv t x := by ext j; fin_cases j <;> simp
  right_inv t x := by ext j; fin_cases j <;> simp
  map_zero x := by ext j; fin_cases j <;> simp

/-- The bulging strand is isotopic to the straight one. -/
theorem vertical_isIsotopic_bulge (a : ℝ) : (vertical 1).IsIsotopic (bulge a) := by
  refine ⟨Equiv.refl _, Equiv.refl _, sidewaysPush a, fun _ => .id, fun _ => .id,
    fun t x hx => ?_, fun i t _ => ?_, fun i => i.elim0⟩
  · have : (1 : ℝ) / 4 ≤ |x 2 - 1 / 2| := by
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
      rcases hx with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    ext j
    fin_cases j <;> simp [sidewaysPush]
    right; right
    simpa using tangleBump_eq_zero this
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    ext j
    fin_cases j <;>
      simp [sidewaysPush, vertical, bulge, ofArc, IntervalReparam.id]

end Tangle

end Canon
