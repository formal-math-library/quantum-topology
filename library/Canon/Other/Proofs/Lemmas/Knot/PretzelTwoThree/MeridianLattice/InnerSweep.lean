import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurledLoop
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Handlebody
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.HandlebodyShear

/-!
# Sweeps of loops through the inner solid torus of the model pretzel knot

A point near the inner circle has as coordinates its turn `u` along the circle and the number
`ζ = z₂`. There the model knot is the chord `u = 1/2 + chordShift (Im ζ)` over `Re ζ = 0`. So a
smooth family of closed curves in these coordinates that misses the chord moves the band of a loop
of a level to that of another, beside every link further out, up to a power of `-A³`.

## Main definitions

* `Canon.PretzelTwoThree.innerPoint`
* `Canon.PretzelTwoThree.innerCoords`: the coordinates of a point of a level.
* `Canon.PretzelTwoThree.IsInnerKnot`

## Main results

* `Canon.PretzelTwoThree.mk_union_innerSweep_isFramingMultiple`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop exists_int_of_unitLoop_eq)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The pair of the turn along the inner circle and the second coordinate. -/
def innerPair (x : ℝ × ℂ) : ℂ × ℂ := ((√(1 - ‖x.2‖ ^ 2) : ℂ) * unitLoop x.1, x.2)

/-- The point of space with these coordinates. -/
def innerPoint (x : ℝ × ℂ) : E := pairPoint (innerPair x)

/-- The inner coordinates of the point of the level `θ` at two angles. -/
def innerCoords (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℂ := (x.1, (knotRadius θ : ℂ) * unitLoop x.2)

section

variable {x y : ℝ × ℂ} (hx : ‖x.2‖ < 1)
include hx

lemma one_sub_norm_sq_pos : 0 < 1 - ‖x.2‖ ^ 2 := by nlinarith [norm_nonneg x.2]

lemma innerPair_fst_ne_zero : (innerPair x).1 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_pos.2 (one_sub_norm_sq_pos hx)).ne')
    (by rw [← norm_ne_zero_iff, norm_unitLoop]; exact one_ne_zero)

lemma norm_sq_innerPair : ‖(innerPair x).1‖ ^ 2 + ‖(innerPair x).2‖ ^ 2 = 1 := by
  simp only [innerPair, norm_mul, norm_unitLoop, mul_one, Complex.norm_real, norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), sq_sqrt (one_sub_norm_sq_pos hx).le]
  ring

lemma spacePair_innerPoint : spacePair (innerPoint x) = innerPair x :=
  spacePair_pairPoint (innerPair_fst_ne_zero hx) (norm_sq_innerPair hx)

lemma contDiffAt_innerPoint : ContDiffAt ℝ ∞ innerPoint x := by
  refine (contDiffAt_pairPoint
    (pairVector_three_ne_one (innerPair_fst_ne_zero hx) (norm_sq_innerPair hx))).comp x
    (((Complex.ofRealCLM.contDiff.contDiffAt.comp x ?_).mul
      (contDiff_unitLoop.contDiffAt.comp x contDiffAt_fst)).prodMk contDiffAt_snd)
  exact (contDiffAt_const.sub
    ((contDiff_norm_sq ℝ).contDiffAt.comp x contDiffAt_snd)).sqrt
      (one_sub_norm_sq_pos hx).ne'

/-- Equal points have equal second coordinates and turns equal modulo one. -/
lemma eq_of_innerPoint_eq (hy : ‖y.2‖ < 1) (h : innerPoint x = innerPoint y) :
    x.2 = y.2 ∧ ∃ k : ℤ, x.1 = y.1 + k := by
  have e := congrArg spacePair h
  rw [spacePair_innerPoint hx, spacePair_innerPoint hy] at e
  simp only [innerPair, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  refine ⟨e2, ?_⟩
  rw [e2] at e1
  exact exists_int_of_unitLoop_eq (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (sqrt_pos.2 (one_sub_norm_sq_pos hy)).ne') e1).symm

/-- The derivative of the point kills no vector. -/
lemma fderiv_innerPoint_eq_zero {v : ℝ × ℂ} (h : fderiv ℝ innerPoint x v = 0) : v = 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun s : ℝ => spacePair (innerPoint (x + s • v))) 0 0 := by
    have hP : HasDerivAt (fun s : ℝ => innerPoint (x + s • v)) 0 0 :=
      (((contDiffAt_innerPoint hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp)).congr_deriv h
    exact (((contDiff_spacePair.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hP).congr_deriv (map_zero _)
  have hev : ∀ᶠ s : ℝ in 𝓝 0, ‖(x + s • v).2‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hx)
  replace hd : HasDerivAt (fun s : ℝ => innerPair (x + s • v)) 0 0 :=
    hd.congr_of_eventuallyEq (hev.mono fun s hs => (spacePair_innerPoint hs).symm)
  have h2 : HasDerivAt (fun s : ℝ => (x + s • v).2) 0 0 :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_deriv
      (map_zero _)
  have v2 : v.2 = 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).unique h2
  have hu : HasDerivAt (fun s : ℝ => x.1 + s * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add x.1
  have h1 : HasDerivAt (fun s : ℝ => (√(1 - ‖x.2‖ ^ 2) : ℂ) * unitLoop (x.1 + s * v.1)) 0 0 :=
    (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_deriv
      (map_zero _)).congr_of_eventuallyEq (.of_forall fun s => by simp [innerPair, v2])
  have e := (((Skein.hasDerivAt_unitLoop (x.1 + 0 * v.1)).scomp (0 : ℝ) hu).const_mul
    (√(1 - ‖x.2‖ ^ 2) : ℂ)).unique h1
  refine Prod.ext ?_ v2
  have hn := congrArg norm e
  simpa [norm_unitLoop, pi_ne_zero, (sqrt_pos.2 (one_sub_norm_sq_pos hx)).ne'] using hn

/-- In the sphere the squared distance from the inner circle is the square of the norm. -/
lemma side_sq_innerPoint :
    (toSphereThree (innerPoint x)).1 2 ^ 2 + (toSphereThree (innerPoint x)).1 3 ^ 2 =
      ‖x.2‖ ^ 2 := by
  rw [← show (spacePair (innerPoint x)).2 = x.2 by rw [spacePair_innerPoint hx]; rfl]
  simp [spacePair, pairCoord, Complex.sq_norm, Complex.normSq_apply]
  ring

end

/-- A turn of one along the circle changes nothing. -/
lemma innerPoint_add_int (x : ℝ × ℂ) (k : ℤ) : innerPoint (x + ((k : ℝ), 0)) = innerPoint x := by
  simp only [innerPoint, innerPair, Prod.fst_add, Prod.snd_add, add_zero, unitLoop_eq]
  rw [show ((2 * π * (x.1 + k) : ℝ) : ℂ) * Complex.I =
    (2 * π * x.1 : ℝ) * Complex.I + k * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The straight point of a top level at two angles is the point at the inner coordinates. -/
lemma straightPoint_eq_innerPoint {n : ℤ} {θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ 22 / 100)
    (x : ℝ × ℝ) : straightPoint n (x.1, x.2, θ) = innerPoint (innerCoords θ x) := by
  have hr : 0 ≤ knotRadius θ := mul_nonneg (by norm_num)
    (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h0)
      (mul_le_of_le_one_right pi_pos.le (by linarith)))
  rw [straightPoint, levelShear_top h, torusPoint, innerPoint, pairPoint]
  congr 1
  have hn : ‖(knotRadius θ : ℂ) * unitLoop x.2‖ = knotRadius θ := by
    simp [norm_unitLoop, abs_of_nonneg hr]
  ext i
  fin_cases i <;> simp only [pairVector, innerPair, innerCoords, hn] <;>
    simp [torusVector, unitLoop_eq, Complex.exp_re, Complex.exp_im]

lemma chordShift_mem (s : ℝ) : chordShift s ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
  rw [chordShift]
  constructor <;> linarith [step_nonneg (1 / 10) (1 / 5) s, step_le_one (1 / 10) (1 / 5) s,
    step_nonneg (1 / 10) (1 / 5) (-s), step_le_one (1 / 10) (1 / 5) (-s)]

/-- Near the inner circle a point off the chord is off the knot. -/
theorem innerPoint_notMem {n : ℤ} {x : ℝ × ℂ} (hx : ‖x.2‖ < 3 / 5)
    (hoff : x.2.re = 0 → Int.fract x.1 ≠ 1 / 2 + chordShift x.2.im) :
    innerPoint x ∉ (modelKnot n).1.image := fun hm => by
  have h1 : ‖x.2‖ < 1 := hx.trans (by norm_num)
  have hq : (toSphereThree (innerPoint x)).1 2 ^ 2 + (toSphereThree (innerPoint x)).1 3 ^ 2 <
      9 / 25 := by
    rw [side_sq_innerPoint h1]
    nlinarith [norm_nonneg x.2]
  have e := congrArg pairCoord ((mem_sphereImage_modelKnot_iff hq).1 ⟨_, hm, rfl⟩)
  rw [show pairCoord (toSphereThree (innerPoint x)).1 = innerPair x from
    spacePair_innerPoint h1] at e
  set s := (toSphereThree (innerPoint x)).1 3
  have e2 := congrArg Prod.snd e
  have hre : x.2.re = 0 := by
    simpa [innerPair, pairCoord, chordVector] using congrArg Complex.re e2
  have him : x.2.im = s := by
    simpa [innerPair, pairCoord, chordVector] using congrArg Complex.im e2
  have hn : ‖x.2‖ ^ 2 = s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hs : √(1 - s ^ 2) ≠ 0 := by
    rw [← hn]; exact (sqrt_pos.2 (one_sub_norm_sq_pos h1)).ne'
  have e1 := congrArg Prod.fst e
  have c0 := congrArg Complex.re e1
  have c1 := congrArg Complex.im e1
  simp [innerPair, pairCoord, chordVector, hn, unitLoop_eq, Complex.exp_re, Complex.exp_im]
    at c0 c1
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin (a := x.1) (b := 1 / 2 + chordShift s)
    (by rw [mul_add, show 2 * π * (1 / 2) = π by ring, add_comm π, cos_add_pi]
        exact mul_left_cancel₀ hs (by linear_combination c0))
    (by rw [mul_add, show 2 * π * (1 / 2) = π by ring, add_comm π, sin_add_pi]
        exact mul_left_cancel₀ hs (by linear_combination c1))
  have hb := chordShift_mem s
  refine hoff hre ?_
  rw [him, hk, Int.fract_add_intCast,
    Int.fract_eq_self.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩]

/-- A closed curve in the inner coordinates within the distance `r` with a field of directions `d`
of `ζ` that are never tangent to it, missing the chord. -/
structure IsInnerKnot (r : ℝ) (c : ℝ → ℝ × ℂ) (d : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ c
  smooth_field : ContDiff ℝ ∞ d
  periodic : ∀ t, ∃ k : ℤ, c (t + 1) = c t + ((k : ℝ), 0)
  periodic_field : Periodic d 1
  injective : ∀ s t, (∃ k : ℤ, c s = c t + ((k : ℝ), 0)) → ∃ m : ℤ, t = s + m
  independent : ∀ t, ∀ a b : ℝ, a • deriv c t + b • ((0 : ℝ), d t) = 0 → a = 0 ∧ b = 0
  small : ∀ t, ‖(c t).2‖ ≤ r
  off : ∀ t, (c t).2.re = 0 → Int.fract (c t).1 ≠ 1 / 2 + chordShift (c t).2.im

/-- Framed along the field such a curve is a framed knot in space. -/
theorem IsInnerKnot.isSpaceKnot {r : ℝ} {c : ℝ → ℝ × ℂ} {d : ℝ → ℂ} (h : IsInnerKnot r c d)
    (hr : r < 1) : Skein.IsSpaceKnot (fun t => innerPoint (c t))
      fun t => fderiv ℝ innerPoint (c t) (0, d t) := by
  have h1 : ∀ t, ‖(c t).2‖ < 1 := fun t => (h.small t).trans_lt hr
  have ho : IsOpen {x : ℝ × ℂ | ‖x.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_innerPoint (h1 t)).comp (f := c) t h.smooth.contDiffAt,
    ((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_innerPoint hx).contDiffWithinAt) ho
      le_rfl).comp_contDiff h.smooth h1).clm_apply (contDiff_const.prodMk h.smooth_field),
    fun t => ?_, fun s t e => ?_, fun t => ?_⟩
  · obtain ⟨k, e⟩ := h.periodic t
    refine ⟨by rw [e, innerPoint_add_int], ?_⟩
    rw [e, ← fderiv_comp_add_right, h.periodic_field t]
    simp only [innerPoint_add_int]
  · obtain ⟨e2, k, e1⟩ := eq_of_innerPoint_eq (h1 s) (h1 t) e
    exact h.injective s t ⟨k, Prod.ext e1 (by simp [e2])⟩
  · rw [show deriv (fun t => innerPoint (c t)) t = fderiv ℝ innerPoint (c t) (deriv c t) from
      (((contDiffAt_innerPoint (h1 t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (h.smooth.differentiable (by simp) t).hasDerivAt).deriv,
      LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact h.independent t a b (fderiv_innerPoint_eq_zero (h1 t) hab)

/-- A family of curves in the inner coordinates moves the band of a loop of a level to that of
another loop beside every link further out, up to a power of `-A³`. -/
theorem mk_union_innerSweep_isFramingMultiple {n : ℤ} {r θ₀ θ₁ : ℝ} (hr : r < 3 / 5)
    (hθ₀ : θ₀ ∈ Icc (0 : ℝ) (22 / 100)) (hθ₁ : θ₁ ∈ Icc (0 : ℝ) (22 / 100))
    {b₀ b₁ : ℝ → ℝ × ℝ} (c : ℝ × ℝ → ℝ × ℂ) (hc : ContDiff ℝ ∞ c) (d : ℝ × ℝ → ℂ)
    (hd : ContDiff ℝ ∞ d)
    (hknot : ∀ s ∈ Icc (0 : ℝ) 1, IsInnerKnot r (fun t => c (s, t)) fun t => d (s, t))
    (h0 : ∀ t, c (0, t) = innerCoords θ₀ (b₀ t)) (h1 : ∀ t, c (1, t) = innerCoords θ₁ (b₁ t))
    {L ν₀ ν₁ : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, r ^ 2 < (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2)
    (hν₀ : IsStraightBand n ν₀ (levelCurve θ₀ b₀)) (hν₁ : IsStraightBand n ν₁ (levelCurve θ₁ b₁))
    (hd₀ : Disjoint L.image ν₀.image) (hd₁ : Disjoint L.image ν₁.image)
    {R : Type*} [CommRing R] (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν₀ hd₀))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν₁ hd₁)) := by
  set c' : ℝ × ℝ → ℝ × ℂ := fun x => c (smoothTransition x.1, x.2)
  have hc' : ContDiff ℝ ∞ c' :=
    hc.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  set d' : ℝ × ℝ → ℂ := fun x => d (smoothTransition x.1, x.2)
  have hd' : ContDiff ℝ ∞ d' :=
    hd.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hknot' : ∀ s, IsInnerKnot r (fun t => c' (s, t)) fun t => d' (s, t) := fun s =>
    hknot _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hlt : ∀ x, ‖(c' x).2‖ < 1 := fun x => by
    linarith [(hknot' x.1).small x.2]
  have hoff : ∀ s t, innerPoint (c' (s, t)) ∉ (modelKnot n).1.image := fun s t =>
    innerPoint_notMem (((hknot' s).small t).trans_lt hr) ((hknot' s).off t)
  have hmiss : ∀ s t, ∀ p ∈ L.image, toSphereThree (innerPoint (c' (s, t))) ≠ p.1 :=
    fun s t p hp e => by
      have := hL p hp
      rw [← e, side_sq_innerPoint (hlt _)] at this
      exact absurd (pow_le_pow_left₀ (norm_nonneg _) ((hknot' s).small t) 2) (not_le.2 this)
  obtain ⟨μ₀, hμ₀⟩ := (modelKnot n).exists_isSpaceBand
    ((hknot' 0).isSpaceKnot (hr.trans (by norm_num))) (hoff 0)
  obtain ⟨μ₁, hμ₁⟩ := (modelKnot n).exists_isSpaceBand
    ((hknot' 1).isSpaceKnot (hr.trans (by norm_num))) (hoff 1)
  have hdμ₀ : Disjoint L.image μ₀.image := hμ₀.disjoint (hmiss 0)
  have hdμ₁ : Disjoint L.image μ₁.image := hμ₁.disjoint (hmiss 1)
  have e₀ : (fun t => straightPoint n (levelCurve θ₀ b₀ t)) = fun t => innerPoint (c' (0, t)) :=
    funext fun t => by
      simp only [c', smoothTransition.zero_of_nonpos le_rfl, h0, levelCurve,
        straightPoint_eq_innerPoint hθ₀.1 hθ₀.2]
  have e₁ : (fun t => straightPoint n (levelCurve θ₁ b₁ t)) = fun t => innerPoint (c' (1, t)) :=
    funext fun t => by
      simp only [c', smoothTransition.one_of_one_le le_rfl, h1, levelCurve,
        straightPoint_eq_innerPoint hθ₁.1 hθ₁.2]
  have s₀ := Knot.IsSpaceBand.mk_union_isFramingMultiple
    (P := fun t => straightPoint n (levelCurve θ₀ b₀ t)) hν₀ (e₀ ▸ hμ₀) hd₀ hdμ₀ A
  have s₁ := Knot.IsSpaceBand.mk_union_isFramingMultiple
    (P := fun t => straightPoint n (levelCurve θ₁ b₁ t)) (e₁ ▸ hμ₁) hν₁ hdμ₁ hd₁ A
  have iso : (L.union μ₀ hdμ₀).IsIsotopic (L.union μ₁ hdμ₁) :=
    (modelKnot n).isIsotopic_union_of_family (fun x => innerPoint (c' x))
      (fun x => fderiv ℝ innerPoint (c' x) (0, d' x))
      (contDiff_iff_contDiffAt.2 fun x =>
        (contDiffAt_innerPoint (hlt x)).comp (f := c') x hc'.contDiffAt)
      (((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_innerPoint hx).contDiffWithinAt)
        (isOpen_lt (by fun_prop) continuous_const : IsOpen {x : ℝ × ℂ | ‖x.2‖ < 1})
        le_rfl).comp_contDiff hc' hlt).clm_apply (contDiff_const.prodMk hd'))
      (fun s _ => (hknot' s).isSpaceKnot (hr.trans (by norm_num))) (fun s _ => hoff s)
      (fun s _ => hmiss s) hμ₀ hμ₁ hdμ₀ hdμ₁
  exact s₀.trans ((Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic iso)).trans s₁)

end Canon.PretzelTwoThree

end
