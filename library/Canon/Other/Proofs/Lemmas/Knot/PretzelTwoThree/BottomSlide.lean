import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TorusCurve
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Slides over the disc below the bottom level

Near the bottom the model knot is an arc on the side `Re z₂ ≤ 0`. So on the other side a curve
that is a graph over the angle around the inner circle, on a torus near the bottom, changes its
turns along the inner circle at will by passing through the discs below it: beside every link above
it the class only changes by a power of `-A³`.

## Main definitions

* `Canon.PretzelTwoThree.discPoint`

## Main results

* `Canon.PretzelTwoThree.mk_union_slide_isFramingMultiple`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Near the bottom the knot has finished all its turns. -/
lemma mem_Ioo_of_le_knotRadius {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : 9 / 10 ≤ knotRadius θ) :
    θ ∈ Ioo (37 / 100 : ℝ) (63 / 100) := by
  by_contra hne
  have hx : 13 * π / 100 ≤ |π * (θ - 1 / 2)| := by
    rw [abs_mul, abs_of_pos pi_pos, show 13 * π / 100 = π * (13 / 100) by ring]
    refine mul_le_mul_of_nonneg_left (le_abs.2 ?_) pi_pos.le
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hne
    rcases hne with e | e
    exacts [.inr (by linarith), .inl (by linarith)]
  have hle : |π * (θ - 1 / 2)| ≤ π := by
    rw [abs_mul, abs_of_pos pi_pos]
    exact mul_le_of_le_one_right pi_pos.le (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have h1 : sin (π * θ) ≤ cos (13 * π / 100) := by
    rw [show π * θ = π * (θ - 1 / 2) + π / 2 by ring, sin_add_pi_div_two, ← cos_abs (π * _)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) hle hx
  have h3 := pi_gt_d2
  have h4 := pi_lt_d2
  have hb := (abs_le.1 (cos_bound (x := 13 * π / 100)
    (by rw [abs_of_pos (by positivity)]; linarith))).2
  rw [abs_of_pos (by positivity : (0 : ℝ) < 13 * π / 100)] at hb
  have h5 : (408 / 1000 : ℝ) ^ 2 ≤ (13 * π / 100) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h6 : (13 * π / 100) ^ 4 ≤ (410 / 1000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [knotRadius] at h
  linarith

lemma shortAngle_of_mem {θ : ℝ} (h : θ ∈ Icc (37 / 100 : ℝ) (63 / 100)) :
    shortAngle θ = 1 / 4 + 2 + capShare θ / 2 := by
  simp only [shortAngle]
  rw [step_of_ge (by norm_num) (by linarith [h.1]), step_of_ge (by norm_num) h.1]
  ring

/-- Near the bottom the knot is on the side `Re z₂ ≤ 0`. -/
lemma cos_shortAngle_nonpos {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h : 9 / 10 ≤ knotRadius θ) :
    cos (2 * π * shortAngle θ) ≤ 0 := by
  rw [shortAngle_of_mem (Ioo_subset_Icc_self (mem_Ioo_of_le_knotRadius hθ h)),
    show 2 * π * (1 / 4 + 2 + capShare θ / 2) = π * capShare θ + π / 2 + (2 : ℕ) * (2 * π) by
      push_cast; ring, cos_add_nat_mul_two_pi, cos_add_pi_div_two, neg_nonpos]
  exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (step_nonneg _ _ _))
    (mul_le_of_le_one_right pi_pos.le (step_le_one _ _ _))

/-- The point with first coordinate `a + b I` and second coordinate at the angle `t`. -/
def discVector (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x.1, x.2.1, √(1 - x.1 ^ 2 - x.2.1 ^ 2) * cos (2 * π * x.2.2),
    √(1 - x.1 ^ 2 - x.2.1 ^ 2) * sin (2 * π * x.2.2)]

/-- The same point in space. -/
def discPoint (x : ℝ × ℝ × ℝ) : E := stereographicExtension (discVector x)

/-- Where the second coordinate is not zero and the point is not at infinity. -/
def discDomain : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 ^ 2 + x.2.1 ^ 2 < 1} ∩
    {x | √(1 - x.1 ^ 2 - x.2.1 ^ 2) * sin (2 * π * x.2.2) ≠ 1}

lemma isOpen_discDomain : IsOpen discDomain :=
  (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)

lemma sq_add_sq_lt_one {x : ℝ × ℝ × ℝ} (hx : x ∈ discDomain) : x.1 ^ 2 + x.2.1 ^ 2 < 1 := hx.1

lemma discVector_sq {x : ℝ × ℝ × ℝ} (hx : x ∈ discDomain) :
    discVector x 0 ^ 2 + discVector x 1 ^ 2 + discVector x 2 ^ 2 + discVector x 3 ^ 2 = 1 := by
  have h := sq_sqrt (show (0 : ℝ) ≤ 1 - x.1 ^ 2 - x.2.1 ^ 2 by linarith [sq_add_sq_lt_one hx])
  have ht := sin_sq_add_cos_sq (2 * π * x.2.2)
  simp only [discVector, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination h + √(1 - x.1 ^ 2 - x.2.1 ^ 2) ^ 2 * ht

lemma contDiffAt_discPoint {x : ℝ × ℝ × ℝ} (hx : x ∈ discDomain) :
    ContDiffAt ℝ ∞ discPoint x := by
  refine (contDiffAt_stereographicExtension
    (by simpa [discVector] using hx.2)).comp x ?_
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => √(1 - y.1 ^ 2 - y.2.1 ^ 2)) x :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => 1 - y.1 ^ 2 - y.2.1 ^ 2) x).sqrt
      (by linarith [sq_add_sq_lt_one hx] : 0 < 1 - x.1 ^ 2 - x.2.1 ^ 2).ne'
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i <;> simp [discVector] <;> fun_prop

/-- In the sphere the point has these coordinates. -/
theorem coe_toSphereThree_discPoint {x : ℝ × ℝ × ℝ} (hx : x ∈ discDomain) :
    (toSphereThree (discPoint x)).1 = discVector x :=
  congrArg Subtype.val (toSphereThree_ofSphereThree
    (q := SphereThree.mk' _ (discVector_sq hx)) fun h =>
      hx.2 (by simpa [discVector, SphereThree.mk'] using (SphereThree.eq_northPole_iff _).1 h))

lemma discVector_add_int (x : ℝ × ℝ × ℝ) (k : ℤ) :
    discVector (x + (0, 0, (k : ℝ))) = discVector x := by
  simp [discVector, mul_add, mul_comm (2 * π) (k : ℝ), cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi]

/-- The derivative of the point in the first coordinate. -/
def discVectorField (x : ℝ × ℝ × ℝ) : E := fderiv ℝ discPoint x (1, 0, 0)

/-- The derivative of the point kills no vector. -/
lemma fderiv_discPoint_eq_zero {x v : ℝ × ℝ × ℝ} (hx : x ∈ discDomain)
    (h : fderiv ℝ discPoint x v = 0) : v = 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hev : ∀ᶠ s : ℝ in 𝓝 0, x + s • v ∈ discDomain :=
    (isOpen_discDomain.preimage (by fun_prop : Continuous fun s : ℝ => x + s • v)).mem_nhds
      (by simpa using hx)
  have h0 : HasDerivAt (fun s : ℝ => discPoint (x + s • v)) 0 0 :=
    (((contDiffAt_discPoint hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hline (by simp)).congr_deriv h
  have hval : ∀ i, HasDerivAt (fun s : ℝ => discVector (x + s • v) i) 0 0 := fun i => by
    have hφ : ContDiff ℝ ∞ fun p : E => (toSphereThree p).1 i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_coe_toSphereThree
    have := ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 h0
    rw [map_zero] at this
    refine this.congr_of_eventuallyEq (hev.mono fun s hs => ?_)
    simp only [comp_apply, coe_toSphereThree_discPoint hs]
  have d0 := hval 0
  have d1 := hval 1
  simp [discVector] at d0 d1
  have hlin : ∀ a : ℝ, HasDerivAt (fun s : ℝ => s * a) a 0 := fun a => by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
  have va : v.1 = 0 := (hlin v.1).unique d0
  have vb : v.2.1 = 0 := (hlin v.2.1).unique d1
  have ht : HasDerivAt (fun s : ℝ => 2 * π * (x.2.2 + s * v.2.2)) (2 * π * v.2.2) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add x.2.2).const_mul (2 * π)
  have d2 := hval 2
  have d3 := hval 3
  simp [discVector, va, vb] at d2 d3
  have a2 := (ht.cos.const_mul √(1 - x.1 ^ 2 - x.2.1 ^ 2)).unique d2
  have a3 := (ht.sin.const_mul √(1 - x.1 ^ 2 - x.2.1 ^ 2)).unique d3
  simp only [zero_mul, add_zero] at a2 a3
  have hq := (sqrt_pos.2 (by linarith [sq_add_sq_lt_one hx] : 0 < 1 - x.1 ^ 2 - x.2.1 ^ 2)).ne'
  have e2 := (mul_eq_zero.1 a2).resolve_left hq
  have e3 := (mul_eq_zero.1 a3).resolve_left hq
  have : 2 * π * v.2.2 = 0 := by
    linear_combination (-sin (2 * π * x.2.2)) * e2 + cos (2 * π * x.2.2) * e3 -
      (2 * π * v.2.2) * sin_sq_add_cos_sq (2 * π * x.2.2)
  exact Prod.ext va (Prod.ext vb (by simpa [pi_ne_zero] using this))

lemma discPoint_add_int (x : ℝ × ℝ × ℝ) (k : ℤ) :
    discPoint (x + (0, 0, (k : ℝ))) = discPoint x :=
  congrArg stereographicExtension (discVector_add_int x k)

/-- A closed curve of these coordinates with a field off its tangents is a framed knot. -/
theorem isSpaceKnot_discCurve {c F : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (hF : ContDiff ℝ ∞ F)
    (hdom : ∀ t, c t ∈ discDomain) (hper : ∀ t, ∃ k : ℤ, c (t + 1) = c t + (0, 0, (k : ℝ)))
    (hFper : ∀ t, F (t + 1) = F t)
    (hinj : ∀ s t, (∃ k : ℤ, c s = c t + (0, 0, (k : ℝ))) → ∃ m : ℤ, t = s + m)
    (hindep : ∀ t, LinearIndependent ℝ ![deriv c t, F t]) :
    Skein.IsSpaceKnot (fun t => discPoint (c t))
      fun t => fderiv ℝ discPoint (c t) (F t) where
  smooth := contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_discPoint (hdom t)).comp (f := c) t hc.contDiffAt
  smooth_framing :=
    ((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_discPoint hx).contDiffWithinAt)
      isOpen_discDomain le_rfl).comp_contDiff hc hdom).clm_apply hF
  periodic t := by
    obtain ⟨k, e⟩ := hper t
    refine ⟨by rw [e, discPoint_add_int], ?_⟩
    rw [e, hFper, ← fderiv_comp_add_right]
    simp only [discPoint_add_int]
  injective s t h := by
    have e : discVector (c s) = discVector (c t) := by
      rw [← coe_toSphereThree_discPoint (hdom s), ← coe_toSphereThree_discPoint (hdom t)]
      exact congrArg (fun p => (toSphereThree p).1) h
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) e
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) e
    have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) e
    simp [discVector] at e0 e1 e2 e3
    have hq := (sqrt_pos.2 (by linarith [sq_add_sq_lt_one (hdom t)] :
      0 < 1 - (c t).1 ^ 2 - (c t).2.1 ^ 2)).ne'
    rw [e0, e1] at e2 e3
    obtain ⟨k, hk⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hq e2) (mul_left_cancel₀ hq e3)
    refine hinj s t ⟨k, ?_⟩
    ext <;> simp [e0, e1, hk]
  independent t := by
    have hcd : HasDerivAt (fun t => discPoint (c t)) _ t :=
      ((contDiffAt_discPoint (hdom t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        (f := c) t (hc.differentiable (by simp) t).hasDerivAt
    rw [hcd.deriv, LinearIndependent.pair_iff]
    intro x y hxy
    rw [← map_smul, ← map_smul, ← map_add] at hxy
    exact LinearIndependent.pair_iff.1 (hindep t) x y (fderiv_discPoint_eq_zero (hdom t) hxy)

/-- A graph over the angle is a framed knot. -/
lemma isSpaceKnot_graph {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (ha' : Periodic a 1) (hb' : Periodic b 1) (hd : ∀ t, (a t, b t, t) ∈ discDomain) :
    Skein.IsSpaceKnot (fun t => discPoint (a t, b t, t))
      fun t => discVectorField (a t, b t, t) := by
  refine isSpaceKnot_discCurve (ha.prodMk (hb.prodMk contDiff_id)) (F := fun _ => (1, 0, 0))
    contDiff_const hd (fun t => ⟨1, by simp [ha' t, hb' t]⟩) (fun _ => rfl) ?_ fun t => ?_
  · rintro s t ⟨k, e⟩
    simp at e
    exact ⟨-k, by push_cast; linarith [e.2.2]⟩
  · have hc := ((ha.differentiable (by simp) t).hasDerivAt.prodMk
      ((hb.differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_id' t)))
    rw [hc.deriv, LinearIndependent.pair_iff]
    intro x y h
    simp at h
    exact ⟨h.2.2, by simpa [h.2.2] using h.1⟩

/-- The coordinates of a point of a torus. -/
lemma discPoint_of_torus (u w : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ^ 2 ≤ 1) :
    discPoint (√(1 - r ^ 2) * cos (2 * π * u), √(1 - r ^ 2) * sin (2 * π * u), w) =
      torusPoint (u, w, r) := by
  refine congrArg stereographicExtension ?_
  have hρs := sq_sqrt (show (0 : ℝ) ≤ 1 - r ^ 2 by linarith)
  simp only [discVector, torusVector]
  rw [show 1 - (√(1 - r ^ 2) * cos (2 * π * u)) ^ 2 - (√(1 - r ^ 2) * sin (2 * π * u)) ^ 2 = r ^ 2
    by linear_combination (-(√(1 - r ^ 2)) ^ 2) * sin_sq_add_cos_sq (2 * π * u) - hρs, sqrt_sq h0]

/-- On the side away from the bottom arc the points near the outer circle are off the knot. -/
theorem discPoint_notMem {n : ℤ} {x : ℝ × ℝ × ℝ} (hx : x ∈ discDomain)
    (ht : 0 < cos (2 * π * x.2.2)) (hq : 9 / 10 ≤ √(1 - x.1 ^ 2 - x.2.1 ^ 2)) :
    discPoint x ∉ (modelKnot n).1.image := fun h => by
  rw [image_modelKnot] at h
  obtain ⟨u, hu⟩ := h
  have e := congrArg (fun p => (toSphereThree p).1) hu
  simp only [coe_toSphereThree_discPoint hx, modelCurve,
    toSphereThree_ofSphereThree (modelPoint_ne_northPole n u)] at e
  replace e : modelVector n (Int.fract u) = discVector x := e
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) e
  have e3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) e
  simp [modelVector, torusVector, discVector] at e2 e3
  set θ := Int.fract u
  set q := √(1 - x.1 ^ 2 - x.2.1 ^ 2)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have hR0 : 0 ≤ knotRadius θ := mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le hθ.1) (mul_le_of_le_one_right pi_pos.le hθ.2))
  have hR : knotRadius θ = q := (sq_eq_sq₀ hR0 (sqrt_nonneg _)).1 (by
    linear_combination (knotRadius θ * cos (2 * π * shortAngle θ) + q * cos (2 * π * x.2.2)) * e2
      + (knotRadius θ * sin (2 * π * shortAngle θ) + q * sin (2 * π * x.2.2)) * e3
      - knotRadius θ ^ 2 * sin_sq_add_cos_sq (2 * π * shortAngle θ)
      + q ^ 2 * sin_sq_add_cos_sq (2 * π * x.2.2))
  have hW := cos_shortAngle_nonpos hθ (by linarith [hR])
  rw [hR] at e2
  nlinarith [mul_left_cancel₀ (by linarith : q ≠ 0) e2]

variable {n : ℤ} {g₀ g₁ : ℝ → ℝ} {r : ℝ}

/-- The first coordinates of the segment between two graphs on the torus `|z₂| = r`. -/
def segmentCoord (F : ℝ → ℝ) (g₀ g₁ : ℝ → ℝ) (r : ℝ) (x : ℝ × ℝ) : ℝ :=
  √(1 - r ^ 2) * ((1 - smoothTransition x.1) * F (2 * π * g₀ x.2) +
    smoothTransition x.1 * F (2 * π * g₁ x.2))

/-- A curve over the angle on a torus near the bottom may change its turns along the inner circle
on the side away from the bottom arc; beside a link above it this changes the class by a power of
`-A³`. -/
theorem mk_union_slide_isFramingMultiple (hr : r ∈ Ico (9 / 10 : ℝ) 1)
    (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁)
    (hp₀ : ∃ k : ℤ, ∀ t, g₀ (t + 1) = g₀ t + k) (hp₁ : ∃ k : ℤ, ∀ t, g₁ (t + 1) = g₁ t + k)
    (hfix : ∀ t, cos (2 * π * t) ≤ 0 → ∃ m : ℤ, g₁ t = g₀ t + m)
    (hK : ∀ t, torusPoint (g₀ t, t, r) ∉ (modelKnot n).1.image)
    {L ν₀ ν₁ : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < r ^ 2)
    (h₀ : IsTorusBand n ν₀ fun t => (g₀ t, t, r)) (h₁ : IsTorusBand n ν₁ fun t => (g₁ t, t, r))
    (hd₀ : Disjoint L.image ν₀.image) (hd₁ : Disjoint L.image ν₁.image) {R : Type*} [CommRing R]
    (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν₀ hd₀))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν₁ hd₁)) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hρ : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
  have hρs := sq_sqrt hρ.le
  set a := segmentCoord cos g₀ g₁ r with hadef
  set b := segmentCoord sin g₀ g₁ r with hbdef
  set c : ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (a x, b x, x.2) with hcdef
  have hca : ContDiff ℝ ∞ a := by
    rw [hadef]; unfold segmentCoord
    exact contDiff_const.mul (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_cos.comp (contDiff_const.mul (hg₀.comp contDiff_snd)))).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_cos.comp (contDiff_const.mul (hg₁.comp contDiff_snd)))))
  have hcb : ContDiff ℝ ∞ b := by
    rw [hbdef]; unfold segmentCoord
    exact contDiff_const.mul (((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_sin.comp (contDiff_const.mul (hg₀.comp contDiff_snd)))).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul
      (contDiff_sin.comp (contDiff_const.mul (hg₁.comp contDiff_snd)))))
  have hcs : ContDiff ℝ ∞ c := hca.prodMk (hcb.prodMk contDiff_snd)
  have hle : ∀ x, a x ^ 2 + b x ^ 2 ≤ 1 - r ^ 2 := fun x => by
    have h0 := smoothTransition.nonneg x.1
    have h1 := smoothTransition.le_one x.1
    have e0 := sin_sq_add_cos_sq (2 * π * g₀ x.2)
    have e1 := sin_sq_add_cos_sq (2 * π * g₁ x.2)
    simp only [hadef, hbdef, segmentCoord, mul_pow, hρs, ← mul_add]
    refine mul_le_of_le_one_right hρ.le ?_
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) h0)
      (add_nonneg (sq_nonneg (cos (2 * π * g₀ x.2) - cos (2 * π * g₁ x.2)))
        (sq_nonneg (sin (2 * π * g₀ x.2) - sin (2 * π * g₁ x.2))))]
  have hend : ∀ (s : ℝ) (g : ℝ → ℝ), (∀ t, a (s, t) = √(1 - r ^ 2) * cos (2 * π * g t) ∧
      b (s, t) = √(1 - r ^ 2) * sin (2 * π * g t)) → ∀ t,
      discPoint (c (s, t)) = torusPoint (g t, t, r) := fun s g h t => by
    simp only [hcdef, (h t).1, (h t).2]
    exact discPoint_of_torus _ _ hr0.le (by linarith)
  have hfix' : ∀ (s t : ℝ), cos (2 * π * t) ≤ 0 → a (s, t) = √(1 - r ^ 2) * cos (2 * π * g₀ t) ∧
      b (s, t) = √(1 - r ^ 2) * sin (2 * π * g₀ t) := fun s t ht => by
    obtain ⟨m, hm⟩ := hfix t ht
    simp only [hadef, hbdef, segmentCoord, hm]
    rw [show 2 * π * (g₀ t + m) = 2 * π * g₀ t + m * (2 * π) by ring, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
    constructor <;> ring
  have hdom : ∀ x, c x ∈ discDomain := fun x => by
    refine ⟨show a x ^ 2 + b x ^ 2 < 1 by linarith [hle x, sq_pos_of_pos hr0],
      fun (h : √(1 - a x ^ 2 - b x ^ 2) * sin (2 * π * x.2) = 1) => ?_⟩
    have hsq : √(1 - a x ^ 2 - b x ^ 2) ≤ 1 :=
      sqrt_le_one.2 (by linarith [sq_nonneg (a x), sq_nonneg (b x)])
    have hq1 : √(1 - a x ^ 2 - b x ^ 2) = 1 := le_antisymm hsq
      (h.symm.le.trans (mul_le_of_le_one_right (sqrt_nonneg _) (sin_le_one _)))
    have hne : sin (2 * π * x.2) = 1 := by rwa [hq1, one_mul] at h
    have hc0 : cos (2 * π * x.2) = 0 := by
      nlinarith [sin_sq_add_cos_sq (2 * π * x.2)]
    obtain ⟨ea, eb⟩ := hfix' x.1 x.2 hc0.le
    rw [sqrt_eq_one, ea, eb, mul_pow, mul_pow, hρs] at hq1
    have : 1 - r ^ 2 = 0 := by
      linear_combination -hq1 - (1 - r ^ 2) * sin_sq_add_cos_sq (2 * π * g₀ x.2)
    linarith
  have hoff : ∀ x, discPoint (c x) ∉ (modelKnot n).1.image := fun x h => by
    rcases le_or_gt (cos (2 * π * x.2)) 0 with ht | ht
    · refine hK x.2 ?_
      obtain ⟨ea, eb⟩ := hfix' x.1 x.2 ht
      simp only [hcdef, ea, eb] at h
      rwa [discPoint_of_torus _ _ hr0.le (by linarith)] at h
    · exact discPoint_notMem (hdom x) ht ((hr.1.trans (le_sqrt_of_sq_le (by linarith [hle x])))) h
  have hper : ∀ s, Periodic (fun t => a (s, t)) 1 ∧ Periodic (fun t => b (s, t)) 1 := fun s => by
    obtain ⟨k₀, hk₀⟩ := hp₀
    obtain ⟨k₁, hk₁⟩ := hp₁
    constructor <;> intro t <;>
      simp only [hadef, hbdef, segmentCoord, hk₀, hk₁, mul_add, mul_comm (2 * π) ((_ : ℤ) : ℝ),
        cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hi : ∀ s : ℝ, ContDiff ℝ ∞ fun t : ℝ => (s, t) := fun s => contDiff_const.prodMk contDiff_id
  have hknot : ∀ s, Skein.IsSpaceKnot (fun t => discPoint (c (s, t)))
      fun t => discVectorField (c (s, t)) := fun s =>
    isSpaceKnot_graph (hca.comp (hi s)) (hcb.comp (hi s)) (hper s).1 (hper s).2 fun t => hdom (s, t)
  obtain ⟨μ₀, hμ₀⟩ := (modelKnot n).exists_isSpaceBand (hknot 0) fun t => hoff (0, t)
  obtain ⟨μ₁, hμ₁⟩ := (modelKnot n).exists_isSpaceBand (hknot 1) fun t => hoff (1, t)
  have hLc : ∀ (s : ℝ) t, ∀ p ∈ L.image, toSphereThree (discPoint (c (s, t))) ≠ p.1 :=
      fun s t p hp e => by
    have h := hL p hp
    rw [← e, coe_toSphereThree_discPoint (hdom _)] at h
    simp only [discVector, hcdef, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
    have hq := sq_sqrt (show (0 : ℝ) ≤ 1 - a (s, t) ^ 2 - b (s, t) ^ 2 by
      linarith [hle (s, t), sq_nonneg r])
    rw [← mul_add, cos_sq_add_sin_sq, mul_one, hq] at h
    linarith [hle (s, t)]
  have hiso := (modelKnot n).isIsotopic_union_of_family (fun x => discPoint (c x))
    (fun x => discVectorField (c x))
    (contDiff_iff_contDiffAt.2 fun x => (contDiffAt_discPoint (hdom x)).comp x hcs.contDiffAt)
    (((ContDiffOn.fderiv_of_isOpen (fun _ hx => (contDiffAt_discPoint hx).contDiffWithinAt)
      isOpen_discDomain le_rfl).clm_apply contDiffOn_const).comp_contDiff hcs hdom)
    (fun u _ => hknot u) (fun u _ t => hoff (u, t)) (fun u _ => hLc u) hμ₀ hμ₁
    (hμ₀.disjoint (hLc 0)) (hμ₁.disjoint (hLc 1))
  have e₀ : (fun t => torusPoint (g₀ t, t, r)) = fun t => discPoint (c (0, t)) := funext fun t =>
    (hend 0 g₀ (fun t => by simp [hadef, hbdef, segmentCoord]) t).symm
  have e₁ : (fun t => torusPoint (g₁ t, t, r)) = fun t => discPoint (c (1, t)) := funext fun t =>
    (hend 1 g₁ (fun t => by simp [hadef, hbdef, segmentCoord]) t).symm
  have h₀' : (modelKnot n).IsSpaceBand ν₀ (fun t => discPoint (c (0, t)))
      fun t => radialVector (g₀ t, t, r) := e₀ ▸ h₀
  have h₁' : (modelKnot n).IsSpaceBand ν₁ (fun t => discPoint (c (1, t)))
      fun t => radialVector (g₁ t, t, r) := e₁ ▸ h₁
  exact (h₀'.mk_union_isFramingMultiple hμ₀ hd₀ (hμ₀.disjoint (hLc 0)) A).trans
    ((Skein.IsFramingMultiple.of_eq (SkeinModule.mk_eq_mk_of_isIsotopic hiso)).trans
      (hμ₁.mk_union_isFramingMultiple h₁' (hμ₁.disjoint (hLc 1)) hd₁ A))

end Canon.PretzelTwoThree

end
