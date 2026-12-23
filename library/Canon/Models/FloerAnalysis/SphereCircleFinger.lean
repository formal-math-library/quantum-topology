/-
The diagram of genus one of `S² × S¹` whose two circles meet twice.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.HeegaardFloer.SphereCirclePairing
import Canon.Lemmas.Manifold3.AttachingCircles
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# The admissible diagram of genus one of `S² × S¹`

On the Heegaard torus of `S² × S¹`, with the coordinates a point `(x, h, 0)` of the equator and a
point `exp (i t)` of the circle, the lower circle is `t = 0` and the upper circle is `t = h`, an
isotopic copy of it.  They meet at the two points over `(±1, 0, 0)` and cut the torus into two
bigons, `0 < t < h` and `h < t < 0`, and one further region.

* `FloerAnalysis.SphereCircleFinger.isPointedHeegaardDiagram`: the pointed diagram.
* `FloerAnalysis.SphereCircleFinger.isPeriodicDomain_bigons`: the difference of the bigons.
* `FloerAnalysis.SphereCircleFinger.exists_eq_of_isPeriodicDomain`: every periodic domain is a
  multiple of it plus a multiple of the surface.
* `FloerAnalysis.SphereCircleFinger.isDual_bigons`: the projection to the circle is dual to it.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Module Manifold3.SphereCircle HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FloerAnalysis

namespace SphereCircleFinger

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The second coordinate of the point of the sphere. -/
abbrev height (p : Space) : ℝ := (p.1 : EuclideanSpace ℝ (Fin 3)) 1

/-- The lower circle: the equator over `1`. -/
abbrev lowerCircle : Fin 1 → Circle → Space := fun _ => equator 1

/-- The upper circle: over the point `u` of the equator it has the angle `Im u`. -/
abbrev upperCircle : Fin 1 → Circle → Space := fun _ u => equator (Circle.exp (u : ℂ).im) u

/-- The basepoint outside the bigons: over `-1`. -/
abbrev outerPoint : Space := equator (Circle.exp π) 1

/-- The basepoint in the bigon `0 < t < h`. -/
abbrev bigonPoint : Space := equator (Circle.exp (1 / 2)) (Circle.exp (π / 2))

/-- The difference of the two bigons: `-1` on `0 < t < h` and `1` on `h < t < 0`. -/
abbrev bigons (p : Space) : ℤ :=
  if 0 < Complex.arg p.2 ∧ Complex.arg p.2 < height p then -1
  else if Complex.arg p.2 < 0 ∧ height p < Complex.arg p.2 then 1 else 0

/-- The point of the torus with the angle `s` along the equator and `t` along the circle. -/
abbrev point (s t : ℝ) : Space := equator (Circle.exp t) (Circle.exp s)

/-- The height is continuous. -/
theorem continuous_height : Continuous height := by fun_prop

/-- The height is at most one in absolute value. -/
theorem abs_height_le (p : Space) : |height p| ≤ 1 := by
  have h : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + height p ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := Manifold3.sphere_fin_three_sq p.1
  rw [← sq_le_one_iff_abs_le_one]
  nlinarith [h]

/-- The height on an equator. -/
theorem height_equator (a u : Circle) : height (equator a u) = (u : ℂ).im := by
  simp [height, coe_equator_fst]

/-- A point of the torus is a point of the equator over its point of the circle. -/
theorem equator_angle {p : Space} (hp : p ∈ lower ∩ upper) : equator p.2 (angle p) = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [coe_equator_fst, coe_angle hp]
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact (le_antisymm hp.1 hp.2).symm

/-- The lower circle is the part of the torus over `1`. -/
theorem mem_lowerCircle {p : Space} (hp : p ∈ lower ∩ upper) :
    p ∈ Manifold3.circleSet lowerCircle ↔ p.2 = 1 := by
  constructor
  · intro h
    obtain ⟨_, u, rfl⟩ := Manifold3.mem_circleSet.1 h
    rfl
  · exact fun h => Manifold3.mem_circleSet.2 ⟨0, angle p, by
      show equator 1 (angle p) = p
      rw [← h, equator_angle hp]⟩

/-- The upper circle is the part of the torus where the angle is the height. -/
theorem mem_upperCircle {p : Space} (hp : p ∈ lower ∩ upper) :
    p ∈ Manifold3.circleSet upperCircle ↔ p.2 = Circle.exp (height p) := by
  constructor
  · intro h
    obtain ⟨_, u, rfl⟩ := Manifold3.mem_circleSet.1 h
    simp [height_equator, equator_snd]
  · intro h
    refine Manifold3.mem_circleSet.2 ⟨0, angle p, ?_⟩
    show equator (Circle.exp (angle p : ℂ).im) (angle p) = p
    rw [coe_angle hp]
    exact h.symm ▸ equator_angle hp

/-- The circles lie on the torus. -/
theorem mem_torus_of_mem_circles {p : Space}
    (hp : p ∈ Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle) :
    p ∈ lower ∩ upper := by
  rcases hp with h | h <;> obtain ⟨_, u, rfl⟩ := Manifold3.mem_circleSet.1 h <;>
    exact equator_mem _ _

/-- Two angles less than a turn apart give one point only if they are equal. -/
theorem eq_of_exp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) (hxy : |x - y| < 2 * π) :
    x = y := by
  rw [abs_lt] at hxy
  rcases lt_trichotomy x y with hl | he | hl
  · exact absurd h (exp_ne_exp hl (by linarith))
  · exact he
  · exact absurd h.symm (exp_ne_exp hl (by linarith))

/-- The shear of the product that carries the equator over `1` to the upper circle. -/
def shear : Space ≃ₜ Space where
  toFun p := (p.1, p.2 * Circle.exp (height p))
  invFun p := (p.1, p.2 * (Circle.exp (height p))⁻¹)
  left_inv p := by simp [height]
  right_inv p := by simp [height]
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.mul (Circle.exp.continuous.comp continuous_height))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.mul (Circle.exp.continuous.comp continuous_height).inv)

/-- The shear keeps the two solid tori. -/
theorem image_shear_eq {H : Set Space} {P : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Prop}
    (hH : ∀ p, p ∈ H ↔ P p.1) : shear '' H = H := by
  ext p
  rw [shear.image_eq_preimage_symm, mem_preimage, hH, hH]
  rfl

/-- The two circles cross transversally at their common points. -/
theorem exists_crossingChart {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ c : OpenPartialHomeomorph ↥(lower ∩ upper) ℂ, c.target = ball 0 1 ∧
      (((c.symm 0 : ↥(lower ∩ upper)) : Space).1 : EuclideanSpace ℝ (Fin 3)) 0 = σ ∧
      ((c.symm 0 : ↥(lower ∩ upper)) : Space).2 = 1 ∧
      Manifold3.IsCrossingChart (lower ∩ upper) (Manifold3.circleSet lowerCircle)
        (Manifold3.circleSet upperCircle) ((c.symm 0 : ↥(lower ∩ upper)) : Space) c ∧
      ∀ z ∈ ball (0 : ℂ) 1, Complex.arg ((c.symm z : ↥(lower ∩ upper)) : Space).2 = z.im / 2 ∧
        height ((c.symm z : ↥(lower ∩ upper)) : Space) = (z.im - z.re) / 2 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let f : ↥(lower ∩ upper) → ℂ := fun p =>
    ⟨2 * (Complex.arg (p : Space).2 - height p), 2 * Complex.arg (p : Space).2⟩
  let b : ℂ → ℝ := fun z => (z.im - z.re) / 2
  have hu : ∀ z : ℂ, ‖(⟨σ * √(1 - (max (-1) (min 1 (b z))) ^ 2),
      max (-1) (min 1 (b z))⟩ : ℂ)‖ = 1 := by
    intro z
    have h1 : max (-1) (min 1 (b z)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq,
      mul_pow, hσ2, Real.sq_sqrt (by linarith)]
    ring
  let u : ℂ → Circle := fun z => ⟨_, mem_sphere_zero_iff_norm.2 (hu z)⟩
  let g : ℂ → ↥(lower ∩ upper) := fun z =>
    ⟨equator (Circle.exp (z.im / 2)) (u z), equator_mem _ _⟩
  have hb : ∀ z ∈ ball (0 : ℂ) 1, |z.im / 2| < 1 / 2 ∧ |b z| < 1 := by
    intro z hz
    have h : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    rw [abs_le] at h1 h2
    simp only [b, abs_lt]
    constructor <;> constructor <;> linarith
  have hheight : ∀ z ∈ ball (0 : ℂ) 1, height (g z : Space) = b z := by
    intro z hz
    have := (hb z hz).2
    rw [abs_lt] at this
    show height (equator _ _) = _
    rw [height_equator]
    show max (-1) (min 1 (b z)) = b z
    rw [min_eq_right this.2.le, max_eq_right this.1.le]
  have hfst : ∀ z ∈ ball (0 : ℂ) 1,
      ((g z : Space).1 : EuclideanSpace ℝ (Fin 3)) 0 = σ * √(1 - b z ^ 2) := by
    intro z hz
    have := (hb z hz).2
    rw [abs_lt] at this
    show ((equator _ _).1 : EuclideanSpace ℝ (Fin 3)) 0 = _
    rw [coe_equator_fst]
    show σ * √(1 - max (-1) (min 1 (b z)) ^ 2) = _
    rw [min_eq_right this.2.le, max_eq_right this.1.le]
  have harg : ∀ z ∈ ball (0 : ℂ) 1, Complex.arg (g z : Space).2 = z.im / 2 := by
    intro z hz
    have := (hb z hz).1
    rw [abs_lt] at this
    exact Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, f (g z) = z := by
    intro z hz
    refine Complex.ext ?_ ?_
    · show 2 * (_ - _) = z.re
      rw [harg z hz, hheight z hz]
      ring
    · show 2 * _ = z.im
      rw [harg z hz]
      ring
  have hgc : Continuous g := by
    refine Continuous.subtype_mk (continuous_equator.comp (Continuous.prodMk
      (Circle.exp.continuous.comp (Complex.continuous_im.div_const 2)) ?_)) _
    refine Circle.isEmbedding_coe.continuous_iff.2 ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun z : ℂ => (σ * √(1 - (max (-1) (min 1 (b z))) ^ 2), max (-1) (min 1 (b z))))
      (by fun_prop)
  let O : Set ↥(lower ∩ upper) :=
    {p | ((p : Space).2 : ℂ) ∈ Complex.slitPlane ∧ 0 < σ * ((p : Space).1 : EuclideanSpace ℝ (Fin 3)) 0}
  have hO : IsOpen O := (Complex.isOpen_slitPlane.preimage (f := fun p : ↥(lower ∩ upper) =>
    ((p : Space).2 : ℂ)) (by fun_prop)).inter (isOpen_lt (f := fun _ : ↥(lower ∩ upper) => (0 : ℝ))
      (g := fun p : ↥(lower ∩ upper) => σ * ((p : Space).1 : EuclideanSpace ℝ (Fin 3)) 0)
      continuous_const (by fun_prop))
  have hfc : ContinuousOn f O := by
    intro p hp
    have ha : ContinuousAt (fun q : ↥(lower ∩ upper) => Complex.arg (q : Space).2) p :=
      (Complex.continuousAt_arg hp.1).comp (f := fun q : ↥(lower ∩ upper) => ((q : Space).2 : ℂ))
        (by fun_prop)
    exact ((Complex.equivRealProdCLM.symm.continuous.continuousAt).comp
      (f := fun q : ↥(lower ∩ upper) =>
        (2 * (Complex.arg (q : Space).2 - height q), 2 * Complex.arg (q : Space).2))
      ((continuousAt_const.mul (ha.sub (continuous_height.comp
        continuous_subtype_val).continuousAt)).prodMk
          (continuousAt_const.mul ha))).continuousWithinAt
  have hgO : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ O := by
    intro z hz
    have h1 := (hb z hz).1
    have h2 := (hb z hz).2
    rw [abs_lt] at h1
    refine ⟨?_, ?_⟩
    · show ((Circle.exp (z.im / 2) : Circle) : ℂ) ∈ Complex.slitPlane
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    · rw [hfst z hz, ← mul_assoc, ← sq, hσ2, one_mul]
      exact Real.sqrt_pos.2 (by nlinarith [sq_lt_one_iff_abs_lt_one (b z) |>.2 h2])
  have hgf : ∀ p ∈ O, f p ∈ ball (0 : ℂ) 1 → g (f p) = p := by
    intro p hp hfp
    have hh : b (f p) = height (p : Space) := by simp only [b, f]; ring
    have h2 := hheight _ hfp
    have h0 := hfst _ hfp
    rw [hh] at h2 h0
    have hsq := Manifold3.sphere_fin_three_sq (p : Space).1
    have hz2 : ((p : Space).1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := le_antisymm p.2.1 p.2.2
    rw [hz2] at hsq
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · ext i
      fin_cases i
      · show ((g (f p) : Space).1 : EuclideanSpace ℝ (Fin 3)) 0 = _
        rw [h0, show 1 - height (p : Space) ^ 2 =
          (σ * ((p : Space).1 : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 by
            rw [mul_pow, hσ2]; simp only [height]; linarith, Real.sqrt_sq hp.2.le,
          ← mul_assoc, ← sq, hσ2, one_mul]
        rfl
      · exact h2
      · exact (le_antisymm (g (f p)).2.1 (g (f p)).2.2).trans hz2.symm
    · show Circle.exp (2 * Complex.arg ((p : Space).2 : ℂ) / 2) = _
      rw [mul_div_cancel_left₀ _ two_ne_zero, Circle.exp_arg]
  let c : OpenPartialHomeomorph ↥(lower ∩ upper) ℂ :=
    { toFun := f
      invFun := g
      source := O ∩ f ⁻¹' ball 0 1
      target := ball 0 1
      map_source' := fun p hp => hp.2
      map_target' := fun z hz => ⟨hgO z hz, by rw [mem_preimage, hfg z hz]; exact hz⟩
      left_inv' := fun p hp => hgf p hp.1 hp.2
      right_inv' := hfg
      open_source := hfc.isOpen_inter_preimage hO isOpen_ball
      open_target := isOpen_ball
      continuousOn_toFun := hfc.mono inter_subset_left
      continuousOn_invFun := hgc.continuousOn }
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨c, rfl, ?_, ?_, ⟨rfl, rfl, fun z hz => ?_⟩, fun z hz => ⟨harg z hz, hheight z hz⟩⟩
  · show ((g 0 : Space).1 : EuclideanSpace ℝ (Fin 3)) 0 = σ
    rw [hfst 0 h0]
    simp [b]
  · show Circle.exp ((0 : ℂ).im / 2) = 1
    simp
  · show ((g z : Space) ∈ _ ↔ _) ∧ ((g z : Space) ∈ _ ↔ _)
    have hz1 := (hb z hz).1
    have hz2 := (hb z hz).2
    rw [abs_lt] at hz1 hz2
    rw [mem_lowerCircle (g z).2, mem_upperCircle (g z).2, hheight z hz]
    show (Circle.exp (z.im / 2) = 1 ↔ _) ∧ (Circle.exp (z.im / 2) = Circle.exp (b z) ↔ _)
    refine ⟨⟨fun h => ?_, fun h => by simp [h]⟩, ⟨fun h => ?_, fun h => by simp [b, h]⟩⟩
    · have := eq_of_exp_eq (x := z.im / 2) (y := 0) (by simpa using h)
        (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
      linarith
    · have := eq_of_exp_eq h (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
      simp only [b] at this
      linarith

/-- A common point of the two circles has height zero. -/
theorem fst_of_mem_inter {p : Space}
    (hp : p ∈ Manifold3.circleSet lowerCircle ∩ Manifold3.circleSet upperCircle) :
    p.2 = 1 ∧ height p = 0 ∧
      ((p.1 : EuclideanSpace ℝ (Fin 3)) 0 = 1 ∨ (p.1 : EuclideanSpace ℝ (Fin 3)) 0 = -1) := by
  have hS := mem_torus_of_mem_circles (Or.inl hp.1)
  have h1 := (mem_lowerCircle hS).1 hp.1
  have h2 := (mem_upperCircle hS).1 hp.2
  have hh : height p = 0 := by
    have := abs_height_le p
    refine eq_of_exp_eq (by rw [← h2, h1, Circle.exp_zero]) ?_
    rw [sub_zero]
    linarith [Real.pi_gt_three]
  refine ⟨h1, hh, ?_⟩
  have hsq : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + height p ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := Manifold3.sphere_fin_three_sq p.1
  rw [show (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from le_antisymm hS.1 hS.2, hh] at hsq
  exact mul_self_eq_one_iff.1 (by linarith)

/-- The diagram, with any basepoint off the circles. -/
theorem isPointedHeegaardDiagram {z : Space} (hz : z ∈ (lower ∩ upper) \
    (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle)) :
    Manifold3.IsPointedHeegaardDiagram 1 1 lower upper lowerCircle upperCircle fun _ => z := by
  refine Manifold3.isPointedHeegaardDiagram_one_iff.2 ⟨?_, fun p hp => ?_, hz⟩
  · refine Manifold3.isHeegaardDiagram_iff.2 ⟨Manifold3.isHeegaardSplitting_sphereCircle,
      Manifold3.isAttachingCircles_sphereCircle (σ := -1) (by norm_num) 1
        (fun p => by simp [lower]) (fun p => by simp [upper]) (fun _ _ => rfl) (fun _ _ => rfl),
      ?_⟩
    have h : Manifold3.IsAttachingCircles upper lower (fun _ : Fin 1 => equator 1) :=
      Manifold3.isAttachingCircles_sphereCircle (σ := 1) (by norm_num) 1
        (fun p => by simp [upper]) (fun p => by simp [lower]) (fun _ _ => rfl) (fun _ _ => rfl)
    have h' := h.image shear
    rw [image_shear_eq (H := upper) (P := fun q => 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2)
        (fun p => Iff.rfl),
      image_shear_eq (H := lower) (P := fun q => (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0)
        (fun p => Iff.rfl)] at h'
    have e : (fun _ : Fin 1 => ⇑shear ∘ equator 1) = upperCircle := by
      funext _ u
      refine Prod.ext rfl ?_
      show (equator 1 u).2 * Circle.exp (height (equator 1 u)) = _
      simp [height_equator, equator_snd]
    rwa [e] at h'
  · obtain ⟨h1, h2, hx⟩ := fst_of_mem_inter hp
    obtain ⟨c, -, hc0, hc1, hc, hcv⟩ := exists_crossingChart (σ := (p.1 : EuclideanSpace ℝ (Fin 3)) 0) hx
    suffices ((c.symm 0 : ↥(lower ∩ upper)) : Space) = p from ⟨c, this ▸ hc⟩
    refine Prod.ext (Subtype.ext ?_) (hc1.trans h1.symm)
    have hS := mem_torus_of_mem_circles (Or.inl hp.1)
    ext i
    fin_cases i
    · exact hc0
    · exact ((hcv 0 (mem_ball_self one_pos)).2.trans (by simp)).trans h2.symm
    · exact (le_antisymm (c.symm 0).2.1 (c.symm 0).2.2).trans (le_antisymm hS.1 hS.2).symm

/-- The lift in `(0, 2 π)` of a point of the circle other than `1`. -/
abbrev turn (w : Circle) : ℝ := π + Complex.arg (-(w : ℂ))

/-- The lift is a lift. -/
theorem exp_turn (w : Circle) : Circle.exp (turn w) = w := by
  apply Circle.ext
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_exp]
  have h := Complex.norm_mul_exp_arg_mul_I (-(w : ℂ))
  rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [h, neg_one_mul, neg_neg]

/-- The lift of an angle in `(0, 2 π)` is the angle. -/
theorem turn_exp {r : ℝ} (hr0 : 0 < r) (hr : r < 2 * π) : turn (Circle.exp r) = r := by
  have h : -((Circle.exp r : Circle) : ℂ) = ((Circle.exp (r - π) : Circle) : ℂ) := by
    rw [Circle.exp_sub, Circle.coe_div, Circle.coe_exp π, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [turn, h, Circle.arg_exp (by linarith) (by linarith)]
  ring

/-- The lift is continuous away from `1`. -/
theorem continuousAt_turn {w : Circle} (hw : w ≠ 1) : ContinuousAt turn w := by
  have h : -(w : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 ?_
    by_contra! hc
    apply hw
    have h' := Circle.normSq_coe w
    simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero] at hc
    rw [Complex.normSq_apply, hc.2, mul_zero, add_zero] at h'
    refine Circle.ext (Complex.ext ?_ (by simpa using hc.2))
    rcases mul_self_eq_one_iff.1 h' with h'' | h''
    · simpa using h''
    · linarith [hc.1]
  exact continuousAt_const.add ((Complex.continuousAt_arg h).comp
    (f := fun v : Circle => -(v : ℂ)) (by fun_prop))

/-- The lift of the projection on the lower solid torus cut along its disc. -/
abbrev lowerLift (p : Space) : ℝ := turn p.2 / (2 * π)

/-- The lift of the projection on the upper solid torus cut along its disc. -/
abbrev upperLift (p : Space) : ℝ := (height p + turn (p.2 / Circle.exp (height p))) / (2 * π)

/-- The difference of the lifts is the difference of the bigons. -/
theorem lowerLift_sub_upperLift {p : Space} (hp : p ∈ (lower ∩ upper) \
    (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle)) :
    lowerLift p - upperLift p = bigons p := by
  set t := Complex.arg (p.2 : ℂ) with ht
  set h := height p with hh
  have hp2 : p.2 = Circle.exp t := (Circle.exp_arg _).symm
  have h1 := abs_height_le p
  rw [← hh, abs_le] at h1
  have hπ := Real.pi_gt_three
  have htl := Complex.neg_pi_lt_arg (p.2 : ℂ)
  have htu := Complex.arg_le_pi (p.2 : ℂ)
  rw [← ht] at htl htu
  have ht0 : t ≠ 0 := fun h0 => hp.2 (Or.inl ((mem_lowerCircle hp.1).2 (by rw [hp2, h0]; simp)))
  have hth : t ≠ h := fun h0 => hp.2 (Or.inr ((mem_upperCircle hp.1).2 (by rw [hp2, h0])))
  have hquot : p.2 / Circle.exp h = Circle.exp (t - h) := by rw [hp2, Circle.exp_sub]
  have hcases : ∀ x : ℝ, x ≠ 0 → -π - 1 < x → x < π + 2 →
      turn (Circle.exp x) = if 0 < x then x else x + 2 * π := by
    intro x hx0 hxl hxu
    split_ifs with hpos
    · exact turn_exp hpos (by linarith)
    · rw [← turn_exp (r := x + 2 * π) (by linarith) (by linarith [lt_of_le_of_ne (not_lt.1 hpos) hx0]),
        Circle.exp_add, Circle.exp_two_pi, mul_one]
  simp only [lowerLift, upperLift, bigons, ← ht, ← hh, hquot]
  rw [show turn p.2 = turn (Circle.exp t) by rw [← hp2], hcases t ht0 (by linarith) (by linarith),
    hcases (t - h) (sub_ne_zero.2 hth) (by linarith) (by linarith)]
  simp only [sub_pos]
  rcases ht0.lt_or_gt with hs | hs <;> rcases hth.lt_or_gt with hd | hd
  all_goals
    simp only [hs, hd, hs.not_gt, hd.not_gt, true_and, and_true, false_and, and_false, if_true,
      if_false, Int.cast_neg, Int.cast_one, Int.cast_zero]
    field_simp
    ring

/-- The disc of the upper circle: the shear of the hemisphere over `1`. -/
theorem exists_upperDisc : ∃ F : Fin 1 → closedBall (0 : ℂ) 1 → Space,
    HasChernPairing.IsDiscSystem upper lower upperCircle F ∧
      ∀ p : Space, p ∈ upper → (p ∈ ⋃ i, range (F i) ↔ p.2 = Circle.exp (height p)) := by
  obtain ⟨F, ⟨hF, -⟩, hFm⟩ := SphereCircleModel.exists_isDiscSystem (σ := 1) (by norm_num)
    (H := upper) (H' := lower) (fun p => by simp [upper]) (fun p => by simp [lower]) 1
  refine ⟨fun i => shear ∘ F i, ⟨fun i => ⟨shear.isEmbedding.comp (hF i).1, ?_, fun z => ?_,
    fun z u hz => ?_⟩, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, fun p hp => ?_⟩
  · rintro _ ⟨z, rfl⟩
    show F i z ∈ upper
    exact (hF i).2.1 (mem_range_self z)
  · exact (hF i).2.2.1 z
  · show shear (F i z) = _
    rw [(hF i).2.2.2 z u hz]
    refine Prod.ext rfl ?_
    show (equator 1 u).2 * Circle.exp (height (equator 1 u)) = _
    simp [height_equator, equator_snd]
  · have hp' : shear.symm p ∈ upper := hp
    rw [show (⋃ i, range (shear ∘ F i)) = shear '' ⋃ i, range (F i) by
      rw [image_iUnion]; simp only [range_comp], shear.image_eq_preimage_symm, mem_preimage,
      hFm _ hp']
    show p.2 * (Circle.exp (height p))⁻¹ = 1 ↔ _
    rw [mul_inv_eq_one]

/-- For all integers `a` and `m` the `m`-th power of the projection is dual to `a` times the
surface plus `m` times the difference of the bigons. -/
theorem isDual_circlePow (a m : ℤ) {φ : Space → ℤ} (hφ : ∀ y ∈ (lower ∩ upper) \
      (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle),
      φ y = a + m * bigons y) :
    HasChernPairing.IsDual lower upper lowerCircle upperCircle φ
      (SphereCircleModel.circlePow m) := by
  obtain ⟨F₁, hF₁, hF₁m⟩ := SphereCircleModel.exists_isDiscSystem (σ := -1) (by norm_num)
    (H := lower) (H' := upper) (fun p => by simp [lower]) (fun p => by simp [upper]) 1
  obtain ⟨F₂, hF₂, hF₂m⟩ := exists_upperDisc
  have hexp : ∀ (p : Space) (r : ℝ) (b : ℤ), p.2 = Circle.exp (2 * π * r) →
      SphereCircleModel.circlePow m p = (Circle.exp (2 * π * (b + m * r)) : ℂ) := fun p r b h => by
    rw [SphereCircleModel.circlePow, h, ← Circle.exp_zsmul, zsmul_eq_mul, mul_add,
      Circle.exp_add, show (2 * π * b : ℝ) = b * (2 * π) by ring, Circle.exp_int_mul_two_pi,
      one_mul]
    congr 2
    ring
  have hcan : ∀ x : ℝ, 2 * π * (x / (2 * π)) = x := fun x => mul_div_cancel₀ _ (by positivity)
  refine ⟨F₁, F₂, fun p => a + m * lowerLift p, fun p => (0 : ℤ) + m * upperLift p, hF₁, hF₂,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hp1 : p.2 ≠ 1 := fun h => hp.2 ((hF₁m p hp.1).2 h)
    exact (continuousAt_const.add (continuousAt_const.mul
      (((continuousAt_turn hp1).comp (f := fun q : Space => q.2)
        continuousAt_snd).div_const _))).continuousWithinAt
  · have hp1 : p.2 / Circle.exp (height p) ≠ 1 := fun h =>
      hp.2 ((hF₂m p hp.1).2 (div_eq_one.1 h))
    exact (continuousAt_const.add (continuousAt_const.mul
      ((continuous_height.continuousAt.add ((continuousAt_turn hp1).comp
        (f := fun q : Space => q.2 / Circle.exp (height q))
        (continuous_snd.div' (Circle.exp.continuous.comp continuous_height)).continuousAt)
          ).div_const _))).continuousWithinAt
  · refine hexp p _ a ?_
    rw [hcan, exp_turn]
  · refine hexp p _ 0 ?_
    rw [hcan, Circle.exp_add, exp_turn, mul_div_cancel]
  · rw [hφ p hp, Int.cast_add, Int.cast_mul, ← lowerLift_sub_upperLift hp]
    push_cast
    ring

/-- The projection to the circle is dual to the difference of the bigons. -/
theorem isDual_bigons : HasChernPairing.IsDual lower upper lowerCircle upperCircle bigons
    (SphereCircleModel.circlePow 1) :=
  isDual_circlePow 0 1 fun _ _ => by ring

/-- A combination of the surface and the bigons that vanishes at the basepoint is periodic. -/
theorem isPeriodicDomain_add_mul (a m : ℤ) {z : Space} (hz : a + m * bigons z = 0) :
    Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
      (Manifold3.circleSet upperCircle) {z} fun y => a + m * bigons y :=
  SpinAdmissible.isPeriodicDomain_of_isDual (SphereCircleModel.contMDiff_circlePow m).continuous
    (fun _ => Circle.norm_coe _) (isDual_circlePow a m fun _ _ => rfl)
    fun y hy => by rw [mem_singleton_iff.1 hy, hz]

/-- The point at the angles `s` and `t` of the torus, with its height and angle. -/
theorem height_point (s t : ℝ) : height (point s t) = Real.sin s := by
  rw [height_equator, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- A preconnected set of angles off the circles gives points of one region. -/
theorem eq_on_band {φ : Space → ℤ} {b : Set Space}
    (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
      (Manifold3.circleSet upperCircle) b φ) {J : Set (ℝ × ℝ)} (hJ : IsPreconnected J)
    (hoff : ∀ q ∈ J, Circle.exp q.2 ≠ 1 ∧ Circle.exp q.2 ≠ Circle.exp (Real.sin q.1))
    {q q' : ℝ × ℝ} (hq : q ∈ J) (hq' : q' ∈ J) :
    φ (point q.1 q.2) = φ (point q'.1 q'.2) := by
  have hmem : ∀ r ∈ J, point r.1 r.2 ∈ (lower ∩ upper) \
      (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle) := by
    intro r hr
    refine ⟨equator_mem _ _, ?_⟩
    rintro (h | h)
    · exact (hoff r hr).1 ((mem_lowerCircle (equator_mem _ _)).1 h)
    · refine (hoff r hr).2 ?_
      rw [← height_point r.1 r.2]
      exact (mem_upperCircle (equator_mem _ _)).1 h
  have hQ : IsPreconnected ((fun r : ℝ × ℝ => point r.1 r.2) '' J) :=
    hJ.image _ (continuous_equator.comp ((Circle.exp.continuous.comp continuous_snd).prodMk
      (Circle.exp.continuous.comp continuous_fst))).continuousOn
  exact hφ.1 _ (hmem q' hq') _ (hQ.subset_connectedComponentIn (mem_image_of_mem _ hq')
    (image_subset_iff.2 hmem) (mem_image_of_mem _ hq))

/-- A periodic domain is a multiple of the surface plus one of the difference of the bigons. -/
theorem exists_eq_of_isPeriodicDomain {φ : Space → ℤ} {b : Set Space}
    (hφ : Manifold3.IsPeriodicDomain (lower ∩ upper) (Manifold3.circleSet lowerCircle)
      (Manifold3.circleSet upperCircle) b φ) :
    ∃ a m : ℤ, ∀ y ∈ (lower ∩ upper) \
      (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle),
      φ y = a + m * bigons y := by
  have hπ := Real.pi_gt_three
  -- the three bands of angles
  let Jp : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, q.2 * Real.sin q.1)) '' Ioo 0 π ×ˢ Ioo 0 1
  let Jn : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, q.2 * Real.sin q.1)) '' Ioo (-π) 0 ×ˢ Ioo 0 1
  let J₀ : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, (1 - q.2) * max 0 (Real.sin q.1) +
    q.2 * (2 * π + min 0 (Real.sin q.1)))) '' univ ×ˢ Ioo 0 1
  have hc : Continuous fun q : ℝ × ℝ => (q.1, q.2 * Real.sin q.1) := by fun_prop
  have hJp : IsPreconnected Jp :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hc.continuousOn
  have hJn : IsPreconnected Jn :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hc.continuousOn
  have hJ₀ : IsPreconnected J₀ :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn (by fun_prop))
  have hsin : ∀ s : ℝ, -1 ≤ Real.sin s ∧ Real.sin s ≤ 1 := fun s =>
    ⟨Real.neg_one_le_sin s, Real.sin_le_one s⟩
  have hne : ∀ x y : ℝ, x ≠ y → |x - y| < 2 * π → Circle.exp x ≠ Circle.exp y :=
    fun x y hxy hb h => hxy (eq_of_exp_eq h hb)
  have hop : ∀ q ∈ Jp, Circle.exp q.2 ≠ 1 ∧ Circle.exp q.2 ≠ Circle.exp (Real.sin q.1) := by
    rintro _ ⟨⟨s, l⟩, ⟨hs, hl0, hl1⟩, rfl⟩
    have h1 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have h2 := hsin s
    refine ⟨Circle.exp_zero ▸ hne _ _ (mul_pos hl0 h1).ne' ?_,
      hne _ _ (by nlinarith : l * Real.sin s < Real.sin s).ne ?_⟩ <;>
    · rw [abs_lt]
      constructor <;> nlinarith
  have hon : ∀ q ∈ Jn, Circle.exp q.2 ≠ 1 ∧ Circle.exp q.2 ≠ Circle.exp (Real.sin q.1) := by
    rintro _ ⟨⟨s, l⟩, ⟨hs, hl0, hl1⟩, rfl⟩
    have h1 : Real.sin s < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hs.2 hs.1
    have h2 := hsin s
    refine ⟨Circle.exp_zero ▸ hne _ _ (mul_neg_of_pos_of_neg hl0 h1).ne ?_,
      hne _ _ (by nlinarith : Real.sin s < l * Real.sin s).ne' ?_⟩ <;>
    · rw [abs_lt]
      constructor <;> nlinarith
  have hoo : ∀ q ∈ J₀, Circle.exp q.2 ≠ 1 ∧ Circle.exp q.2 ≠ Circle.exp (Real.sin q.1) := by
    rintro _ ⟨⟨s, l⟩, ⟨-, hl0, hl1⟩, rfl⟩
    have h2 := hsin s
    set A := max 0 (Real.sin s) with hA
    set B := 2 * π + min 0 (Real.sin s) with hB
    have hA0 : 0 ≤ A ∧ Real.sin s ≤ A := ⟨le_max_left _ _, le_max_right _ _⟩
    have hA1 : A ≤ 1 := max_le zero_le_one h2.2
    have hB1 : B ≤ 2 * π ∧ B ≤ 2 * π + Real.sin s :=
      ⟨by linarith [min_le_left 0 (Real.sin s)], by linarith [min_le_right 0 (Real.sin s)]⟩
    have hB0 : 2 * π - 1 ≤ B := by
      rw [hB]
      linarith [le_min (by norm_num : (-1 : ℝ) ≤ 0) h2.1]
    have hv : A < (1 - l) * A + l * B ∧ (1 - l) * A + l * B < B := by constructor <;> nlinarith
    refine ⟨Circle.exp_zero ▸ hne _ _ (by linarith : (0 : ℝ) < _).ne' ?_,
      hne _ _ (by linarith : Real.sin s < _).ne' ?_⟩ <;>
    · rw [abs_lt]
      constructor <;> linarith
  have mp : (π / 2, 1 / 2) ∈ Jp :=
    ⟨(π / 2, 1 / 2), ⟨⟨by positivity, by linarith⟩, by norm_num⟩, by simp⟩
  have mn : (-(π / 2), -(1 / 2)) ∈ Jn :=
    ⟨(-(π / 2), 1 / 2), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, by simp⟩
  have m₀ : (0, π) ∈ J₀ := ⟨(0, 1 / 2), ⟨trivial, by norm_num⟩, by simp⟩
  -- at the crossing over `(1, 0, 0)` the two bigons sum to twice the third region
  have hrel : φ (point (π / 2) (1 / 2)) + φ (point (-(π / 2)) (-(1 / 2))) =
      2 * φ (point 0 π) := by
    obtain ⟨c, -, hc0, hc1, hcc, hcv⟩ := exists_crossingChart (σ := 1) (Or.inl rfl)
    let z : ZMod 4 → ℂ := fun j =>
      (⟨(-1 : ℝ) ^ ((j.val + 1) / 2) / 4, (-1 : ℝ) ^ (j.val / 2) / 8⟩ : ℂ)
    have hzn : ∀ j, ‖z j‖ < 1 := fun j => by
      rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
      rcases neg_one_pow_eq_or ℝ ((j.val + 1) / 2) with h | h <;>
        rcases neg_one_pow_eq_or ℝ (j.val / 2) with h' | h' <;> rw [h, h'] <;> norm_num
    have hzs : ∀ j, z j ∈ sector j := fun j => (Manifold3.mem_sector_iff j _).2 ⟨hzn j, by
      rcases neg_one_pow_eq_or ℝ ((j.val + 1) / 2) with h | h <;> norm_num [z, h], by
      rcases neg_one_pow_eq_or ℝ (j.val / 2) with h | h <;> norm_num [z, h]⟩
    have hp : ((c.symm 0 : ↥(lower ∩ upper)) : Space) ∈
        Manifold3.circleSet lowerCircle ∩ Manifold3.circleSet upperCircle :=
      ⟨(hcc.2.2 0 (mem_ball_self one_pos)).1.2 rfl, (hcc.2.2 0 (mem_ball_self one_pos)).2.2 rfl⟩
    let q : ZMod 4 → Space := fun j => ((c.symm (z j) : ↥(lower ∩ upper)) : Space)
    have h := hφ.2.2 _ hp c hcc q fun j => ⟨z j, hzs j, rfl⟩
    have hval : ∀ j, height (q j) = ((z j).im - (z j).re) / 2 ∧
        Complex.arg (q j).2 = (z j).im / 2 := fun j =>
      ⟨(hcv _ (mem_ball_zero_iff.2 (hzn j))).2, (hcv _ (mem_ball_zero_iff.2 (hzn j))).1⟩
    have hpt : ∀ j, ∃ s : ℝ, s ∈ Ioo (-π) π ∪ {π} ∧
        Real.sin s = ((z j).im - (z j).re) / 2 ∧ q j = point s ((z j).im / 2) := by
      intro j
      have hS : q j ∈ lower ∩ upper := (c.symm (z j)).2
      refine ⟨Complex.arg (angle (q j) : ℂ), ?_, ?_, ?_⟩
      · rcases (Complex.arg_le_pi (angle (q j) : ℂ)).lt_or_eq with h | h
        · exact Or.inl ⟨Complex.neg_pi_lt_arg _, h⟩
        · exact Or.inr h
      · rw [← (hval j).1, Complex.sin_arg, Circle.norm_coe, div_one, coe_angle hS]
      · show q j = equator _ _
        rw [Circle.exp_arg, ← (hval j).2, Circle.exp_arg, equator_angle hS]
    have h1 : (1 : ZMod 4).val = 1 := rfl
    have h2 : (2 : ZMod 4).val = 2 := rfl
    have h3 : (3 : ZMod 4).val = 3 := rfl
    obtain ⟨s₀, hs₀, he₀, hq₀⟩ := hpt 0
    obtain ⟨s₁, hs₁, he₁, hq₁⟩ := hpt 1
    obtain ⟨s₂, hs₂, he₂, hq₂⟩ := hpt 2
    obtain ⟨s₃, hs₃, he₃, hq₃⟩ := hpt 3
    simp only [z, h1, h2, h3] at he₀ he₁ he₂ he₃ hq₀ hq₁ hq₂ hq₃
    norm_num at he₀ he₁ he₂ he₃ hq₀ hq₁ hq₂ hq₃
    have hsgn : ∀ s : ℝ, s ∈ Ioo (-π) π ∪ {π} →
        (0 < Real.sin s → 0 < s ∧ s < π) ∧ (Real.sin s < 0 → -π < s ∧ s < 0) := by
      rintro s (⟨hl, hu⟩ | rfl)
      · refine ⟨fun h => ⟨?_, hu⟩, fun h => ⟨hl, ?_⟩⟩ <;> by_contra hc' <;> rw [not_lt] at hc'
        · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hc' hl.le]
        · linarith [Real.sin_nonneg_of_nonneg_of_le_pi hc' hu.le]
      · simp
    have e₁ : φ (q 1) = φ (point (π / 2) (1 / 2)) := by
      rw [hq₁]
      refine eq_on_band hφ hJp hop (q := (s₁, 1 / 16)) ?_ mp
      exact ⟨(s₁, 1 / 16 / Real.sin s₁), ⟨(hsgn s₁ hs₁).1 (by rw [he₁]; norm_num),
        by rw [he₁]; norm_num⟩, by simp [he₁]⟩
    have e₃ : φ (q 3) = φ (point (-(π / 2)) (-(1 / 2))) := by
      rw [hq₃]
      refine eq_on_band hφ hJn hon (q := (s₃, -(1 / 16))) ?_ mn
      exact ⟨(s₃, -(1 / 16) / Real.sin s₃), ⟨(hsgn s₃ hs₃).2 (by rw [he₃]; norm_num),
        by rw [he₃]; norm_num⟩, by simp [he₃]⟩
    have e₀ : φ (q 0) = φ (point 0 π) := by
      rw [hq₀]
      refine eq_on_band hφ hJ₀ hoo (q := (s₀, 1 / 16)) ?_ m₀
      refine ⟨(s₀, 1 / 16 / (2 * π - 1 / 16)), ⟨trivial, ?_, ?_⟩, ?_⟩
      · exact div_pos (by norm_num) (by linarith)
      · rw [div_lt_one (by linarith)]; linarith
      · refine Prod.ext rfl ?_
        show (1 - _) * max 0 (Real.sin s₀) + _ * (2 * π + min 0 (Real.sin s₀)) = 1 / 16
        rw [he₀, max_eq_left (by norm_num), min_eq_right (by norm_num), mul_zero, zero_add,
          ← sub_eq_add_neg, div_mul_cancel₀ _ (by linarith : (2 * π - 1 / 16 : ℝ) ≠ 0)]
    have e₂ : φ (q 2) = φ (point 0 π) := by
      rw [hq₂, show point s₂ (-(1 / 16)) = point s₂ (2 * π - 1 / 16) by
        rw [point, point, show (2 * π - 1 / 16 : ℝ) = -(1 / 16) + 2 * π by ring, Circle.exp_add,
          Circle.exp_two_pi, mul_one]]
      refine eq_on_band hφ hJ₀ hoo (q := (s₂, 2 * π - 1 / 16)) ?_ m₀
      refine ⟨(s₂, (2 * π - 1 / 8) / (2 * π - 1 / 16)), ⟨trivial, ?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith) (by linarith)
      · rw [div_lt_one (by linarith)]; linarith
      · refine Prod.ext rfl ?_
        show (1 - _) * max 0 (Real.sin s₂) + _ * (2 * π + min 0 (Real.sin s₂)) = 2 * π - 1 / 16
        rw [he₂, max_eq_right (by norm_num), min_eq_left (by norm_num), add_zero,
          sub_mul, one_mul, sub_add, ← mul_sub,
          show (1 / 16 - 2 * π : ℝ) = -(2 * π - 1 / 16) by ring, mul_neg, sub_neg_eq_add,
          div_mul_cancel₀ _ (by linarith : (2 * π - 1 / 16 : ℝ) ≠ 0)]
        ring
    have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, ZMod.val_zero, h1, h2, h3, e₀, e₁,
      e₂, e₃] at h
    linarith
  refine ⟨φ (point 0 π), φ (point (-(π / 2)) (-(1 / 2))) - φ (point 0 π), fun y hy => ?_⟩
  set t := Complex.arg (y.2 : ℂ) with ht
  set s := Complex.arg (angle y : ℂ) with hs
  have hy' : y = point s t := by
    rw [point, hs, ht, Circle.exp_arg, Circle.exp_arg, equator_angle hy.1]
  have hh : height y = Real.sin s := by rw [hy', height_point]
  have hst := Complex.neg_pi_lt_arg (y.2 : ℂ)
  have hsu := Complex.arg_le_pi (y.2 : ℂ)
  have hsl := Complex.neg_pi_lt_arg (angle y : ℂ)
  have hsr := Complex.arg_le_pi (angle y : ℂ)
  rw [← ht] at hst hsu
  rw [← hs] at hsl hsr
  have ht0 : t ≠ 0 := fun h => hy.2 (Or.inl ((mem_lowerCircle hy.1).2 (by
    rw [hy']; show Circle.exp t = 1; rw [h, Circle.exp_zero])))
  have hth : t ≠ Real.sin s := fun h => hy.2 (Or.inr ((mem_upperCircle hy.1).2 (by
    rw [hh, hy']; show Circle.exp t = _; rw [h])))
  have h2 := hsin s
  simp only [bigons, ← ht, hh]
  split_ifs with hP hN
  · have hs' : 0 < s ∧ s < π := by
      refine ⟨?_, lt_of_le_of_ne hsr fun h => ?_⟩
      · by_contra hc'
        linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc') hsl.le]
      · rw [h, Real.sin_pi] at hP
        linarith
    rw [hy', eq_on_band hφ hJp hop (q := (s, t)) ⟨(s, t / Real.sin s),
      ⟨hs', div_pos hP.1 (by linarith), (div_lt_one (by linarith)).2 hP.2⟩, by
      simp [(hP.1.trans hP.2).ne']⟩ mp]
    linarith
  · have hs' : s < 0 := by
      by_contra hc'
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hc') hsr]
    rw [hy', eq_on_band hφ hJn hon (q := (s, t)) ⟨(s, t / Real.sin s),
      ⟨⟨hsl, hs'⟩, div_pos_of_neg_of_neg hN.1 (hN.2.trans hN.1),
        (div_lt_one_of_neg (hN.2.trans hN.1)).2 hN.2⟩, by simp [(hN.2.trans hN.1).ne]⟩ mn]
    ring
  · set t' := if 0 < t then t else t + 2 * π with ht'
    have hexp : point s t' = y := by
      rw [hy', ht']
      split_ifs with h
      · rfl
      · rw [point, point, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have hlo : max 0 (Real.sin s) < t' ∧ t' < 2 * π + min 0 (Real.sin s) := by
      simp only [not_and, not_lt] at hP hN
      rw [max_lt_iff, ← sub_lt_iff_lt_add', lt_min_iff, ht']
      split_ifs with h
      · refine ⟨⟨h, lt_of_le_of_ne (hP h) hth.symm⟩, ?_, ?_⟩ <;> linarith
      · have htn : t < 0 := lt_of_le_of_ne (not_lt.1 h) ht0
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [lt_of_le_of_ne (hN htn) hth]
    have hAB : 0 < 2 * π + min 0 (Real.sin s) - max 0 (Real.sin s) := by linarith
    rw [← hexp, eq_on_band hφ hJ₀ hoo (q := (s, t')) ⟨(s, (t' - max 0 (Real.sin s)) /
        (2 * π + min 0 (Real.sin s) - max 0 (Real.sin s))),
      ⟨trivial, div_pos (by linarith) hAB, (div_lt_one hAB).2 (by linarith)⟩, by
        refine Prod.ext rfl ?_
        show (1 - _) * _ + _ * _ = t'
        field_simp
        ring⟩ m₀]
    ring

end SphereCircleFinger

end FloerAnalysis
