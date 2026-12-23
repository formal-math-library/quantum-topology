/-
Linking signs of great circles of the sphere of ℂ² under maps of degree one.
-/
import Canon.Lemmas.Manifold3.ComplexSphere.AxisWinding

/-!
# Great circles and maps of degree one

The great circle with the directions `a` and `b` is the image of
`u ↦ (a re u, b im u)`.  Its sign of linking with the circle of real points is that of
`im a * im b`.  A homeomorphism of degree one that carries two such circles onto two others
carries this sign along, multiplied by the degrees with which it acts on the two circles.

## Main results

* `Knot.TwoBridgeCover.pos_mul_im_of_degree_one`: the signs of linking of corresponding circles.
-/

open Metric Manifold3
open scoped unitInterval

noncomputable section

namespace Knot.TwoBridgeCover

/-- The plane `ℂ²`. -/
private abbrev E : Type := EuclideanSpace ℂ (Fin 2)

/-- The unit sphere of `ℂ²`. -/
private abbrev S : Type := ↥(sphere (0 : E) 1)

/-- The great circle through `(a, 0)` and `(0, b)`. -/
def greatLoop (a b : Circle) : C(Circle, S) where
  toFun u := ComplexSphere.mk ((a : ℂ) * ((u : ℂ).re : ℂ)) ((b : ℂ) * ((u : ℂ).im : ℂ)) (by
    rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      ← Complex.sq_norm_sub_sq_re (u : ℂ), Circle.norm_coe]
    ring)
  continuous_toFun := ComplexSphere.continuous_mk (by fun_prop) (by fun_prop) _

/-- The coordinates of a point of a great circle. -/
@[simp]
theorem greatLoop_zero (a b u : Circle) :
    (greatLoop a b u : E) 0 = (a : ℂ) * ((u : ℂ).re : ℂ) := rfl

/-- The second coordinate of a great circle is its direction times the imaginary part. -/
@[simp]
theorem greatLoop_one (a b u : Circle) :
    (greatLoop a b u : E) 1 = (b : ℂ) * ((u : ℂ).im : ℂ) := rfl

/-- A rotation carries a great circle to a great circle, point by point. -/
theorem rot_greatLoop (a b c d u : Circle) :
    ComplexSphere.rot c d (greatLoop a b u) = greatLoop (c * a) (d * b) u := by
  apply ComplexSphere.ext <;> simp [mul_assoc]

/-- The exchange `(z, w) ↦ (re z + i re w, im z + i im w)` of real coordinates. -/
def realExchange : S ≃ₜ S where
  toFun x := ComplexSphere.mk ⟨((x : E) 0).re, ((x : E) 1).re⟩ ⟨((x : E) 0).im, ((x : E) 1).im⟩
    (by
      have h := ComplexSphere.norm_sq_add x
      simp only [Complex.sq_norm, Complex.normSq_apply] at h ⊢
      linarith)
  invFun x := ComplexSphere.mk ⟨((x : E) 0).re, ((x : E) 1).re⟩ ⟨((x : E) 0).im, ((x : E) 1).im⟩
    (by
      have h := ComplexSphere.norm_sq_add x
      simp only [Complex.sq_norm, Complex.normSq_apply] at h ⊢
      linarith)
  left_inv x := by apply ComplexSphere.ext <;> apply Complex.ext <;> rfl
  right_inv x := by apply ComplexSphere.ext <;> apply Complex.ext <;> rfl
  continuous_toFun := by
    refine ComplexSphere.continuous_mk ?_ ?_ _
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_re.comp (ComplexSphere.continuous_coord 0)).prodMk
          (Complex.continuous_re.comp (ComplexSphere.continuous_coord 1)))
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_im.comp (ComplexSphere.continuous_coord 0)).prodMk
          (Complex.continuous_im.comp (ComplexSphere.continuous_coord 1)))
  continuous_invFun := by
    refine ComplexSphere.continuous_mk ?_ ?_ _
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_re.comp (ComplexSphere.continuous_coord 0)).prodMk
          (Complex.continuous_re.comp (ComplexSphere.continuous_coord 1)))
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_im.comp (ComplexSphere.continuous_coord 0)).prodMk
          (Complex.continuous_im.comp (ComplexSphere.continuous_coord 1)))

/-- The exchange is an involution. -/
theorem realExchange_realExchange (x : S) : realExchange (realExchange x) = x :=
  realExchange.left_inv x

/-- The exchanged real circle is the circle `w = 0`. -/
theorem realExchange_greatLoop_one (u : Circle) :
    realExchange (greatLoop 1 1 u) = ComplexSphere.mk (u : ℂ) 0 (by simp [Circle.norm_coe]) := by
  apply ComplexSphere.ext <;> apply Complex.ext <;> simp [realExchange]

/-- The second coordinate of an exchanged great circle. -/
theorem realExchange_greatLoop_snd (a b u : Circle) :
    (realExchange (greatLoop a b u) : E) 1 =
      ⟨(a : ℂ).im * (u : ℂ).re, (b : ℂ).im * (u : ℂ).im⟩ := by
  apply Complex.ext <;> simp [realExchange]

/-- An exchanged great circle avoids the circle `w = 0` if neither direction is real. -/
theorem realExchange_greatLoop_ne_zero {a b : Circle} (ha : (a : ℂ).im ≠ 0) (hb : (b : ℂ).im ≠ 0)
    (u : Circle) : (realExchange (greatLoop a b u) : E) 1 ≠ 0 := by
  rw [realExchange_greatLoop_snd]
  intro h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [Complex.zero_re, Complex.zero_im, mul_eq_zero, ha, hb, false_or] at h0 h1
  exact Circle.coe_ne_zero u (Complex.ext h0 h1)

/-- The winding of an exchanged great circle around `w = 0` is the sign of `im a * im b`. -/
theorem degree_sndDirection_greatLoop {a b : Circle} (ha : (a : ℂ).im ≠ 0)
    (hb : (b : ℂ).im ≠ 0) :
    Circle.degree (ComplexSphere.sndDirection ((realExchange : C(S, S)).comp (greatLoop a b))
      (realExchange_greatLoop_ne_zero ha hb)) =
      if 0 < (a : ℂ).im * (b : ℂ).im then 1 else -1 := by
  set x := (a : ℂ).im
  set y := (b : ℂ).im
  set e : ℤ := if 0 < x * y then 1 else -1 with he
  set τ : Circle := if 0 < x then 1 else Circle.exp Real.pi with hτ
  have hxy : x * y ≠ 0 := mul_ne_zero ha hb
  -- the map `u ↦ τ u ^ e`
  let f : C(Circle, Circle) := ⟨fun u => τ * u ^ e, by fun_prop⟩
  have hf : ∀ u : Circle,
      (f u : ℂ) = ⟨x / |x| * (u : ℂ).re, y / |y| * (u : ℂ).im⟩ := by
    intro u
    rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2 <;>
      simp [f, e, τ, not_lt.2 h1.le, not_lt.2 h2.le, abs_of_neg, abs_of_pos, h1, h2, mul_pos_of_neg_of_neg,
        ha, hb, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.ext_iff]
  let P : I × Circle → ℂ := fun p => ⟨((1 - (p.1 : ℝ)) * |x| + p.1) * (x / |x|) * (p.2 : ℂ).re,
    ((1 - (p.1 : ℝ)) * |y| + p.1) * (y / |y|) * (p.2 : ℂ).im⟩
  have hP : Continuous P := Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
    Continuous fun p : I × Circle => (((1 - (p.1 : ℝ)) * |x| + p.1) * (x / |x|) * (p.2 : ℂ).re,
      ((1 - (p.1 : ℝ)) * |y| + p.1) * (y / |y|) * (p.2 : ℂ).im))
  have hP0 : ∀ p, P p ≠ 0 := fun ⟨t, u⟩ h => by
    have hpos : ∀ z : ℝ, z ≠ 0 → ((1 - (t : ℝ)) * |z| + t) * (z / |z|) ≠ 0 := fun z hz => by
      refine mul_ne_zero (ne_of_gt ?_) (div_ne_zero hz (abs_ne_zero.2 hz))
      rcases t.2.1.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using hz
      · have := t.2.2
        have : 0 ≤ (1 - (t : ℝ)) * |z| := mul_nonneg (by linarith) (abs_nonneg z)
        linarith
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [P, Complex.zero_re, Complex.zero_im] at h0 h1
    exact Circle.coe_ne_zero u (Complex.ext ((mul_eq_zero.1 h0).resolve_left (hpos x ha))
      ((mul_eq_zero.1 h1).resolve_left (hpos y hb)))
  have hzero : ∀ u, P (0, u) = (realExchange (greatLoop a b u) : E) 1 := fun u => by
    rw [realExchange_greatLoop_snd]
    apply Complex.ext <;>
      simp [P, x, y, mul_div_cancel₀ _ (abs_ne_zero.2 ha), mul_div_cancel₀ _ (abs_ne_zero.2 hb)]
  have hone : ∀ u : Circle, P (1, u) = (f u : ℂ) := fun u => by
    rw [hf]
    apply Complex.ext <;> simp [P]
  have hdeg : Circle.degree f = e := by
    have h : f = (⟨fun u => τ * u, by fun_prop⟩ : C(Circle, Circle)).comp
        ⟨fun z : Circle => z ^ e, continuous_zpow e⟩ := rfl
    have h1 : Circle.degree (⟨fun u => τ * u, by fun_prop⟩ : C(Circle, Circle)) = 1 :=
      Circle.degree_eq_of_lift (F := fun t => Complex.arg τ + t) (by fun_prop)
        (fun t => by simp [Circle.exp_add]) (t := 0) (by ring)
    rw [h, Circle.degree_comp, h1, Circle.degree_zpow, one_mul]
  rw [← hdeg]
  refine Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p => ComplexSphere.unitDirection (P p)
    continuous_toFun := continuous_iff_continuousAt.2 fun p =>
      ComplexSphere.continuousAt_unitDirection_comp hP (hP0 p)
    map_zero_left := fun u => by rw [hzero]; rfl
    map_one_left := fun u => ?_ }⟩
  rw [hone]
  exact Circle.ext (by
    conv_rhs => rw [← ComplexSphere.norm_mul_unitDirection (f u : ℂ), Circle.norm_coe,
      Complex.ofReal_one, one_mul])

/-- A point lies on the real great circle exactly when its exchange has second coordinate
zero. -/
theorem mem_range_greatLoop_one_iff (x : S) :
    x ∈ Set.range (greatLoop 1 1) ↔ (realExchange x : E) 1 = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [realExchange_greatLoop_one]
    rfl
  · intro h
    have hn : ‖(realExchange x : E) 0‖ = 1 := by
      have h' := ComplexSphere.norm_sq_add (realExchange x)
      rw [h, norm_zero, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h'
      exact h'.resolve_right (by linarith [norm_nonneg ((realExchange x : E) 0)])
    obtain ⟨v, hv⟩ : ∃ v : Circle, (v : ℂ) = (realExchange x : E) 0 :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
    refine ⟨v, realExchange.injective ?_⟩
    rw [realExchange_greatLoop_one]
    exact ComplexSphere.ext hv h.symm

/-- **Linking signs under a homeomorphism of degree one.**  Let `H` have degree one and carry the
real great circle exactly onto the one with directions `c, d`, acting by `b₀`, and the one with
directions `a, b` onto the one with directions `a', b'`, acting by `b₁`.  Then the product of the
degrees of `b₀`, `b₁` and of the two linking signs is positive. -/
theorem pos_mul_im_of_degree_one (H : S ≃ₜ S) (hH : ComplexSphere.degree (H : C(S, S)) = 1)
    {a b a' b' c d : Circle} (b₀ b₁ : C(Circle, Circle))
    (hiff : ∀ x, H x ∈ Set.range (greatLoop c d) ↔ x ∈ Set.range (greatLoop 1 1))
    (h₀ : ∀ u, H (greatLoop 1 1 u) = greatLoop c d (b₀ u))
    (h₁ : ∀ u, H (greatLoop a b u) = greatLoop a' b' (b₁ u))
    (ha : (a : ℂ).im ≠ 0) (hb : (b : ℂ).im ≠ 0)
    (ha' : ((c⁻¹ * a' : Circle) : ℂ).im ≠ 0) (hb' : ((d⁻¹ * b' : Circle) : ℂ).im ≠ 0) :
    0 < (Circle.degree b₀ * Circle.degree b₁ : ℝ) * ((a : ℂ).im * (b : ℂ).im) *
      (((c⁻¹ * a' : Circle) : ℂ).im * ((d⁻¹ * b' : Circle) : ℂ).im) := by
  set R := ComplexSphere.rot c⁻¹ d⁻¹ with hR
  let H' : C(S, S) := (realExchange : C(S, S)).comp
    ((R : C(S, S)).comp ((H : C(S, S)).comp (realExchange : C(S, S))))
  have hR' : ∀ x, R x ∈ Set.range (greatLoop 1 1) ↔ x ∈ Set.range (greatLoop c d) := fun x => by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, R.injective ?_⟩
      rw [hR, rot_greatLoop, inv_mul_cancel, inv_mul_cancel]
      exact hu
    · rintro ⟨u, rfl⟩
      exact ⟨u, by rw [hR, rot_greatLoop, inv_mul_cancel, inv_mul_cancel]⟩
  have hiff' : ∀ x : S, (H' x : E) 1 = 0 ↔ (x : E) 1 = 0 := fun x => by
    show (realExchange (R (H (realExchange x))) : E) 1 = 0 ↔ _
    rw [← mem_range_greatLoop_one_iff, hR', hiff, mem_range_greatLoop_one_iff,
      realExchange_realExchange]
  have hg : ∀ u : Circle,
      (H' (ComplexSphere.mk (u : ℂ) 0 (by simp [Circle.norm_coe])) : E) 0 = (b₀ u : ℂ) := by
    intro u
    show (realExchange (R (H (realExchange _))) : E) 0 = _
    rw [← realExchange_greatLoop_one, realExchange_realExchange, h₀, hR, rot_greatLoop,
      inv_mul_cancel, inv_mul_cancel, realExchange_greatLoop_one]
    rfl
  obtain ⟨k, hk, hwind⟩ := ComplexSphere.exists_degree_eq_mul H' hiff' b₀ hg
  have hdeg : ComplexSphere.degree H' = 1 := by
    simp only [H', ComplexSphere.degree_comp, hH, ComplexSphere.degree_rot, hR]
    rcases ComplexSphere.degree_homeomorph realExchange with h | h <;> rw [h] <;> norm_num
  rw [hdeg] at hk
  have h2 := hwind ((realExchange : C(S, S)).comp (greatLoop a b))
    (realExchange_greatLoop_ne_zero ha hb)
  have hcomp : ∀ h, Circle.degree (ComplexSphere.sndDirection
        (H'.comp ((realExchange : C(S, S)).comp (greatLoop a b))) h) =
      Circle.degree (ComplexSphere.sndDirection ((realExchange : C(S, S)).comp
        (greatLoop (c⁻¹ * a') (d⁻¹ * b'))) (realExchange_greatLoop_ne_zero ha' hb')) *
        Circle.degree b₁ := fun h => by
    rw [← Circle.degree_comp]
    congr 1
    ext u : 1
    show ComplexSphere.unitDirection ((H' (realExchange (greatLoop a b u)) : E) 1) = _
    show ComplexSphere.unitDirection
      ((realExchange (R (H (realExchange (realExchange (greatLoop a b u))))) : E) 1) = _
    rw [realExchange_realExchange, h₁, hR, rot_greatLoop]
    rfl
  rw [hcomp, degree_sndDirection_greatLoop ha hb, degree_sndDirection_greatLoop ha' hb'] at h2
  have hx := mul_ne_zero ha hb
  have hy := mul_ne_zero ha' hb'
  generalize (a : ℂ).im * (b : ℂ).im = X at h2 hx ⊢
  generalize ((c⁻¹ * a' : Circle) : ℂ).im * ((d⁻¹ * b' : Circle) : ℂ).im = Y at h2 hy ⊢
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hk.symm with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
    rw [e1] at h2 <;> rw [e0] <;>
    rcases lt_or_gt_of_ne hx with p | p <;> rcases lt_or_gt_of_ne hy with q | q <;>
    simp only [p, q, not_lt.2 p.le, not_lt.2 q.le, if_true, if_false] at h2 <;>
    · obtain e | e : Circle.degree b₁ = 1 ∨ Circle.degree b₁ = -1 := by omega
      all_goals rw [e] at h2 ⊢
      all_goals first | omega | (push_cast; nlinarith [p, q])

end Knot.TwoBridgeCover
