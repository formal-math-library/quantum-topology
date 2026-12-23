/-
The great circles over the fixed curves of the conjugation of a lens space.
-/
import Canon.Lemmas.TwoBridgeCover.GreatCircles
import Canon.Lemmas.TwoBridgeCover.LensTubes

/-!
# The great circles over the fixed curves of the conjugation

Let `η = exp (π i / p)` and let `m` be odd.  The great circle of index `j` has the directions
`η ^ j` and `η ^ (m j)`.  The points whose class in the lens space `L(p, m)` is fixed by the
conjugation are those of these circles, and two points of one circle with the same class are
equal or opposite.

## Main results

* `Knot.TwoBridgeCover.mem_range_levelLoop_iff`: the equation of the circle of an index.
* `Knot.TwoBridgeCover.eq_or_eq_mul_exp_pi_of_mk_eq`: the points of one circle with one class.
-/

open Metric Manifold3
open scoped ComplexConjugate Real

noncomputable section

namespace Knot.TwoBridgeCover

/-- The unit sphere of `ℂ²`. -/
private abbrev S : Type := ↥(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)

/-- The great circle of index `j`. -/
def levelLoop (p : ℕ) (m j : ℤ) : C(Circle, S) :=
  greatLoop (Circle.exp (π / p) ^ j) (Circle.exp (π / p) ^ (m * j))

/-- The circle of index zero is that of the real points. -/
theorem levelLoop_index_zero (p : ℕ) (m : ℤ) : levelLoop p m 0 = greatLoop 1 1 := by
  rw [levelLoop, mul_zero, zpow_zero]

/-- A half rotation shifts the index. -/
theorem halfRot_levelLoop (p : ℕ) (m i j : ℤ) (u : Circle) :
    halfRot p m i (levelLoop p m j u) = levelLoop p m (i + j) u := by
  rw [halfRot, levelLoop, levelLoop, rot_greatLoop, mul_add, zpow_add, zpow_add]

/-- The conjugation changes the sign of the index. -/
theorem conjBoth_levelLoop (p : ℕ) (m j : ℤ) (u : Circle) :
    conjBoth (levelLoop p m j u) = levelLoop p m (-j) u := by
  apply ComplexSphere.ext <;>
    simp only [levelLoop, conjBoth_zero, conjBoth_one, greatLoop_zero, greatLoop_one, map_mul,
      ← Circle.coe_inv_eq_conj, Complex.conj_ofReal, mul_neg, zpow_neg]

/-- A great circle is run injectively. -/
theorem greatLoop_injective (a b : Circle) : Function.Injective (greatLoop a b) := fun u v h => by
  have h0 := congrArg (fun x : S => (x : EuclideanSpace ℂ (Fin 2)) 0) h
  have h1 := congrArg (fun x : S => (x : EuclideanSpace ℂ (Fin 2)) 1) h
  simp only [greatLoop_zero, greatLoop_one] at h0 h1
  exact Circle.ext (Complex.ext
    (Complex.ofReal_inj.1 (mul_left_cancel₀ (Circle.coe_ne_zero a) h0))
    (Complex.ofReal_inj.1 (mul_left_cancel₀ (Circle.coe_ne_zero b) h1)))

/-- The points of the circle of index `j` are those that the conjugation, followed by the half
rotation of index `2 j`, fixes. -/
theorem mem_range_levelLoop_iff (p : ℕ) (m j : ℤ) (x : S) :
    x ∈ Set.range (levelLoop p m j) ↔ halfRot p m (2 * j) (conjBoth x) = x := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [conjBoth_levelLoop, halfRot_levelLoop, show 2 * j + -j = j by ring]
  · intro h
    have hy : conjBoth (halfRot p m (-j) x) = halfRot p m (-j) x := by
      conv_rhs => rw [← h]
      rw [conjBoth_halfRot, halfRot_halfRot, neg_neg, show -j + 2 * j = j by ring]
    generalize hydef : halfRot p m (-j) x = y at hy
    have hy0 := congrArg (fun x : S => (x : EuclideanSpace ℂ (Fin 2)) 0) hy
    have hy1 := congrArg (fun x : S => (x : EuclideanSpace ℂ (Fin 2)) 1) hy
    simp only [conjBoth_zero, conjBoth_one, Complex.conj_eq_iff_im] at hy0 hy1
    have hn : ((y : EuclideanSpace ℂ (Fin 2)) 0).re ^ 2 +
        ((y : EuclideanSpace ℂ (Fin 2)) 1).re ^ 2 = 1 := by
      have h' := ComplexSphere.norm_sq_add y
      simp only [Complex.sq_norm, Complex.normSq_apply, hy0, hy1] at h'
      linarith
    obtain ⟨u, hur, hui⟩ : ∃ u : Circle, (u : ℂ).re = ((y : EuclideanSpace ℂ (Fin 2)) 0).re ∧
        (u : ℂ).im = ((y : EuclideanSpace ℂ (Fin 2)) 1).re :=
      ⟨⟨⟨((y : EuclideanSpace ℂ (Fin 2)) 0).re, ((y : EuclideanSpace ℂ (Fin 2)) 1).re⟩,
        mem_sphere_zero_iff_norm.2 (by
          rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]; exact hn)⟩, rfl, rfl⟩
    refine ⟨u, (halfRot p m (-j)).injective ?_⟩
    rw [halfRot_levelLoop, neg_add_cancel, hydef, levelLoop_index_zero]
    apply ComplexSphere.ext <;> apply Complex.ext <;> simp [hur, hui, hy0, hy1]

/-- The imaginary part of a power of `η`. -/
theorem exp_pi_div_zpow_im (p : ℕ) (z : ℤ) :
    ((Circle.exp (π / p) ^ z : Circle) : ℂ).im = Real.sin (π * z / p) := by
  rw [← Circle.exp_intCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  congr 1
  ring

/-- A power of `η` that is `± 1`. -/
theorem exp_pi_div_zpow_mul_natCast {p : ℕ} (hp : 0 < p) (l : ℤ) :
    Circle.exp (π / p) ^ ((p : ℤ) * l) = Circle.exp π ^ l := by
  rw [zpow_mul, zpow_natCast]
  congr 1
  rw [← zpow_natCast, ← Circle.exp_intCast_mul]
  congr 1
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

/-- The two parameters of one point on circles of two indices differ by a power of `-1`. -/
theorem exists_eq_mul_of_levelLoop_eq {p : ℕ} (hp : 0 < p) {m : ℤ} (hm : Odd m)
    (hpm : IsCoprime (p : ℤ) m) {i j : ℤ} {u v : Circle}
    (h : levelLoop p m i u = levelLoop p m j v) :
    ∃ l : ℤ, i = j + p * l ∧ v = Circle.exp π ^ l * u := by
  have hη := isPrimitiveRoot_exp_pi_div hp
  have h' : levelLoop p m (i - j) u = levelLoop p m 0 v := by
    have := congrArg (halfRot p m (-j)) h
    rwa [halfRot_levelLoop, halfRot_levelLoop, neg_add_cancel, neg_add_eq_sub] at this
  set d := i - j with hd
  have h0 := congrArg (fun x : S => (x : EuclideanSpace ℂ (Fin 2)) 0) h'
  have h1 := congrArg (fun x : S => (x : EuclideanSpace ℂ (Fin 2)) 1) h'
  simp only [levelLoop, greatLoop_zero, greatLoop_one, mul_zero, zpow_zero, Circle.coe_one,
    one_mul] at h0 h1
  have key : ∀ {a b : ℝ} {z : ℤ}, a ≠ 0 →
      ((Circle.exp (π / p) ^ z : Circle) : ℂ) * (a : ℂ) = (b : ℂ) → (p : ℤ) ∣ z := by
    intro a b z ha hab
    have him := congrArg Complex.im hab
    rw [Complex.im_mul_ofReal, Complex.ofReal_im, exp_pi_div_zpow_im, mul_eq_zero,
      or_iff_left ha, Real.sin_eq_zero_iff] at him
    obtain ⟨n, hn⟩ := him
    refine ⟨n, ?_⟩
    have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have h' : (z : ℝ) = p * n := by
      field_simp at hn
      nlinarith [Real.pi_pos]
    exact_mod_cast h'
  obtain ⟨l, hl⟩ : (p : ℤ) ∣ d := by
    rcases eq_or_ne (u : ℂ).re 0 with hr | hr
    · have hi : (u : ℂ).im ≠ 0 := fun hi => Circle.coe_ne_zero u (Complex.ext hr hi)
      exact hpm.dvd_of_dvd_mul_left (key hi h1)
    · exact key hr h0
  refine ⟨l, by linarith, ?_⟩
  have hml : Circle.exp π ^ (m * l) = Circle.exp π ^ l := by
    obtain ⟨c, rfl⟩ := hm
    rw [show (2 * c + 1) * l = 2 * (c * l) + l by ring, zpow_add, zpow_mul,
      show Circle.exp π ^ (2 : ℤ) = 1 by
        rw [← Circle.exp_intCast_mul]; push_cast; exact Circle.exp_two_pi,
      one_zpow, one_mul]
  rw [hl, exp_pi_div_zpow_mul_natCast hp] at h0
  rw [hl, show m * ((p : ℤ) * l) = p * (m * l) by ring, exp_pi_div_zpow_mul_natCast hp, hml] at h1
  have hs : ((Circle.exp π ^ l : Circle) : ℂ).im = 0 := by
    rw [← Circle.exp_intCast_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_int_mul_pi]
  have h0' := congrArg Complex.re h0
  have h1' := congrArg Complex.re h1
  simp only [Complex.mul_re, hs, Complex.ofReal_re, zero_mul, sub_zero] at h0' h1'
  apply Circle.ext
  apply Complex.ext <;>
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im, hs, zero_mul, sub_zero, add_zero,
      h0', h1']

/-- The classes of `L(p, m)` are the orbits of the even half rotations of any exponent congruent
to `m`. -/
theorem mk_eq_mk_iff_exists_halfRot_of_modEq {p : ℕ} {m m' : ℤ} (hp : 0 < p)
    (h : m' ≡ m [ZMOD p]) (x y : S) :
    LensSpace.mk p m x = LensSpace.mk p m y ↔ ∃ k : ℤ, halfRot p m' (2 * k) x = y := by
  have hη := isPrimitiveRoot_exp_pi_div hp
  refine (mk_eq_mk_iff_exists_halfRot p m x y).trans (exists_congr fun k => ?_)
  suffices h : halfRot p m' (2 * k) = halfRot p m (2 * k) by rw [h]
  obtain ⟨c, hc⟩ := Int.modEq_iff_add_fac.1 h
  rw [halfRot, halfRot, hc, show (m' + p * c) * (2 * k) =
      m' * (2 * k) + ((2 * p : ℕ) : ℤ) * (c * k) by push_cast; ring, zpow_add, zpow_mul _
      ((2 * p : ℕ) : ℤ), zpow_natCast, hη.pow_eq_one, one_zpow, mul_one]

/-- The classes of the points of a circle are fixed by the conjugation. -/
theorem mk_conjBoth_levelLoop {p : ℕ} {m m' : ℤ} (hp : 0 < p) (h : m' ≡ m [ZMOD p]) (j : ℤ)
    (u : Circle) :
    LensSpace.mk p m (conjBoth (levelLoop p m' j u)) = LensSpace.mk p m (levelLoop p m' j u) :=
  (mk_eq_mk_iff_exists_halfRot_of_modEq hp h _ _).2
    ⟨j, (mem_range_levelLoop_iff p m' j _).1 ⟨u, rfl⟩⟩

/-- Two points of one circle with one class are equal or opposite. -/
theorem eq_or_eq_mul_exp_pi_of_mk_eq {p : ℕ} (hp : 0 < p) {m m' : ℤ} (hm : Odd m')
    (hpm : IsCoprime (p : ℤ) m') (h : m' ≡ m [ZMOD p]) {j : ℤ} {u v : Circle}
    (he : LensSpace.mk p m (levelLoop p m' j u) = LensSpace.mk p m (levelLoop p m' j v)) :
    ∃ l : ℤ, v = Circle.exp π ^ l * u := by
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff_exists_halfRot_of_modEq hp h _ _).1 he
  rw [halfRot_levelLoop] at hk
  obtain ⟨l, -, hl⟩ := exists_eq_mul_of_levelLoop_eq hp hm hpm hk
  exact ⟨l, hl⟩

end Knot.TwoBridgeCover
