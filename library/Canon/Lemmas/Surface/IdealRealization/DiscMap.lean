/-
The straight map of a space glued from ideal triangles with named vertices into the plane.
-/
import Canon.Lemmas.Surface.FlipSide
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# The straight map of a glued space of ideal triangles into the disc

Let `side : F → Fin 3 → E` label the sides of a family of ideal triangles, let `vert` name their
missing vertices by the elements of a set `C` of cusps, compatibly with the gluing
(`Surface.IdealRealization.IsVertexLabelling`), and let `u : C → ℂ` place the cusps in the plane.
The *straight map* sends the point of the triangle `f` with barycentric coordinates `x` to the
point `∑ k, x k • u (vert f k)` of the plane: every triangle goes affinely onto the triangle
spanned by the places of its three cusps.

When the cusps are placed on the unit circle, the straight map takes its values in the open unit
disc and tends to `u v` along the neighbourhoods of the cusp `v`.  When moreover every triangle
is placed counterclockwise and any two triangles are separated by the line through a side of one
of them, the straight map is injective: the glued space is drawn in the disc, with its cusps on
the boundary circle.

## Main definitions and statements

* `Surface.IdealRealization.cross`: the cross product of two vectors of the plane.
* `Surface.IdealRealization.IsVertexLabelling.discMap`: the straight map.
* `Surface.IdealRealization.IsVertexLabelling.continuous_discMap`,
  `norm_discMap_lt_one`, `tendsto_discMap_cusp`, `injective_discMap`: its properties.
-/

open Filter Topology

namespace Surface

namespace IdealRealization

/-- The cross product of two vectors of the plane: the determinant of the pair `(w, z)`.  It is
positive exactly when `z` points to the left of `w`. -/
def cross (w z : ℂ) : ℝ :=
  w.re * z.im - w.im * z.re

/-- The cross product of a vector of the plane with itself is zero. -/
theorem cross_self (w : ℂ) : cross w w = 0 := by
  unfold cross
  ring

/-- The cross product of a vector of the plane with the zero vector is zero. -/
theorem cross_zero_right (w : ℂ) : cross w 0 = 0 := by
  simp [cross]

/-- The cross product of the zero vector with a vector of the plane is zero. -/
theorem cross_zero_left (z : ℂ) : cross 0 z = 0 := by
  simp [cross]

/-- The cross product is additive in its second argument. -/
theorem cross_add_right (w z z' : ℂ) : cross w (z + z') = cross w z + cross w z' := by
  simp only [cross, Complex.add_re, Complex.add_im]
  ring

/-- The cross product is homogeneous in its second argument, for real factors. -/
theorem cross_ofReal_mul_right (w : ℂ) (r : ℝ) (z : ℂ) : cross w (r * z) = r * cross w z := by
  simp only [cross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- The sum of three terms indexed by `Fin 3`, written cyclically from any index. -/
theorem sum_cyclic_complex (g : Fin 3 → ℂ) (k : Fin 3) :
    ∑ i, g i = g k + g (k + 1) + g (k + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp <;> ring

namespace IsVertexLabelling

variable {F E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- The *straight map* of the glued space into the plane, for a placing `u` of the cusps: the
point of the triangle `f` with the barycentric coordinates `x` goes to `∑ k, x k • u (vert f k)`.
Glued sides have the same ends, so the map is well defined. -/
noncomputable def discMap (h : IsVertexLabelling side vert) (u : C → ℂ) :
    IdealRealization side → ℂ :=
  lift (fun f x => ∑ k : Fin 3, (((x : Fin 3 → ℝ) k : ℝ) : ℂ) * u (vert f k)) (by
    rintro ⟨p, x⟩ ⟨q, y⟩ ⟨k, l, hne, hs, hx, hy, h1, h2⟩
    obtain ⟨e1, e2⟩ := h.eq_of_side_eq p q k l hne hs
    simp only at hx hy h1 h2 ⊢
    rw [sum_cyclic_complex _ k, sum_cyclic_complex _ l, hx, hy, h1, h2, e1, e2]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact add_comm _ _)

/-- The straight map on the triangle `f`. -/
theorem discMap_mk (h : IsVertexLabelling side vert) (u : C → ℂ) (f : F) (x : idealTriangle) :
    h.discMap u (IdealRealization.mk side f x) =
      ∑ k : Fin 3, (((x : Fin 3 → ℝ) k : ℝ) : ℂ) * u (vert f k) :=
  rfl

/-- The straight map is continuous. -/
theorem continuous_discMap (h : IsVertexLabelling side vert) (u : C → ℂ) :
    Continuous (h.discMap u) := by
  refine continuous_lift _ fun f => continuous_finsetSum _ fun k _ => ?_
  exact (Complex.continuous_ofReal.comp ((continuous_apply k).comp continuous_subtype_val)).mul
    continuous_const

/-- The barycentric coordinates of a point of the ideal triangle add up to `1`, as complex
numbers. -/
theorem sum_coe_eq_one (x : idealTriangle) :
    ∑ k : Fin 3, (((x : Fin 3 → ℝ) k : ℝ) : ℂ) = 1 := by
  have hsum : ∑ k : Fin 3, (x : Fin 3 → ℝ) k = 1 := x.2.1.2
  rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- The straight map measured from a point `a` of the plane: a combination of the places of the
three cusps measured from `a`. -/
theorem discMap_mk_sub (h : IsVertexLabelling side vert) (u : C → ℂ) (f : F) (x : idealTriangle)
    (a : ℂ) :
    h.discMap u (IdealRealization.mk side f x) - a =
      ∑ k : Fin 3, (((x : Fin 3 → ℝ) k : ℝ) : ℂ) * (u (vert f k) - a) := by
  rw [discMap_mk]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_coe_eq_one, one_mul]

/-- The cross product of a vector with the straight map measured from a point. -/
theorem cross_discMap_mk_sub (h : IsVertexLabelling side vert) (u : C → ℂ) (f : F)
    (x : idealTriangle) (w a : ℂ) :
    cross w (h.discMap u (IdealRealization.mk side f x) - a) =
      ∑ k : Fin 3, (x : Fin 3 → ℝ) k * cross w (u (vert f k) - a) := by
  rw [discMap_mk_sub, Fin.sum_univ_three, Fin.sum_univ_three, cross_add_right, cross_add_right,
    cross_ofReal_mul_right, cross_ofReal_mul_right, cross_ofReal_mul_right]

/-- **The straight map is close to a cusp where the height at that cusp is close to `1`.**  When
the cusps are placed on the unit circle, the distance from the image of a point to the place of
the cusp `v` is at most twice the defect of the height at `v`. -/
theorem norm_discMap_sub_le (h : IsVertexLabelling side vert) {u : C → ℂ}
    (hu : ∀ c, ‖u c‖ = 1) (v : C) (z : IdealRealization side) :
    ‖h.discMap u z - u v‖ ≤ 2 * (1 - h.cuspHeight v z) := by
  classical
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [discMap_mk_sub, cuspHeight_mk]
  have hsum : ∑ k : Fin 3, (x : Fin 3 → ℝ) k = 1 := x.2.1.2
  have key : ∀ k : Fin 3, ‖(((x : Fin 3 → ℝ) k : ℝ) : ℂ) * (u (vert f k) - u v)‖ ≤
      2 * ((x : Fin 3 → ℝ) k - if vert f k = v then (x : Fin 3 → ℝ) k else 0) := by
    intro k
    have hk := idealTriangle_nonneg x.2 k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk]
    split_ifs with e
    · rw [e, sub_self, norm_zero]
      simp
    · have hle : ‖u (vert f k) - u v‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [hu, hu]
        norm_num
      nlinarith
  calc ‖∑ k : Fin 3, (((x : Fin 3 → ℝ) k : ℝ) : ℂ) * (u (vert f k) - u v)‖
      ≤ ∑ k : Fin 3, ‖(((x : Fin 3 → ℝ) k : ℝ) : ℂ) * (u (vert f k) - u v)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin 3, 2 * ((x : Fin 3 → ℝ) k - if vert f k = v then (x : Fin 3 → ℝ) k else 0) :=
      Finset.sum_le_sum fun k _ => key k
    _ = 2 * (1 - ∑ k : Fin 3, if vert f k = v then (x : Fin 3 → ℝ) k else 0) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum]

/-- **The straight map runs into the place of a cusp along its neighbourhoods**, when the cusps
are placed on the unit circle. -/
theorem tendsto_discMap_cusp (h : IsVertexLabelling side vert) {u : C → ℂ}
    (hu : ∀ c, ‖u c‖ = 1) (v : C) : Tendsto (h.discMap u) (h.cusp v) (𝓝 (u v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun z => 2 * (1 - h.cuspHeight v z)) (h.cusp v) (𝓝 (2 * (1 - 1))) :=
    (tendsto_const_nhds.sub (tendsto_comap (f := h.cuspHeight v) (x := 𝓝 1))).const_mul 2
  rw [sub_self, mul_zero] at h1
  exact squeeze_zero (fun z => norm_nonneg _) (fun z => h.norm_discMap_sub_le hu v z) h1

/-- **The straight map takes its values in the open unit disc**, when the cusps are placed on
the unit circle and the three cusps of every triangle at three different places: the distance
from the origin is given by
`1 - ‖z‖ ^ 2 = ∑ x j * x k * ‖u j - u k‖ ^ 2`, the sum over the three pairs of vertices. -/
theorem norm_discMap_lt_one (h : IsVertexLabelling side vert) {u : C → ℂ}
    (hu : ∀ c, ‖u c‖ = 1) (hinj : ∀ f, Function.Injective fun k => u (vert f k))
    (z : IdealRealization side) : ‖h.discMap u z‖ < 1 := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [discMap_mk, Fin.sum_univ_three]
  have hsum : (x : Fin 3 → ℝ) 0 + (x : Fin 3 → ℝ) 1 + (x : Fin 3 → ℝ) 2 = 1 := by
    have := x.2.1.2
    rwa [Fin.sum_univ_three] at this
  have h0 := idealTriangle_nonneg x.2 0
  have h1 := idealTriangle_nonneg x.2 1
  have h2 := idealTriangle_nonneg x.2 2
  have l0 := idealTriangle_lt_one x.2 0
  have l1 := idealTriangle_lt_one x.2 1
  have l2 := idealTriangle_lt_one x.2 2
  have n : ∀ k : Fin 3, (u (vert f k)).re ^ 2 + (u (vert f k)).im ^ 2 = 1 := fun k => by
    have := hu (vert f k)
    rw [← Complex.sq_norm_sub_sq_re] 
    nlinarith [Complex.abs_re_le_norm (u (vert f k)), this]
  have d : ∀ j k : Fin 3, j ≠ k →
      0 < ((u (vert f j)).re - (u (vert f k)).re) ^ 2 +
        ((u (vert f j)).im - (u (vert f k)).im) ^ 2 := by
    intro j k hjk
    have hne : u (vert f j) ≠ u (vert f k) := fun e => hjk (hinj f e)
    by_contra hcon
    have hz : ((u (vert f j)).re - (u (vert f k)).re) ^ 2 +
        ((u (vert f j)).im - (u (vert f k)).im) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hcon) (by positivity)
    have hre : (u (vert f j)).re - (u (vert f k)).re = 0 := by nlinarith
    have him : (u (vert f j)).im - (u (vert f k)).im = 0 := by nlinarith
    exact hne (Complex.ext (sub_eq_zero.mp hre) (sub_eq_zero.mp him))
  set x0 := (x : Fin 3 → ℝ) 0
  set x1 := (x : Fin 3 → ℝ) 1
  set x2 := (x : Fin 3 → ℝ) 2
  set a0 := (u (vert f 0)).re
  set b0 := (u (vert f 0)).im
  set a1 := (u (vert f 1)).re
  set b1 := (u (vert f 1)).im
  set a2 := (u (vert f 2)).re
  set b2 := (u (vert f 2)).im
  have hsq : ‖(x0 : ℂ) * u (vert f 0) + (x1 : ℂ) * u (vert f 1) + (x2 : ℂ) * u (vert f 2)‖ ^ 2 =
      (x0 * a0 + x1 * a1 + x2 * a2) ^ 2 + (x0 * b0 + x1 * b1 + x2 * b2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have key : 1 - ((x0 * a0 + x1 * a1 + x2 * a2) ^ 2 + (x0 * b0 + x1 * b1 + x2 * b2) ^ 2) =
      x0 * x1 * ((a0 - a1) ^ 2 + (b0 - b1) ^ 2) + x0 * x2 * ((a0 - a2) ^ 2 + (b0 - b2) ^ 2) +
        x1 * x2 * ((a1 - a2) ^ 2 + (b1 - b2) ^ 2) := by
    have e0 := n 0
    have e1 := n 1
    have e2 := n 2
    linear_combination (-(x0 + x1 + x2 + 1)) * hsum - (x0 ^ 2 + x0 * x1 + x0 * x2) * e0 -
      (x1 ^ 2 + x0 * x1 + x1 * x2) * e1 - (x2 ^ 2 + x0 * x2 + x1 * x2) * e2
  have d01 := d 0 1 (by decide)
  have d02 := d 0 2 (by decide)
  have d12 := d 1 2 (by decide)
  have hpos : 0 < x0 * x1 * ((a0 - a1) ^ 2 + (b0 - b1) ^ 2) +
      x0 * x2 * ((a0 - a2) ^ 2 + (b0 - b2) ^ 2) + x1 * x2 * ((a1 - a2) ^ 2 + (b1 - b2) ^ 2) := by
    have t01 := mul_nonneg (mul_nonneg h0 h1) d01.le
    have t02 := mul_nonneg (mul_nonneg h0 h2) d02.le
    have t12 := mul_nonneg (mul_nonneg h1 h2) d12.le
    by_contra hcon
    have z01 : x0 * x1 * ((a0 - a1) ^ 2 + (b0 - b1) ^ 2) = 0 := by linarith
    have z02 : x0 * x2 * ((a0 - a2) ^ 2 + (b0 - b2) ^ 2) = 0 := by linarith
    have z12 : x1 * x2 * ((a1 - a2) ^ 2 + (b1 - b2) ^ 2) = 0 := by linarith
    have p01 : x0 * x1 = 0 := (mul_eq_zero.mp z01).resolve_right d01.ne'
    have p02 : x0 * x2 = 0 := (mul_eq_zero.mp z02).resolve_right d02.ne'
    have p12 : x1 * x2 = 0 := (mul_eq_zero.mp z12).resolve_right d12.ne'
    rcases mul_eq_zero.mp p01 with e | e
    · rcases mul_eq_zero.mp p12 with e' | e'
      · have : x2 = 1 := by linarith
        linarith
      · have : x1 = 1 := by linarith
        linarith
    · rcases mul_eq_zero.mp p02 with e' | e'
      · have : x2 = 1 := by linarith
        linarith
      · have : x0 = 1 := by linarith
        linarith
  have hlt : ‖(x0 : ℂ) * u (vert f 0) + (x1 : ℂ) * u (vert f 1) + (x2 : ℂ) * u (vert f 2)‖ ^ 2
      < 1 := by
    rw [hsq]
    linarith
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp hlt

/-- **The straight map is injective** when every triangle is placed counterclockwise, any two
different triangles are separated by a side of the first (the cusps of the second lie on the
right of that side or at its ends), and two sides with the same ends, in opposite orders, are
glued.  Two points with the same image lie then in one triangle, where the map is affine and
injective, or on the common side of two triangles, where they are glued. -/
theorem injective_discMap (h : IsVertexLabelling side vert) (u : C → ℂ)
    (hpos : ∀ f k, 0 < cross (u (vert f (k + 1)) - u (vert f k))
      (u (vert f (k + 2)) - u (vert f k)))
    (hsep : ∀ f g, f ≠ g → ∃ k, ∀ j,
      cross (u (vert f (k + 1)) - u (vert f k)) (u (vert g j) - u (vert f k)) ≤ 0 ∧
      (cross (u (vert f (k + 1)) - u (vert f k)) (u (vert g j) - u (vert f k)) = 0 →
        vert g j = vert f k ∨ vert g j = vert f (k + 1)))
    (hside : ∀ f g k l, vert f k = vert g (l + 1) → vert f (k + 1) = vert g l →
      side f k = side g l) :
    Function.Injective (h.discMap u) := by
  intro z z' hzz
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨g, y, rfl⟩ := exists_rep z'
  -- the cross product with a side of `f`, at a point of `f`
  have hL : ∀ k : Fin 3, cross (u (vert f (k + 1)) - u (vert f k))
      (h.discMap u (IdealRealization.mk side f x) - u (vert f k)) =
      (x : Fin 3 → ℝ) (k + 2) * cross (u (vert f (k + 1)) - u (vert f k))
        (u (vert f (k + 2)) - u (vert f k)) := by
    intro k
    rw [cross_discMap_mk_sub, sum_cyclic _ k, sub_self, cross_zero_right, cross_self]
    ring
  by_cases hfg : f = g
  · subst hfg
    have hk : ∀ k : Fin 3, (x : Fin 3 → ℝ) (k + 2) = (y : Fin 3 → ℝ) (k + 2) := by
      intro k
      have e1 := hL k
      have e2 : cross (u (vert f (k + 1)) - u (vert f k))
          (h.discMap u (IdealRealization.mk side f y) - u (vert f k)) =
          (y : Fin 3 → ℝ) (k + 2) * cross (u (vert f (k + 1)) - u (vert f k))
            (u (vert f (k + 2)) - u (vert f k)) := by
        rw [cross_discMap_mk_sub, sum_cyclic _ k, sub_self, cross_zero_right, cross_self]
        ring
      rw [hzz, e2] at e1
      exact (mul_right_cancel₀ (hpos f k).ne' e1).symm
    have : x = y := by
      apply Subtype.ext
      funext i
      have hi : i = (i + 1) + 2 := by fin_cases i <;> rfl
      rw [hi]
      exact hk (i + 1)
    rw [this]
  · obtain ⟨k, hk⟩ := hsep f g hfg
    set e := u (vert f (k + 1)) - u (vert f k) with he
    have e1 := hL k
    have e2 : cross e (h.discMap u (IdealRealization.mk side g y) - u (vert f k)) =
        ∑ j : Fin 3, (y : Fin 3 → ℝ) j * cross e (u (vert g j) - u (vert f k)) :=
      cross_discMap_mk_sub h u g y e (u (vert f k))
    rw [hzz, e2] at e1
    have hterm : ∀ j : Fin 3, (y : Fin 3 → ℝ) j * cross e (u (vert g j) - u (vert f k)) ≤ 0 :=
      fun j => mul_nonpos_of_nonneg_of_nonpos (idealTriangle_nonneg y.2 j) (hk j).1
    have hxk : 0 ≤ (x : Fin 3 → ℝ) (k + 2) * cross e (u (vert f (k + 2)) - u (vert f k)) :=
      mul_nonneg (idealTriangle_nonneg x.2 (k + 2)) (hpos f k).le
    have hsum0 : ∑ j : Fin 3, (y : Fin 3 → ℝ) j * cross e (u (vert g j) - u (vert f k)) = 0 :=
      le_antisymm (Finset.sum_nonpos fun j _ => hterm j) (e1 ▸ hxk)
    have hterm0 : ∀ j : Fin 3, (y : Fin 3 → ℝ) j * cross e (u (vert g j) - u (vert f k)) = 0 :=
      fun j => (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hterm j).mp hsum0 j (Finset.mem_univ j)
    have hx0 : (x : Fin 3 → ℝ) (k + 2) = 0 := by
      rw [hsum0] at e1
      exact (mul_eq_zero.mp e1.symm).resolve_right (hpos f k).ne'
    -- a cusp of `g` with a positive coordinate is an end of the side `k` of `f`
    have hend : ∀ j : Fin 3, (y : Fin 3 → ℝ) j ≠ 0 →
        vert g j = vert f k ∨ vert g j = vert f (k + 1) := fun j hj =>
      (hk j).2 ((mul_eq_zero.mp (hterm0 j)).resolve_left hj)
    -- some coordinate of `y` vanishes: three cusps of `g` are not among two cusps
    obtain ⟨m, hm⟩ : ∃ m : Fin 3, (y : Fin 3 → ℝ) m = 0 := by
      by_contra hcon
      push Not at hcon
      have c0 := hend 0 (hcon 0)
      have c1 := hend 1 (hcon 1)
      have c2 := hend 2 (hcon 2)
      have i01 : vert g 0 ≠ vert g 1 := fun e => absurd (h.injective g e) (by decide)
      have i02 : vert g 0 ≠ vert g 2 := fun e => absurd (h.injective g e) (by decide)
      have i12 : vert g 1 ≠ vert g 2 := fun e => absurd (h.injective g e) (by decide)
      rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2 <;>
        simp_all
    obtain ⟨l, rfl⟩ : ∃ l : Fin 3, m = l + 2 := ⟨m + 1, by fin_cases m <;> rfl⟩
    obtain ⟨yl, yl1⟩ := idealTriangle_pos_of_side y.2 hm
    have cl := hend l yl.ne'
    have cl1 := hend (l + 1) yl1.ne'
    have il : vert g l ≠ vert g (l + 1) := h.ne_add_one g l
    have hfk : vert f k ≠ vert f (k + 1) := h.ne_add_one f k
    -- the side `l` of `g` is the side `k` of `f`, in the opposite order
    have hopp : vert g l = vert f (k + 1) ∧ vert g (l + 1) = vert f k := by
      rcases cl with cl | cl <;> rcases cl1 with cl1 | cl1
      · exact absurd (cl.trans cl1.symm) il
      · exfalso
        have hp := hpos g l
        rw [cl, cl1] at hp
        exact absurd hp (not_lt.mpr (hk (l + 2)).1)
      · exact ⟨cl, cl1⟩
      · exact absurd (cl.trans cl1.symm) il
    -- the two points have the same coordinates along the common side
    have hxs := idealTriangle_sum x.2 k
    have hys := idealTriangle_sum y.2 l
    rw [hx0] at hxs
    rw [hm] at hys
    have hfx : h.discMap u (IdealRealization.mk side f x) =
        ((x : Fin 3 → ℝ) k : ℂ) * u (vert f k) +
          ((x : Fin 3 → ℝ) (k + 1) : ℂ) * u (vert f (k + 1)) := by
      rw [discMap_mk, sum_cyclic_complex _ k, hx0]
      simp
    have hgy : h.discMap u (IdealRealization.mk side g y) =
        ((y : Fin 3 → ℝ) l : ℂ) * u (vert f (k + 1)) +
          ((y : Fin 3 → ℝ) (l + 1) : ℂ) * u (vert f k) := by
      rw [discMap_mk, sum_cyclic_complex _ l, hm, hopp.1, hopp.2]
      simp
    have hne : u (vert f (k + 1)) - u (vert f k) ≠ 0 := by
      intro e0
      have := hpos f k
      rw [e0, cross_zero_left] at this
      exact lt_irrefl _ this
    have hcoef : (x : Fin 3 → ℝ) (k + 1) = (y : Fin 3 → ℝ) l := by
      have e3 : (((x : Fin 3 → ℝ) (k + 1) : ℂ) - ((y : Fin 3 → ℝ) l : ℂ)) *
          (u (vert f (k + 1)) - u (vert f k)) = 0 := by
        have hxc : ((x : Fin 3 → ℝ) k : ℂ) = 1 - ((x : Fin 3 → ℝ) (k + 1) : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
          congr 1
          linarith
        have hyc : ((y : Fin 3 → ℝ) (l + 1) : ℂ) = 1 - ((y : Fin 3 → ℝ) l : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
          congr 1
          linarith
        have := hzz
        rw [hfx, hgy, hxc, hyc] at this
        linear_combination this
      have := (mul_eq_zero.mp e3).resolve_right hne
      exact_mod_cast sub_eq_zero.mp this
    refine mk_eq_mk_of_glued ⟨k, l, fun e => hfg (congrArg Prod.fst e), ?_, hx0, hm, ?_, ?_⟩
    · exact hside f g k l hopp.2.symm hopp.1.symm
    · exact hcoef.symm
    · show (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k
      linarith

end IsVertexLabelling

end IdealRealization

end Surface
