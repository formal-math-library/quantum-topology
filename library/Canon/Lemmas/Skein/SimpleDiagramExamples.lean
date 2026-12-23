import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# Vertically framed links over circles in the plane and in the annulus

Five framed links in thickened surfaces, four with vertical bands standing over circles: one over the
unit circle of the plane, one over a level circle of the open annulus `Circle × ℝ`, two
parallel ones over the same level circle at different heights, and two over distinct levels;
the fifth lies flat over a level circle of the annulus.

## Main definitions

* `FramedLink.planeKnot`, `FramedLink.levelKnot`, `FramedLink.parallelLevelLink`,
  `FramedLink.separatedLevelLink`, `FramedLink.flatLevelKnot`.
-/

open Set
open scoped unitInterval

noncomputable section

namespace FramedLink

/-- The tube over the annulus between the radii `1/2` and `3/2` in the thickened plane: the band
stands vertically over the circle of radius `1/2 + t`. -/
def planeKnot : FramedLink (ℂ × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ :=
    { toFun := fun x => (((1 / 2 + (x.2.2 : ℝ) : ℝ) : ℂ) * x.1,
        ⟨(x.2.1 : ℝ) - 1 / 2, by linarith [x.2.1.2.1], by linarith [x.2.1.2.2]⟩)
      continuous_toFun :=
        Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) }
  injective := by
    rintro ⟨⟨⟩, θ, s, t⟩ ⟨⟨⟩, θ', s', t'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h2 := congrArg Subtype.val h2
    have hn := congrArg norm h1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one] at hn
    rw [abs_of_pos (by linarith [t.2.1]), abs_of_pos (by linarith [t'.2.1])] at hn
    obtain rfl : t = t' := Subtype.ext (by linarith)
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : θ = θ' :=
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [t.2.1])) h1)
    rfl

/-- The tube over the band between the levels `-1/2` and `1/2` of the open annulus, its framing
band standing vertically over the level circle `0`. -/
def levelKnot : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ :=
    { toFun := fun x => ((x.1, (x.2.2 : ℝ) - 1 / 2),
        ⟨(x.2.1 : ℝ) - 1 / 2, by linarith [x.2.1.2.1], by linarith [x.2.1.2.2]⟩)
      continuous_toFun :=
        Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) }
  injective := by
    rintro ⟨⟨⟩, θ, s, t⟩ ⟨⟨⟩, θ', s', t'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    have h2 := congrArg Subtype.val h2
    obtain rfl : t = t' := Subtype.ext (by linarith)
    obtain rfl : s = s' := Subtype.ext (by linarith)
    rfl

/-- Two vertical bands over the level circle `0` of the open annulus, the component `false`
below height `0` and the component `true` above it. -/
def parallelLevelLink : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) where
  ι := Bool
  toFun b :=
    { toFun := fun x => ((x.1, (x.2.2 : ℝ) - 1 / 2),
        ⟨((x.2.1 : ℝ) - 1 / 2) / 4 + cond b (1 / 2) (-1 / 2), by
          cases b <;> simp only [cond_true, cond_false] <;> linarith [x.2.1.2.1], by
          cases b <;> simp only [cond_true, cond_false] <;> linarith [x.2.1.2.2]⟩)
      continuous_toFun :=
        Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) }
  injective := by
    rintro ⟨b, θ, s, t⟩ ⟨b', θ', s', t'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    have h2 := congrArg Subtype.val h2
    obtain rfl : t = t' := Subtype.ext (by linarith)
    cases b <;> cases b' <;> simp only [cond_true, cond_false] at h2
    · obtain rfl : s = s' := Subtype.ext (by linarith)
      rfl
    · exfalso; linarith [s.2.2, s'.2.1]
    · exfalso; linarith [s.2.1, s'.2.2]
    · obtain rfl : s = s' := Subtype.ext (by linarith)
      rfl

/-- Two vertical bands over the level circles `0` and `2` of the open annulus. -/
def separatedLevelLink : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) where
  ι := Bool
  toFun b :=
    { toFun := fun x => ((x.1, (x.2.2 : ℝ) - 1 / 2 + cond b 2 0),
        ⟨(x.2.1 : ℝ) - 1 / 2, by linarith [x.2.1.2.1], by linarith [x.2.1.2.2]⟩)
      continuous_toFun :=
        Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) }
  injective := by
    rintro ⟨b, θ, s, t⟩ ⟨b', θ', s', t'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    have h2 := congrArg Subtype.val h2
    obtain rfl : s = s' := Subtype.ext (by linarith)
    cases b <;> cases b' <;> simp only [cond_true, cond_false] at h1
    · obtain rfl : t = t' := Subtype.ext (by linarith)
      rfl
    · exfalso; linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
    · exfalso; linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
    · obtain rfl : t = t' := Subtype.ext (by linarith)
      rfl

/-- The tube over the band between the levels `-1/2` and `1/2` of the open annulus, its framing
band lying flat in the annulus at height `0`. -/
def flatLevelKnot : FramedLink ((Circle × ℝ) × Ioo (-1 : ℝ) 1) where
  ι := Unit
  toFun _ :=
    { toFun := fun x => ((x.1, (x.2.1 : ℝ) - 1 / 2),
        ⟨(x.2.2 : ℝ) - 1 / 2, by linarith [x.2.2.2.1], by linarith [x.2.2.2.2]⟩)
      continuous_toFun :=
        Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) }
  injective := by
    rintro ⟨⟨⟩, θ, s, t⟩ ⟨⟨⟩, θ', s', t'⟩ h
    simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    have h2 := congrArg Subtype.val h2
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : t = t' := Subtype.ext (by linarith)
    rfl

end FramedLink
