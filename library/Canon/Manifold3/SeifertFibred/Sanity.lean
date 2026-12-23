import Canon.Manifold3.SeifertFibred
import Canon.Lemmas.Manifold3.SeifertFibred.Closed
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeAtlas
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.TwoPatternCircles
import Canon.Manifold3.Models.DoubledSolidTorus
import Canon.Manifold3.Models.ReflectionTorusBundleAtlas
import Canon.Manifold3.Models.SeifertSolidTorus
import Mathlib.Topology.Instances.RatLemmas

/-!
# Tests for fibred solid tori and Seifert fibrations

The fibres are the classes of the partitions: two points lie on one fibre when a class contains
both.

The fibred solid torus of type `(p, q)`: it is the solid cylinder with its ends glued by the
rotation through `2πp/q` (`exists_cylinder_quotient`, `fibredSolidTorus_disc`); its core is a
fibre, and every other fibre meets a meridian disc in `|q|` points
(`fibredSolidTorus_core`, `fibredSolidTorus_ncard_disc`); type `(0, 1)` is the product and
every type `(p, 1)` is regularly fibred (`fibredSolidTorus_zero_one`, `fibredSolidTorus_regular`);
the type depends on `p` modulo `q` and on the ratio of `p` and `q`
only, and changing the sign of `p` gives the mirror image (`fibredSolidTorus_twist`,
`fibredSolidTorus_mul`, `fibredSolidTorus_neg_neg`, `fibredSolidTorus_conj`); for `q = 0` the
formula gives no fibred solid torus (`fibredSolidTorus_zero_right`).

Seifert fibrations.  Examples: the fibred solid tori themselves, the three-sphere with the
fibrations of type `(a, b)` (the Hopf fibration among them), the complements of the torus knots,
the three-torus.  Spaces without one: a point, the product of the rationals with any non-empty
space, the product of an uncountable discrete space with any non-empty space, spaces that are not
Hausdorff, among them the solid torus with its core doubled, a union of two open fibred solid
tori (`exists_doubledCore_isEmpty_seifertFibration`); the partition of type `(1, 0)` of the solid
torus is none, and neither is a partition of the open solid torus into circles with two
patterns, each circle lying in a fibred solid torus (`exists_twoPattern_not_seifertFibration`).
Properties: the space is an orientable 3-manifold; the fibres are compact, connected and closed
and every point lies on exactly one; the pairs of points on one fibre form a closed set; the
space is locally a solid torus; homeomorphisms, open unions of fibres and complements of fibres
keep the structure; the fibres are circles as soon as the local models exist.  If they are circles,
the neighbourhoods are unions of fibres, and the type may be any pair of integers.

The smooth case: on an orientable manifold of class `C¹` over the half-space, a partition whose
local models are fibre-preserving diffeomorphisms of class `C¹` from the solid torus, as in the
source, is a Seifert fibration (`exists_seifertFibration_of_smooth_localModels`); the solid torus
with the identity is an instance.

Orientable 3-manifolds, the spaces that may carry a Seifert fibration: a manifold over the
half-space that is orientable in the sense of `Manifold.IsOrientableB` is one
(`isOrientableManifold_of_isOrientable`), and conversely: the atlas does not matter
(`isOrientableManifold_iff_isOrientable`).  So are the three-sphere, the solid torus and the
three-torus, and the property passes to homeomorphic spaces and to open subsets.  The product of
the Klein bottle and the circle, the quotient of `S¹ × S¹ × ℝ` by the identifications
`(a, b, t) ∼ (a, b⁻¹, t + 1)`, is a closed 3-manifold that is not orientable, whatever the atlas:
it carries no Seifert fibration (`isEmpty_seifertFibration_of_kleinBottle_prod_circle`), while
the three-torus carries one.
-/

namespace Manifold3.SeifertFibredSanity

open Set Metric Real
open scoped Topology Manifold ContDiff

/-! ### The fibred solid torus -/

/-- The fibred solid torus of type `(0, 1)` is the product fibration: its fibres are the circles
`{z} × S¹`, the fibres of the projection to the disc. -/
theorem fibredSolidTorus_zero_one :
    fibredSolidTorus 0 1 =
      Setoid.ker (Prod.fst : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1) := by
  ext x y
  rw [Setoid.ker_def]
  constructor
  · rintro ⟨θ, h, -⟩
    apply Subtype.ext
    simpa using h.symm
  · intro h
    refine ⟨y.2 / x.2, ?_, ?_⟩
    · simp [h]
    · simp

/-- The fibred solid torus of type `(p + k * q, q)` is that of type `(p, q)` up to the twist
`(z, w) ↦ (w ^ k * z, w)`, a homeomorphism of the solid torus: the type depends on `p` modulo `q`
only, as does the rotation through `2πp/q`. -/
theorem fibredSolidTorus_twist (p q k : ℤ) :
    ∃ h : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x, ((h x).1 : ℂ) = (x.2 ^ k : Circle) * (x.1 : ℂ) ∧ (h x).2 = x.2) ∧
      Setoid.comap h (fibredSolidTorus (p + k * q) q) = fibredSolidTorus p q :=
  ⟨solidTorusTwist k, fun _ => ⟨rfl, rfl⟩, comap_solidTorusTwist p q k⟩

/-- The fibred solid torus of type `(p, 1)` is regularly fibred: the homeomorphism
`(z, w) ↦ (w ^ p * z, w)` of the solid torus carries the product fibration, with fibres
`{z} × S¹`, to it. -/
theorem fibredSolidTorus_regular (p : ℤ) :
    ∃ h : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x, ((h x).1 : ℂ) = (x.2 ^ p : Circle) * (x.1 : ℂ) ∧ (h x).2 = x.2) ∧
      Setoid.comap h (fibredSolidTorus p 1) =
        Setoid.ker (Prod.fst : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1) := by
  refine ⟨solidTorusTwist p, fun _ => ⟨rfl, rfl⟩, ?_⟩
  have h := comap_solidTorusTwist 0 1 p
  rw [mul_one, zero_add] at h
  rw [h, fibredSolidTorus_zero_one]

/-- The fibred solid torus of type `(-p, q)` is the mirror image of that of type `(p, q)`: the
complex conjugation of the disc, a homeomorphism of the solid torus, carries the fibres of the one
to the fibres of the other. The direction of the gluing rotation is a matter of orientation. -/
theorem fibredSolidTorus_conj (p q : ℤ) :
    ∃ h : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ x, ((h x).1 : ℂ) = (starRingEnd ℂ) (x.1 : ℂ) ∧ (h x).2 = x.2) ∧
      Setoid.comap h (fibredSolidTorus (-p) q) = fibredSolidTorus p q :=
  ⟨solidTorusConj, fun _ => ⟨rfl, rfl⟩, comap_solidTorusConj p q⟩

/-- Replacing `(p, q)` by `(-p, -q)` does not change the fibred solid torus. -/
theorem fibredSolidTorus_neg_neg (p q : ℤ) : fibredSolidTorus (-p) (-q) = fibredSolidTorus p q := by
  ext x y
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ⁻¹, ?_, ?_⟩
    · rw [h₁, inv_zpow']
    · rw [h₂, inv_zpow']
  · rintro ⟨θ, h₁, h₂⟩
    refine ⟨θ⁻¹, ?_, ?_⟩
    · rw [h₁, inv_zpow', neg_neg]
    · rw [h₂, inv_zpow', neg_neg]

/-- Only the ratio of `p` and `q` matters: a common factor can be removed, so that the formula
for integers that are not coprime gives the fibred solid torus of the reduced pair. -/
theorem fibredSolidTorus_mul {g : ℤ} (hg : g ≠ 0) (p q : ℤ) :
    fibredSolidTorus (g * p) (g * q) = fibredSolidTorus p q := by
  ext x y
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    exact ⟨θ ^ g, by rw [h₁, zpow_mul], by rw [h₂, zpow_mul]⟩
  · rintro ⟨θ, h₁, h₂⟩
    obtain ⟨η, rfl⟩ := exists_zpow_eq hg θ
    exact ⟨η, by rw [h₁, zpow_mul], by rw [h₂, zpow_mul]⟩

/-- The core `{0} × S¹` of the solid torus is a fibre of the fibred solid torus of type `(p, q)`,
`q ≠ 0`: the exceptional fibre. -/
theorem fibredSolidTorus_core {p q : ℤ} (hq : q ≠ 0) :
    {x : closedBall (0 : ℂ) 1 × Circle | (x.1 : ℂ) = 0} ∈ (fibredSolidTorus p q).classes := by
  refine ⟨(⟨0, by simp⟩, 1), ?_⟩
  ext y
  change (y.1 : ℂ) = 0 ↔ (fibredSolidTorus p q).r y (⟨0, by simp⟩, 1)
  rw [← fibredSolidTorus_rel_core (p := p) hq 1 y]
  exact ⟨(fibredSolidTorus p q).symm, (fibredSolidTorus p q).symm⟩

/-- The gluing rotation of the fibred solid torus of type `(p, q)`: two points of one disc
`D² × {w}` lie on one fibre exactly when they differ by a rotation of the disc through a multiple
of `2πp/q`. -/
theorem fibredSolidTorus_disc {p q : ℤ} (hq : q ≠ 0) {x y : closedBall (0 : ℂ) 1 × Circle}
    (h : x.2 = y.2) :
    (∃ c ∈ (fibredSolidTorus p q).classes, x ∈ c ∧ y ∈ c) ↔
      ∃ k : ℤ, (y.1 : ℂ) = Circle.exp (2 * π * p / q * k) * (x.1 : ℂ) := by
  rw [← Setoid.rel_iff_exists_classes]
  exact fibredSolidTorus_rel_iff_of_snd_eq hq h

/-- A normal fibre of the fibred solid torus of type `(p, q)`, that is a fibre other than the
core, with `p` and `q` coprime and `q ≠ 0`, meets every disc `D² × {w}` in exactly `|q|` points:
it is made of `|q|` segments of the solid cylinder. -/
theorem fibredSolidTorus_ncard_disc {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    {c : Set (closedBall (0 : ℂ) 1 × Circle)} (hc : c ∈ (fibredSolidTorus p q).classes)
    (hc₀ : c ≠ {x | (x.1 : ℂ) = 0}) (w : Circle) :
    {z : closedBall (0 : ℂ) 1 | (z, w) ∈ c}.ncard = q.natAbs :=
  ncard_fibredSolidTorus_disc hpq hq hc hc₀ w

/-- For coprime `p` and `q` with `q ≠ 0`, the fibres of the fibred solid torus of type `(p, q)`
are circles. -/
theorem fibredSolidTorus_classes_circle {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∀ c ∈ (fibredSolidTorus p q).classes, Nonempty (c ≃ₜ Circle) :=
  fibredSolidTorus_isCircle hpq hq

/-- For `q = 0` the formula does not give a fibred solid torus: the points of the core are
classes by themselves. -/
theorem fibredSolidTorus_zero_right (p : ℤ) {x : closedBall (0 : ℂ) 1 × Circle}
    (hx : (x.1 : ℂ) = 0) : {x} ∈ (fibredSolidTorus p 0).classes := by
  refine ⟨x, ?_⟩
  ext y
  change y = x ↔ (fibredSolidTorus p 0).r y x
  constructor
  · rintro rfl
    exact (fibredSolidTorus p 0).refl _
  · intro h
    obtain ⟨θ, h₁, h₂⟩ := (fibredSolidTorus p 0).symm h
    refine Prod.ext (Subtype.ext ?_) ?_
    · rw [h₁, hx, mul_zero]
    · rw [h₂, zpow_zero, one_mul]

/-- In the fibred solid torus of type `(1, 2)` the two points `(z, w)` and `(-z, w)` lie on one
fibre: the ends of the solid cylinder are glued by the half turn. -/
theorem fibredSolidTorus_one_two {x y : closedBall (0 : ℂ) 1 × Circle}
    (h₁ : (y.1 : ℂ) = -(x.1 : ℂ)) (h₂ : y.2 = x.2) :
    ∃ c ∈ (fibredSolidTorus 1 2).classes, x ∈ c ∧ y ∈ c := by
  rw [← Setoid.rel_iff_exists_classes]
  refine ⟨-1, ?_, ?_⟩
  · rw [h₁, zpow_one, Circle.coe_neg, Circle.coe_one, neg_one_mul]
  · rw [h₂]
    have h : (-1 : Circle) ^ (2 : ℤ) = 1 := by
      apply Circle.ext
      rw [zpow_ofNat, Circle.coe_pow, Circle.coe_neg, Circle.coe_one]
      norm_num
    rw [h, one_mul]

/-- The construction of the source: the fibred solid torus of type `(p, q)` is the solid cylinder
`D² × [0, 1]` with its end `D² × {1}` glued to the end `D² × {0}` by the rotation through
`2πp/q`, and its fibres are made of the intervals `{z} × [0, 1]`: two points of the cylinder go
to one fibre exactly when their intervals are related by a power of the rotation. The quotient
map sends the height `t` to the point `exp (2πi t)` of the circle and is the identity on the
bottom disc, which fixes the direction: going once around the circle in the positive sense from
`(z, 1)`, the fibre arrives at `(exp (2πi p/q) z, 1)`. -/
theorem exists_cylinder_quotient {p q : ℤ} (hq : q ≠ 0) :
    ∃ Φ : closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1 → closedBall (0 : ℂ) 1 × Circle,
      Topology.IsQuotientMap Φ ∧
      (∀ a, (Φ a).2 = Circle.exp (2 * π * a.2)) ∧
      (∀ a, (a.2 : ℝ) = 0 → (Φ a).1 = a.1) ∧
      (∀ a b, Φ a = Φ b ↔ a = b ∨
        ((a.2 : ℝ) = 1 ∧ (b.2 : ℝ) = 0 ∧ (b.1 : ℂ) = Circle.exp (2 * π * p / q) * (a.1 : ℂ)) ∨
        ((b.2 : ℝ) = 1 ∧ (a.2 : ℝ) = 0 ∧ (a.1 : ℂ) = Circle.exp (2 * π * p / q) * (b.1 : ℂ))) ∧
      ∀ a b, (∃ c ∈ (fibredSolidTorus p q).classes, Φ a ∈ c ∧ Φ b ∈ c) ↔
        ∃ k : ℤ, (b.1 : ℂ) = Circle.exp (2 * π * p / q * k) * (a.1 : ℂ) := by
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  let one : Circle := 1
  let Φ : closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1 → closedBall (0 : ℂ) 1 × Circle := fun a =>
    solidTorusAct p q (Circle.exp (2 * π * a.2 / q)) (a.1, one)
  have hΦ₁ : ∀ a, ((Φ a).1 : ℂ) = Circle.exp (2 * π * p / q * a.2) * (a.1 : ℂ) := by
    intro a
    change ((Circle.exp (2 * π * a.2 / q) ^ p : Circle) : ℂ) * (a.1 : ℂ) = _
    rw [← Circle.exp_zsmul, zsmul_eq_mul]
    congr 3
    field_simp
  have hΦ₂ : ∀ a, (Φ a).2 = Circle.exp (2 * π * a.2) := by
    intro a
    change Circle.exp (2 * π * a.2 / q) ^ q * one = _
    rw [mul_one, ← Circle.exp_zsmul, zsmul_eq_mul]
    congr 1
    field_simp
  have hcont : Continuous Φ := by
    have h1 : Continuous fun a : closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1 =>
        (Circle.exp (2 * π * a.2 / q), ((a.1, one) : closedBall (0 : ℂ) 1 × Circle)) := by
      refine Continuous.prodMk (Circle.exp.continuous.comp ?_) (by fun_prop)
      fun_prop
    exact (continuous_solidTorusAct p q).comp h1
  have hsurj : Function.Surjective Φ := by
    rintro ⟨z', w⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    let t : Icc (0 : ℝ) 1 := ⟨Int.fract (s / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have ht : Circle.exp (2 * π * (t : ℝ)) = Circle.exp s := by
      change Circle.exp (2 * π * Int.fract (s / (2 * π))) = _
      have : 2 * π * Int.fract (s / (2 * π)) = s - ⌊s / (2 * π)⌋ * (2 * π) := by
        rw [Int.fract]
        field_simp
      rw [this, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
    refine ⟨((solidTorusAct p q (Circle.exp (2 * π * t / q))⁻¹ (z', Circle.exp s)).1, t), ?_⟩
    have h2 : solidTorusAct p q (Circle.exp (2 * π * t / q))⁻¹ (z', Circle.exp s) =
        ((solidTorusAct p q (Circle.exp (2 * π * t / q))⁻¹ (z', Circle.exp s)).1, one) := by
      refine Prod.ext rfl ?_
      change (Circle.exp (2 * π * t / q))⁻¹ ^ q * Circle.exp s = 1
      rw [inv_zpow, ← Circle.exp_zsmul, zsmul_eq_mul, ← ht, inv_mul_eq_one]
      congr 1
      field_simp
    change solidTorusAct p q (Circle.exp (2 * π * t / q)) (_, one) = _
    rw [← h2, solidTorusAct_act_inv]
  refine ⟨Φ, (hcont.isClosedMap).isQuotientMap hcont hsurj, hΦ₂, ?_, ?_, ?_⟩
  · intro a ha
    apply Subtype.ext
    rw [hΦ₁, ha, mul_zero, Circle.exp_zero, Circle.coe_one, one_mul]
  · intro a b
    constructor
    · intro hab
      have e₁ : Circle.exp (2 * π * p / q * a.2) * (a.1 : ℂ) =
          Circle.exp (2 * π * p / q * b.2) * (b.1 : ℂ) := by
        rw [← hΦ₁, ← hΦ₁, hab]
      have e₂ : Circle.exp (2 * π * a.2) = Circle.exp (2 * π * b.2) := by
        rw [← hΦ₂, ← hΦ₂, hab]
      rw [Circle.exp_eq_exp] at e₂
      obtain ⟨m, hm⟩ := e₂
      have hπ : (0 : ℝ) < π := Real.pi_pos
      have hm' : (a.2 : ℝ) = b.2 + m := by
        have : 2 * π * ((a.2 : ℝ) - b.2 - m) = 0 := by linarith
        have h0 : (a.2 : ℝ) - b.2 - m = 0 := by
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact h
        linarith
      have ha0 := a.2.2.1
      have ha1 := a.2.2.2
      have hb0 := b.2.2.1
      have hb1 := b.2.2.2
      have hmle : (m : ℝ) ≤ 1 := by linarith
      have hmge : (-1 : ℝ) ≤ m := by linarith
      have hmle' : m ≤ 1 := by exact_mod_cast hmle
      have hmge' : -1 ≤ m := by exact_mod_cast hmge
      have hcases : m = 0 ∨ m = 1 ∨ m = -1 := by omega
      rcases hcases with rfl | rfl | rfl
      · left
        have hab2 : a.2 = b.2 := Subtype.ext (by simpa using hm')
        refine Prod.ext (Subtype.ext ?_) hab2
        rw [hab2] at e₁
        exact mul_left_cancel₀ (Circle.coe_ne_zero _) e₁
      · right; left
        have ha : (a.2 : ℝ) = 1 := by
          have : (a.2 : ℝ) = b.2 + 1 := by simpa using hm'
          linarith
        have hb : (b.2 : ℝ) = 0 := by
          have : (a.2 : ℝ) = b.2 + 1 := by simpa using hm'
          linarith
        refine ⟨ha, hb, ?_⟩
        rw [ha, hb, mul_zero, mul_one, Circle.exp_zero, Circle.coe_one, one_mul] at e₁
        exact e₁.symm
      · right; right
        have ha : (a.2 : ℝ) = 0 := by
          have : (a.2 : ℝ) = b.2 + (-1 : ℤ) := hm'
          push_cast at this
          linarith
        have hb : (b.2 : ℝ) = 1 := by
          have : (a.2 : ℝ) = b.2 + (-1 : ℤ) := hm'
          push_cast at this
          linarith
        refine ⟨hb, ha, ?_⟩
        rw [ha, hb, mul_zero, mul_one, Circle.exp_zero, Circle.coe_one, one_mul] at e₁
        exact e₁
    · rintro (rfl | ⟨ha, hb, h⟩ | ⟨hb, ha, h⟩)
      · rfl
      · refine Prod.ext (Subtype.ext ?_) ?_
        · rw [hΦ₁, hΦ₁, ha, hb, h, mul_zero, mul_one, Circle.exp_zero, Circle.coe_one, one_mul]
        · rw [hΦ₂, hΦ₂, ha, hb, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
      · refine Prod.ext (Subtype.ext ?_) ?_
        · rw [hΦ₁, hΦ₁, ha, hb, h, mul_zero, mul_one, Circle.exp_zero, Circle.coe_one, one_mul]
        · rw [hΦ₂, hΦ₂, ha, hb, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]
  · intro a b
    have hrel : ∀ c : closedBall (0 : ℂ) 1 × Icc (0 : ℝ) 1,
        (fibredSolidTorus p q).r ((c.1, one) : closedBall (0 : ℂ) 1 × Circle) (Φ c) := fun c =>
      fibredSolidTorus_rel_iff.mpr ⟨_, rfl⟩
    have h1 : (fibredSolidTorus p q).r (Φ a) (Φ b) ↔
        (fibredSolidTorus p q).r ((a.1, one) : closedBall (0 : ℂ) 1 × Circle) (b.1, one) :=
      ⟨fun h => (fibredSolidTorus p q).trans ((fibredSolidTorus p q).trans (hrel a) h)
          ((fibredSolidTorus p q).symm (hrel b)),
        fun h => (fibredSolidTorus p q).trans ((fibredSolidTorus p q).trans
          ((fibredSolidTorus p q).symm (hrel a)) h) (hrel b)⟩
    rw [← Setoid.rel_iff_exists_classes, h1]
    exact fibredSolidTorus_rel_iff_of_snd_eq hq rfl

/-! ### Seifert fibrations: examples -/

/-- The fibred solid torus of type `(p, q)`, with `p` and `q` coprime and `q ≠ 0`, is Seifert
fibred by its fibres; the fibres on the boundary torus are allowed. -/
theorem exists_seifertFibration_solidTorus {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus p q :=
  ⟨SeifertFibration.ofLocalModels isOrientableManifold_solidTorus (fibredSolidTorus p q) fun _ =>
    ⟨univ, p, q, Homeomorph.Set.univ _, Filter.univ_mem, fun _ _ _ _ => mem_univ _, hpq, hq,
      fun _ _ => Iff.rfl⟩, rfl⟩

/-- The partition of type `(1, 0)` of the solid torus is not a Seifert fibration: the points of
the core are not circles. -/
theorem not_exists_seifertFibration_one_zero :
    ¬ ∃ S : SeifertFibration (closedBall (0 : ℂ) 1 × Circle), S.fibres = fibredSolidTorus 1 0 := by
  rintro ⟨S, hS⟩
  let x₀ : closedBall (0 : ℂ) 1 × Circle := (⟨0, by simp⟩, 1)
  have hx₀ : ({x₀} : Set (closedBall (0 : ℂ) 1 × Circle)) ∈ S.fibres.classes := by
    rw [hS]
    exact fibredSolidTorus_zero_right 1 rfl
  obtain ⟨g⟩ := S.isCircle _ hx₀
  have h1 : g.symm 1 = g.symm (-1) := Subtype.ext ((g.symm 1).2.trans (g.symm (-1)).2.symm)
  have h2 : (1 : Circle) = -1 := g.symm.injective h1
  have h3 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h2
  rw [Circle.coe_one, Circle.coe_neg, Circle.coe_one] at h3
  norm_num at h3

/-- The three-sphere is Seifert fibred, for coprime non-zero `a` and `b`, by the orbits of the
circle action `θ • (u, v) = (θ ^ a * u, θ ^ b * v)` in the complex coordinates `u = x 0 + x 1 * I`
and `v = x 2 + x 3 * I`; for `a = b = 1` this is the Hopf fibration. The sphere is the union of
two solid tori, of which the fibration makes the first a fibred solid torus of type `(a, b)` and
the second one of type `(b, a)`. -/
theorem sphere_union_fibredSolidTori {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ S : SeifertFibration (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (∃ c ∈ S.fibres.classes, x ∈ c ∧ y ∈ c) ↔ ∃ θ : Circle,
          (⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
              (θ ^ a : Circle) *
                (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) ∧
            (⟨(y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
              (θ ^ b : Circle) *
                (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)) ∧
      ∃ (V W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (eV : V ≃ₜ closedBall (0 : ℂ) 1 × Circle) (eW : W ≃ₜ closedBall (0 : ℂ) 1 × Circle),
        V ∪ W = univ ∧
          Setoid.comap Subtype.val S.fibres = Setoid.comap eV (fibredSolidTorus a b) ∧
          Setoid.comap Subtype.val S.fibres = Setoid.comap eW (fibredSolidTorus b a) := by
  obtain ⟨S, hS, V, W, eV, eW, hVW, hV, hW⟩ := exists_seifertFibration_sphere_solidTori hab ha hb
  refine ⟨S, fun x y => ?_, V, W, eV, eW, hVW, ?_, ?_⟩
  · rw [← Setoid.rel_iff_exists_classes]
    exact hS x y
  · ext x y
    exact hV x y
  · ext x y
    exact hW x y

/-- The complement in the three-sphere of the torus knot `{(θ ^ a, θ ^ b) / √2 | θ ∈ S¹}`, for
coprime non-zero `a` and `b`, admits a Seifert fibration. -/
theorem nonempty_seifertFibration_compl_torusKnot' {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    Nonempty (SeifertFibration ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ θ : Circle,
      (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
          (θ ^ a : Circle) * (((√2)⁻¹ : ℝ) : ℂ) ∧
        (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
          (θ ^ b : Circle) * (((√2)⁻¹ : ℝ) : ℂ)}ᶜ)) :=
  nonempty_seifertFibration_compl_torusKnot hab ha hb

/-- The three-torus is Seifert fibred by the circles `{x} × S¹`, the fibres of the projection to
the two-torus. -/
theorem exists_seifertFibration_torus3 :
    ∃ S : SeifertFibration ((Circle × Circle) × Circle),
      S.fibres = Setoid.ker (Prod.fst : (Circle × Circle) × Circle → Circle × Circle) :=
  ⟨SeifertFibration.prodCircle hasDiscNhds_circle_prod_circle isOrientableManifold_torus3, rfl⟩

/-- The empty space has a Seifert fibration, with no fibres. -/
theorem nonempty_seifertFibration_empty : Nonempty (SeifertFibration Empty) :=
  ⟨SeifertFibration.ofLocalModels IsOrientableManifold.of_isEmpty ⊥ fun x => x.elim⟩

/-! ### Seifert fibrations: spaces without one -/

/-- A one-point space has no Seifert fibration: a point is not a circle. -/
theorem isEmpty_seifertFibration_unit : IsEmpty (SeifertFibration Unit) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨g⟩ := S.isCircle _ (S.fibres.mem_classes ())
  have h2 : (1 : Circle) = -1 := g.symm.injective (Subsingleton.elim _ _)
  have h3 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h2
  rw [Circle.coe_one, Circle.coe_neg, Circle.coe_one] at h3
  norm_num at h3

/-- The product of the rationals with a non-empty space has no Seifert fibration, whatever the
second factor: a neighbourhood of a point is not contained in a slice `{r} × X`, while a solid
torus, being connected, is. So a partition of a space into circles is not enough. -/
theorem isEmpty_seifertFibration_rat_prod (X : Type*) [TopologicalSpace X] [Nonempty X] :
    IsEmpty (SeifertFibration (ℚ × X)) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨N, p, q, e, hN, -⟩ := S.exists_fibredSolidTorus _ (S.fibres.mem_classes ((0 : ℚ), x₀))
  have hN' : N ∈ 𝓝 ((0 : ℚ), x₀) := mem_nhdsSet_iff_forall.mp hN _ (S.fibres.refl _)
  have hconn : IsPreconnected N := by
    have h1 : ConnectedSpace (closedBall (0 : ℂ) 1) :=
      isConnected_iff_connectedSpace.mp
        ⟨⟨0, by simp⟩, (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
    have h2 : ConnectedSpace N := e.symm.surjective.connectedSpace e.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have himg : (Prod.fst '' N).Subsingleton :=
    (hconn.image _ continuous_fst.continuousOn).subsingleton
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hN'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  have hrU : r ∈ U := by
    apply hball
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hr0]
    exact hrε
  have h1 : r ∈ Prod.fst '' N := ⟨(r, x₀), hUV ⟨hrU, mem_of_mem_nhds hV⟩, rfl⟩
  have h2 : (0 : ℚ) ∈ Prod.fst '' N := ⟨((0 : ℚ), x₀), mem_of_mem_nhds hN', rfl⟩
  have h3 : r = 0 := himg h1 h2
  rw [h3] at hr0
  simp at hr0

/-- The product of an uncountable discrete space with any non-empty space has no Seifert
fibration: it is not second countable, so it is not a manifold. An uncountable disjoint union of
solid tori is such a product, although each of its points lies in a fibred solid torus. -/
theorem isEmpty_seifertFibration_discrete_prod (X : Type) [TopologicalSpace X]
    [DiscreteTopology X] [Uncountable X] (Y : Type) [TopologicalSpace Y] [Nonempty Y] :
    IsEmpty (SeifertFibration (X × Y)) := by
  refine ⟨fun S => ?_⟩
  have hsc : SecondCountableTopology (X × Y) := S.isOrientableManifold.secondCountableTopology
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hX : SecondCountableTopology X := (isEmbedding_prodMkLeft y).secondCountableTopology
  have hc : Countable X := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact not_countable hc

/-- A space that is not Hausdorff has no Seifert fibration, even if it is a union of fibred solid
tori. -/
theorem isEmpty_seifertFibration_of_not_t2Space {M : Type*} [TopologicalSpace M]
    (h : ¬ T2Space M) : IsEmpty (SeifertFibration M) :=
  ⟨fun S => h S.t2Space⟩

/-- The solid torus with its core doubled: a second countable space `X` covered by two open
copies of the solid torus, which agree exactly off the core, with a partition that is the product
fibration on each copy.  The two copies of a point of the core cannot be separated: `X` is not
Hausdorff, so it carries no Seifert fibration. -/
theorem exists_doubledCore_isEmpty_seifertFibration :
    ∃ (X : Type) (_ : TopologicalSpace X) (f g : closedBall (0 : ℂ) 1 × Circle → X)
      (r : Setoid X),
      Topology.IsOpenEmbedding f ∧ Topology.IsOpenEmbedding g ∧ range f ∪ range g = univ ∧
      (∀ x y, f x = g y ↔ x = y ∧ (x.1 : ℂ) ≠ 0) ∧
      Setoid.comap f r = fibredSolidTorus 0 1 ∧ Setoid.comap g r = fibredSolidTorus 0 1 ∧
      SecondCountableTopology X ∧ ¬ T2Space X ∧ IsEmpty (SeifertFibration X) := by
  refine ⟨DoubledSolidTorus, inferInstance, DoubledSolidTorus.copy false,
    DoubledSolidTorus.copy true, Setoid.ker DoubledSolidTorus.fibreMap,
    DoubledSolidTorus.isOpenEmbedding_copy false, DoubledSolidTorus.isOpenEmbedding_copy true,
    DoubledSolidTorus.range_copy_union_range_copy, fun x y => ?_, ?_, ?_,
    DoubledSolidTorus.secondCountableTopology, DoubledSolidTorus.not_t2Space,
    isEmpty_seifertFibration_of_not_t2Space DoubledSolidTorus.not_t2Space⟩
  · rw [DoubledSolidTorus.copy_eq_copy_iff]
    simp
  · rw [fibredSolidTorus_zero_one, DoubledSolidTorus.comap_copy_ker_fibreMap]
  · rw [fibredSolidTorus_zero_one, DoubledSolidTorus.comap_copy_ker_fibreMap]

/-- A partition of an orientable 3-manifold into circles, each lying in a fibred solid torus
that is a union of the circles, need not be a Seifert fibration: the solid torus has to be a
neighbourhood of the circle. The open solid torus `ℂ × S¹` is partitioned into the circles
`{(θ z, θ w)}` for `|z| ≤ 1` and the circles `{z} × S¹` for `|z| > 1`; along the torus `|z| = 1`
the two patterns do not fit. -/
theorem exists_twoPattern_not_seifertFibration :
    IsOrientableManifold (ℂ × Circle) ∧ ∃ r : Setoid (ℂ × Circle),
      (∀ x y : ℂ × Circle, r.r x y ↔
        (‖x.1‖ ≤ 1 ∧ ∃ θ : Circle, y.1 = θ * x.1 ∧ y.2 = θ * x.2) ∨ (1 < ‖x.1‖ ∧ y.1 = x.1)) ∧
      (∀ c ∈ r.classes, Nonempty (c ≃ₜ Circle) ∧
        ∃ (N : Set (ℂ × Circle)) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
          c ⊆ N ∧ (∀ d ∈ r.classes, (d ∩ N).Nonempty → d ⊆ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
            Setoid.comap Subtype.val r = Setoid.comap e (fibredSolidTorus p q)) ∧
      ¬ ∃ S : SeifertFibration (ℂ × Circle), S.fibres = r := by
  refine ⟨⟨inferInstance, inferInstance, exists_isOrientable_complex_prod_circle⟩,
    Setoid.ker twoPatternMap, fun x y => twoPatternMap_eq_iff_or, ?_, ?_⟩
  · rintro c ⟨x, rfl⟩
    refine ⟨nonempty_homeomorph_circle_twoPattern x, ?_⟩
    obtain ⟨N, p, q, e, hx, hsat, hpq, hq, he⟩ := exists_solidTorus_twoPattern x
    refine ⟨N, p, q, e, fun y hy => hsat x hx y (Eq.symm hy), ?_, hpq, hq,
      Setoid.ext fun a b => he a b⟩
    rintro d ⟨y, rfl⟩ ⟨a, ha, haN⟩ b hb
    exact hsat a haN b (Eq.trans ha (Eq.symm hb))
  · rintro ⟨S, hS⟩
    have h := S.isClosed_setOf_rel
    rw [hS] at h
    exact not_isClosed_setOf_twoPatternMap_eq h

/-! ### Seifert fibrations: properties -/

/-- Every point of a Seifert fibred space lies on exactly one fibre. -/
theorem existsUnique_fibre {M : Type*} [TopologicalSpace M] (S : SeifertFibration M) (x : M) :
    ∃! c, c ∈ S.fibres.classes ∧ x ∈ c := by
  obtain ⟨c, hc, huniq⟩ := Setoid.classes_eqv_classes (r := S.fibres) x
  exact ⟨c, hc, fun d hd => huniq d hd⟩

/-- The fibres of a Seifert fibration are compact and connected. -/
theorem isCompact_isConnected_fibre {M : Type*} [TopologicalSpace M] (S : SeifertFibration M) :
    ∀ c ∈ S.fibres.classes, IsCompact c ∧ IsConnected c := by
  rintro c ⟨x, rfl⟩
  exact ⟨S.isCompact_fibre x, S.isConnected_fibre x⟩

/-- The fibres of a Seifert fibration are closed. -/
theorem isClosed_fibre {M : Type*} [TopologicalSpace M] (S : SeifertFibration M) :
    ∀ c ∈ S.fibres.classes, IsClosed c := by
  rintro c ⟨x, rfl⟩
  exact S.isClosed_fibre x

/-- The pairs of points of a Seifert fibred space that lie on one fibre form a closed subset of
the product: a limit of pairs of points on one fibre is such a pair. -/
theorem isClosed_setOf_rel {M : Type*} [TopologicalSpace M] (S : SeifertFibration M) :
    IsClosed {a : M × M | S.fibres.r a.1 a.2} :=
  S.isClosed_setOf_rel

/-- A Seifert fibred space is locally a solid torus: every point has a neighbourhood
homeomorphic to `D² × S¹`. -/
theorem exists_nhds_homeomorph_solidTorus {M : Type*} [TopologicalSpace M]
    (S : SeifertFibration M) (x : M) :
    ∃ N ∈ 𝓝 x, Nonempty (N ≃ₜ closedBall (0 : ℂ) 1 × Circle) :=
  S.exists_nhds_homeomorph_solidTorus x

/-- Admitting a Seifert fibration is a property of the homeomorphism type. -/
theorem nonempty_seifertFibration_of_homeomorph {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] (h : M ≃ₜ M') :
    Nonempty (SeifertFibration M) ↔ Nonempty (SeifertFibration M') :=
  nonempty_seifertFibration_congr h

/-- A homeomorphism carries a Seifert fibration to one whose fibres are the images of the
fibres. -/
theorem exists_seifertFibration_map {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (S : SeifertFibration M) (h : M ≃ₜ M') :
    ∃ S' : SeifertFibration M', Setoid.comap h S'.fibres = S.fibres := by
  refine ⟨S.map h, ?_⟩
  ext x y
  change S.fibres.r (h.symm (h x)) (h.symm (h y)) ↔ _
  rw [h.symm_apply_apply, h.symm_apply_apply]

/-- An open union of fibres of a Seifert fibred space is Seifert fibred by the fibres in it. -/
theorem exists_seifertFibration_restrict {M : Type*} [TopologicalSpace M]
    (S : SeifertFibration M) {U : Set M} (hU : IsOpen U)
    (hsat : ∀ c ∈ S.fibres.classes, (c ∩ U).Nonempty → c ⊆ U) :
    ∃ S' : SeifertFibration U, S'.fibres = Setoid.comap Subtype.val S.fibres :=
  ⟨S.restrict U hU (saturated_iff.mp hsat), rfl⟩

/-- Removing a fibre from a Seifert fibred space leaves a Seifert fibred space. -/
theorem nonempty_seifertFibration_compl_fibre {M : Type*} [TopologicalSpace M]
    (S : SeifertFibration M) :
    ∀ c ∈ S.fibres.classes, Nonempty (SeifertFibration ↥cᶜ) := by
  rintro c ⟨x, rfl⟩
  exact S.nonempty_compl_fibre x

/-- The condition that the fibres be circles follows from the local models: a partition of an
orientable 3-manifold all of whose classes have fibred solid torus neighbourhoods is the
partition of a Seifert fibration. -/
theorem exists_seifertFibration_of_localModels {M : Type*} [TopologicalSpace M]
    (hM : IsOrientableManifold M) (r : Setoid M)
    (h : ∀ c ∈ r.classes, ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ c ∧ (∀ d ∈ r.classes, (d ∩ N).Nonempty → d ⊆ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
        Setoid.comap Subtype.val r = Setoid.comap e (fibredSolidTorus p q)) :
    ∃ S : SeifertFibration M, S.fibres = r := by
  refine ⟨SeifertFibration.ofLocalModels hM r fun x => ?_, rfl⟩
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, hcomap⟩ := h _ (r.mem_classes x)
  refine ⟨N, p, q, e, hN, saturated_iff.mp hsat, hpq, hq, fun a b => ?_⟩
  have h' : Setoid.comap Subtype.val r a b ↔ Setoid.comap e (fibredSolidTorus p q) a b := by
    rw [hcomap]
  simpa only [Setoid.comap_rel] using h'

/-- That the neighbourhood is a union of fibres follows when the fibres are circles: a circle inside
a circle fills it. -/
theorem subset_of_homeomorph_fibredSolidTorus {M : Type*} [TopologicalSpace M] {r : Setoid M}
    (hr : ∀ c ∈ r.classes, Nonempty (c ≃ₜ Circle)) {N : Set M} {p q : ℤ} (hpq : IsCoprime p q)
    (hq : q ≠ 0) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (h : Setoid.comap Subtype.val r = Setoid.comap e (fibredSolidTorus p q)) :
    ∀ d ∈ r.classes, (d ∩ N).Nonempty → d ⊆ N := by
  rintro d hd ⟨x, hxd, hxN⟩ y hy
  obtain ⟨g⟩ := hr d hd
  obtain ⟨f⟩ := fibredSolidTorus_classes_circle hpq hq _
    ((fibredSolidTorus p q).mem_classes (e ⟨x, hxN⟩))
  have hrel : ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (e a) (e b) := fun a b => by
    have : Setoid.comap Subtype.val r a b ↔ Setoid.comap e (fibredSolidTorus p q) a b := by rw [h]
    simpa only [Setoid.comap_rel] using this
  have hmem : ∀ v : {v | (fibredSolidTorus p q).r v (e ⟨x, hxN⟩)},
      (e.symm v.1 : M) ∈ d := fun v => by
    obtain ⟨z, rfl⟩ := hd
    exact r.trans ((hrel (e.symm v.1) ⟨x, hxN⟩).2 (by rw [e.apply_symm_apply]; exact v.2)) hxd
  let k : Circle → Circle := fun u => g ⟨e.symm (f.symm u).1, hmem _⟩
  have hk : Continuous k := by fun_prop
  have hki : Function.Injective k := fun u v huv => by
    have h₁ := congrArg Subtype.val (g.injective huv)
    exact f.symm.injective (Subtype.ext (e.symm.injective (Subtype.ext h₁)))
  have hks : Function.Surjective k := by
    intro c
    by_contra hc
    have hn : ∀ z : Circle, ‖-(z : ℂ)‖ = 1 := fun z => (norm_neg _).trans (Circle.norm_coe z)
    have hco : Continuous fun z : Circle => (z : ℂ) := by
      first
        | fun_prop
        | exact continuous_subtype_val
        | exact Isometry.continuous fun _ _ => rfl
    let φ : Circle → ℝ := fun u => Complex.arg (-((k u / c : Circle) : ℂ))
    have hφ : Continuous φ := by
      refine continuous_iff_continuousAt.2 fun u => ?_
      have hs : -((k u / c : Circle) : ℂ) ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h₁ => hc ⟨u, ?_⟩, fun h₁ => ?_⟩
        · have h₂ : -((k u / c : Circle) : ℂ) = -1 :=
            Complex.ext_norm_arg (by rw [hn, norm_neg, norm_one])
              (by rw [h₁, Complex.arg_neg_one])
          exact div_eq_one.1 (Circle.ext (by rw [neg_inj.1 h₂, Circle.coe_one]))
        · have h₂ := hn (k u / c)
          rw [h₁, norm_zero] at h₂
          exact zero_ne_one h₂
      have h₁ : Continuous fun u => -((k u / c : Circle) : ℂ) :=
        (hco.comp (hk.div' continuous_const)).neg
      exact ContinuousAt.comp (g := Complex.arg) (f := fun u => -((k u / c : Circle) : ℂ))
        (Complex.continuousAt_arg hs) h₁.continuousAt
    have hφi : Function.Injective φ := fun u v huv => by
      have h₁ : -((k u / c : Circle) : ℂ) = -((k v / c : Circle) : ℂ) :=
        Complex.ext_norm_arg ((hn _).trans (hn _).symm) huv
      exact hki (div_left_inj.1 (Circle.ext (neg_inj.1 h₁)))
    have hψ : Continuous fun t : ℝ => φ (Circle.exp t) - φ (Circle.exp (t + π)) :=
      (hφ.comp Circle.exp.continuous).sub
        (hφ.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const)))
    have h₀ : φ (Circle.exp (π + π)) = φ (Circle.exp 0) := by
      rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]
    obtain ⟨t, ht⟩ : (0 : ℝ) ∈
        range fun t : ℝ => φ (Circle.exp t) - φ (Circle.exp (t + π)) := by
      rcases le_total (φ (Circle.exp 0)) (φ (Circle.exp π)) with h₁ | h₁
      · exact mem_range_of_exists_le_of_exists_ge hψ
          ⟨0, by simp only [zero_add]; linarith⟩ ⟨π, by simp only [h₀]; linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge hψ
          ⟨π, by simp only [h₀]; linarith⟩ ⟨0, by simp only [zero_add]; linarith⟩
    have h₁ : Circle.exp t = Circle.exp (t + π) := hφi (sub_eq_zero.1 ht)
    rw [Circle.exp_eq_exp] at h₁
    obtain ⟨m, hm⟩ := h₁
    have h₂ : π * (1 + 2 * (m : ℝ)) = 0 := by linarith
    have h₃ : 1 + 2 * (m : ℝ) = 0 := (mul_eq_zero.1 h₂).resolve_left Real.pi_ne_zero
    have h₄ : 1 + 2 * m = 0 := by exact_mod_cast h₃
    omega
  obtain ⟨u, hu⟩ := hks (g ⟨y, hy⟩)
  have h₁ : (e.symm (f.symm u).1 : M) = y := congrArg Subtype.val (g.injective hu)
  exact h₁ ▸ (e.symm (f.symm u).1).2

/-- For a partition into circles the type `(p, q)` of the neighbourhoods may be any pair of
integers: `q` cannot be zero then, and a common factor does not change the fibred solid torus. -/
theorem exists_seifertFibration_of_any_type {M : Type*} [TopologicalSpace M]
    (hM : IsOrientableManifold M) (r : Setoid M) (hr : ∀ c ∈ r.classes, Nonempty (c ≃ₜ Circle))
    (h : ∀ c ∈ r.classes, ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ c ∧ (∀ d ∈ r.classes, (d ∩ N).Nonempty → d ⊆ N) ∧
        Setoid.comap Subtype.val r = Setoid.comap e (fibredSolidTorus p q)) :
    ∃ S : SeifertFibration M, S.fibres = r := by
  refine exists_seifertFibration_of_localModels hM r fun c hc => ?_
  obtain ⟨N, p, q, e, hN, hsat, he⟩ := h c hc
  have hq : q ≠ 0 := by
    rintro rfl
    let x : N := e.symm (⟨0, by simp⟩, 1)
    have hx : (e x).1 = (0 : ℂ) := by simp [x]
    obtain ⟨g⟩ := hr _ (r.mem_classes x)
    have hs : ∀ y, r.r y x → y = x := fun y hy => by
      have hyN : y ∈ N := hsat _ (r.mem_classes (x : M)) ⟨x, r.refl _, x.2⟩ hy
      have h₁ : Setoid.comap Subtype.val r ⟨y, hyN⟩ x := hy
      rw [he] at h₁
      obtain ⟨c, hc, hyc, hxc⟩ := (Setoid.rel_iff_exists_classes _).1
        (show (fibredSolidTorus p 0).r _ _ from h₁)
      rw [Setoid.eq_of_mem_classes hc hxc (fibredSolidTorus_zero_right p hx) rfl] at hyc
      exact congrArg Subtype.val (e.injective hyc)
    have h₂ : (g.symm 1 : M) = g.symm (-1) := (hs _ (g.symm 1).2).trans (hs _ (g.symm (-1)).2).symm
    have h₃ := congrArg (fun u : Circle => (u : ℂ)) (g.symm.injective (Subtype.ext h₂))
    norm_num at h₃
  have hg : (p.gcd q : ℤ) ≠ 0 := by simp [hq]
  obtain ⟨p', q', hpq, hp', hq'⟩ := Int.exists_gcd_one (m := p) (n := q) (by omega)
  rw [mul_comm] at hp' hq'
  refine ⟨N, p', q', e, hN, hsat, Int.isCoprime_iff_gcd_eq_one.2 hpq, fun h₀ => hq ?_, ?_⟩
  · rw [hq', h₀, mul_zero]
  · rw [he, ← fibredSolidTorus_mul hg p' q', ← hp', ← hq']

/-! ### The smooth case -/

/-- The smooth case is an instance. Let `M` be a Hausdorff, second countable manifold of class
`C¹` over the half-space of dimension 3 that is orientable, and let a partition of `M` be given
such that every class has a neighbourhood `N`, a union of classes, onto which the solid torus
`Manifold3.SolidTorus` is carried by a diffeomorphism of class `C¹`, a `C¹` map `f` with image
`N` and with an inverse `g` that is `C¹` on `N`, in such a way that the fibres of a fibred solid
torus of some type `(p, q)`, with `p` and `q` coprime and `q ≠ 0`, go to the classes in `N`. Then
the partition is that of a Seifert fibration: a fibration with fibre-preserving diffeomorphisms,
as in the source, is a Seifert fibration in the present sense. -/
theorem exists_seifertFibration_of_smooth_localModels {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (r : Setoid M)
    (h : ∀ c ∈ r.classes, ∃ (N : Set M) (p q : ℤ) (f : SolidTorus → M) (g : M → SolidTorus),
      N ∈ 𝓝ˢ c ∧ (∀ d ∈ r.classes, (d ∩ N).Nonempty → d ⊆ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
        ContMDiff (𝓡∂ 3) (𝓡∂ 3) 1 f ∧ range f = N ∧ ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) 1 g N ∧
        (∀ x, g (f x) = x) ∧
        ∀ x y, r.r (f x) (f y) ↔
          (fibredSolidTorus p q).r (SolidTorus.toComplexModel x) (SolidTorus.toComplexModel y)) :
    ∃ S : SeifertFibration M, S.fibres = r := by
  refine exists_seifertFibration_of_localModels (IsOrientableManifold.of_isOrientable hM) r
    fun c hc => ?_
  obtain ⟨N, p, q, f, g, hN, hsat, hpq, hq, hf, hfN, hg, hgf, hr⟩ := h c hc
  have hmem : ∀ y, f y ∈ N := fun y => hfN ▸ mem_range_self y
  have hfg : ∀ x : N, f (g x) = x := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ : x ∈ range f := hfN ▸ hx
    rw [hgf]
  let e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle :=
    { toFun := fun x => SolidTorus.toComplexModel (g x)
      invFun := fun y => ⟨f (SolidTorus.toComplexModel.symm y), hmem _⟩
      left_inv := fun x => Subtype.ext (by simp [hfg x])
      right_inv := fun y => by simp [hgf]
      continuous_toFun :=
        SolidTorus.toComplexModel.continuous.comp hg.continuousOn.domRestrict
      continuous_invFun :=
        (hf.continuous.comp SolidTorus.toComplexModel.symm.continuous).subtype_mk _ }
  refine ⟨N, p, q, e, hN, hsat, hpq, hq, Setoid.ext fun a b => ?_⟩
  have h1 := hr (g a) (g b)
  rw [hfg a, hfg b] at h1
  exact h1

/-- The smooth criterion applies to the solid torus `Manifold3.SolidTorus`, a manifold over the
half-space, with the identity as diffeomorphism: it is Seifert fibred by the fibres of every type
`(p, q)` with `p` and `q` coprime and `q ≠ 0`. -/
theorem exists_seifertFibration_smooth_solidTorus {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0) :
    ∃ S : SeifertFibration SolidTorus, ∀ x y, S.fibres.r x y ↔
      (fibredSolidTorus p q).r (SolidTorus.toComplexModel x) (SolidTorus.toComplexModel y) := by
  obtain ⟨S, hS⟩ := exists_seifertFibration_of_smooth_localModels SolidTorus.isOrientable
    (Setoid.comap SolidTorus.toComplexModel (fibredSolidTorus p q)) fun c _ =>
      ⟨univ, p, q, id, id, Filter.univ_mem, fun d _ _ => subset_univ d, hpq, hq, contMDiff_id,
        range_id, contMDiffOn_id, fun _ => rfl, fun _ _ => Iff.rfl⟩
  exact ⟨S, fun x y => by rw [hS]; rfl⟩

/-! ### The standing hypothesis: orientable 3-manifolds -/

/-- A Seifert fibred space is an orientable 3-manifold: it is Hausdorff and second countable, and
it has an atlas of class `C¹` over the half-space of dimension 3 for which it is orientable. -/
theorem exists_isOrientable_of_seifertFibration {M : Type*} [TopologicalSpace M]
    (S : SeifertFibration M) :
    T2Space M ∧ SecondCountableTopology M ∧
      ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) 1 M),
        Manifold.IsOrientableB (𝓡∂ 3) M :=
  S.isOrientableManifold

/-- A Hausdorff, second countable manifold over the half-space of dimension 3 that is orientable
in the sense of `Manifold.IsOrientableB` is an orientable 3-manifold. -/
theorem isOrientableManifold_of_isOrientable {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    (h : Manifold.IsOrientableB (𝓡∂ 3) M) : IsOrientableManifold M :=
  IsOrientableManifold.of_isOrientable h

/-- The atlas does not matter: on a Hausdorff, second countable space with a structure of class
`C¹` over the half-space of dimension 3, with or without boundary, being an orientable 3-manifold
is the orientability of that structure in the sense of `Manifold.IsOrientableB`. -/
theorem isOrientableManifold_iff_isOrientable {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] :
    IsOrientableManifold M ↔ Manifold.IsOrientableB (𝓡∂ 3) M :=
  Manifold3.isOrientableManifold_iff_isOrientable

/-- The three-sphere, the solid torus `D² × S¹` and the three-torus are orientable
3-manifolds. -/
theorem isOrientableManifold_sphere_solidTorus_torus3 :
    IsOrientableManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsOrientableManifold (closedBall (0 : ℂ) 1 × Circle) ∧
      IsOrientableManifold ((Circle × Circle) × Circle) :=
  ⟨isOrientableManifold_sphere, isOrientableManifold_solidTorus, isOrientableManifold_torus3⟩

/-- Being an orientable 3-manifold is a property of the homeomorphism type. -/
theorem isOrientableManifold_congr {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (h : M ≃ₜ M') : IsOrientableManifold M ↔ IsOrientableManifold M' :=
  ⟨fun hM => hM.of_homeomorph h, fun hM => hM.of_homeomorph h.symm⟩

/-- An open subset of an orientable 3-manifold is an orientable 3-manifold. -/
theorem isOrientableManifold_of_isOpen {M : Type*} [TopologicalSpace M]
    (hM : IsOrientableManifold M) {U : Set M} (hU : IsOpen U) : IsOrientableManifold U :=
  hM.of_isOpen hU

/-- The empty space is an orientable 3-manifold. -/
theorem isOrientableManifold_empty : IsOrientableManifold Empty :=
  IsOrientableManifold.of_isEmpty

/-- A one-point space is not an orientable 3-manifold: a non-empty open subset of the half-space
has more than one point. -/
theorem not_isOrientableManifold_unit : ¬ IsOrientableManifold Unit :=
  not_isOrientableManifold_of_subsingleton

/-- The torus bundle of the reflection `(a, b) ↦ (a, b⁻¹)`, the product of the Klein bottle and
the circle, is a compact, Hausdorff, second countable smooth manifold over the half-space of
dimension 3, but it is not an orientable 3-manifold: no atlas of class `C¹` of this space over
the half-space is orientable. -/
theorem not_isOrientableManifold_reflectionTorusBundle :
    CompactSpace ReflectionTorusBundle ∧ T2Space ReflectionTorusBundle ∧
      SecondCountableTopology ReflectionTorusBundle ∧
      IsManifold (𝓡∂ 3) ∞ ReflectionTorusBundle ∧
      ¬ IsOrientableManifold ReflectionTorusBundle := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rintro ⟨-, -, cs, hm, ho⟩
  exact ReflectionTorusBundle.not_isOrientable_of_chartedSpace cs hm ho

/-- The torus bundle of the reflection is the quotient of `S¹ × S¹ × ℝ` by the identifications
`(a, b, t) ∼ (a, b⁻¹, t + 1)`: the product of the circle and the Klein bottle. -/
theorem exists_isQuotientMap_reflectionTorusBundle :
    ∃ q : (Circle × Circle) × ℝ → ReflectionTorusBundle, Topology.IsQuotientMap q ∧
      ∀ p p' : (Circle × Circle) × ℝ, q p = q p' ↔
        ∃ n : ℤ, p' = ((p.1.1, if Even n then p.1.2 else p.1.2⁻¹), p.2 + n) :=
  ⟨ReflectionTorusBundle.torusProj, ReflectionTorusBundle.isQuotientMap_torusProj,
    fun _ _ => ReflectionTorusBundle.torusProj_eq_iff⟩

/-- The product of the Klein bottle and the circle, a compact, Hausdorff, second countable smooth
manifold over the half-space of dimension 3, carries no Seifert fibration: it is not
orientable. -/
theorem isEmpty_seifertFibration_reflectionTorusBundle :
    CompactSpace ReflectionTorusBundle ∧ T2Space ReflectionTorusBundle ∧
      SecondCountableTopology ReflectionTorusBundle ∧
      IsManifold (𝓡∂ 3) ∞ ReflectionTorusBundle ∧
      IsEmpty (SeifertFibration ReflectionTorusBundle) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun S => not_isOrientableManifold_reflectionTorusBundle.2.2.2.2 S.isOrientableManifold⟩⟩

/-- The same without reference to a model: a space `X` presented as the quotient of
`S¹ × S¹ × ℝ` by the identifications `(a, b, t) ∼ (a, b⁻¹, t + 1)`, that is, the product of the
circle and the Klein bottle, carries no Seifert fibration.  The three-torus carries one
(`exists_seifertFibration_torus3`). -/
theorem isEmpty_seifertFibration_of_kleinBottle_prod_circle {X : Type*} [TopologicalSpace X]
    {q : (Circle × Circle) × ℝ → X} (hq : Topology.IsQuotientMap q)
    (hq' : ∀ p p' : (Circle × Circle) × ℝ, q p = q p' ↔
      ∃ n : ℤ, p' = ((p.1.1, if Even n then p.1.2 else p.1.2⁻¹), p.2 + n)) :
    IsEmpty (SeifertFibration X) := by
  obtain ⟨e⟩ := ReflectionTorusBundle.nonempty_homeomorph_of_isQuotientMap hq hq'
  exact ⟨fun S => not_isOrientableManifold_reflectionTorusBundle.2.2.2.2
    (S.isOrientableManifold.of_homeomorph e)⟩

/-- The atlas does not matter for a Seifert fibration: if `M` carries a Seifert fibration, then
every structure of class `C¹` on `M` over the half-space of dimension 3 is orientable in the
sense of `Manifold.IsOrientableB`, not only the one that the definition asks to exist. -/
theorem isOrientable_of_seifertFibration {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] (S : SeifertFibration M) :
    Manifold.IsOrientableB (𝓡∂ 3) M := by
  have := S.isOrientableManifold.1
  have := S.isOrientableManifold.2.1
  exact isOrientableManifold_iff_isOrientable.1 S.isOrientableManifold

end Manifold3.SeifertFibredSanity
