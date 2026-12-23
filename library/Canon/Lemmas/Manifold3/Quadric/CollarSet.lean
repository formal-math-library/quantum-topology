/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.Collar

/-!
# The disc bundle of the quadric and its collar, as sets

The disc bundle `|b| ≤ 1/8` of the quadric is compact and connected: it is the image of the
product of the unit sphere and the closed ball of radius `1/8` under
`(a, w) ↦ (√(1 + |b|²) a, b)`, where `b = w - (a ⬝ w) a`.  Its interior is the open disc bundle
`|b| < 1/8`, and its frontier, the sphere bundle `|b| = 1/8`, lies in the level `s = 0` of the
collar `(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)`, `t = 1/8 - s`.  The collar is continuous,
injective on `|s| < 1/16`, and there it meets the disc bundle exactly in `s ≥ 0`.

## Main definitions and results

* `Manifold3.Quadric.discBundle`: the disc bundle `|b| ≤ 1/8`.
* `Manifold3.Quadric.isCompact_discBundle`, `Manifold3.Quadric.isConnected_discBundle`.
* `Manifold3.Quadric.interior_discBundle`, `Manifold3.Quadric.frontier_discBundle_subset`.
* `Manifold3.Quadric.continuous_collar`, `Manifold3.Quadric.injOn_collar`,
  `Manifold3.Quadric.collar_mem_discBundle_iff`.
-/

open Metric
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

/-- The disc bundle `|b| ≤ 1/8` of the quadric. -/
def discBundle : Set Space :=
  {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64}

/-! ### The disc bundle as the image of a product -/

/-- The square of the norm of a vector of `ℝ³` is the sum of the squares of its coordinates. -/
theorem norm_sq_eq_sum (a : EuclideanSpace ℝ (Fin 3)) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The part `w - (a ⬝ w) a` of a vector `w` of `ℝ³`: for a unit vector `a`, the component of
`w` orthogonal to `a`. -/
def tangentPart (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  p.2 - (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) • p.1

/-- The map `(a, w) ↦ (√(1 + |b|²) a, b)`, `b = w - (a ⬝ w) a`, which carries the product of the
unit sphere and the closed ball of radius `1/8` onto the disc bundle. -/
def discBundleParam (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (√(1 + (tangentPart p 0 ^ 2 + tangentPart p 1 ^ 2 + tangentPart p 2 ^ 2)) • p.1,
    tangentPart p)

/-- The part `w - (a ⬝ w) a` depends continuously on the pair `(a, w)`. -/
theorem continuous_tangentPart : Continuous tangentPart := by
  have h1 : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_fst
  have h2 : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  exact continuous_snd.sub
    (((((h1 0).mul (h2 0)).add ((h1 1).mul (h2 1))).add ((h1 2).mul (h2 2))).smul continuous_fst)

/-- The map `(a, w) ↦ (√(1 + |b|²) a, b)` is continuous. -/
theorem continuous_discBundleParam : Continuous discBundleParam := by
  have h : ∀ i : Fin 3, Continuous
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => tangentPart p i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_tangentPart
  exact ((Real.continuous_sqrt.comp (continuous_const.add
    ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)))).smul continuous_fst).prodMk
    continuous_tangentPart

/-- The coordinates of the part `w - (a ⬝ w) a`. -/
theorem tangentPart_apply (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    tangentPart p i = p.2 i - (p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2) * p.1 i :=
  rfl

/-- The part `w - (a ⬝ w) a` of a vector `w` orthogonal to `a` is `w`. -/
theorem tangentPart_of_orthogonal {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (h : p.1 0 * p.2 0 + p.1 1 * p.2 1 + p.1 2 * p.2 2 = 0) : tangentPart p = p.2 := by
  rw [tangentPart, h, zero_smul, sub_zero]

/-- A pair `(√(1 + |b|²) a, b)`, where `a` is a unit vector orthogonal to `b` and `|b| < 1/4`,
lies in the region. -/
theorem sqrt_smul_mem_region {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (hab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 < 1 / 16) :
    (√(1 + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) • a, b) ∈ region := by
  have hc2 : √(1 + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) ^ 2 = 1 + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) :=
    Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, hb⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination √(1 + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) * hab
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * hc2 +
      (1 + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) * ha

/-- The pairs of the points of the disc bundle are the images of the pairs of a unit vector and
a vector of norm at most `1/8` under `(a, w) ↦ (√(1 + |b|²) a, b)`, `b = w - (a ⬝ w) a`. -/
theorem val_image_discBundle :
    Space.val '' discBundle = discBundleParam ''
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 8)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, -⟩ := x.val_mem
    have hx' : x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64 := hx
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(1 + (x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2)) :=
      ⟨_, rfl⟩
    have hc2 : c ^ 2 = 1 + (x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2) := by
      rw [hc]
      exact Real.sq_sqrt (by positivity)
    have hcpos : 0 < c := by
      rw [hc]
      exact Real.sqrt_pos.2 (by positivity)
    have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hcpos.ne'
    have hd : tangentPart (c⁻¹ • x.val.1, x.val.2) = x.val.2 := by
      refine tangentPart_of_orthogonal ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination c⁻¹ * h1
    refine ⟨(c⁻¹ • x.val.1, x.val.2), ⟨?_, ?_⟩, ?_⟩
    · have h3 : ‖c⁻¹ • x.val.1‖ ^ 2 = 1 := by
        rw [norm_sq_eq_sum]
        simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination c⁻¹ ^ 2 * (h2 - hc2) + (c⁻¹ * c + 1) * hcc
      exact mem_sphere_zero_iff_norm.2
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3)
    · have h3 : ‖x.val.2‖ ^ 2 ≤ (1 / 8) ^ 2 := by
        rw [norm_sq_eq_sum]
        linarith
      exact mem_closedBall_zero_iff.2 (le_of_sq_le_sq h3 (by norm_num))
    · rw [discBundleParam, hd, ← hc, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  · rintro _ ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩
    have ha1 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
      rw [← norm_sq_eq_sum, mem_sphere_zero_iff_norm.1 ha, one_pow]
    have hw1 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ 1 / 64 := by
      rw [← norm_sq_eq_sum]
      have h3 := mem_closedBall_zero_iff.1 hw
      nlinarith [norm_nonneg w]
    have hab : a 0 * tangentPart (a, w) 0 + a 1 * tangentPart (a, w) 1 +
        a 2 * tangentPart (a, w) 2 = 0 := by
      simp only [tangentPart_apply]
      linear_combination (-(a 0 * w 0 + a 1 * w 1 + a 2 * w 2)) * ha1
    have hn : tangentPart (a, w) 0 ^ 2 + tangentPart (a, w) 1 ^ 2 + tangentPart (a, w) 2 ^ 2 =
        w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 - (a 0 * w 0 + a 1 * w 1 + a 2 * w 2) ^ 2 := by
      simp only [tangentPart_apply]
      linear_combination (a 0 * w 0 + a 1 * w 1 + a 2 * w 2) ^ 2 * ha1
    have hle : tangentPart (a, w) 0 ^ 2 + tangentPart (a, w) 1 ^ 2 + tangentPart (a, w) 2 ^ 2 ≤
        1 / 64 := by
      rw [hn]
      nlinarith [sq_nonneg (a 0 * w 0 + a 1 * w 1 + a 2 * w 2)]
    exact ⟨Space.mk (discBundleParam (a, w))
      (sqrt_smul_mem_region ha1 hab (hle.trans_lt (by norm_num))), hle, Space.val_mk _ _⟩

/-- The disc bundle `|b| ≤ 1/8` of the quadric is compact. -/
theorem isCompact_discBundle : IsCompact discBundle := by
  rw [Space.isEmbedding_val.isInducing.isCompact_iff, val_image_discBundle]
  exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image continuous_discBundleParam

/-- The disc bundle `|b| ≤ 1/8` of the quadric is connected. -/
theorem isConnected_discBundle : IsConnected discBundle := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h1 : IsConnected (Space.val '' discBundle) := by
    rw [val_image_discBundle]
    exact ((isConnected_sphere hrank 0 zero_le_one).prod
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 / 8)).isConnected
        (nonempty_closedBall.2 (by norm_num)))).image _ continuous_discBundleParam.continuousOn
  exact ⟨Set.image_nonempty.1 h1.nonempty,
    Space.isEmbedding_val.isInducing.isPreconnected_image.1 h1.isPreconnected⟩

/-! ### The collar -/

/-- The vector of the imaginary coordinates depends continuously on the quaternion. -/
theorem continuous_imVec : Continuous imVec := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK

/-- The clipped parameter `1/8 - s` depends continuously on `s`. -/
theorem continuous_collarParam : Continuous collarParam :=
  continuous_const.sub (continuous_const.max (continuous_id.min continuous_const))

/-- The collar `(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)`, `t = 1/8 - s`, is continuous. -/
theorem continuous_collar : Continuous collar := by
  have h1 : Continuous fun p : ℝ × SphereQuotient Quaternion.signSubgroup =>
      (Quaternion.adPairHomeomorph p.2 : ℍ[ℝ] × ℍ[ℝ]) :=
    continuous_subtype_val.comp (Quaternion.adPairHomeomorph.continuous.comp continuous_snd)
  have h2 : Continuous fun p : ℝ × SphereQuotient Quaternion.signSubgroup => collarParam p.1 :=
    continuous_collarParam.comp continuous_fst
  have h3 : Continuous fun p : ℝ × SphereQuotient Quaternion.signSubgroup =>
      collarPair (collarParam p.1) (Quaternion.adPairHomeomorph p.2 : ℍ[ℝ] × ℍ[ℝ]) :=
    ((Real.continuous_sqrt.comp (continuous_const.add (h2.pow 2))).smul
      (continuous_imVec.comp (continuous_fst.comp h1))).prodMk
      (h2.smul (continuous_imVec.comp (continuous_snd.comp h1)))
  exact h3.subtype_mk _

/-- The second vector of a point `collar (s, ±p)` of the collar has square norm `t²`, where `t`
is the clipped parameter `1/8 - s`. -/
theorem collar_val_snd_sq (p : ℝ × SphereQuotient Quaternion.signSubgroup) :
    (collar p).val.2 0 ^ 2 + (collar p).val.2 1 ^ 2 + (collar p).val.2 2 ^ 2 =
      collarParam p.1 ^ 2 := by
  obtain ⟨-, hb, -⟩ := (Quaternion.adPairHomeomorph p.2).2
  obtain ⟨-, hb1⟩ := re_eq_zero_and_of_mul_self hb
  rw [collar_val]
  simp only [collarPair, PiLp.smul_apply, smul_eq_mul, imVec_apply_zero, imVec_apply_one,
    imVec_apply_two]
  linear_combination collarParam p.1 ^ 2 * hb1

/-- On `|s| < 1/16`, a point `collar (s, ±p)` of the collar lies in the disc bundle `|b| ≤ 1/8`
exactly when `0 ≤ s`. -/
theorem collar_mem_discBundle_iff (p : ℝ × SphereQuotient Quaternion.signSubgroup)
    (hp : |p.1| < 1 / 16) : collar p ∈ discBundle ↔ 0 ≤ p.1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  change (collar p).val.2 0 ^ 2 + (collar p).val.2 1 ^ 2 + (collar p).val.2 2 ^ 2 ≤ 1 / 64 ↔ _
  rw [collar_val_snd_sq, collarParam_of_abs_lt hp]
  constructor
  · intro h
    by_contra hneg
    nlinarith [not_le.1 hneg]
  · intro h
    nlinarith

/-- Two imaginary quaternions with the same vector of imaginary coordinates are equal. -/
theorem eq_of_imVec_eq {a b : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0) (h : imVec a = imVec b) :
    a = b := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [imVec_apply_zero, imVec_apply_one, imVec_apply_two] at h0 h1 h2
  exact Quaternion.ext _ _ (ha.trans hb.symm) h0 h1 h2

/-- The collar is injective on `|s| < 1/16`. -/
theorem injOn_collar : Set.InjOn collar {p | |p.1| < 1 / 16} := by
  rintro ⟨s, P⟩ hs ⟨s', P'⟩ hs' h
  have hs1 : |s| < 1 / 16 := hs
  have hs1' : |s'| < 1 / 16 := hs'
  obtain ⟨hl, hu⟩ := abs_lt.1 hs1
  obtain ⟨hl', hu'⟩ := abs_lt.1 hs1'
  have hsq : collarParam s ^ 2 = collarParam s' ^ 2 := by
    rw [← collar_val_snd_sq (s, P), ← collar_val_snd_sq (s', P'), h]
  rw [collarParam_of_abs_lt hs1, collarParam_of_abs_lt hs1'] at hsq
  have hss : s = s' := by
    have h3 : (s - s') * (1 / 4 - s - s') = 0 := by linear_combination -hsq
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  subst hss
  have hval := congrArg Space.val h
  rw [collar_val, collar_val, collarParam_of_abs_lt hs1] at hval
  obtain ⟨ha, hb, -⟩ := (Quaternion.adPairHomeomorph P).2
  obtain ⟨ha', hb', -⟩ := (Quaternion.adPairHomeomorph P').2
  have hc : √(1 + (1 / 8 - s) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have ht : (1 / 8 - s : ℝ) ≠ 0 := by linarith
  have e1 : (Quaternion.adPairHomeomorph P : ℍ[ℝ] × ℍ[ℝ]).1 =
      (Quaternion.adPairHomeomorph P' : ℍ[ℝ] × ℍ[ℝ]).1 :=
    eq_of_imVec_eq (re_eq_zero_and_of_mul_self ha).1 (re_eq_zero_and_of_mul_self ha').1
      (smul_right_injective _ hc (congrArg Prod.fst hval))
  have e2 : (Quaternion.adPairHomeomorph P : ℍ[ℝ] × ℍ[ℝ]).2 =
      (Quaternion.adPairHomeomorph P' : ℍ[ℝ] × ℍ[ℝ]).2 :=
    eq_of_imVec_eq (re_eq_zero_and_of_mul_self hb).1 (re_eq_zero_and_of_mul_self hb').1
      (smul_right_injective _ ht (congrArg Prod.snd hval))
  have hP : P = P' := Quaternion.adPairHomeomorph.injective (Subtype.ext (Prod.ext e1 e2))
  rw [hP]

/-! ### Interior and frontier of the disc bundle -/

/-- The square norm of the second vector depends continuously on the point of the quadric. -/
theorem continuous_val_snd_sq :
    Continuous fun x : Space => x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 := by
  have h : ∀ i : Fin 3, Continuous fun x : Space => x.val.2 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_snd.comp Space.continuous_val)
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

/-- The disc bundle is closed in the quadric. -/
theorem isClosed_discBundle : IsClosed discBundle :=
  isClosed_le continuous_val_snd_sq continuous_const

/-- An imaginary quaternion of norm one is a square root of `-1`. -/
theorem mul_self_eq_neg_one_of_re_eq_zero {a : ℍ[ℝ]} (ha0 : a.re = 0)
    (ha : a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 = 1) : a * a = -1 := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one, ha0]
    linear_combination -ha
  · simp only [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_one, ha0]
    ring
  · simp only [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_one, ha0]
    ring
  · simp only [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_one, ha0]
    ring

/-- Two imaginary quaternions of norm one with orthogonal vectors are a pair of anticommuting
square roots of `-1`. -/
theorem mem_imPairs_of_re_eq_zero {u v : ℍ[ℝ]} (hu0 : u.re = 0) (hv0 : v.re = 0)
    (hu : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1) (hv : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1)
    (huv : u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK = 0) :
    (u, v) ∈ Quaternion.ImPairs := by
  refine ⟨mul_self_eq_neg_one_of_re_eq_zero hu0 hu, mul_self_eq_neg_one_of_re_eq_zero hv0 hv, ?_⟩
  change u * v = -(v * u)
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_
  · simp only [Quaternion.re_mul, Quaternion.re_neg, hu0, hv0]
    linear_combination -2 * huv
  · simp only [Quaternion.imI_mul, Quaternion.imI_neg, hu0, hv0]
    ring
  · simp only [Quaternion.imJ_mul, Quaternion.imJ_neg, hu0, hv0]
    ring
  · simp only [Quaternion.imK_mul, Quaternion.imK_neg, hu0, hv0]
    ring

/-- Two vectors of `ℝ³` with the same three coordinates are equal. -/
theorem ext_three {a b : EuclideanSpace ℝ (Fin 3)} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The imaginary quaternion whose imaginary coordinates are those of a vector of `ℝ³`. -/
def ofImVec (a : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  ⟨0, a 0, a 1, a 2⟩

/-- The imaginary quaternion of a vector has real part `0`. -/
theorem ofImVec_re (a : EuclideanSpace ℝ (Fin 3)) : (ofImVec a).re = 0 := rfl

/-- The first imaginary coordinate of the imaginary quaternion of a vector. -/
theorem ofImVec_imI (a : EuclideanSpace ℝ (Fin 3)) : (ofImVec a).imI = a 0 := rfl

/-- The second imaginary coordinate of the imaginary quaternion of a vector. -/
theorem ofImVec_imJ (a : EuclideanSpace ℝ (Fin 3)) : (ofImVec a).imJ = a 1 := rfl

/-- The third imaginary coordinate of the imaginary quaternion of a vector. -/
theorem ofImVec_imK (a : EuclideanSpace ℝ (Fin 3)) : (ofImVec a).imK = a 2 := rfl

/-- The vector of the imaginary coordinates of the imaginary quaternion of a vector is the
vector. -/
theorem imVec_ofImVec (a : EuclideanSpace ℝ (Fin 3)) : imVec (ofImVec a) = a :=
  ext_three rfl rfl rfl

/-- Every point of the sphere bundle `|b| = 1/8` lies in the level `s = 0` of the collar. -/
theorem exists_collar_zero_eq {x : Space}
    (hx : x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 = 1 / 64) :
    ∃ P : SphereQuotient Quaternion.signSubgroup, collar (0, P) = x := by
  obtain ⟨h1, h2, -⟩ := x.val_mem
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(1 + (1 / 8 : ℝ) ^ 2) := ⟨_, rfl⟩
  have hc2 : c ^ 2 = 1 + (1 / 8 : ℝ) ^ 2 := by
    rw [hc]
    exact Real.sq_sqrt (by positivity)
  have hcpos : 0 < c := by
    rw [hc]
    exact Real.sqrt_pos.2 (by positivity)
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hcpos.ne'
  have huv : (ofImVec (c⁻¹ • x.val.1), ofImVec ((8 : ℝ) • x.val.2)) ∈ Quaternion.ImPairs := by
    refine mem_imPairs_of_re_eq_zero (ofImVec_re _) (ofImVec_re _) ?_ ?_ ?_
    · simp only [ofImVec_imI, ofImVec_imJ, ofImVec_imK, PiLp.smul_apply, smul_eq_mul]
      linear_combination c⁻¹ ^ 2 * (h2 + hx - hc2) + (c⁻¹ * c + 1) * hcc
    · simp only [ofImVec_imI, ofImVec_imJ, ofImVec_imK, PiLp.smul_apply, smul_eq_mul]
      linear_combination 64 * hx
    · simp only [ofImVec_imI, ofImVec_imJ, ofImVec_imK, PiLp.smul_apply, smul_eq_mul]
      linear_combination 8 * c⁻¹ * h1
  refine ⟨Quaternion.adPairHomeomorph.symm ⟨_, huv⟩, Space.val_injective ?_⟩
  rw [collar_val, Homeomorph.apply_symm_apply,
    collarParam_of_abs_lt (by norm_num : |(0 : ℝ)| < 1 / 16), sub_zero, collarPair, ← hc,
    imVec_ofImVec, imVec_ofImVec, smul_smul, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul,
    show (1 / 8 * 8 : ℝ) = 1 by norm_num, one_smul]

/-- The interior of the disc bundle `|b| ≤ 1/8` in the quadric is the open disc bundle
`|b| < 1/8`. -/
theorem interior_discBundle :
    interior discBundle =
      {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 < 1 / 64} := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hlt
    have hmem : x ∈ discBundle := interior_subset hx
    have hle : x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64 := hmem
    obtain ⟨P, rfl⟩ := exists_collar_zero_eq (le_antisymm hle (not_lt.1 hlt))
    have hcont : Continuous fun s : ℝ => collar (s, P) :=
      continuous_collar.comp (continuous_id.prodMk continuous_const)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hx))
    have hm : 0 < min (ε / 2) (1 / 32) := lt_min (by positivity) (by norm_num)
    have hs1 : -min (ε / 2) (1 / 32) ∈ ball (0 : ℝ) ε := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos hm]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hs2 : |(-min (ε / 2) (1 / 32) : ℝ)| < 1 / 16 := by
      rw [abs_neg, abs_of_pos hm]
      exact (min_le_right _ _).trans_lt (by norm_num)
    have h0 := (collar_mem_discBundle_iff (-min (ε / 2) (1 / 32), P) hs2).1
      (interior_subset (hball hs1))
    have h0' : (0 : ℝ) ≤ -min (ε / 2) (1 / 32) := h0
    linarith
  · refine interior_maximal (fun x hx => ?_) (isOpen_lt continuous_val_snd_sq continuous_const)
    change x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64
    exact le_of_lt hx

/-- The frontier of the disc bundle `|b| ≤ 1/8` in the quadric lies in the level `s = 0` of the
collar. -/
theorem frontier_discBundle_subset : frontier discBundle ⊆ collar '' {p | p.1 = 0} := by
  intro x hx
  rw [isClosed_discBundle.frontier_eq, interior_discBundle] at hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨P, hP⟩ := exists_collar_zero_eq (le_antisymm hx1 (not_lt.1 hx2))
  exact ⟨(0, P), rfl, hP⟩

end Quadric

end Manifold3
