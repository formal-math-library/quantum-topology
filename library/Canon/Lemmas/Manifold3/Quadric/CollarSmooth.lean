/-
The collar of the disc bundle of the quadric is a local diffeomorphism.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.Quadric.Collar
import Canon.Lemmas.Manifold3.Quadric.Flat
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The collar of the disc bundle of the quadric is a local diffeomorphism

The map `Manifold3.Quadric.collar`, `(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)` with `t = 1/8 - s`,
from the product of the line and real projective three-space to the part `|b| < 1/4` of the
quadric, is a local diffeomorphism at the points with `|s| < 1/16`.

The proof reads the collar on the product of the line and the unit quaternions, which covers
the source.  There the collar followed by the immersion of the quadric in `ℝ⁴` is the
restriction of a smooth map of `ℝ × ℍ`, so the collar is smooth.  Its differential is injective:
the chart map of the quadric is the restriction of the complex model map
`z ↦ ((1 + i z₂) z₀, (1 + i z₂) z₁, z₀² + z₁² + z₂²)`, whose derivative is injective at the points
of the quadric with `|Im z₂| < 1/4`; and a vector `(σ, η)` at `(s, q)`, with `η` orthogonal to
`q`, that the derivative of `(s, x) ↦ (√(1 + t²) x i x̄, t x j x̄)` kills has `σ = 0`, by the
component of the second entry along `q j q̄`, and then `q̄ η` commutes with `i` and `j` and has no
real part, so `η = 0`.  The source and the target have dimension four, and the inverse function
theorem applies.

## Main results

* `Quaternion.exists_hasFDerivAt_mul_mul_star`: the derivative of `x ↦ x e x̄`.
* `Manifold3.Quadric.eq_zero_of_collarQuat_derivative`: the quaternion algebra of the proof.
* `Manifold3.Quadric.exists_hasFDerivAt_complexModel_collarPair`: the derivative of the collar
  in the complex model is injective on the tangent vectors.
* `Manifold3.Quadric.isLocalDiffeomorphAt_collar_mk`: the collar on the product of the line and
  the unit quaternions is a local diffeomorphism at the points with `|s| < 1/16`.
* `Manifold3.Quadric.isLocalDiffeomorphAt_collar`: the collar is a local diffeomorphism at the
  points with `|s| < 1/16`.
-/

open Metric
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace Quaternion

/-- Conjugation of the real quaternions, as a continuous linear map. -/
def starCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    (IsLinearMap.mk' (star : ℍ[ℝ] → ℍ[ℝ]) ⟨star_add, fun r x => Quaternion.star_smul r x⟩)

/-- The continuous linear map of conjugation is conjugation. -/
theorem starCLM_apply (x : ℍ[ℝ]) : starCLM x = star x := rfl

/-- The derivative of the conjugation orbit map `x ↦ x e x̄` of the quaternions at `q` is
`η ↦ η e q̄ + q e η̄`. -/
theorem exists_hasFDerivAt_mul_mul_star (e q : ℍ[ℝ]) :
    ∃ D : ℍ[ℝ] →L[ℝ] ℍ[ℝ], HasFDerivAt (fun x : ℍ[ℝ] => x * e * star x) D q ∧
      ∀ η, D η = η * e * star q + q * e * star η := by
  have h1 : HasFDerivAt (fun x : ℍ[ℝ] => x * e) ((ContinuousLinearMap.id ℝ ℍ[ℝ]).smulRight e) q :=
    (hasFDerivAt_id q).mul_const' e
  have h2 : HasFDerivAt (fun x : ℍ[ℝ] => star x) starCLM q := starCLM.hasFDerivAt
  refine ⟨_, h1.mul' h2, fun η => ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, starCLM_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, smul_eq_mul]
  exact add_comm _ _

/-- The real part of `ā b` is the inner product of the quaternions `a` and `b`. -/
theorem re_star_mul_eq_inner (a b : ℍ[ℝ]) : (star a * b).re = inner ℝ a b := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- The conjugation orbit of a quaternion with vanishing real part consists of quaternions with
vanishing real part. -/
theorem re_mul_mul_star {e : ℍ[ℝ]} (he : e.re = 0) (x : ℍ[ℝ]) : (x * e * star x).re = 0 := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, he]
  ring

/-- The derivative of the conjugation orbit map of a quaternion with vanishing real part takes
its values in the quaternions with vanishing real part. -/
theorem re_mul_mul_star_add {e : ℍ[ℝ]} (he : e.re = 0) (x η : ℍ[ℝ]) :
    (η * e * star x + x * e * star η).re = 0 := by
  simp only [Quaternion.re_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, he]
  ring

end Quaternion

namespace Manifold3

namespace Quadric

/-! ### The quaternionic form of the collar -/

/-- The quaternionic form of the collar: `(s, x) ↦ (√(1 + t²) x e₁ x̄, t x e₂ x̄)`, `t = 1/8 - s`,
for two quaternions `e₁`, `e₂`. -/
def collarQuat (e₁ e₂ : ℍ[ℝ]) (y : ℝ × ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (√(1 + (1 / 8 - y.1) ^ 2) • (y.2 * e₁ * star y.2), (1 / 8 - y.1) • (y.2 * e₂ * star y.2))

/-- The derivative of the quaternionic form of the collar at `(s, x)`: the vector `(σ, η)` goes
to `(c σ x e₁ x̄ + √(1 + t²) (η e₁ x̄ + x e₁ η̄), -σ x e₂ x̄ + t (η e₂ x̄ + x e₂ η̄))`, where `c` is
the derivative of `s ↦ √(1 + t²)`. -/
theorem exists_hasFDerivAt_collarQuat (e₁ e₂ : ℍ[ℝ]) (y : ℝ × ℍ[ℝ]) :
    ∃ (c : ℝ) (D : ℝ × ℍ[ℝ] →L[ℝ] ℍ[ℝ] × ℍ[ℝ]), HasFDerivAt (collarQuat e₁ e₂) D y ∧
      ∀ u, D u = ((c * u.1) • (y.2 * e₁ * star y.2) +
          √(1 + (1 / 8 - y.1) ^ 2) • (u.2 * e₁ * star y.2 + y.2 * e₁ * star u.2),
        (-u.1) • (y.2 * e₂ * star y.2) +
          (1 / 8 - y.1) • (u.2 * e₂ * star y.2 + y.2 * e₂ * star u.2)) := by
  obtain ⟨DA, hDA, hDA'⟩ := Quaternion.exists_hasFDerivAt_mul_mul_star e₁ y.2
  obtain ⟨DB, hDB, hDB'⟩ := Quaternion.exists_hasFDerivAt_mul_mul_star e₂ y.2
  have hτ : HasFDerivAt (fun y : ℝ × ℍ[ℝ] => 1 / 8 - y.1) (-ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]) y :=
    hasFDerivAt_fst.const_sub (1 / 8)
  have hpos : (1 : ℝ) + (1 / 8 - y.1) ^ 2 ≠ 0 := by positivity
  have hρ := ((hτ.pow 2).const_add 1).sqrt hpos
  have hA : HasFDerivAt (fun y : ℝ × ℍ[ℝ] => y.2 * e₁ * star y.2)
      (DA ∘L ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]) y := hDA.comp y hasFDerivAt_snd
  have hB : HasFDerivAt (fun y : ℝ × ℍ[ℝ] => y.2 * e₂ * star y.2)
      (DB ∘L ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]) y := hDB.comp y hasFDerivAt_snd
  refine ⟨-((1 / 8 - y.1) / √(1 + (1 / 8 - y.1) ^ 2)), _, (hρ.smul hA).prodMk (hτ.smul hB),
    fun u => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hDA', hDB', Prod.mk.injEq]
  constructor
  · module
  · module

/-- **The differential of the quaternionic collar is injective on the tangent vectors**: a
pair `(σ, η)` with `η` orthogonal to the unit quaternion `q` on which the two components of the
differential of `(s, x) ↦ (r x e₁ x̄, t x e₂ x̄)` vanish is zero, when `r ≠ 0`, `t ≠ 0`, the
quaternion `e₂` is `j`, and only the real quaternions commute with `e₁` and `e₂`. -/
theorem eq_zero_of_collarQuat_derivative {q η e₁ e₂ : ℍ[ℝ]} {σ c r t : ℝ}
    (he₂ : e₂.imI = 0 ∧ e₂.imJ = 1 ∧ e₂.imK = 0)
    (hcomm : ∀ u : ℍ[ℝ], u * e₁ = e₁ * u → u * e₂ = e₂ * u → ∃ x : ℝ, u = x)
    (hq : star q * q = 1) (hq' : q * star q = 1) (hη : (star q * η).re = 0) (hr : r ≠ 0)
    (ht : t ≠ 0)
    (h1 : (c * σ) • (q * e₁ * star q) + r • (η * e₁ * star q + q * e₁ * star η) = 0)
    (h2 : (-σ) • (q * e₂ * star q) + t • (η * e₂ * star q + q * e₂ * star η) = 0) :
    σ = 0 ∧ η = 0 := by
  set X : ℍ[ℝ] := star q * η with hX
  have hηX : η = q * X := by rw [hX, ← mul_assoc, hq', one_mul]
  have hXs : star η = -(X * star q) := by
    rw [hηX, star_mul, Quaternion.star_eq_neg.2 hη, neg_mul]
  -- conjugating back by `q`
  have key : ∀ (a b : ℝ) (e : ℍ[ℝ]),
      a • (q * e * star q) + b • (η * e * star q + q * e * star η) = 0 →
        a • e + b • (X * e - e * X) = 0 := by
    intro a b e h
    have h3 : a • (q * e * star q) + b • (η * e * star q + q * e * star η) =
        q * (a • e + b • (X * e - e * X)) * star q := by
      rw [hXs, hηX]
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_neg,
        mul_assoc, smul_add, smul_sub, smul_neg]
      abel
    rw [h3] at h
    have h4 := congrArg (fun z => star q * z * q) h
    simp only [mul_zero, zero_mul] at h4
    rwa [← mul_assoc, ← mul_assoc, hq, one_mul, mul_assoc, hq, mul_one] at h4
  have k2 := key _ _ _ h2
  have k1 := key _ _ _ h1
  -- the component along `e₂` of the second equation
  have hσ : σ = 0 := by
    have h5 := congrArg QuaternionAlgebra.imJ k2
    simp only [Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imJ_smul, Quaternion.imJ_mul,
      Quaternion.imJ_zero, smul_eq_mul, he₂.1, he₂.2.1, he₂.2.2] at h5
    linarith
  subst hσ
  simp only [neg_zero, mul_zero, zero_smul, zero_add] at k1 k2
  have c1 : X * e₁ = e₁ * X := sub_eq_zero.1 ((smul_eq_zero.1 k1).resolve_left hr)
  have c2 : X * e₂ = e₂ * X := sub_eq_zero.1 ((smul_eq_zero.1 k2).resolve_left ht)
  obtain ⟨x, hx⟩ := hcomm X c1 c2
  have hx0 : x = 0 := by
    have h6 := congrArg QuaternionAlgebra.re hx
    rw [hη] at h6
    simpa using h6.symm
  refine ⟨rfl, ?_⟩
  rw [hηX, hx, hx0]
  simp

/-! ### The collar in complex coordinates -/

/-- The complex coordinates `a + i b` of the pair of the vectors of the imaginary parts of two
quaternions, as a continuous linear map. -/
def pairToComplex : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] ℂ × ℂ × ℂ :=
  LinearMap.toContinuousLinearMap (IsLinearMap.mk'
    (fun r : ℍ[ℝ] × ℍ[ℝ] => toComplex (imVec r.1, imVec r.2))
    ⟨fun a b => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp [toComplex],
    fun c a => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp [toComplex]⟩)

/-- The value of the linear map `pairToComplex`. -/
theorem pairToComplex_apply (r : ℍ[ℝ] × ℍ[ℝ]) :
    pairToComplex r = toComplex (imVec r.1, imVec r.2) := rfl

/-- The complex coordinates of the pair `(√(1 + t²) u, t v)`. -/
theorem toComplex_collarPair (t : ℝ) (r : ℍ[ℝ] × ℍ[ℝ]) :
    toComplex (collarPair t r) = pairToComplex (√(1 + t ^ 2) • r.1, t • r.2) := by
  rw [pairToComplex_apply]
  refine congrArg toComplex (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp [collarPair]

/-- A pair of quaternions with vanishing real parts whose complex coordinates vanish is zero. -/
theorem eq_zero_of_pairToComplex_eq_zero {w : ℍ[ℝ] × ℍ[ℝ]} (h : pairToComplex w = 0)
    (h1 : w.1.re = 0) (h2 : w.2.re = 0) : w = 0 := by
  rw [pairToComplex_apply] at h
  have e1 := congrArg (fun z : ℂ × ℂ × ℂ => z.1) h
  have e2 := congrArg (fun z : ℂ × ℂ × ℂ => z.2.1) h
  have e3 := congrArg (fun z : ℂ × ℂ × ℂ => z.2.2) h
  simp only [toComplex, Complex.ext_iff] at e1 e2 e3
  refine Prod.ext ?_ ?_
  · ext
    · exact h1
    · exact e1.1
    · exact e2.1
    · exact e3.1
  · ext
    · exact h2
    · exact e1.2
    · exact e2.2
    · exact e3.2

/-- **The collar has injective differential, in the model.**  Let `q` be a unit quaternion and
`e₁`, `e₂` quaternions with vanishing real part, `e₂ = j`, such that only the real quaternions
commute with both.  At a point `(s, q)` with `s ≠ 1/8` that the map
`(s, x) ↦ (√(1 + t²) x e₁ x̄, t x e₂ x̄)`, `t = 1/8 - s`, sends into the part `|b| < 1/4` of the
quadric, the composite of this map with the complex model map is differentiable, and its
derivative kills no non-zero vector `(σ, η)` with `η` orthogonal to `q`. -/
theorem exists_hasFDerivAt_complexModel_collarPair {e₁ e₂ q : ℍ[ℝ]} {s : ℝ} (he₁ : e₁.re = 0)
    (he₂ : e₂.re = 0) (he₂' : e₂.imI = 0 ∧ e₂.imJ = 1 ∧ e₂.imK = 0)
    (hcomm : ∀ u : ℍ[ℝ], u * e₁ = e₁ * u → u * e₂ = e₂ * u → ∃ x : ℝ, u = x)
    (hq : star q * q = 1) (hq' : q * star q = 1) (hs : 1 / 8 - s ≠ 0)
    (hreg : collarPair (1 / 8 - s) (q * e₁ * star q, q * e₂ * star q) ∈ region) :
    ∃ D : ℝ × ℍ[ℝ] →L[ℝ] ℂ × ℂ × ℂ,
      HasFDerivAt (fun y : ℝ × ℍ[ℝ] => complexModel (toComplex
        (collarPair (1 / 8 - y.1) (y.2 * e₁ * star y.2, y.2 * e₂ * star y.2)))) D (s, q) ∧
      ∀ u : ℝ × ℍ[ℝ], (star q * u.2).re = 0 → D u = 0 → u = 0 := by
  obtain ⟨L, hL, hLapp⟩ := exists_hasStrictFDerivAt_complexModel
    (toComplex (collarPair (1 / 8 - s) (q * e₁ * star q, q * e₂ * star q)))
  obtain ⟨c, DK, hDK, hDK'⟩ := exists_hasFDerivAt_collarQuat e₁ e₂ (s, q)
  have hfun : (fun y : ℝ × ℍ[ℝ] => complexModel (toComplex
      (collarPair (1 / 8 - y.1) (y.2 * e₁ * star y.2, y.2 * e₂ * star y.2)))) =
      complexModel ∘ pairToComplex ∘ collarQuat e₁ e₂ := by
    funext y
    exact congrArg complexModel
      (toComplex_collarPair (1 / 8 - y.1) (y.2 * e₁ * star y.2, y.2 * e₂ * star y.2))
  have hbase : pairToComplex (collarQuat e₁ e₂ (s, q)) =
      toComplex (collarPair (1 / 8 - s) (q * e₁ * star q, q * e₂ * star q)) :=
    (toComplex_collarPair (1 / 8 - s) (q * e₁ * star q, q * e₂ * star q)).symm
  have hcomp : HasFDerivAt (complexModel ∘ pairToComplex ∘ collarQuat e₁ e₂)
      ((L.restrictScalars ℝ) ∘L (pairToComplex ∘L DK)) (s, q) := by
    refine HasFDerivAt.comp (s, q) ?_ (pairToComplex.hasFDerivAt.comp (s, q) hDK)
    rw [Function.comp_apply, hbase]
    exact hL.hasFDerivAt.restrictScalars ℝ
  rw [← hfun] at hcomp
  refine ⟨_, hcomp, fun u hu h => ?_⟩
  -- the derivative of the complex model map is injective at the points of the quadric
  have h0 : L (pairToComplex (DK u)) = 0 := h
  rw [hLapp] at h0
  have hw : pairToComplex (DK u) = 0 :=
    eq_zero_of_derivative_eq_zero (toComplex_sq_add hreg) (toComplex_im_sq_lt hreg)
      (congrArg Prod.fst h0) (congrArg (fun p => p.2.1) h0) (congrArg (fun p => p.2.2) h0)
  have hK := hDK' u
  have hzero : DK u = 0 := by
    refine eq_zero_of_pairToComplex_eq_zero hw ?_ ?_
    · rw [hK]
      simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_mul_mul_star he₁,
        Quaternion.re_mul_mul_star_add he₁, smul_zero, add_zero]
    · rw [hK]
      simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_mul_mul_star he₂,
        Quaternion.re_mul_mul_star_add he₂, smul_zero, add_zero]
  rw [hzero] at hK
  have hpos : √(1 + (1 / 8 - s) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  obtain ⟨h1, h2⟩ := eq_zero_of_collarQuat_derivative he₂' hcomm hq hq' hu hpos hs
    (congrArg Prod.fst hK).symm (congrArg Prod.snd hK).symm
  exact Prod.ext h1 h2

/-! ### Smoothness of the model -/

/-- The map `w` in real coordinates is smooth. -/
theorem contDiff_flatMap : ContDiff ℝ ∞ flatMap := by
  have h0 : ∀ i : Fin 3, ContDiff ℝ ∞
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.1 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have h1 : ∀ i : Fin 3, ContDiff ℝ ∞
      fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_const.sub (h1 2)).mul (h0 0)).sub ((h0 2).mul (h1 0))
  · exact ((contDiff_const.sub (h1 2)).mul (h1 0)).add ((h0 2).mul (h0 0))
  · exact ((contDiff_const.sub (h1 2)).mul (h0 1)).sub ((h0 2).mul (h1 1))
  · exact ((contDiff_const.sub (h1 2)).mul (h1 1)).add ((h0 2).mul (h0 1))

/-- The vector of the imaginary coordinates of a quaternion depends smoothly on it. -/
theorem contDiff_imVec : ContDiff ℝ ∞ imVec :=
  (LinearMap.toContinuousLinearMap (IsLinearMap.mk' imVec
    ⟨fun a b => by ext i; fin_cases i <;> simp [imVec],
      fun r a => by ext i; fin_cases i <;> simp [imVec]⟩)).contDiff

/-- The map `(s, x) ↦ (√(1 + t²) x e₁ x̄, t x e₂ x̄)`, `t = 1/8 - s`, to the pairs of vectors of
`ℝ³` is smooth. -/
theorem contDiff_collarPair (e₁ e₂ : ℍ[ℝ]) : ContDiff ℝ ∞ fun y : ℝ × ℍ[ℝ] =>
    collarPair (1 / 8 - y.1) (y.2 * e₁ * star y.2, y.2 * e₂ * star y.2) := by
  have hs : ContDiff ℝ ∞ fun y : ℝ × ℍ[ℝ] => star y.2 :=
    Quaternion.starCLM.contDiff.comp contDiff_snd
  have hA : ∀ e : ℍ[ℝ], ContDiff ℝ ∞ fun y : ℝ × ℍ[ℝ] => imVec (y.2 * e * star y.2) := fun e =>
    contDiff_imVec.comp ((contDiff_snd.mul contDiff_const).mul hs)
  have ht : ContDiff ℝ ∞ fun y : ℝ × ℍ[ℝ] => 1 / 8 - y.1 := contDiff_const.sub contDiff_fst
  have hr : ContDiff ℝ ∞ fun y : ℝ × ℍ[ℝ] => √(1 + (1 / 8 - y.1) ^ 2) :=
    (contDiff_const.add (ht.pow 2)).sqrt fun y => by positivity
  exact (hr.smul (hA e₁)).prodMk (ht.smul (hA e₂))

/-- The map from the half-space to complex three-space is smooth. -/
theorem contMDiff_halfSpaceToComplex :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ halfSpaceToComplex := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) => v i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
  have hc : ∀ f g : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun v => (⟨f v, g v⟩ : ℂ) := fun f g hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have hall : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 4) =>
      (((⟨v 0 - 4, v 1⟩ : ℂ), (⟨v 2, v 3⟩ : ℂ), (1 : ℂ)) : ℂ × ℂ × ℂ) :=
    (hc _ _ ((h 0).sub contDiff_const) (h 1)).prodMk ((hc _ _ (h 2) (h 3)).prodMk contDiff_const)
  exact hall.contMDiff.comp (𝓡∂ 4).contMDiff

/-- A map into the quadric is of class `C^n` at a point exactly when it is continuous there and
its composite with the immersion of the quadric in `ℝ⁴` is of class `C^n`. -/
theorem contMDiffAt_iff_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] {n : WithTop ℕ∞} {f : N → Space} {x : N} :
    ContMDiffAt J (𝓡∂ 4) n f x ↔
      ContinuousAt f x ∧ ContMDiffAt J (𝓡 4) n (fun y => flat (f y)) x := by
  have h : ∀ z : Space, (extChartAt (𝓡∂ 4) z : Space → EuclideanSpace ℝ (Fin 4)) = flat := by
    intro z
    funext y
    rw [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      atlas_eq _ (chart_mem_atlas (EuclideanHalfSpace 4) z)]
    rfl
  rw [contMDiffAt_iff_target, h]
  rfl

/-! ### The collar on the product of the line and the unit quaternions -/

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The collar read on the product of the line and the unit quaternions,
`(s, p) ↦ (√(1 + t²) p i p̄, t p j p̄)` with `t = 1/8 - s`, is a local diffeomorphism at the
points with `|s| < 1/16`. -/
theorem isLocalDiffeomorphAt_collar_mk {s : ℝ} (hs : |s| < 1 / 16) (q : sphere (0 : ℍ[ℝ]) 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞
      (fun y : ℝ × sphere (0 : ℍ[ℝ]) 1 =>
        collar (y.1, SphereQuotient.mk Quaternion.signSubgroup y.2)) (s, q) := by
  set f : ℝ × sphere (0 : ℍ[ℝ]) 1 → Space := fun y =>
    collar (y.1, SphereQuotient.mk Quaternion.signSubgroup y.2)
  -- the inclusion of the product in `ℝ × ℍ` and the model of the collar
  set incl : ℝ × sphere (0 : ℍ[ℝ]) 1 → ℝ × ℍ[ℝ] := fun y => (y.1, (y.2 : ℍ[ℝ]))
  set K : ℝ × ℍ[ℝ] → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun y =>
    collarPair (1 / 8 - y.1) (y.2 * ⟨0, 1, 0, 0⟩ * star y.2, y.2 * ⟨0, 0, 1, 0⟩ * star y.2)
  have hval : ∀ y : ℝ × sphere (0 : ℍ[ℝ]) 1, |y.1| < 1 / 16 → (f y).val = K (incl y) :=
    fun y hy => collar_val_mk hy y.2
  have hnhds : ∀ y : ℝ × sphere (0 : ℍ[ℝ]) 1, |y.1| < 1 / 16 → ∀ᶠ y' in 𝓝 y, |y'.1| < 1 / 16 :=
    fun y hy => (continuous_abs.comp continuous_fst).continuousAt.eventually_lt
      continuousAt_const hy
  have hincl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ incl :=
    contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)
  have hK : ContDiff ℝ ∞ K := contDiff_collarPair _ _
  -- the collar is smooth near the point
  have hsmooth : ∀ y : ℝ × sphere (0 : ℍ[ℝ]) 1, |y.1| < 1 / 16 →
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ f y := by
    intro y hy
    rw [contMDiffAt_iff_flat]
    constructor
    · rw [Space.isEmbedding_val.isInducing.continuousAt_iff]
      have hc : ContinuousAt (K ∘ incl) y := (hK.continuous.comp hincl.continuous).continuousAt
      refine hc.congr ?_
      filter_upwards [hnhds y hy] with y' hy'
      exact (hval y' hy').symm
    · have hG : ContDiff ℝ ∞ fun z : ℝ × ℍ[ℝ] => flatMap (K z) + EuclideanSpace.single 0 4 :=
        (contDiff_flatMap.comp hK).add contDiff_const
      refine ((hG.contMDiff.comp hincl) y).congr_of_eventuallyEq ?_
      filter_upwards [hnhds y hy] with y' hy'
      change (chartMap (f y')).val = flatMap (K (incl y')) + EuclideanSpace.single 0 4
      rw [chartMap_val, hval y' hy']
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hnhds (s, q) hs] with y hy
    exact hsmooth y hy
  -- the differential is injective, between spaces of the same dimension
  have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) f (s, q) :=
    (hsmooth (s, q) hs).mdifferentiableAt (by simp)
  set g : Space → ℂ × ℂ × ℂ := fun x => halfSpaceToComplex (chartMap x)
  have hgd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) g (f (s, q)) :=
    ((contMDiff_halfSpaceToComplex.comp (Manifold.contMDiff_of_atlas_eq atlas_eq ∞))
      (f (s, q))).mdifferentiableAt (by simp)
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  obtain ⟨D, hD, hDinj⟩ := exists_hasFDerivAt_complexModel_collarPair (e₁ := ⟨0, 1, 0, 0⟩)
    (e₂ := ⟨0, 0, 1, 0⟩) (q := (q : ℍ[ℝ])) (s := s) rfl rfl ⟨rfl, rfl, rfl⟩
    (fun u => Quaternion.exists_eq_coe_of_commute)
    (by rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]; simp)
    (by rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]; simp) (by linarith)
    (collarPair_mem_region (by nlinarith) (Quaternion.adPair_mem q))
  -- the derivative of the inclusion
  set Dc : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ])) q
  have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun y : ℝ × sphere (0 : ℍ[ℝ]) 1 => y.1) (s, q)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))) := hasMFDerivAt_fst (s, q)
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ])) q Dc :=
    ((contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := h2.comp (s, q) (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (s, q))
  have hincl' : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) incl (s, q)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        (Dc ∘L ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨h1.1.prodMk h3.1, h1.2.prodMk h3.2⟩
  -- two computations of the derivative of the collar followed by the complex model map
  have hA := (hD.hasMFDerivAt).comp (s, q) hincl'
  have hB := hgd.hasMFDerivAt.comp (s, q) hfd.hasMFDerivAt
  have heq : g ∘ f =ᶠ[𝓝 (s, q)] (fun y : ℝ × ℍ[ℝ] => complexModel (toComplex (K y))) ∘ incl := by
    filter_upwards [hnhds (s, q) hs] with y hy
    change halfSpaceToComplex (chartMap (f y)) = complexModel (toComplex (K (incl y)))
    rw [← complexModel_toComplex, hval y hy]
  have huniq := hasMFDerivAt_unique (hA.congr_of_eventuallyEq heq) hB
  have hinj : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) f (s, q)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h4 : D (v.1, Dc v.2) = 0 := by
      have h5 := DFunLike.congr_fun huniq v
      exact h5.trans ((congrArg (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ × ℂ) g (f (s, q))) hv).trans
        (map_zero _))
    have hmem : Dc v.2 ∈ (ℝ ∙ (q : ℍ[ℝ]))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 3) q]
      exact LinearMap.mem_range_self _ v.2
    have hperp : (star (q : ℍ[ℝ]) * Dc v.2).re = 0 := by
      rw [Quaternion.re_star_mul_eq_inner]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem
    have h6 := hDinj (v.1, Dc v.2) hperp h4
    have h7 : Dc v.2 = 0 := congrArg Prod.snd h6
    have h8 : v.2 = 0 :=
      injective_mvfderiv_subtypeVal_sphere (n := 3) q (h7.trans (map_zero _).symm)
    have h9 : v.1 = 0 := congrArg Prod.fst h6
    exact Prod.ext h9 h8
  have hfin : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) f (s, q)) :
        ℝ × EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) hfin).1 hinj⟩

/-- **The collar is a local diffeomorphism** at the points `(s, ±p)` with `|s| < 1/16`, from the
product of the line and real projective three-space to the quadric. -/
theorem isLocalDiffeomorphAt_collar (p : ℝ × SphereQuotient Quaternion.signSubgroup)
    (hp : |p.1| < 1 / 16) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ collar p := by
  obtain ⟨s, P⟩ := p
  obtain ⟨q, rfl⟩ := SphereQuotient.mk_surjective Quaternion.signSubgroup P
  -- the projection of the product of the line and the unit quaternions
  have hmk : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (SphereQuotient.mk Quaternion.signSubgroup) q := by
    obtain ⟨Φ, hΦ, heq⟩ := SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup q
    exact ⟨{ toPartialEquiv := Φ.toPartialEquiv
             open_source := Φ.open_source
             open_target := Φ.open_target
             contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le le_top
             contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le le_top }, hΦ, heq⟩
  have hproj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id (SphereQuotient.mk Quaternion.signSubgroup)) (s, q) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s) hmk
  have h := Manifold.isLocalDiffeomorphAt_of_comp_right (ψ := collar) (K := 𝓡∂ 4) hproj
    (isLocalDiffeomorphAt_collar_mk (s := s) hp q)
  exact h

end Quadric

end Manifold3
