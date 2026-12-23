/-
The 3-sphere cut along the Clifford torus: a two-sided collar of the torus, the Heegaard
splitting of genus one into two solid tori, and a meridian disc of the first solid torus.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Topology.CliffordSplitting
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.WRT.HeegaardCollar
import Canon.Manifold.Orientation.Sphere
import Canon.Skein.Algebra
import Canon.Skein.Torus
import Canon.Surface.Torus

/-!
# The Clifford torus of the 3-sphere as a separating collar

Write a point of the unit sphere of `ℝ⁴` as a pair of complex numbers `(z₁, z₂)` with
`|z₁|² + |z₂|² = 1`.  The Clifford torus `|z₁| = |z₂|` cuts the sphere into the two open solid
tori `|z₂| < |z₁|` and `|z₁| < |z₂|`, whose closures form a Heegaard splitting of genus one.
The map `((u, w), t) ↦ (√(1 - ρ) u, √ρ w)`, `ρ = (1 + t / √(1 + t²)) / 2`, is an injective local
diffeomorphism of the thickened torus `(S¹ × S¹) × ℝ` into the sphere: a two-sided collar of the
Clifford torus, which is the level `0`, with the negative heights in the first solid torus and
the positive heights in the second.

The curve `{1} × S¹` of the torus is a meridian of the first solid torus.  Its band between two
suitable heights of the collar is an annulus in the meridian disc where `z₁` is a positive
number, and an explicit coordinate ball around this disc carries the standard flat annulus onto
it.  So this band is a trivial framed knot of the solid torus: its class in the skein module is
`-(A² + A⁻²)` times the class of the empty link.

## Main definitions and results

* `WRT.Clifford.bicollar`: the two-sided collar, with `WRT.Clifford.isLocalDiffeomorph_bicollar`,
  `WRT.Clifford.injective_bicollar` and `WRT.Clifford.range_bicollar`.
* `WRT.Clifford.lower`, `WRT.Clifford.upper`: the two open solid tori, with
  `WRT.Clifford.bicollar_mem_lower_iff` and `WRT.Clifford.bicollar_mem_upper_iff`.
* `WRT.Clifford.exists_preserves_bicollar`: one of the two orientations of the 3-sphere makes
  the collar preserve orientation.
* `WRT.Clifford.image_bicollar_zero`: the level `0` is the Clifford torus.
* `WRT.Clifford.isHeegaardSplitting`: the closed solid tori form a Heegaard splitting of genus
  one.
* `WRT.Clifford.collar`: the collar of the boundary of the first solid torus.
* `WRT.Clifford.meridianBall`: a coordinate ball around a meridian disc, with
  `WRT.Clifford.image_collar_meridian`: it carries the standard flat annulus onto the band over
  the meridian.
* `WRT.Clifford.mk_meridian`: the class of this band is `-(A² + A⁻²)` times the class of the
  empty link.
-/

open scoped Manifold ContDiff
open Metric Module Set

noncomputable section

namespace WRT

namespace Clifford

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The square of the modulus of the second complex coordinate at the height `t` of the
two-sided collar of the Clifford torus: the number `(1 + t / √(1 + t²)) / 2`, which increases
from `0` to `1` and is `1/2` at height `0`. -/
def weight (t : ℝ) : ℝ := (1 + t / √(1 + t ^ 2)) / 2

/-- The number `√(1 + t²)` is positive. -/
theorem sqrt_one_add_sq_pos (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The number `√(1 + t²)` is greater than `|t|`. -/
theorem abs_lt_sqrt_one_add_sq (t : ℝ) : |t| < √(1 + t ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)

/-- The weight is positive. -/
theorem weight_pos (t : ℝ) : 0 < weight t := by
  have h := abs_lt_sqrt_one_add_sq t
  have hs := sqrt_one_add_sq_pos t
  have h1 : -1 < t / √(1 + t ^ 2) := by
    rw [lt_div_iff₀ hs]
    linarith [neg_abs_le t]
  unfold weight
  linarith

/-- The weight is less than `1`. -/
theorem weight_lt_one (t : ℝ) : weight t < 1 := by
  have h := abs_lt_sqrt_one_add_sq t
  have hs := sqrt_one_add_sq_pos t
  have h1 : t / √(1 + t ^ 2) < 1 := by
    rw [div_lt_iff₀ hs]
    linarith [le_abs_self t]
  unfold weight
  linarith

/-- The weight is less than `1/2` exactly at negative heights. -/
theorem weight_lt_half_iff (t : ℝ) : weight t < 1 / 2 ↔ t < 0 := by
  have hs := sqrt_one_add_sq_pos t
  unfold weight
  constructor
  · intro h
    have h1 : t / √(1 + t ^ 2) < 0 := by linarith
    by_contra hc
    exact absurd h1 (not_lt.2 (div_nonneg (not_lt.1 hc) hs.le))
  · intro h
    have h1 : t / √(1 + t ^ 2) < 0 := div_neg_of_neg_of_pos h hs
    linarith

/-- The weight is greater than `1/2` exactly at positive heights. -/
theorem half_lt_weight_iff (t : ℝ) : 1 / 2 < weight t ↔ 0 < t := by
  have hs := sqrt_one_add_sq_pos t
  unfold weight
  constructor
  · intro h
    have h1 : 0 < t / √(1 + t ^ 2) := by linarith
    by_contra hc
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hs.le))
  · intro h
    have h1 : 0 < t / √(1 + t ^ 2) := div_pos h hs
    linarith

/-- The weight is a smooth function of the height. -/
theorem contDiff_weight : ContDiff ℝ ∞ weight := by
  unfold weight
  have h1 : ContDiff ℝ ∞ fun t : ℝ => √(1 + t ^ 2) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity
  exact ((contDiff_const.add (contDiff_id.div h1 fun t => (sqrt_one_add_sq_pos t).ne')).div_const _)

/-- The product of the two squared moduli at height `t`. -/
theorem weight_mul_one_sub (t : ℝ) : weight t * (1 - weight t) = 1 / (4 * (1 + t ^ 2)) := by
  have hs := sqrt_one_add_sq_pos t
  have h2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  unfold weight
  field_simp
  nlinarith [h2]

/-! ### Complex coordinates on four-space -/

/-- The first complex coordinate of a point of `ℝ⁴`. -/
def coord₁ (x : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨x 0, x 1⟩

/-- The second complex coordinate of a point of `ℝ⁴`. -/
def coord₂ (x : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨x 2, x 3⟩

/-- The squared modulus of the first complex coordinate. -/
def normSq₁ (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- The squared modulus of the second complex coordinate. -/
def normSq₂ (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 2 ^ 2 + x 3 ^ 2

/-- The squared modulus of the first complex coordinate, as a squared norm. -/
theorem norm_coord₁_sq (x : EuclideanSpace ℝ (Fin 4)) : ‖coord₁ x‖ ^ 2 = normSq₁ x := by
  rw [Complex.sq_norm, Complex.normSq_apply, coord₁, normSq₁]
  ring

/-- The squared modulus of the second complex coordinate, as a squared norm. -/
theorem norm_coord₂_sq (x : EuclideanSpace ℝ (Fin 4)) : ‖coord₂ x‖ ^ 2 = normSq₂ x := by
  rw [Complex.sq_norm, Complex.normSq_apply, coord₂, normSq₂]
  ring

/-- The modulus of the first complex coordinate. -/
theorem norm_coord₁ (x : EuclideanSpace ℝ (Fin 4)) : ‖coord₁ x‖ = √(normSq₁ x) := by
  rw [← norm_coord₁_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The modulus of the second complex coordinate. -/
theorem norm_coord₂ (x : EuclideanSpace ℝ (Fin 4)) : ‖coord₂ x‖ = √(normSq₂ x) := by
  rw [← norm_coord₂_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The first complex coordinate does not vanish exactly when its squared modulus is
positive. -/
theorem normSq₁_pos_iff (x : EuclideanSpace ℝ (Fin 4)) : 0 < normSq₁ x ↔ coord₁ x ≠ 0 := by
  rw [← norm_coord₁_sq, ← norm_pos_iff]
  exact ⟨fun h => by by_contra hc; rw [not_lt] at hc; nlinarith [norm_nonneg (coord₁ x)],
    fun h => by positivity⟩

/-- The second complex coordinate does not vanish exactly when its squared modulus is
positive. -/
theorem normSq₂_pos_iff (x : EuclideanSpace ℝ (Fin 4)) : 0 < normSq₂ x ↔ coord₂ x ≠ 0 := by
  rw [← norm_coord₂_sq, ← norm_pos_iff]
  exact ⟨fun h => by by_contra hc; rw [not_lt] at hc; nlinarith [norm_nonneg (coord₂ x)],
    fun h => by positivity⟩

/-- On the unit sphere the two squared moduli add up to one. -/
theorem normSq_add (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    normSq₁ (x : EuclideanSpace ℝ (Fin 4)) + normSq₂ (x : EuclideanSpace ℝ (Fin 4)) = 1 := by
  have hp : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hp
  simp only [Real.norm_eq_abs, sq_abs] at hp
  unfold normSq₁ normSq₂
  linarith

/-- The first complex coordinate of the point of the sphere with complex coordinates `(a, b)`. -/
theorem coord₁_spherePair (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    coord₁ (Complex.spherePair a b h : EuclideanSpace ℝ (Fin 4)) = a :=
  Complex.ext rfl rfl

/-- The second complex coordinate of the point of the sphere with complex coordinates
`(a, b)`. -/
theorem coord₂_spherePair (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    coord₂ (Complex.spherePair a b h : EuclideanSpace ℝ (Fin 4)) = b :=
  Complex.ext rfl rfl

/-- The squared modulus of the first complex coordinate of the point with complex coordinates
`(a, b)`. -/
theorem normSq₁_spherePair (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    normSq₁ (Complex.spherePair a b h : EuclideanSpace ℝ (Fin 4)) = ‖a‖ ^ 2 := by
  rw [← norm_coord₁_sq, coord₁_spherePair]

/-- The squared modulus of the second complex coordinate of the point with complex coordinates
`(a, b)`. -/
theorem normSq₂_spherePair (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    normSq₂ (Complex.spherePair a b h : EuclideanSpace ℝ (Fin 4)) = ‖b‖ ^ 2 := by
  rw [← norm_coord₂_sq, coord₂_spherePair]

/-- A point of the sphere is the point with its two complex coordinates. -/
theorem spherePair_coord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ‖coord₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
      ‖coord₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1) :
    Complex.spherePair (coord₁ x) (coord₂ x) h = x := by
  apply Subtype.ext
  ext i
  fin_cases i <;> rfl

/-! ### The two-sided collar of the Clifford torus -/

theorem norm_sq_ofReal_sqrt_mul {r : ℝ} (hr : 0 ≤ r) (u : Circle) :
    ‖((√r : ℝ) : ℂ) * (u : ℂ)‖ ^ 2 = r := by
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr]

/-- The complex numbers `√(1 - ρ) u` and `√ρ w`, for `u`, `w` on the unit circle and `ρ` the
weight of a height, are the coordinates of a point of the unit sphere. -/
theorem bicollar_aux (q : (Circle × Circle) × ℝ) :
    ‖((√(1 - weight q.2) : ℝ) : ℂ) * (q.1.1 : ℂ)‖ ^ 2 +
      ‖((√(weight q.2) : ℝ) : ℂ) * (q.1.2 : ℂ)‖ ^ 2 = 1 := by
  rw [norm_sq_ofReal_sqrt_mul (by linarith [weight_lt_one q.2]),
    norm_sq_ofReal_sqrt_mul (weight_pos q.2).le]
  ring

/-- The two-sided collar of the Clifford torus in the 3-sphere: the point `(u, w)` of the torus
and the height `t` give the point with complex coordinates `(√(1 - ρ) u, √ρ w)`, where
`ρ = weight t`.  The level `0` is the Clifford torus, where the two coordinates have the same
modulus; the negative heights fill the solid torus where the second coordinate is the smaller
one, its core circle excepted, and the positive heights the other solid torus. -/
def bicollar (q : (Circle × Circle) × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Complex.spherePair (((√(1 - weight q.2) : ℝ) : ℂ) * (q.1.1 : ℂ))
    (((√(weight q.2) : ℝ) : ℂ) * (q.1.2 : ℂ)) (bicollar_aux q)

/-- The first complex coordinate of a point of the collar. -/
theorem coord₁_bicollar (q : (Circle × Circle) × ℝ) :
    coord₁ (bicollar q : EuclideanSpace ℝ (Fin 4)) =
      ((√(1 - weight q.2) : ℝ) : ℂ) * (q.1.1 : ℂ) :=
  coord₁_spherePair _ _ _

/-- The second complex coordinate of a point of the collar. -/
theorem coord₂_bicollar (q : (Circle × Circle) × ℝ) :
    coord₂ (bicollar q : EuclideanSpace ℝ (Fin 4)) = ((√(weight q.2) : ℝ) : ℂ) * (q.1.2 : ℂ) :=
  coord₂_spherePair _ _ _

/-- The squared modulus of the first complex coordinate of a point of the collar. -/
theorem normSq₁_bicollar (q : (Circle × Circle) × ℝ) :
    normSq₁ (bicollar q : EuclideanSpace ℝ (Fin 4)) = 1 - weight q.2 := by
  rw [bicollar, normSq₁_spherePair, norm_sq_ofReal_sqrt_mul (by linarith [weight_lt_one q.2])]

/-- The squared modulus of the second complex coordinate of a point of the collar: the weight
of its height. -/
theorem normSq₂_bicollar (q : (Circle × Circle) × ℝ) :
    normSq₂ (bicollar q : EuclideanSpace ℝ (Fin 4)) = weight q.2 := by
  rw [bicollar, normSq₂_spherePair, norm_sq_ofReal_sqrt_mul (weight_pos q.2).le]

/-- The height of a point of `ℝ⁴` over the Clifford torus, in the coordinate of the two-sided
collar. -/
def height (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (normSq₂ x - normSq₁ x) / (2 * √(normSq₁ x * normSq₂ x))

/-- The height of the collar point at height `t` is `t`. -/
theorem height_bicollar (q : (Circle × Circle) × ℝ) :
    height (bicollar q : EuclideanSpace ℝ (Fin 4)) = q.2 := by
  have hs := sqrt_one_add_sq_pos q.2
  have h1 : (1 - weight q.2) * weight q.2 = (1 / (2 * √(1 + q.2 ^ 2))) ^ 2 := by
    rw [mul_comm, weight_mul_one_sub, div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [height, normSq₁_bicollar, normSq₂_bicollar, h1, Real.sqrt_sq (by positivity)]
  unfold weight
  field_simp
  ring

/-- On the sphere, away from the two core circles, the weight of the height of a point is the
squared modulus of its second complex coordinate. -/
theorem weight_height {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h1 : 0 < normSq₁ (x : EuclideanSpace ℝ (Fin 4)))
    (h2 : 0 < normSq₂ (x : EuclideanSpace ℝ (Fin 4))) :
    weight (height (x : EuclideanSpace ℝ (Fin 4))) = normSq₂ (x : EuclideanSpace ℝ (Fin 4)) := by
  have hadd := normSq_add x
  set n₁ := normSq₁ (x : EuclideanSpace ℝ (Fin 4)) with hn₁
  set n₂ := normSq₂ (x : EuclideanSpace ℝ (Fin 4)) with hn₂
  have hp : 0 < √(n₁ * n₂) := Real.sqrt_pos.2 (mul_pos h1 h2)
  have hp2 : √(n₁ * n₂) ^ 2 = n₁ * n₂ := Real.sq_sqrt (mul_pos h1 h2).le
  have hsq : 1 + height (x : EuclideanSpace ℝ (Fin 4)) ^ 2 = (1 / (2 * √(n₁ * n₂))) ^ 2 := by
    rw [height, ← hn₁, ← hn₂]
    have hp2' : √(n₂ * n₁) ^ 2 = n₂ * n₁ := by rw [mul_comm n₂ n₁]; exact hp2
    have e : (n₁ + n₂) ^ 2 = 1 := by rw [hadd]; norm_num
    field_simp
    linear_combination 4 * hp2' + e
  unfold weight
  rw [hsq, Real.sqrt_sq (by positivity), height, ← hn₁, ← hn₂]
  field_simp
  linarith

/-! ### Smoothness -/

theorem contDiff_coord₁ : ContDiff ℝ ∞ coord₁ := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 1 :=
    contDiff_euclidean.1 contDiff_id 1
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h0.prodMk h1)

/-- The second complex coordinate is smooth. -/
theorem contDiff_coord₂ : ContDiff ℝ ∞ coord₂ := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 2 :=
    contDiff_euclidean.1 contDiff_id 2
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 3 :=
    contDiff_euclidean.1 contDiff_id 3
  exact Complex.equivRealProdCLM.symm.contDiff.comp (h0.prodMk h1)

/-- The squared modulus of the first complex coordinate is smooth. -/
theorem contDiff_normSq₁ : ContDiff ℝ ∞ normSq₁ := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 1 :=
    contDiff_euclidean.1 contDiff_id 1
  exact (h0.pow 2).add (h1.pow 2)

/-- The squared modulus of the second complex coordinate is smooth. -/
theorem contDiff_normSq₂ : ContDiff ℝ ∞ normSq₂ := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 2 :=
    contDiff_euclidean.1 contDiff_id 2
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 3 :=
    contDiff_euclidean.1 contDiff_id 3
  exact (h0.pow 2).add (h1.pow 2)

/-- The map of `ℂ × ℂ` to `ℝ⁴` listing real and imaginary parts is smooth. -/
theorem contDiff_pair : ContDiff ℝ ∞
    fun p : ℂ × ℂ => (!₂[p.1.re, p.1.im, p.2.re, p.2.im] : EuclideanSpace ℝ (Fin 4)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The two-sided collar of the Clifford torus is smooth. -/
theorem contMDiff_bicollar :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ bicollar := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => √(1 - weight t) :=
    (contDiff_const.sub contDiff_weight).sqrt fun t => by linarith [weight_lt_one t]
  have hs : ContDiff ℝ ∞ fun t : ℝ => √(weight t) :=
    contDiff_weight.sqrt fun t => (weight_pos t).ne'
  have h1 : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × Circle) × ℝ => √(1 - weight q.2) • (q.1.1 : ℂ)) :=
    (hc.contMDiff.comp contMDiff_snd).smul
      (PlanarDomain.contMDiff_coe_circle.comp (contMDiff_fst.comp contMDiff_fst))
  have h2 : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × Circle) × ℝ => √(weight q.2) • (q.1.2 : ℂ)) :=
    (hs.contMDiff.comp contMDiff_snd).smul
      (PlanarDomain.contMDiff_coe_circle.comp (contMDiff_snd.comp contMDiff_fst))
  have hcoe : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun q : (Circle × Circle) × ℝ => (bicollar q : EuclideanSpace ℝ (Fin 4))) := by
    have h3 := contDiff_pair.contMDiff.comp (h1.prodMk_space h2)
    refine h3.congr fun q => ?_
    simp only [Function.comp_apply, Complex.real_smul]
    rfl
  exact ContMDiff.codRestrict_sphere hcoe fun q => (bicollar q).2

/-- The height is smooth on the sphere away from the two core circles. -/
theorem contMDiffOn_height :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => height (x : EuclideanSpace ℝ (Fin 4)))
      {x | coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
        coord₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0} := by
  intro x hx
  have h1 := (normSq₁_pos_iff _).2 hx.1
  have h2 := (normSq₂_pos_iff _).2 hx.2
  have hd : ContDiffAt ℝ ∞ height (x : EuclideanSpace ℝ (Fin 4)) := by
    unfold height
    refine (contDiff_normSq₂.contDiffAt.sub contDiff_normSq₁.contDiffAt).div
      (contDiffAt_const.mul ((contDiff_normSq₁.contDiffAt.mul contDiff_normSq₂.contDiffAt).sqrt
        (mul_pos h1 h2).ne')) ?_
    have := Real.sqrt_pos.2 (mul_pos h1 h2)
    positivity
  exact (hd.contMDiffAt.comp x (contMDiff_coe_sphere x)).contMDiffWithinAt

/-- The two-sided collar of the Clifford torus as a partial diffeomorphism onto the complement
of the two core circles. -/
def bicollarDiffeomorph :
    PartialDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      ((Circle × Circle) × ℝ) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ where
  toFun := bicollar
  invFun x := ((PlanarDomain.dir (coord₁ (x : EuclideanSpace ℝ (Fin 4))),
    PlanarDomain.dir (coord₂ (x : EuclideanSpace ℝ (Fin 4)))),
    height (x : EuclideanSpace ℝ (Fin 4)))
  source := univ
  target := {x | coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
    coord₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0}
  map_source' q _ := by
    refine ⟨(normSq₁_pos_iff _).1 ?_, (normSq₂_pos_iff _).1 ?_⟩
    · rw [normSq₁_bicollar]
      linarith [weight_lt_one q.2]
    · rw [normSq₂_bicollar]
      exact weight_pos q.2
  map_target' _ _ := mem_univ _
  left_inv' q _ := by
    refine Prod.ext (Prod.ext ?_ ?_) (height_bicollar q)
    · change PlanarDomain.dir (coord₁ (bicollar q : EuclideanSpace ℝ (Fin 4))) = q.1.1
      rw [coord₁_bicollar]
      exact PlanarDomain.dir_mul_coe (Real.sqrt_pos.2 (by linarith [weight_lt_one q.2])) _
    · change PlanarDomain.dir (coord₂ (bicollar q : EuclideanSpace ℝ (Fin 4))) = q.1.2
      rw [coord₂_bicollar]
      exact PlanarDomain.dir_mul_coe (Real.sqrt_pos.2 (weight_pos q.2)) _
  right_inv' x hx := by
    have h1 := (normSq₁_pos_iff _).2 hx.1
    have h2 := (normSq₂_pos_iff _).2 hx.2
    have hw := weight_height h1 h2
    have hadd := normSq_add x
    have e1 : ((√(1 - weight (height (x : EuclideanSpace ℝ (Fin 4)))) : ℝ) : ℂ) *
        (PlanarDomain.dir (coord₁ (x : EuclideanSpace ℝ (Fin 4))) : ℂ) =
        coord₁ (x : EuclideanSpace ℝ (Fin 4)) := by
      rw [hw, show 1 - normSq₂ (x : EuclideanSpace ℝ (Fin 4)) =
        normSq₁ (x : EuclideanSpace ℝ (Fin 4)) by linarith, ← norm_coord₁]
      exact PlanarDomain.norm_mul_dir hx.1
    have e2 : ((√(weight (height (x : EuclideanSpace ℝ (Fin 4)))) : ℝ) : ℂ) *
        (PlanarDomain.dir (coord₂ (x : EuclideanSpace ℝ (Fin 4))) : ℂ) =
        coord₂ (x : EuclideanSpace ℝ (Fin 4)) := by
      rw [hw, ← norm_coord₂]
      exact PlanarDomain.norm_mul_dir hx.2
    change Complex.spherePair _ _ _ = x
    have h3 : ‖coord₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
        ‖coord₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [norm_coord₁_sq, norm_coord₂_sq, hadd]
    rw [← spherePair_coord x h3]
    exact Complex.spherePair_eq_iff.2 ⟨e1, e2⟩
  open_source := isOpen_univ
  open_target :=
    (isOpen_ne_fun (contDiff_coord₁.continuous.comp continuous_subtype_val)
      continuous_const).inter
      (isOpen_ne_fun (contDiff_coord₂.continuous.comp continuous_subtype_val) continuous_const)
  contMDiffOn_toFun := contMDiff_bicollar.contMDiffOn
  contMDiffOn_invFun := by
    have h1 : ContMDiffOn (𝓡 3) (𝓡 1) ∞
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          PlanarDomain.dir (coord₁ (x : EuclideanSpace ℝ (Fin 4))))
        {x | coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
          coord₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0} := fun x hx =>
      ((PlanarDomain.contMDiffAt_dir hx.1).comp x
        (contDiff_coord₁.contMDiff.contMDiffAt.comp x (contMDiff_coe_sphere x))).contMDiffWithinAt
    have h2 : ContMDiffOn (𝓡 3) (𝓡 1) ∞
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          PlanarDomain.dir (coord₂ (x : EuclideanSpace ℝ (Fin 4))))
        {x | coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧
          coord₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0} := fun x hx =>
      ((PlanarDomain.contMDiffAt_dir hx.2).comp x
        (contDiff_coord₂.contMDiff.contMDiffAt.comp x (contMDiff_coe_sphere x))).contMDiffWithinAt
    exact (h1.prodMk h2).prodMk contMDiffOn_height

/-- The two-sided collar of the Clifford torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bicollar :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ bicollar := fun q =>
  bicollarDiffeomorph.isLocalDiffeomorphAt _ _ _ (mem_univ q)

/-- The two-sided collar of the Clifford torus is injective. -/
theorem injective_bicollar : Function.Injective bicollar := by
  intro q q' h
  have h1 := bicollarDiffeomorph.left_inv' (x := q) (mem_univ q)
  have h2 := bicollarDiffeomorph.left_inv' (x := q') (mem_univ q')
  change bicollarDiffeomorph.invFun (bicollar q) = q at h1
  change bicollarDiffeomorph.invFun (bicollar q') = q' at h2
  rw [← h1, ← h2, h]

/-- The image of the two-sided collar is the complement of the two core circles. -/
theorem range_bicollar :
    range bicollar = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      coord₁ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 ∧ coord₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact bicollarDiffeomorph.map_source' (mem_univ q)
  · intro hx
    exact ⟨_, bicollarDiffeomorph.right_inv' hx⟩

/-! ### The two solid tori -/

/-- The open solid torus of the 3-sphere where the second complex coordinate has the smaller
modulus; its core is the circle where the second coordinate vanishes. -/
def lower : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨{x | normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < normSq₁ (x : EuclideanSpace ℝ (Fin 4))},
    isOpen_lt (contDiff_normSq₂.continuous.comp continuous_subtype_val)
      (contDiff_normSq₁.continuous.comp continuous_subtype_val)⟩

/-- The open solid torus of the 3-sphere where the first complex coordinate has the smaller
modulus; its core is the circle where the first coordinate vanishes. -/
def upper : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨{x | normSq₁ (x : EuclideanSpace ℝ (Fin 4)) < normSq₂ (x : EuclideanSpace ℝ (Fin 4))},
    isOpen_lt (contDiff_normSq₁.continuous.comp continuous_subtype_val)
      (contDiff_normSq₂.continuous.comp continuous_subtype_val)⟩

/-- A point of the sphere lies in the first solid torus exactly when the squared modulus of
its second complex coordinate is less than `1/2`. -/
theorem mem_lower_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ lower ↔ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := by
  have h := normSq_add x
  change normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < normSq₁ (x : EuclideanSpace ℝ (Fin 4)) ↔ _
  constructor <;> intro h' <;> linarith

/-- A point of the sphere lies in the second solid torus exactly when the squared modulus of
its second complex coordinate is greater than `1/2`. -/
theorem mem_upper_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ upper ↔ 1 / 2 < normSq₂ (x : EuclideanSpace ℝ (Fin 4)) := by
  have h := normSq_add x
  change normSq₁ (x : EuclideanSpace ℝ (Fin 4)) < normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ↔ _
  constructor <;> intro h' <;> linarith

/-- A point of the collar lies in the first solid torus exactly at negative heights. -/
theorem bicollar_mem_lower_iff (q : (Circle × Circle) × ℝ) : bicollar q ∈ lower ↔ q.2 < 0 := by
  rw [mem_lower_iff, normSq₂_bicollar, weight_lt_half_iff]

/-- A point of the collar lies in the second solid torus exactly at positive heights. -/
theorem bicollar_mem_upper_iff (q : (Circle × Circle) × ℝ) : bicollar q ∈ upper ↔ 0 < q.2 := by
  rw [mem_upper_iff, normSq₂_bicollar, half_lt_weight_iff]

/-- The two open solid tori are disjoint. -/
theorem disjoint_lower_upper :
    Disjoint (lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) upper :=
  Set.disjoint_left.2 fun x
    (h : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < normSq₁ (x : EuclideanSpace ℝ (Fin 4)))
    (h' : normSq₁ (x : EuclideanSpace ℝ (Fin 4)) < normSq₂ (x : EuclideanSpace ℝ (Fin 4))) =>
    lt_asymm h h'

/-- The thickened torus is connected. -/
theorem preconnectedSpace_prod : PreconnectedSpace ((Circle × Circle) × ℝ) := by
  have := Circle.connectedSpace
  infer_instance

/-- For every orientation of the torus, one of the two orientations of the 3-sphere makes the
two-sided collar of the Clifford torus preserve orientation. -/
theorem exists_preserves_bicollar
    (oT : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    ∃ oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Skein.thickenedOrientation oT).Preserves oN bicollar := by
  have hB := isLocalDiffeomorph_bicollar
  have hf : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) 1 bicollar :=
    hB.contMDiff.of_le (by norm_num)
  have hf' : ∀ x, Function.Bijective
      (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) bicollar x) :=
    fun x => (hB.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have := preconnectedSpace_prod
  rcases Manifold.Orientation.eq_or_eq_neg (Skein.thickenedOrientation oT)
    ((Manifold.sphereOrientation 3).comap bicollar hf hf') with h | h
  · exact ⟨Manifold.sphereOrientation 3,
      (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 h⟩
  · refine ⟨-Manifold.sphereOrientation 3,
      (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 ?_⟩
    rw [Manifold.Orientation.comap_neg]
    exact h

/-- The two-sided collar maps the level `0` onto the Clifford torus, the complement of the two
open solid tori. -/
theorem image_bicollar_zero :
    bicollar '' (univ ×ˢ {0}) =
      ((lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪ upper)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst ht0
    rintro (h | h)
    · exact lt_irrefl _ ((bicollar_mem_lower_iff (p, 0)).1 h)
    · exact lt_irrefl _ ((bicollar_mem_upper_iff (p, 0)).1 h)
  · intro hx
    have h1 : ¬ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) < 1 / 2 := fun h =>
      hx (Or.inl ((mem_lower_iff x).2 h))
    have h2 : ¬ 1 / 2 < normSq₂ (x : EuclideanSpace ℝ (Fin 4)) := fun h =>
      hx (Or.inr ((mem_upper_iff x).2 h))
    have h3 : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) = 1 / 2 :=
      le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    have h4 : normSq₁ (x : EuclideanSpace ℝ (Fin 4)) = 1 / 2 := by
      have := normSq_add x
      linarith
    have hr : x ∈ range bicollar := by
      rw [range_bicollar]
      exact ⟨(normSq₁_pos_iff _).1 (by rw [h4]; norm_num),
        (normSq₂_pos_iff _).1 (by rw [h3]; norm_num)⟩
    obtain ⟨⟨p, t⟩, rfl⟩ := hr
    rw [normSq₂_bicollar] at h3
    have ht : t = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd ((weight_lt_half_iff t).2 h) (by rw [h3]; exact lt_irrefl _)
      · exact absurd ((half_lt_weight_iff t).2 h) (by rw [h3]; exact lt_irrefl _)
    exact ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩

/-- The closed solid tori complementary to the two open solid tori form a Heegaard splitting of
genus one of the 3-sphere. -/
theorem isHeegaardSplitting :
    Manifold3.IsHeegaardSplitting 1
      (upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
      (lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
  have h := Manifold3.isHeegaardSplitting_clifford_sphere.symm
  have e1 : (upper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
    ext x
    exact not_lt (a := normSq₁ (x : EuclideanSpace ℝ (Fin 4)))
      (b := normSq₂ (x : EuclideanSpace ℝ (Fin 4)))
  have e2 : (lower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
    ext x
    exact not_lt (a := normSq₂ (x : EuclideanSpace ℝ (Fin 4)))
      (b := normSq₁ (x : EuclideanSpace ℝ (Fin 4)))
  rw [e1, e2]
  exact h

/-- A point of `ℝ⁴` lies on the unit sphere exactly when the squared moduli of its two complex
coordinates add up to one. -/
theorem mem_sphere_iff_normSq (a : EuclideanSpace ℝ (Fin 4)) :
    a ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ normSq₁ a + normSq₂ a = 1 := by
  rw [mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
    Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold normSq₁ normSq₂
  constructor <;> intro h <;> linarith

/-! ### A ball around a disc -/

/-- A smooth injective map of `ℝ³` onto an open subset of the 3-sphere, in coordinates
`(x, y, z)` with `r² = x² + y²`: the second complex coordinate is `(x + i y) / √(k + m r²)`, the
first one is the positive number `√(1 - r² / (k + m r²))` times the point `(1 + i z) / (1 - i z)`
of the unit circle.  The plane `z = 0` goes into the disc where the first complex coordinate is
a positive number. -/
def ballFun (k m : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[√(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
      ((1 - p 2 ^ 2) / (1 + p 2 ^ 2)),
    √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) * (2 * p 2 / (1 + p 2 ^ 2)),
    p 0 / √(k + m * (p 0 ^ 2 + p 1 ^ 2)), p 1 / √(k + m * (p 0 ^ 2 + p 1 ^ 2))]

/-- A left inverse of `ballFun k m`. -/
def ballInv (k m : ℝ) (a : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 2 * √(k / (1 - m * normSq₂ a)), a 3 * √(k / (1 - m * normSq₂ a)),
    a 1 / (√(normSq₁ a) + a 0)]

section Ball

variable {k m : ℝ}

/-- The denominator `k + m r²` is positive. -/
theorem ball_denom_pos (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < k + m * (p 0 ^ 2 + p 1 ^ 2) := by
  have : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  nlinarith

/-- The squared modulus `r² / (k + m r²)` of the second complex coordinate of a point of the
ball is less than `1 / m`. -/
theorem ball_ratio_lt (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    m * ((p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) < 1 := by
  have hD := ball_denom_pos hk hm p
  rw [← mul_div_assoc, div_lt_one hD]
  linarith

/-- The squared modulus `1 - r² / (k + m r²)` of the first complex coordinate of a point of
the ball is positive. -/
theorem ball_height_pos (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < 1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2)) := by
  have h := ball_ratio_lt hk hm p
  have h0 : 0 ≤ (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2)) :=
    div_nonneg (by positivity) (ball_denom_pos hk hm p).le
  nlinarith

/-- The squared modulus of the second complex coordinate of a point of the ball. -/
theorem normSq₂_ballFun (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    normSq₂ (ballFun k m p) = (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2)) := by
  have hD := ball_denom_pos hk hm p
  have e2 : ballFun k m p 2 = p 0 / √(k + m * (p 0 ^ 2 + p 1 ^ 2)) := rfl
  have e3 : ballFun k m p 3 = p 1 / √(k + m * (p 0 ^ 2 + p 1 ^ 2)) := rfl
  rw [normSq₂, e2, e3, div_pow, div_pow, Real.sq_sqrt hD.le]
  ring

/-- The squared modulus of the first complex coordinate of a point of the ball. -/
theorem normSq₁_ballFun (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    normSq₁ (ballFun k m p) = 1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2)) := by
  have hC := ball_height_pos hk hm p
  have hz : (0 : ℝ) < 1 + p 2 ^ 2 := by positivity
  have e0 : ballFun k m p 0 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
      ((1 - p 2 ^ 2) / (1 + p 2 ^ 2)) := rfl
  have e1 : ballFun k m p 1 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
      (2 * p 2 / (1 + p 2 ^ 2)) := rfl
  rw [normSq₁, e0, e1, mul_pow, mul_pow, Real.sq_sqrt hC.le]
  field_simp
  ring

/-- The map `ballFun k m` has its values in the unit sphere. -/
theorem ballFun_mem_sphere (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    ballFun k m p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_iff_normSq, normSq₁_ballFun hk hm, normSq₂_ballFun hk hm]
  ring

/-- The map `ballInv k m` is a left inverse of `ballFun k m`. -/
theorem ballInv_ballFun (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    ballInv k m (ballFun k m p) = p := by
  have hD := ball_denom_pos hk hm p
  have hC := ball_height_pos hk hm p
  have hz : (0 : ℝ) < 1 + p 2 ^ 2 := by positivity
  have hsD : 0 < √(k + m * (p 0 ^ 2 + p 1 ^ 2)) := Real.sqrt_pos.2 hD
  have hsC : 0 < √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) :=
    Real.sqrt_pos.2 hC
  have hscale : √(k / (1 - m * normSq₂ (ballFun k m p))) = √(k + m * (p 0 ^ 2 + p 1 ^ 2)) := by
    congr 1
    rw [normSq₂_ballFun hk hm]
    have h1 : 1 - m * ((p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) =
        k / (k + m * (p 0 ^ 2 + p 1 ^ 2)) := by
      field_simp
      ring
    rw [h1, div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self hk.ne', mul_one]
  have e2 : ballFun k m p 2 = p 0 / √(k + m * (p 0 ^ 2 + p 1 ^ 2)) := rfl
  have e3 : ballFun k m p 3 = p 1 / √(k + m * (p 0 ^ 2 + p 1 ^ 2)) := rfl
  have e0 : ballFun k m p 0 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
      ((1 - p 2 ^ 2) / (1 + p 2 ^ 2)) := rfl
  have e1 : ballFun k m p 1 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
      (2 * p 2 / (1 + p 2 ^ 2)) := rfl
  ext i
  fin_cases i
  · show ballFun k m p 2 * √(k / (1 - m * normSq₂ (ballFun k m p))) = p 0
    rw [hscale, e2]
    field_simp
  · show ballFun k m p 3 * √(k / (1 - m * normSq₂ (ballFun k m p))) = p 1
    rw [hscale, e3]
    field_simp
  · show ballFun k m p 1 / (√(normSq₁ (ballFun k m p)) + ballFun k m p 0) = p 2
    rw [normSq₁_ballFun hk hm, e0, e1]
    generalize √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) = C at hsC
    field_simp
    ring

/-- The map `ballFun k m` is injective. -/
theorem injective_ballFun (hk : 0 < k) (hm : 1 < m) : Function.Injective (ballFun k m) :=
  Function.LeftInverse.injective (ballInv_ballFun hk hm)

/-- The map `ballFun k m` is smooth. -/
theorem contDiff_ballFun (hk : 0 < k) (hm : 1 < m) : ContDiff ℝ ∞ (ballFun k m) := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    contDiff_euclidean.1 contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    contDiff_euclidean.1 contDiff_id 2
  have hr : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2 :=
    (h0.pow 2).add (h1.pow 2)
  have hD : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => k + m * (p 0 ^ 2 + p 1 ^ 2) :=
    contDiff_const.add (contDiff_const.mul hr)
  have hsD : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => √(k + m * (p 0 ^ 2 + p 1 ^ 2)) :=
    hD.sqrt fun p => (ball_denom_pos hk hm p).ne'
  have hC : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) :=
    (contDiff_const.sub (hr.div hD fun p => (ball_denom_pos hk hm p).ne')).sqrt
      fun p => (ball_height_pos hk hm p).ne'
  have hz : ∀ p : EuclideanSpace ℝ (Fin 3), (1 : ℝ) + p 2 ^ 2 ≠ 0 := fun p => by positivity
  have hz' : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 1 + p 2 ^ 2 :=
    contDiff_const.add (h2.pow 2)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hC.mul ((contDiff_const.sub (h2.pow 2)).div hz' hz)
  · exact hC.mul ((contDiff_const.mul h2).div hz' hz)
  · exact h0.div hsD fun p => (Real.sqrt_pos.2 (ball_denom_pos hk hm p)).ne'
  · exact h1.div hsD fun p => (Real.sqrt_pos.2 (ball_denom_pos hk hm p)).ne'

/-- The left inverse `ballInv k m` is differentiable at the points of the image of
`ballFun k m`. -/
theorem differentiableAt_ballInv (hk : 0 < k) (hm : 1 < m) (p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (ballInv k m) (ballFun k m p) := by
  have hD := ball_denom_pos hk hm p
  have hC := ball_height_pos hk hm p
  have hz : (0 : ℝ) < 1 + p 2 ^ 2 := by positivity
  have hsC : 0 < √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) :=
    Real.sqrt_pos.2 hC
  have d0 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 0) (ballFun k m p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 0
  have d1 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 1) (ballFun k m p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 1
  have d2 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 2) (ballFun k m p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 2
  have d3 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) => a 3) (ballFun k m p) :=
    (contDiffAt_euclidean.1 contDiffAt_id) 3
  have dn1 : ContDiffAt ℝ ∞ normSq₁ (ballFun k m p) := contDiff_normSq₁.contDiffAt
  have dn2 : ContDiffAt ℝ ∞ normSq₂ (ballFun k m p) := contDiff_normSq₂.contDiffAt
  have hden : 1 - m * normSq₂ (ballFun k m p) ≠ 0 := by
    rw [normSq₂_ballFun hk hm]
    exact (sub_pos.2 (ball_ratio_lt hk hm p)).ne'
  have hquot : k / (1 - m * normSq₂ (ballFun k m p)) ≠ 0 := div_ne_zero hk.ne' hden
  have dscale : ContDiffAt ℝ ∞
      (fun a : EuclideanSpace ℝ (Fin 4) => √(k / (1 - m * normSq₂ a))) (ballFun k m p) :=
    (contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul dn2)) hden).sqrt hquot
  have hn1 : normSq₁ (ballFun k m p) ≠ 0 := by
    rw [normSq₁_ballFun hk hm]
    exact hC.ne'
  have hsum : √(normSq₁ (ballFun k m p)) + ballFun k m p 0 ≠ 0 := by
    have e0 : ballFun k m p 0 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
        ((1 - p 2 ^ 2) / (1 + p 2 ^ 2)) := rfl
    rw [normSq₁_ballFun hk hm, e0]
    have e : √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) +
        √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
          ((1 - p 2 ^ 2) / (1 + p 2 ^ 2)) =
        √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) * (2 / (1 + p 2 ^ 2)) := by
      field_simp
      ring
    rw [e]
    positivity
  refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact d2.mul dscale
  · exact d3.mul dscale
  · exact d1.div ((dn1.sqrt hn1).add d0) hsum

/-- The image of the standard flat annulus under `ballFun k m`: the points of the unit sphere
whose first complex coordinate is a positive number and whose second complex coordinate has its
squared modulus between `1 / (k + m)` and `4 / (k + 4 m)`. -/
theorem image_ballFun_standardAnnulus (hk : 0 < k) (hm : 1 < m) :
    ballFun k m '' Skein.standardAnnulus =
      {a | a 1 = 0 ∧ 0 < a 0 ∧ normSq₁ a + normSq₂ a = 1 ∧
        1 / (k + m) ≤ normSq₂ a ∧ normSq₂ a ≤ 4 / (k + 4 * m)} := by
  ext a
  constructor
  · rintro ⟨p, ⟨hp2, hp1, hp4⟩, rfl⟩
    have hD := ball_denom_pos hk hm p
    have hC := ball_height_pos hk hm p
    have hr1 : 1 ≤ p 0 ^ 2 + p 1 ^ 2 := by nlinarith
    have hr4 : p 0 ^ 2 + p 1 ^ 2 ≤ 4 := by nlinarith
    have e0 : ballFun k m p 0 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
        ((1 - p 2 ^ 2) / (1 + p 2 ^ 2)) := rfl
    have e1 : ballFun k m p 1 = √(1 - (p 0 ^ 2 + p 1 ^ 2) / (k + m * (p 0 ^ 2 + p 1 ^ 2))) *
        (2 * p 2 / (1 + p 2 ^ 2)) := rfl
    refine ⟨?_, ?_, (mem_sphere_iff_normSq _).1 (ballFun_mem_sphere hk hm p), ?_, ?_⟩
    · rw [e1, hp2]
      simp
    · rw [e0, hp2]
      simpa using Real.sqrt_pos.2 hC
    · rw [normSq₂_ballFun hk hm, div_le_div_iff₀ (by linarith) hD]
      nlinarith
    · rw [normSq₂_ballFun hk hm, div_le_div_iff₀ hD (by linarith)]
      nlinarith
  · rintro ⟨ha1, ha0, hsph, hlo, hhi⟩
    have hkm : 0 < k + m := by linarith
    have hk4m : 0 < k + 4 * m := by linarith
    have hn2 : 0 ≤ normSq₂ a := by unfold normSq₂; positivity
    have hmn : m * normSq₂ a < 1 := by
      have h1 : normSq₂ a * (k + 4 * m) ≤ 4 := by rwa [le_div_iff₀ hk4m] at hhi
      nlinarith
    have hden : 0 < 1 - m * normSq₂ a := by linarith
    have hq : 0 < k / (1 - m * normSq₂ a) := div_pos hk hden
    set h := √(k / (1 - m * normSq₂ a)) with hh
    have hh2 : h ^ 2 = k / (1 - m * normSq₂ a) := Real.sq_sqrt hq.le
    have hhpos : 0 < h := Real.sqrt_pos.2 hq
    have hp0 : ballInv k m a 0 = a 2 * h := rfl
    have hp1 : ballInv k m a 1 = a 3 * h := rfl
    have hp2 : ballInv k m a 2 = 0 := by
      show a 1 / (√(normSq₁ a) + a 0) = 0
      rw [ha1, zero_div]
    have hr : ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2 = normSq₂ a * h ^ 2 := by
      rw [hp0, hp1, normSq₂]
      ring
    have hrval : ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2 =
        normSq₂ a * k / (1 - m * normSq₂ a) := by
      rw [hr, hh2, mul_div_assoc]
    have hDval : k + m * (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2) = h ^ 2 := by
      rw [hrval, hh2]
      field_simp
      ring
    have hsD : √(k + m * (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2)) = h := by
      rw [hDval, Real.sqrt_sq hhpos.le]
    have hratio : (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2) /
        (k + m * (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2)) = normSq₂ a := by
      rw [hDval, hr, mul_div_assoc, div_self (pow_pos hhpos 2).ne', mul_one]
    have hn1 : normSq₁ a = a 0 ^ 2 := by
      rw [normSq₁, ha1]
      ring
    have hC : √(1 - normSq₂ a) = a 0 := by
      rw [show 1 - normSq₂ a = a 0 ^ 2 by linarith, Real.sqrt_sq ha0.le]
    refine ⟨ballInv k m a, ⟨hp2, ?_, ?_⟩, ?_⟩
    · have h1 : (k + m) * normSq₂ a ≥ 1 := by
        rw [div_le_iff₀ hkm] at hlo
        linarith
      have : 1 ≤ normSq₂ a * k / (1 - m * normSq₂ a) := by
        rw [le_div_iff₀ hden]
        linarith
      nlinarith [hrval]
    · have h1 : normSq₂ a * (k + 4 * m) ≤ 4 := by rwa [le_div_iff₀ hk4m] at hhi
      have : normSq₂ a * k / (1 - m * normSq₂ a) ≤ 4 := by
        rw [div_le_iff₀ hden]
        linarith
      nlinarith [hrval]
    · ext i
      fin_cases i
      · show √(1 - (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2) /
            (k + m * (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2))) *
          ((1 - ballInv k m a 2 ^ 2) / (1 + ballInv k m a 2 ^ 2)) = a 0
        rw [hratio, hC, hp2]
        simp
      · show √(1 - (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2) /
            (k + m * (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2))) *
          (2 * ballInv k m a 2 / (1 + ballInv k m a 2 ^ 2)) = a 1
        rw [hp2, ha1]
        simp
      · show ballInv k m a 0 / √(k + m * (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2)) = a 2
        rw [hsD, hp0, mul_div_assoc, div_self hhpos.ne', mul_one]
      · show ballInv k m a 1 / √(k + m * (ballInv k m a 0 ^ 2 + ballInv k m a 1 ^ 2)) = a 3
        rw [hsD, hp1, mul_div_assoc, div_self hhpos.ne', mul_one]

end Ball

/-! ### The meridian disc of the first solid torus -/

/-- The collar of the boundary of the first solid torus: the part of the two-sided collar of the
Clifford torus over the heights between `-1` and `0`. -/
def collar (q : (Circle × Circle) × ℝ) : lower :=
  ⟨bicollar (q.1, -1 / (1 + Real.exp q.2)),
    (bicollar_mem_lower_iff (q.1, -1 / (1 + Real.exp q.2))).2 (lowerCollar_neg q.2)⟩

/-- The ball with parameters `7/3` and `8/3` lies in the first solid torus. -/
theorem ballFun_mem_lower (p : EuclideanSpace ℝ (Fin 3)) :
    (⟨ballFun (7 / 3) (8 / 3) p, ballFun_mem_sphere (by norm_num) (by norm_num) p⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ lower := by
  have h1 := ball_ratio_lt (k := 7 / 3) (m := 8 / 3) (by norm_num) (by norm_num) p
  have h2 := ball_denom_pos (k := 7 / 3) (m := 8 / 3) (by norm_num) (by norm_num) p
  have h0 : 0 ≤ (p 0 ^ 2 + p 1 ^ 2) / (7 / 3 + 8 / 3 * (p 0 ^ 2 + p 1 ^ 2)) :=
    div_nonneg (by positivity) h2.le
  rw [mem_lower_iff]
  change normSq₂ (ballFun (7 / 3) (8 / 3) p) < 1 / 2
  rw [normSq₂_ballFun (by norm_num) (by norm_num)]
  linarith

/-- A coordinate ball of the first solid torus around a meridian disc: the plane `z = 0` of
`ℝ³` goes into the disc of the points whose first complex coordinate is a positive number, and
the standard flat annulus goes onto the part of this disc where the squared modulus of the
second complex coordinate lies between `1/5` and `4/13`. -/
def meridianBall (p : EuclideanSpace ℝ (Fin 3)) : lower :=
  ⟨⟨ballFun (7 / 3) (8 / 3) p, ballFun_mem_sphere (by norm_num) (by norm_num) p⟩,
    ballFun_mem_lower p⟩

/-- The meridian ball, as a map into `ℝ⁴`. -/
theorem coe_meridianBall (p : EuclideanSpace ℝ (Fin 3)) :
    ((meridianBall p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      ballFun (7 / 3) (8 / 3) p := rfl

/-- The meridian ball is smooth. -/
theorem contMDiff_meridianBall :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ meridianBall := by
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        (⟨ballFun (7 / 3) (8 / 3) p, ballFun_mem_sphere (by norm_num) (by norm_num) p⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ContMDiff.codRestrict_sphere (contDiff_ballFun (by norm_num) (by norm_num)).contMDiff _
  exact contMDiff_of_coe_eq (fun _ => rfl) h1

/-- The meridian ball is injective. -/
theorem injective_meridianBall : Function.Injective meridianBall := fun p p' h =>
  injective_ballFun (k := 7 / 3) (m := 8 / 3) (by norm_num) (by norm_num)
    (by rw [← coe_meridianBall, ← coe_meridianBall, h])

/-- The differential of the meridian ball is invertible at every point. -/
theorem bijective_mfderiv_meridianBall (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) meridianBall p) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : lower => ballInv (7 / 3) (8 / 3)
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
      (meridianBall p) := by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun x : lower => ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))) (meridianBall p) :=
      ((contMDiff_coe_sphere (n := 3)).comp contMDiff_subtype_val).mdifferentiableAt hn
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (ballInv (7 / 3) (8 / 3))
        (((meridianBall p : lower) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) :=
      (differentiableAt_ballInv (k := 7 / 3) (m := 8 / 3) (by norm_num) (by norm_num)
        p).mdifferentiableAt
    have h3 := MDifferentiableAt.comp (meridianBall p) h2 h1
    exact h3
  exact QuantumRep.bijective_mfderiv_of_leftInverse (f := meridianBall)
    (g := fun x : lower => ballInv (7 / 3) (8 / 3)
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
    (fun q => ballInv_ballFun (k := 7 / 3) (m := 8 / 3) (by norm_num) (by norm_num) q) rfl
    (contMDiff_meridianBall.mdifferentiableAt hn) hg

/-- The weight increases with the height. -/
theorem strictMono_weight : StrictMono weight := by
  intro a b hab
  have key : ∀ t : ℝ, t / √(1 + t ^ 2) = Real.sin (Real.arctan t) := fun t =>
    (Real.sin_arctan t).symm
  have h := Real.strictMonoOn_sin (Ioo_subset_Icc_self (Real.arctan_mem_Ioo a))
    (Ioo_subset_Icc_self (Real.arctan_mem_Ioo b)) (Real.arctan_strictMono hab)
  unfold weight
  rw [key, key]
  linarith

/-- The weight of the height `-3/4` is `1/5`. -/
theorem weight_neg_three_quarters : weight (-3 / 4) = 1 / 5 := by
  have h : √(1 + (-3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 + (-3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold weight
  rw [h]
  norm_num

/-- The weight of the height `-5/12` is `4/13`. -/
theorem weight_neg_five_twelfths : weight (-5 / 12) = 4 / 13 := by
  have h : √(1 + (-5 / 12 : ℝ) ^ 2) = 13 / 12 := by
    rw [show (1 + (-5 / 12 : ℝ) ^ 2) = (13 / 12) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold weight
  rw [h]
  norm_num

/-- The collar of the first solid torus sends the height `-log 3` to the height `-3/4` of the
two-sided collar. -/
theorem lowerCollar_neg_log_three : lowerCollar (-Real.log 3) = -3 / 4 := by
  unfold lowerCollar
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The collar of the first solid torus sends the height `log (7/5)` to the height `-5/12` of
the two-sided collar. -/
theorem lowerCollar_log_seven_fifths : lowerCollar (Real.log (7 / 5)) = -5 / 12 := by
  unfold lowerCollar
  rw [Real.exp_log (by norm_num)]
  norm_num

/-- The band over the meridian of the torus between the heights `-log 3` and `log (7/5)`, seen in
the first solid torus through its collar, is the image of the standard flat annulus under the
meridian ball: an annulus in a meridian disc. -/
theorem image_collar_meridian :
    collar '' (Skein.torusCurve 0 1 ×ˢ Icc (-Real.log 3) (Real.log (7 / 5))) =
      meridianBall '' Skein.standardAnnulus := by
  have hD : ∀ x : lower, x ∈ meridianBall '' Skein.standardAnnulus ↔
      ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 1 = 0 ∧
        0 < ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 ∧
        1 / 5 ≤ normSq₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) ∧
        normSq₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ≤
          4 / 13 := by
    intro x
    have himg := image_ballFun_standardAnnulus (k := 7 / 3) (m := 8 / 3) (by norm_num)
      (by norm_num)
    have hx : x ∈ meridianBall '' Skein.standardAnnulus ↔
        ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ∈
          ballFun (7 / 3) (8 / 3) '' Skein.standardAnnulus := by
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, hpx⟩
        exact ⟨p, hp, Subtype.ext (Subtype.ext hpx)⟩
    rw [hx, himg]
    have hs := normSq_add (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    constructor
    · rintro ⟨h1, h0, -, hlo, hhi⟩
      exact ⟨h1, h0, by norm_num at hlo; linarith, by norm_num at hhi; linarith⟩
    · rintro ⟨h1, h0, hlo, hhi⟩
      exact ⟨h1, h0, hs, by norm_num; linarith, by norm_num; linarith⟩
  ext x
  rw [hD]
  constructor
  · rintro ⟨⟨⟨u, w⟩, t⟩, ⟨⟨z, hz⟩, ht⟩, rfl⟩
    have hu : u = 1 := by
      have := congrArg Prod.fst hz
      simpa using this.symm
    subst hu
    have hτ1 : -3 / 4 ≤ lowerCollar t := by
      rw [← lowerCollar_neg_log_three]
      exact isReparam_lowerCollar.strictMono.monotone ht.1
    have hτ2 : lowerCollar t ≤ -5 / 12 := by
      rw [← lowerCollar_log_seven_fifths]
      exact isReparam_lowerCollar.strictMono.monotone ht.2
    have hc : coord₁ (bicollar ((1, w), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) =
        ((√(1 - weight (lowerCollar t)) : ℝ) : ℂ) := by
      rw [coord₁_bicollar]
      simp
    have hpos : 0 < √(1 - weight (lowerCollar t)) :=
      Real.sqrt_pos.2 (by linarith [weight_lt_one (lowerCollar t)])
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg Complex.im hc
      change (bicollar ((1, w), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) 1 = 0
      simpa [coord₁] using this
    · have := congrArg Complex.re hc
      have h0 : (bicollar ((1, w), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) 0 =
          √(1 - weight (lowerCollar t)) := by simpa [coord₁] using this
      change 0 < (bicollar ((1, w), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) 0
      rw [h0]
      exact hpos
    · change 1 / 5 ≤ normSq₂ (bicollar ((1, w), lowerCollar t) : EuclideanSpace ℝ (Fin 4))
      rw [normSq₂_bicollar, ← weight_neg_three_quarters]
      exact strictMono_weight.monotone hτ1
    · change normSq₂ (bicollar ((1, w), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) ≤ 4 / 13
      rw [normSq₂_bicollar, ← weight_neg_five_twelfths]
      exact strictMono_weight.monotone hτ2
  · rintro ⟨h1, h0, hlo, hhi⟩
    have hs := normSq_add (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    have hr : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range bicollar := by
      rw [range_bicollar]
      exact ⟨(normSq₁_pos_iff _).1 (by linarith), (normSq₂_pos_iff _).1 (by linarith)⟩
    obtain ⟨⟨⟨u, w⟩, τ⟩, hq⟩ := hr
    have hpos : 0 < √(1 - weight τ) := Real.sqrt_pos.2 (by linarith [weight_lt_one τ])
    have hc : coord₁ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = ((√(1 - weight τ) : ℝ) : ℂ) * (u : ℂ) := by
      rw [← hq]
      exact coord₁_bicollar _
    have hre : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 0 =
        √(1 - weight τ) * (u : ℂ).re := by
      have := congrArg Complex.re hc
      simpa [coord₁] using this
    have him : ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 1 =
        √(1 - weight τ) * (u : ℂ).im := by
      have := congrArg Complex.im hc
      simpa [coord₁] using this
    have huim : (u : ℂ).im = 0 := by
      rw [h1] at him
      rcases mul_eq_zero.1 him.symm with h | h
      · exact absurd h hpos.ne'
      · exact h
    have hure : 0 < (u : ℂ).re := by
      rw [hre] at h0
      exact (pos_iff_pos_of_mul_pos h0).1 hpos
    have hu : u = 1 := by
      apply Circle.ext
      have hn : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
        have := Circle.normSq_coe u
        rwa [Complex.normSq_apply] at this
      rw [huim] at hn
      have hre1 : (u : ℂ).re = 1 := by nlinarith
      exact Complex.ext (by simpa using hre1) (by simpa using huim)
    subst hu
    have hw : weight τ = normSq₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := by
      rw [← hq]
      exact (normSq₂_bicollar ((1, w), τ)).symm
    have hτ1 : -3 / 4 ≤ τ := by
      rw [← strictMono_weight.le_iff_le, weight_neg_three_quarters, hw]
      exact hlo
    have hτ2 : τ ≤ -5 / 12 := by
      rw [← strictMono_weight.le_iff_le, weight_neg_five_twelfths, hw]
      exact hhi
    obtain ⟨t, ht⟩ := exists_lowerCollar_eq (t := τ) (by linarith) (by linarith)
    refine ⟨((1, w), t), ⟨⟨w, by simp⟩, ?_, ?_⟩, ?_⟩
    · rw [← isReparam_lowerCollar.strictMono.le_iff_le, lowerCollar_neg_log_three, ht]
      exact hτ1
    · rw [← isReparam_lowerCollar.strictMono.le_iff_le, lowerCollar_log_seven_fifths, ht]
      exact hτ2
    · apply Subtype.ext
      change bicollar ((1, w), lowerCollar t) = _
      rw [ht, hq]

variable {R : Type*} [CommRing R]

/-- **The meridian bounds a disc.**  A framed link of the first solid torus whose set of points
is the band over the meridian of the torus between the heights `-log 3` and `log (7/5)`, seen
through the collar, is a trivial framed knot: its class in the skein module is `-(A² + A⁻²)`
times the class of the empty link, for every orientation of the solid torus. -/
theorem mk_meridian (o : Manifold.Orientation (𝓡 3) lower) (A : Rˣ)
    {K : Skein.FramedLink (𝓡 3) lower}
    (hK : (K : Set lower) =
      collar '' (Skein.torusCurve 0 1 ×ˢ Icc (-Real.log 3) (Real.log (7 / 5)))) :
    Skein.SkeinModule.mk o R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Skein.SkeinModule.mk o R A ∅) := by
  refine Skein.SkeinModule.mk_tiltedBand_of_bijective o R A contMDiff_meridianBall
    bijective_mfderiv_meridianBall injective_meridianBall.injOn 0 ?_
  rw [hK, image_collar_meridian, Skein.bandSet_comp meridianBall fun _ : Fin 1 =>
    Skein.tiltedBand 0, Skein.bandSet_tiltedBand_zero]

end Clifford

end WRT
