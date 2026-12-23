/-
The 3-sphere cut along its equator: a two-sided collar of the equatorial 2-sphere and the
Heegaard splitting of genus zero into the two hemispheres.
-/
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Manifold.Orientation.Sphere
import Canon.Skein.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The equator of the 3-sphere as a separating collar

Let `v` be a point of the unit sphere of `ℝ⁴`.  The ball chart of the 3-sphere centred at `-v`
(the inverse of the stereographic projection from `v`, scaled so that the unit sphere of `ℝ³`
goes to the equator) composed with the polar coordinates `(p, t) ↦ exp t • p` of `ℝ³` is an
injective local diffeomorphism of the thickened 2-sphere `S² × ℝ` into the 3-sphere.  The level
`0` goes onto the equator `⟪x, v⟫ = 0`, the negative heights fill the open hemisphere around
`-v` and the positive heights the open hemisphere around `v`, the two poles excepted.  The
closed hemispheres form a Heegaard splitting of genus zero.

## Main definitions and results

* `WRT.Hemisphere.polar`, `WRT.Hemisphere.isLocalDiffeomorph_polar`: polar coordinates of `ℝ³`.
* `WRT.Hemisphere.bicollar`: the two-sided collar of the equator, with
  `WRT.Hemisphere.isLocalDiffeomorph_bicollar`, `WRT.Hemisphere.injective_bicollar` and
  `WRT.Hemisphere.inner_bicollar`, the height of a point of the collar above the equator.
* `WRT.Hemisphere.lower`, `WRT.Hemisphere.upper`: the two open hemispheres, with
  `WRT.Hemisphere.inner_bicollar_neg_iff` and `WRT.Hemisphere.inner_bicollar_pos_iff`: the collar
  sends the negative heights into the lower one and the positive heights into the upper one.
* `WRT.Hemisphere.exists_preserves_bicollar`: one of the two orientations of the 3-sphere makes
  the collar preserve orientation.
* `WRT.Hemisphere.image_bicollar_zero`: the level `0` is the equator.
* `WRT.Hemisphere.isHeegaardSplitting`: the closed hemispheres form a Heegaard splitting of
  genus zero.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module Set

noncomputable section

namespace WRT

namespace Hemisphere

/-- The euclidean space of dimension three has the dimension `2 + 1`. -/
local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The euclidean space of dimension four has the dimension `3 + 1`. -/
local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Polar coordinates of Euclidean 3-space: the point of the unit sphere `p` and the height `t`
give the point `exp t • p`. -/
def polar (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))

/-- The norm of the point with polar coordinates `(p, t)` is `exp t`. -/
theorem norm_polar (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    ‖polar q‖ = Real.exp q.2 := by
  rw [polar, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Polar coordinates never give the origin. -/
theorem polar_ne_zero (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) : polar q ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_polar]
  exact (Real.exp_pos _).ne'

/-- Polar coordinates are smooth. -/
theorem contMDiff_polar :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ polar := by
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => Real.exp q.2) :=
    Real.contDiff_exp.contMDiff.comp contMDiff_snd
  have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ => (q.1 : EuclideanSpace ℝ (Fin 3))) :=
    (contMDiff_coe_sphere (n := 2)).comp contMDiff_fst
  exact h1.smul h2

/-- Polar coordinates as a partial diffeomorphism onto the complement of the origin. -/
def polarDiffeomorph (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) (EuclideanSpace ℝ (Fin 3)) ∞ where
  toFun := polar
  invFun z := (Manifold.SphereCone.radial v z, Real.log ‖z‖)
  source := univ
  target := {z | z ≠ 0}
  map_source' q _ := polar_ne_zero q
  map_target' _ _ := mem_univ _
  left_inv' q _ := by
    refine Prod.ext ?_ ?_
    · exact Manifold.SphereCone.radial_smul v (Real.exp_pos _) q.1
    · change Real.log ‖polar q‖ = q.2
      rw [norm_polar, Real.log_exp]
  right_inv' z hz := by
    change Real.exp (Real.log ‖z‖) • (Manifold.SphereCone.radial v z : EuclideanSpace ℝ (Fin 3)) = z
    rw [Real.exp_log (norm_pos_iff.2 hz), Manifold.SphereCone.norm_smul_radial v hz]
  open_source := isOpen_univ
  open_target := isOpen_ne
  contMDiffOn_toFun := contMDiff_polar.contMDiffOn
  contMDiffOn_invFun := by
    have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun z : EuclideanSpace ℝ (Fin 3) => Real.log ‖z‖) {z | z ≠ 0} := by
      have : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => Real.log ‖z‖) {z | z ≠ 0} :=
        fun z hz => ((contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.2 hz)).contDiffWithinAt
      exact this.contMDiffOn
    exact (Manifold.SphereCone.contMDiffOn_radial (n := 2) v).prodMk h1

/-- Polar coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorph_polar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ polar := by
  have v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact fun q => (polarDiffeomorph v).isLocalDiffeomorphAt _ _ _ (mem_univ q)

/-- Polar coordinates are injective. -/
theorem injective_polar : Function.Injective polar := by
  have v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  intro q q' h
  have := (polarDiffeomorph v).left_inv' (x := q) (mem_univ q)
  have h' := (polarDiffeomorph v).left_inv' (x := q') (mem_univ q')
  change (polarDiffeomorph v).invFun (polar q) = q at this
  change (polarDiffeomorph v).invFun (polar q') = q' at h'
  rw [← this, ← h', h]

/-- The inner product of a point of the ball chart with the pole. -/
theorem inner_sphereBall (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (y : EuclideanSpace ℝ (Fin 3)) :
    ⟪(Manifold.sphereBall v y : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ =
      (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := by
  have h0 : ⟪((Manifold.stereoIso v).symm y : EuclideanSpace ℝ (Fin 4)),
      (v : EuclideanSpace ℝ (Fin 4))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 ((Manifold.stereoIso v).symm y).2
  have h1 : ⟪(v : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  rw [Manifold.sphereBall_coe, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, h0, h1, mul_zero, zero_add, mul_one, div_eq_inv_mul]

/-- The two-sided collar of the equator of the 3-sphere with pole `v`: the point `p` of the
2-sphere and the height `t` give the point at the position `exp t • p` of the ball chart centred
at `-v`, so the heights `t < 0` fill the hemisphere around `-v` and the heights `0 < t` the
hemisphere around `v`, the two poles excepted. -/
def bicollar (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereBall v (polar q)

/-- The height over the equator of the collar point at height `t`: its inner product with the
pole `v` is `(exp t ^ 2 - 1) / (exp t ^ 2 + 1)`. -/
theorem inner_bicollar (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    ⟪(bicollar v q : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ =
      (Real.exp q.2 ^ 2 - 1) / (Real.exp q.2 ^ 2 + 1) := by
  rw [bicollar, inner_sphereBall, norm_polar]

/-- A point of the collar lies in the hemisphere around `-v` exactly at negative heights. -/
theorem inner_bicollar_neg_iff (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    ⟪(bicollar v q : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ < 0 ↔
      q.2 < 0 := by
  have hpos : (0 : ℝ) < Real.exp q.2 ^ 2 + 1 := by positivity
  rw [inner_bicollar, div_lt_iff₀ hpos, zero_mul, sub_neg,
    pow_lt_one_iff_of_nonneg (Real.exp_pos _).le two_ne_zero, Real.exp_lt_one_iff]

/-- A point of the collar lies in the hemisphere around `v` exactly at positive heights. -/
theorem inner_bicollar_pos_iff (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    0 < ⟪(bicollar v q : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ ↔
      0 < q.2 := by
  have hpos : (0 : ℝ) < Real.exp q.2 ^ 2 + 1 := by positivity
  rw [inner_bicollar, lt_div_iff₀ hpos, zero_mul, sub_pos,
    one_lt_pow_iff_of_nonneg (Real.exp_pos _).le two_ne_zero, Real.one_lt_exp_iff]

/-- The two-sided collar of the equator is a local diffeomorphism. -/
theorem isLocalDiffeomorph_bicollar (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (bicollar v) := fun q =>
  IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_polar q)
    (Manifold.isLocalDiffeomorph_sphereBall (n := 3) v (polar q))

/-- The two-sided collar of the equator is injective. -/
theorem injective_bicollar (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Injective (bicollar v) :=
  (Manifold.injective_sphereBall (n := 3) v).comp injective_polar

/-- The open hemisphere of the 3-sphere around `-v`. -/
def lower (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨{x | ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ < 0},
    isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const⟩

/-- The open hemisphere of the 3-sphere around `v`. -/
def upper (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨{x | 0 < ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫},
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)⟩

/-- The two open hemispheres are disjoint. -/
theorem disjoint_lower_upper (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Disjoint (lower v : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (upper v) :=
  Set.disjoint_left.2 fun x
    (h : ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ < 0)
    (h' : 0 < ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫) => lt_asymm h h'

/-- The 2-sphere times the line is connected. -/
theorem preconnectedSpace_prod :
    PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  infer_instance

/-- For every orientation of the 2-sphere, one of the two orientations of the 3-sphere makes the
two-sided collar of the equator preserve orientation. -/
theorem exists_preserves_bicollar
    (oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Skein.thickenedOrientation oS).Preserves oN (bicollar v) := by
  have hB := isLocalDiffeomorph_bicollar v
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) 1 (bicollar v) :=
    hB.contMDiff.of_le (by norm_num)
  have hf' : ∀ x, Function.Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (bicollar v) x) :=
    fun x => (hB.mfderivToContinuousLinearEquiv (by norm_num) x).bijective
  have := preconnectedSpace_prod
  rcases Manifold.Orientation.eq_or_eq_neg (Skein.thickenedOrientation oS)
    ((Manifold.sphereOrientation 3).comap (bicollar v) hf hf') with h | h
  · exact ⟨Manifold.sphereOrientation 3,
      (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 h⟩
  · refine ⟨-Manifold.sphereOrientation 3,
      (Manifold.Orientation.preserves_iff_eq_comap hf hf').2 ?_⟩
    rw [Manifold.Orientation.comap_neg]
    exact h

/-- The two-sided collar maps the level `0` onto the equator, the complement of the two open
hemispheres. -/
theorem image_bicollar_zero (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    bicollar v '' (univ ×ˢ {0}) =
      ((lower v : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∪ upper v)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst ht0
    rintro (h | h)
    · exact lt_irrefl _ ((inner_bicollar_neg_iff v (p, 0)).1 h)
    · exact lt_irrefl _ ((inner_bicollar_pos_iff v (p, 0)).1 h)
  · intro hx
    have h0 : ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hx (Or.inl h)
      · exact hx (Or.inr h)
    have hxv : x ≠ v := by
      rintro rfl
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow] at h0
      exact one_ne_zero h0
    have hr : x ∈ range (Manifold.sphereBall (n := 3) v) := by
      rw [Manifold.range_sphereBall]
      exact hxv
    obtain ⟨y, rfl⟩ := hr
    rw [inner_sphereBall, div_eq_zero_iff] at h0
    have hy : ‖y‖ = 1 := by
      rcases h0 with h0 | h0
      · have h1 : ‖y‖ ^ 2 = 1 := by linarith
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) two_ne_zero).1 h1
      · have : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
        exact absurd h0 this.ne'
    refine ⟨(⟨y, by rw [mem_sphere_zero_iff_norm, hy]⟩, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    rw [bicollar, polar, Real.exp_zero, one_smul]

/-- The closed hemispheres complementary to the two open hemispheres form a Heegaard splitting
of genus zero of the 3-sphere. -/
theorem isHeegaardSplitting (v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Manifold3.IsHeegaardSplitting 0
      (upper v : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
      (lower v : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
  have h := (Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4))
    finrank_euclideanSpace_fin (v : EuclideanSpace ℝ (Fin 4)) (norm_eq_of_mem_sphere v)).symm
  have e1 : (upper v : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ ≤ 0} := by
    ext x
    exact not_lt (a := (0 : ℝ))
  have e2 : (lower v : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫} := by
    ext x
    exact not_lt (b := (0 : ℝ))
  rw [e1, e2]
  exact h

end Hemisphere

end WRT
