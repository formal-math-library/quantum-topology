/-
Vectors of the curves of the Clifford torus in the space of a Heegaard splitting of genus one.
-/
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.CliffordTwist
import Canon.Lemmas.WRT.CliffordLongitude
import Canon.Lemmas.WRT.WittenRootValues
import Canon.Lemmas.WRT.HeegaardConstruction

/-!
# The curves of the Clifford torus acting on the vector of the empty link

Let `s` be a Heegaard splitting of genus one of the 3-sphere whose first solid torus and
two-sided collar are those of the Clifford torus.  The skein algebra of the torus acts on the
space `WRT.BHMVSpace s R A`, and this file computes the action of three curves on the vector of
the empty link, over every ring and at every unit `A`:

* `WRT.Clifford.exists_heegaardSplitting`: such a splitting exists;
* `WRT.Clifford.skeinOperator_meridian_mk_empty`: the meridian `(0, 1)` of the first solid torus
  multiplies the vector of the empty link by `-(A² + A⁻²)`;
* `WRT.Clifford.skeinOperator_torusCurve_one_mk_empty`: the curve of slope `(1, q)` sends it to
  `(-A³)^(-q)` times its image under the longitude `(1, 0)`;
* `WRT.Clifford.skeinOperator_longitude_mk_empty_ne_zero`: the image under the longitude, the
  vector of the core of the solid torus, is not zero when `A² + A⁻² ≠ 0`.

At the root `A = -exp(πi/(2r))` of the quantum `SU(2)` invariant of level `r`, over `ℂ`, the
scalars are `-2 cos(π/r)` and `exp(-3πi/(2r))`
(`WRT.Clifford.skeinOperator_meridian_wittenRoot`,
`WRT.Clifford.skeinOperator_torusCurve_one_one_wittenRoot`), and the vector of the core is not
zero for `r ≥ 3` (`WRT.Clifford.skeinOperator_longitude_wittenRoot_ne_zero`).
-/

open scoped Manifold ContDiff
open Skein Set

namespace WRT

namespace Clifford

open BHMVSpace (collarAction)

variable {R : Type*} [CommRing R]

/-- The two open solid tori bounded by the Clifford torus, with the two-sided collar of the
torus, form a Heegaard splitting of genus one of the 3-sphere. -/
theorem exists_heegaardSplitting :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = lower ∧ s.upper = upper ∧ s.bicollar = bicollar := by
  obtain ⟨oN, hoN⟩ := exists_preserves_bicollar Surface.torusOrientation
  exact ⟨HeegaardSplitting.ofIsHeegaardSplitting oN lower upper bicollar isHeegaardSplitting
    isLocalDiffeomorph_bicollar injective_bicollar hoN image_bicollar_zero
    (fun p t ht => (bicollar_mem_lower_iff (p, t)).2 ht)
    (fun p t ht => (bicollar_mem_upper_iff (p, t)).2 ht), rfl, rfl, rfl⟩

/-- The meridian band is a trivial framed knot in every open set equal to the first solid
torus, whatever its orientation. -/
theorem mk_meridian_of_eq
    {U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : U = lower)
    (o : Manifold.Orientation (𝓡 3) U) (A : Rˣ) {K : FramedLink (𝓡 3) U}
    (hK : Subtype.val '' (K : Set U) = Subtype.val ''
      (collar '' (torusCurve 0 1 ×ˢ Icc (-Real.log 3) (Real.log (7 / 5))))) :
    SkeinModule.mk o R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A ∅) := by
  subst hU
  exact mk_meridian o A (Subtype.val_injective.image_injective hK)

/-- The band over the curve of slope `(1, -m)` is `(-A³)^m` times the band over the longitude,
in every open set equal to the first solid torus and oriented as a part of the sphere. -/
theorem mk_collar_torusCurve_of_eq
    {U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : U = lower)
    {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {o₁ : Manifold.Orientation (𝓡 3) U} (h₁ : o₁.Preserves oN Subtype.val)
    (hB : (thickenedOrientation Surface.torusOrientation).Preserves oN bicollar)
    (A : Rˣ) (m : ℤ) {K K' : FramedLink (𝓡 3) U}
    (hK : Subtype.val '' (K : Set U) = Subtype.val ''
      (collar '' (torusCurve 1 0 ×ˢ Icc (-Real.log 2) 0)))
    (hK' : Subtype.val '' (K' : Set U) = Subtype.val ''
      (collar '' (torusCurve 1 (-m) ×ˢ Icc (-Real.log 2) 0))) :
    SkeinModule.mk o₁ R A K' = (((-(A ^ 3)) ^ m : Rˣ) : R) • SkeinModule.mk o₁ R A K := by
  subst hU
  exact mk_collar_torusCurve h₁ hB A m (Subtype.val_injective.image_injective hK)
    (Subtype.val_injective.image_injective hK')

variable (s : HeegaardSplitting Surface.torusOrientation 1)

/-- **A curve of the torus pushed into the solid torus.**  The class of the curve of slope
`(p, q)` in the skein algebra of the torus acts on the class of the empty link of the first
solid torus as the class of the band over this curve, between any two heights, seen through the
collar. -/
theorem collarAction_curveClass_mk_empty (hb : s.bicollar = bicollar) (A : Rˣ) {p q : ℤ}
    (hpq : IsCoprime p q) {a b : ℝ} (hab : a < b) :
    ∃ K : FramedLink (𝓡 3) s.lower,
      Subtype.val '' (K : Set s.lower) =
        Subtype.val '' (collar '' (torusCurve p q ×ˢ Icc a b)) ∧
      collarAction s R A (curveClass Surface.torusOrientation R A (torusCurve p q))
          (SkeinModule.mk s.lowerOrientation R A ∅) = SkeinModule.mk s.lowerOrientation R A K := by
  have hL := coe_ofSet_torusCurve_prod_Icc hpq hab
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve p q ×ˢ Icc a b)) (L' := ∅)
    (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  refine ⟨K, ?_, ?_⟩
  · rw [hK, FramedLink.coe_empty, union_empty, hL, image_image, image_image]
    refine image_congr fun x _ => ?_
    rw [s.coe_collar, hb]
    rfl
  · rw [curveClass_torusCurve_eq_mk R A hpq hab hL]
    exact s.isCollarAction_collarAction R A _ ∅ K
      (by rw [FramedLink.coe_empty]; exact disjoint_empty _) hK

/-- **The meridian bounds a disc in the solid torus**: the operator of the meridian, the curve
of slope `(0, 1)` of the torus, multiplies the vector of the empty link by `-(A² + A⁻²)`. -/
theorem skeinOperator_meridian_mk_empty (hl : s.lower = lower) (hb : s.bicollar = bicollar)
    (A : Rˣ) :
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅)) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅)) := by
  have hab : -Real.log 3 < Real.log (7 / 5) := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  obtain ⟨K, hK, e⟩ := collarAction_curveClass_mk_empty (R := R) s hb A
    (isCoprime_zero_left.2 isUnit_one) hab
  rw [s.skeinOperator_mk R A, e, mk_meridian_of_eq hl s.lowerOrientation A hK, map_neg, map_smul]

/-- **The curves which run once along the core of the solid torus**: the operator of the curve
of slope `(1, q)` sends the vector of the empty link to `(-A³)^(-q)` times its image under the
operator of the longitude, the curve of slope `(1, 0)`. -/
theorem skeinOperator_torusCurve_one_mk_empty (hl : s.lower = lower) (hb : s.bicollar = bicollar)
    (A : Rˣ) (q : ℤ) :
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 q))
        (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅)) =
      (((-(A ^ 3)) ^ (-q) : Rˣ) : R) •
        skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅)) := by
  have hab : -Real.log 2 < 0 := neg_lt_zero.2 (Real.log_pos (by norm_num))
  obtain ⟨K', hK', e'⟩ := collarAction_curveClass_mk_empty (R := R) s hb A
    (isCoprime_one_left : IsCoprime 1 q) hab
  obtain ⟨K, hK, e⟩ := collarAction_curveClass_mk_empty (R := R) s hb A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  have hB : (thickenedOrientation Surface.torusOrientation).Preserves s.orientation bicollar :=
    hb ▸ s.preserves
  rw [s.skeinOperator_mk R A, s.skeinOperator_mk R A, e', e,
    mk_collar_torusCurve_of_eq hl s.preserves_lower hB A (-q) hK (by rw [neg_neg]; exact hK'),
    map_smul]

/-- **The vector of the core of the solid torus is not zero** when `A² + A⁻² ≠ 0`: the
longitude pushed into the first solid torus bounds a disc in the 3-sphere, so its pairing with
the empty link of the second solid torus is `-(A² + A⁻²)` times the class of the empty link of
the 3-sphere, which corresponds to `1` in the ground ring. -/
theorem skeinOperator_longitude_mk_empty_ne_zero (hb : s.bicollar = bicollar) (A : Rˣ)
    (hδ : (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) ≠ 0) :
    skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅)) ≠ 0 := by
  have hab : -Real.log 3 < Real.log (7 / 5) := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  obtain ⟨K, hK, e⟩ := collarAction_curveClass_mk_empty (R := R) s hb A
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  obtain ⟨L, hL⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
    Subtype.val_injective s.preserves_lower contMDiff_subtype_val Subtype.val_injective
    s.preserves_upper
    (by rw [Subtype.range_coe, Subtype.range_coe]; exact s.isSplittingCollar.disjoint) K ∅
  rw [s.skeinOperator_mk R A, e]
  intro h0
  have h1 := LinearMap.congr_fun (LinearMap.mem_ker.1 ((Submodule.Quotient.mk_eq_zero _).1 h0))
    (SkeinModule.mk s.upperOrientation R A ∅)
  rw [s.isUnionPairing_hopfPairing R A K ∅ L hL, LinearMap.zero_apply,
    mk_longitude_sphere s.orientation A
      (by rw [hL, FramedLink.coe_empty, image_empty, union_empty, hK])] at h1
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) s.orientation A
  have h2 := congrArg e h1
  rw [map_neg, map_smul, he, map_zero, smul_eq_mul, mul_one, neg_eq_zero] at h2
  exact hδ h2

/-! ### At the root of the quantum `SU(2)` invariant -/

/-- At `A = -exp(πi/(2r))` the operator of the meridian multiplies the vector of the empty link
by `-2 cos(π/r)`. -/
theorem skeinOperator_meridian_wittenRoot (hl : s.lower = lower) (hb : s.bicollar = bicollar)
    (r : ℕ) :
    skeinOperator s ℂ (wittenRoot r)
        (curveClass Surface.torusOrientation ℂ (wittenRoot r) (torusCurve 0 1))
        (BHMVSpace.ofLink s ℂ (wittenRoot r) ∅) =
      ((-(2 * Real.cos (Real.pi / r)) : ℝ) : ℂ) • BHMVSpace.ofLink s ℂ (wittenRoot r) ∅ := by
  refine (skeinOperator_meridian_mk_empty s hl hb (wittenRoot r)).trans ?_
  rw [wittenRoot_mul_self_add_inv, ← neg_smul, Complex.ofReal_neg]
  rfl

/-- At `A = -exp(πi/(2r))` the operator of the curve of slope `(1, 1)` sends the vector of the
empty link to `exp(-3πi/(2r))` times its image under the operator of the longitude. -/
theorem skeinOperator_torusCurve_one_one_wittenRoot (hl : s.lower = lower)
    (hb : s.bicollar = bicollar) (r : ℕ) :
    skeinOperator s ℂ (wittenRoot r)
        (curveClass Surface.torusOrientation ℂ (wittenRoot r) (torusCurve 1 1))
        (BHMVSpace.ofLink s ℂ (wittenRoot r) ∅) =
      Complex.exp (-(3 * Real.pi * Complex.I / (2 * r))) •
        skeinOperator s ℂ (wittenRoot r)
          (curveClass Surface.torusOrientation ℂ (wittenRoot r) (torusCurve 1 0))
          (BHMVSpace.ofLink s ℂ (wittenRoot r) ∅) := by
  refine (skeinOperator_torusCurve_one_mk_empty s hl hb (wittenRoot r) 1).trans ?_
  rw [neg_wittenRoot_pow_three_zpow_neg_one]
  rfl

/-- At `A = -exp(πi/(2r))` with `r ≥ 3` the vector of the core of the solid torus is not
zero. -/
theorem skeinOperator_longitude_wittenRoot_ne_zero (hb : s.bicollar = bicollar) {r : ℕ}
    (hr : 3 ≤ r) :
    skeinOperator s ℂ (wittenRoot r)
        (curveClass Surface.torusOrientation ℂ (wittenRoot r) (torusCurve 1 0))
        (BHMVSpace.ofLink s ℂ (wittenRoot r) ∅) ≠ 0 := by
  refine skeinOperator_longitude_mk_empty_ne_zero s hb (wittenRoot r) ?_
  rw [wittenRoot_mul_self_add_inv]
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpos : 0 < Real.cos (Real.pi / r) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := div_pos Real.pi_pos hr0
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff_of_pos_left Real.pi_pos hr0 (by norm_num)]
      exact_mod_cast (by omega : 2 < r)
  exact_mod_cast (mul_pos two_pos hpos).ne'

end Clifford

end WRT
