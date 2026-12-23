/-
The one-point compactification of a closed half-space of `ℝ⁴` is the closed ball.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The one-point compactification of a closed half-space

The one-point compactification of the closed half-space `ℝ³ × (-∞, 0]` is homeomorphic to the
closed unit ball of `ℝ⁴`.

Inversion in the sphere of radius `√2` about a unit vector `N` exchanges the closed half-space
`⟪q, N⟫ ≤ 0` with the closed unit ball less `N`: for `q ≠ N`,
`‖inversion N √2 q‖ ^ 2 = 1 + 4 * ⟪q, N⟫ / ‖q - N‖ ^ 2` and
`⟪inversion N √2 q, N⟫ = (‖q‖ ^ 2 - 1) / ‖q - N‖ ^ 2`.  With `N` the north pole
`(0, 0, 0, 1)` of `ℝ⁴` this embeds the half-space in the closed ball with range the complement
of `N`, and `OnePoint.equivOfIsEmbeddingOfRangeEq` concludes.

## Main results

* `OnePoint.HalfSpaceBall.halfSpaceHomeomorph`: the closed half-space is homeomorphic to the
  closed unit ball of `ℝ⁴` less its north pole.
* `OnePoint.nonempty_homeomorph_closedBall_halfSpace`: the one-point compactification of the
  closed half-space is homeomorphic to the closed unit ball of `ℝ⁴`.
-/

open EuclideanGeometry Topology
open scoped RealInnerProductSpace

namespace OnePoint.HalfSpaceBall

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inversion in the sphere of radius `√2` about `N`, as a formula in the vector space. -/
theorem inversion_sqrt_two_eq (N q : E) :
    inversion N (√2) q = N + (2 / ‖q - N‖ ^ 2) • (q - N) := by
  rw [inversion, dist_eq_norm, div_pow, Real.sq_sqrt (by norm_num), vsub_eq_sub, vadd_eq_add,
    add_comm]

/-- The squared norm of the inverse of `q` in the sphere of radius `√2` about a unit
vector `N`. -/
theorem norm_sq_inversion {N q : E} (hN : ‖N‖ = 1) (hq : q ≠ N) :
    ‖inversion N (√2) q‖ ^ 2 = 1 + 4 * ⟪q, N⟫ / ‖q - N‖ ^ 2 := by
  have hd : ‖q - N‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hq))
  have hdq : ‖q - N‖ ^ 2 = ‖q‖ ^ 2 - 2 * ⟪q, N⟫ + 1 := by
    rw [norm_sub_sq_real, hN]; ring
  rw [inversion_sqrt_two_eq, norm_add_sq_real, norm_smul, inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hN, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]
  field_simp
  ring

/-- The height over the centre `N`, a unit vector, of the inverse of `p` in the sphere of
radius `√2` about `N`. -/
theorem inner_inversion {N p : E} (hN : ‖N‖ = 1) (hp : p ≠ N) :
    ⟪inversion N (√2) p, N⟫ = (‖p‖ ^ 2 - 1) / ‖p - N‖ ^ 2 := by
  have hd : ‖p - N‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hp))
  have hdq : ‖p - N‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, N⟫ + 1 := by
    rw [norm_sub_sq_real, hN]; ring
  rw [inversion_sqrt_two_eq, inner_add_left, inner_smul_left, inner_sub_left,
    real_inner_self_eq_norm_sq, hN]
  simp only [conj_trivial]
  rw [hdq] at hd ⊢
  field_simp
  ring

/-- Inversion in the sphere of radius `√2` about a unit vector `N` sends the closed half-space
`⟪q, N⟫ ≤ 0` into the closed unit ball. -/
theorem norm_inversion_le_one {N q : E} (hN : ‖N‖ = 1) (hq : q ≠ N) (h : ⟪q, N⟫ ≤ 0) :
    ‖inversion N (√2) q‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  rw [norm_sq_inversion hN hq]
  have : 4 * ⟪q, N⟫ / ‖q - N‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Inversion in the sphere of radius `√2` about a unit vector `N` sends the closed unit ball
less `N` into the closed half-space `⟪q, N⟫ ≤ 0`. -/
theorem inner_inversion_nonpos {N p : E} (hN : ‖N‖ = 1) (hp : p ≠ N) (h : ‖p‖ ≤ 1) :
    ⟪inversion N (√2) p, N⟫ ≤ 0 := by
  rw [inner_inversion hN hp]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have := (sq_le_one_iff₀ (norm_nonneg p)).2 h
  linarith

end Inversion

/-- The north pole `(0, 0, 0, 1)` of `ℝ⁴`. -/
noncomputable abbrev pole : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1

/-- The north pole is a unit vector. -/
theorem norm_pole : ‖pole‖ = 1 := by simp [pole]

/-- The inner product of a vector `q` of `ℝ⁴` with the north pole is the last coordinate of `q`. -/
theorem inner_pole (q : EuclideanSpace ℝ (Fin 4)) : ⟪q, pole⟫ = q 3 := by
  simp [pole, EuclideanSpace.inner_single_right]

/-- The north pole `(0, 0, 0, 1)` of the closed unit ball of `ℝ⁴`. -/
noncomputable def northPole : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pole, by simp⟩

/-- A point of the closed unit ball other than `northPole` is, as a vector of `ℝ⁴`, different from
`pole`. -/
theorem val_ne_pole {p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ≠ northPole) : (p : EuclideanSpace ℝ (Fin 4)) ≠ pole :=
  fun h => hp (Subtype.ext h)

/-- The inclusion of the closed half-space `ℝ³ × (-∞, 0]` in `ℝ⁴`. -/
def toEuclidean (x : (ℝ × ℝ × ℝ) × Set.Iic (0 : ℝ)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x.1.1, x.1.2.1, x.1.2.2, (x.2 : ℝ)]

/-- The inclusion `toEuclidean` of the closed half-space in `ℝ⁴` is continuous. -/
theorem continuous_toEuclidean : Continuous toEuclidean := by
  unfold toEuclidean
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A vector `q` of `ℝ⁴` with `q 3 ≤ 0` is the image under `toEuclidean` of the point of the closed
half-space with the coordinates of `q`. -/
theorem toEuclidean_mk (q : EuclideanSpace ℝ (Fin 4)) (h : q 3 ≤ 0) :
    toEuclidean ((q 0, q 1, q 2), ⟨q 3, h⟩) = q := by
  ext i
  fin_cases i <;> simp [toEuclidean]

/-- The inner product of a point of the closed half-space, included in `ℝ⁴`, with the north pole is
at most `0`. -/
theorem inner_toEuclidean_nonpos (x : (ℝ × ℝ × ℝ) × Set.Iic (0 : ℝ)) :
    ⟪toEuclidean x, pole⟫ ≤ 0 := by
  rw [inner_pole]
  exact x.2.2

/-- The north pole is not in the image of `toEuclidean`. -/
theorem toEuclidean_ne (x : (ℝ × ℝ × ℝ) × Set.Iic (0 : ℝ)) : toEuclidean x ≠ pole := by
  intro h
  have h3 := inner_toEuclidean_nonpos x
  rw [h, real_inner_self_eq_norm_sq, norm_pole] at h3
  norm_num at h3

/-- Inversion in the sphere of radius `√2` about the north pole identifies the closed half-space
`ℝ³ × (-∞, 0]` with the closed unit ball of `ℝ⁴` less its north pole. -/
noncomputable def halfSpaceHomeomorph :
    (ℝ × ℝ × ℝ) × Set.Iic (0 : ℝ) ≃ₜ
      {p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 // p ≠ northPole} where
  toFun x :=
    ⟨⟨inversion pole (√2) (toEuclidean x), mem_closedBall_zero_iff.2 <|
        norm_inversion_le_one norm_pole (toEuclidean_ne x) (inner_toEuclidean_nonpos x)⟩,
      fun h => toEuclidean_ne x
        ((inversion_eq_center (by positivity)).1 (congrArg Subtype.val h))⟩
  invFun p :=
    ((inversion pole (√2) p.1.1 0, inversion pole (√2) p.1.1 1, inversion pole (√2) p.1.1 2),
      ⟨inversion pole (√2) p.1.1 3, (inner_pole _).symm.trans_le <|
        inner_inversion_nonpos norm_pole (val_ne_pole p.2) (mem_closedBall_zero_iff.1 p.1.2)⟩)
  left_inv x := by
    have h : inversion pole (√2) (inversion pole (√2) (toEuclidean x)) = toEuclidean x :=
      inversion_inversion _ (by positivity) _
    simp only [h]
    ext <;> simp [toEuclidean]
  right_inv p := by
    have h : inversion pole (√2) (inversion pole (√2) p.1.1) = p.1.1 :=
      inversion_inversion _ (by positivity) _
    exact Subtype.ext (Subtype.ext
      ((congrArg (inversion pole (√2)) (toEuclidean_mk _ _)).trans h))
  continuous_toFun :=
    ((Continuous.inversion continuous_const continuous_const continuous_toEuclidean
      toEuclidean_ne).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hc : Continuous fun p : {p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 //
        p ≠ northPole} => inversion pole (√2) p.1.1 :=
      Continuous.inversion continuous_const continuous_const
        (continuous_subtype_val.comp continuous_subtype_val) fun p => val_ne_pole p.2
    have hi (i : Fin 4) : Continuous fun p : {p : Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin 4)) 1 // p ≠ northPole} => inversion pole (√2) p.1.1 i :=
      (EuclideanSpace.proj i).continuous.comp hc
    exact ((hi 0).prodMk ((hi 1).prodMk (hi 2))).prodMk ((hi 3).subtype_mk _)

end OnePoint.HalfSpaceBall

open OnePoint.HalfSpaceBall in
/-- The one-point compactification of the closed half-space `ℝ³ × (-∞, 0]` is the closed unit
ball of `ℝ⁴`. -/
theorem OnePoint.nonempty_homeomorph_closedBall_halfSpace :
    Nonempty (OnePoint ((ℝ × ℝ × ℝ) × Set.Iic (0 : ℝ)) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hf : IsEmbedding (Subtype.val ∘ halfSpaceHomeomorph) :=
    IsEmbedding.subtypeVal.comp halfSpaceHomeomorph.isEmbedding
  have hy : Set.range (Subtype.val ∘ halfSpaceHomeomorph) = {northPole}ᶜ := by
    rw [Set.range_comp, halfSpaceHomeomorph.surjective.range_eq, Set.image_univ,
      Subtype.range_coe_subtype]
    rfl
  exact ⟨OnePoint.equivOfIsEmbeddingOfRangeEq northPole _ hf hy⟩
