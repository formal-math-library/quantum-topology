/-
The commutators of the letters of a representation near a diagonal one.
-/
import Canon.Lemmas.SU2Rep.SliceMap
import Canon.Lemmas.Walker.WallCrossing.CommutatorDefect
import Canon.Lemmas.Walker.WallCrossing.Equation
import Canon.Lemmas.Walker.WallCrossing.TorusLinear

/-!
# The commutators of the letters near a diagonal representation

The distance `commutatorDefect` of a representation of a free group from the reducible ones is the
square of the norm of a smooth map of the coordinates around a diagonal representation `σ₀`.  Its
derivative at `σ₀` vanishes on the tangent directions of the diagonal representations and on those
of conjugation, and only there.

## Main definition and results

* `ComparisonTheorems.Walker.commutatorMap`
* `ComparisonTheorems.Walker.fderiv_commutatorMap`: its derivative.
* `ComparisonTheorems.Walker.exists_eq_mul_of_fderiv_eq_zero`: the kernel of the derivative.
-/

open Matrix SU2Rep Filter
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {G : Type*} [Group G]

/-- The coordinates of the matrices `A B - B A` for the values `A`, `B` at two generators of the
representation with the coordinates `ξ` around `σ₀`. -/
def commutatorMap (x : FreeGroupBasis (Fin g) G) (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (ξ : Fin g × Fin 3 → ℝ) : EuclideanSpace ℝ ((Fin g × Fin g) × Fin 3) :=
  WithLp.toLp 2 fun p => su2CoordLin p.2
    ((nearRep x σ₀ ξ (x p.1.1)).1 * (nearRep x σ₀ ξ (x p.1.2)).1 -
      (nearRep x σ₀ ξ (x p.1.2)).1 * (nearRep x σ₀ ξ (x p.1.1)).1)

/-- The square of its norm is the distance from the reducible representations. -/
theorem norm_commutatorMap_sq (x : FreeGroupBasis (Fin g) G)
    (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ) (ξ : Fin g × Fin 3 → ℝ) :
    ‖commutatorMap x σ₀ ξ‖ ^ 2 = commutatorDefect x (RepSpace.mk (nearRep x σ₀ ξ)) := by
  rw [commutatorDefect_mk, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp [commutatorMap]

/-- The map is smooth. -/
theorem contDiff_commutatorMap (x : FreeGroupBasis (Fin g) G)
    (σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ) : ContDiff ℝ ∞ (commutatorMap x σ₀) := by
  have h1 : ∀ j r s, ContDiff ℝ ∞ fun ξ => (nearRep x σ₀ ξ (x j)).1 r s := fun j r s => by
    simp only [nearRep_apply]
    exact contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 (contDiff_entryFamily _) j) r) s
  have h2 : ∀ j k r s, ContDiff ℝ ∞ fun ξ => ((nearRep x σ₀ ξ (x j)).1 *
      (nearRep x σ₀ ξ (x k)).1) r s := fun j k r s =>
    contDiffOn_univ.1 (contDiffOn_su2_mul (fun r s => (h1 j r s).contDiffOn)
      (fun r s => (h1 k r s).contDiffOn) r s)
  refine contDiff_euclidean.2 fun p => ?_
  have h3 := contDiff_pi.1 (contDiff_su2Coord_comp (U := fun ξ => (nearRep x σ₀ ξ (x p.1.1)).1 *
    (nearRep x σ₀ ξ (x p.1.2)).1 - (nearRep x σ₀ ξ (x p.1.2)).1 * (nearRep x σ₀ ξ (x p.1.1)).1)
      fun r s => (h2 p.1.1 p.1.2 r s).sub (h2 p.1.2 p.1.1 r s)) p.2
  simp only [su2Coord_eq_su2CoordLin] at h3
  exact h3

/-- The derivative of the map at a diagonal representation. -/
theorem fderiv_commutatorMap (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0)
    (ξ : Fin g × Fin 3 → ℝ) (j k : Fin g) :
    fderiv ℝ (commutatorMap x σ₀) 0 ξ ((j, k), 0) = 0 ∧
      (fderiv ℝ (commutatorMap x σ₀) 0 ξ ((j, k), 1) +
        fderiv ℝ (commutatorMap x σ₀) 0 ξ ((j, k), 2) * Complex.I : ℂ) =
        offPart (Fin g) ξ k * star ((σ₀ (x k)).1 0 0) *
            ((σ₀ (x j)).1 0 0 - star ((σ₀ (x j)).1 0 0)) -
          offPart (Fin g) ξ j * star ((σ₀ (x j)).1 0 0) *
            ((σ₀ (x k)).1 0 0 - star ((σ₀ (x k)).1 0 0)) := by
  let D : Fin g → Matrix (Fin 2) (Fin 2) ℂ := fun j => su2Family (Fin g) ξ j * (σ₀ (x j)).1
  have h0 : ∀ j, (nearRep x σ₀ ((0 : ℝ) • ξ) (x j)).1 = (σ₀ (x j)).1 := fun j => by
    rw [nearRep_apply, zero_smul, genFamily_zero]
  have h1 : ∀ j r s, HasDerivAt (fun t : ℝ => (nearRep x σ₀ (t • ξ) (x j)).1 r s) (D j r s) 0 :=
    fun j r s => by
      simp only [nearRep_apply]
      exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_pi.1
        (hasDerivAt_entryFamily (fun j => σ₀ (x j)) ξ) j) r) s
  have h2 : ∀ j k r s, HasDerivAt (fun t : ℝ => ((nearRep x σ₀ (t • ξ) (x j)).1 *
      (nearRep x σ₀ (t • ξ) (x k)).1) r s) ((D j * (σ₀ (x k)).1 + (σ₀ (x j)).1 * D k) r s) 0 :=
    fun j k r s => by
      have h3 := hasDerivAt_entries_mul (h1 j) (h1 k) r s
      rwa [h0, h0] at h3
  have h3 := hasDerivAt_su2Coord fun r s => (h2 j k r s).sub (h2 k j r s)
  have h4 : HasDerivAt (fun t : ℝ => commutatorMap x σ₀ (t • ξ)) (fderiv ℝ (commutatorMap x σ₀) 0 ξ)
      0 := by
    have h := ((contDiff_commutatorMap x σ₀).differentiable (by simp) ((0 : ℝ) • ξ)).hasFDerivAt
    have h5 := h.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const ξ)
    simpa [Function.comp_def] using h5
  have h5 : ∀ c, fderiv ℝ (commutatorMap x σ₀) 0 ξ ((j, k), c) =
      su2Coord ((D j * (σ₀ (x k)).1 + (σ₀ (x j)).1 * D k) -
        (D k * (σ₀ (x j)).1 + (σ₀ (x k)).1 * D j)) c := fun c => by
    have h6 := (EuclideanSpace.proj ((j, k), c) :
      EuclideanSpace ℝ ((Fin g × Fin g) × Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    refine h6.unique ((hasDerivAt_pi.1 h3 c).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
    exact (su2Coord_eq_su2CoordLin _ c).symm
  obtain ⟨hj1, hj2, -⟩ := su2_normal_form (σ₀ (x j))
  obtain ⟨hk1, hk2, -⟩ := su2_normal_form (σ₀ (x k))
  rw [hσ₀, star_zero, neg_zero] at hj2 hk2
  have h6 : ∀ l, D l 0 1 = (su2Family (Fin g) ξ l) 0 0 * (σ₀ (x l)).1 0 1 +
      offPart (Fin g) ξ l * (σ₀ (x l)).1 1 1 := fun l => by
    simp only [D, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  rw [h5, h5, h5]
  constructor
  · change (_ : ℂ).im = 0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hσ₀, hj2,
      hk2]
    rw [← Complex.zero_im]
    congr 1
    ring
  · refine (Complex.re_add_im _).trans ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hσ₀, hj1,
      hk1, h6]
    ring

/-- The derivative sees only the upper right entries. -/
theorem fderiv_commutatorMap_eq_zero (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0)
    {ξ : Fin g × Fin 3 → ℝ} (hξ : offPart (Fin g) ξ = 0) :
    fderiv ℝ (commutatorMap x σ₀) 0 ξ = 0 := by
  ext ⟨⟨j, k⟩, c⟩
  obtain ⟨h1, h2⟩ := fderiv_commutatorMap x hσ₀ ξ j k
  rw [hξ, Pi.zero_apply, Pi.zero_apply, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero] at h2
  fin_cases c
  · exact h1
  · simpa using congrArg Complex.re h2
  · simpa using congrArg Complex.im h2

/-- If the derivative vanishes, the upper right entries are those of a velocity of conjugation. -/
theorem exists_eq_mul_of_fderiv_eq_zero (x : FreeGroupBasis (Fin g) G)
    {σ₀ : G →* specialUnitaryGroup (Fin 2) ℂ} (hσ₀ : ∀ γ, (σ₀ γ).1 0 1 = 0)
    {ξ : Fin g × Fin 3 → ℝ} (hξ : fderiv ℝ (commutatorMap x σ₀) 0 ξ = 0) {k : Fin g}
    (hk : (σ₀ (x k)).1 0 0 ^ 2 ≠ 1) :
    ∃ c : ℂ, ∀ j, offPart (Fin g) ξ j = c * (1 - (σ₀ (x j)).1 0 0 ^ 2) := by
  refine ⟨offPart (Fin g) ξ k / (1 - (σ₀ (x k)).1 0 0 ^ 2), fun j => ?_⟩
  have h1 := (fderiv_commutatorMap x hσ₀ ξ j k).2
  have hn : ∀ l, (σ₀ (x l)).1 0 0 * star ((σ₀ (x l)).1 0 0) = 1 := fun l => by
    have h2 := (su2_normal_form (σ₀ (x l))).2.2
    rw [hσ₀, map_zero, add_zero] at h2
    rw [Complex.star_def, Complex.mul_conj, h2, Complex.ofReal_one]
  rw [hξ] at h1
  simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_mul, zero_add] at h1
  have h2 : 1 - (σ₀ (x k)).1 0 0 ^ 2 ≠ 0 := fun h => hk (sub_eq_zero.1 h).symm
  rw [div_mul_eq_mul_div, eq_div_iff h2]
  linear_combination -((σ₀ (x j)).1 0 0 * (σ₀ (x k)).1 0 0) * h1 + (offPart (Fin g) ξ k +
    offPart (Fin g) ξ j * ((σ₀ (x k)).1 0 0 ^ 2 -
      (σ₀ (x k)).1 0 0 * star ((σ₀ (x k)).1 0 0))) * hn j -
    (offPart (Fin g) ξ k * ((σ₀ (x j)).1 0 0 ^ 2 - (σ₀ (x j)).1 0 0 * star ((σ₀ (x j)).1 0 0)) +
      offPart (Fin g) ξ j) * hn k

end ComparisonTheorems.Walker

end
