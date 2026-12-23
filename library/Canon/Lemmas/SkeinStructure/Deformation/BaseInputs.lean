/-
The two lines of the specialised operators and the gluing of the torus.
-/
import Canon.EllipticHall.MacdonaldRepresentation
import Canon.Lemmas.SkeinStructure.EllipticHall.Grading
import Canon.Lemmas.SkeinStructure.EllipticHall.VerticalLine
import Canon.Lemmas.SkeinStructure.Interface.HallRepresentation
import Canon.Lemmas.SkeinStructure.Meridian.ClosureEigen
import Canon.Lemmas.SkeinStructure.Meridian.DiscDecoration
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.SpaceSkein
import Canon.Lemmas.SymmetricFunction.SchurBasis
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# The base cases of the comparison

At `q = t = s²` the element `u_(1,0)` becomes `p₁ / (s⁻² - 1)` and `u_(0,k)` has the Schur
functions as eigenvectors.  In the skein of the solid torus the gluing of `P_(1,0)` is `s⁻¹` times
the first, normalised by `s^(-d) - s^d`, and that of `P_(0,k)` is `v^k` times the second up to a
constant.

## Main results

* `SkeinStructure.Deformation.raisesDegree_one_zero`: degree of the horizontal operator.
* `SkeinStructure.Deformation.raisesDegree_zero_left`: degree of the vertical operators.
* `SkeinStructure.Deformation.boundaryAction_one_zero`: the comparison at `(1, 0)`.
* `SkeinStructure.Deformation.exists_boundaryAction_zero_left`: the comparison at `(0, k)`.
-/

noncomputable section

namespace SkeinStructure.Deformation

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra Homfly
  Homfly.FramedAnnulus

variable {R : Type*} [Field R] {s v : Rˣ}

/-- The content of a diagram, weighted by the powers of `s^(-2k)`. -/
theorem verticalEigenvalue_sq_sq (s : Rˣ) (μ : YoungDiagram) (k : ℤ) :
    verticalEigenvalue ((s : R) ^ 2) ((s : R) ^ 2) μ k = (k.sign : R) *
      ∑ a ∈ μ.cells, (((s ^ (-2 : ℤ)) ^ (((a.2 : ℤ) - a.1) * k) : Rˣ) : R) := by
  rw [verticalEigenvalue_eq]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [show ((s : R) ^ 2)⁻¹ ^ a.2 * ((s : R) ^ 2) ^ a.1 =
      (((s ^ (-2 : ℤ)) ^ ((a.2 : ℤ) - a.1) : Rˣ) : R) by
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val, ← Units.val_mul]
    congr 1
    simp only [← zpow_natCast, ← zpow_neg, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring, ← Units.val_zpow_eq_zpow_val, ← zpow_mul]

/-- The first power sum is `h₁`. -/
theorem powerSum_one_eq_complete (R : Type*) [CommRing R] :
    SymmetricFunction.powerSum R 1 = complete R 1 := by
  rw [SymmetricFunction.powerSum]
  simp

variable {U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R)}

/-- The horizontal operator raises the degree by one. -/
theorem raisesDegree_one_zero (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (hU10 : ∀ a, (((s : R) ^ 2)⁻¹ - 1) • U (1, 0) a = SymmetricFunction.powerSum R 1 * a) :
    RaisesDegree (U (1, 0)) 1 := by
  intro f D hf
  have hne : ((s : R) ^ 2)⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun e => hs 2 two_ne_zero (Units.ext (by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, inv_eq_one.1 e, Units.val_one]))
  have hp : SymmetricFunction.powerSum R 1 = X 0 := by
    rw [powerSum_one_eq_complete]
    simp [complete]
  have hh : IsWeightedHomogeneous partWeight (SymmetricFunction.powerSum R 1 * f) (D + 1) := by
    rw [hp, add_comm]
    exact (isWeightedHomogeneous_X R partWeight 0).mul hf
  rw [← hU10] at hh
  have := (weightedHomogeneousSubmodule R partWeight (D + 1)).smul_mem (((s : R) ^ 2)⁻¹ - 1)⁻¹ hh
  rwa [inv_smul_smul₀ hne] at this

/-- An operator with the Schur functions as eigenvectors keeps the degree. -/
theorem raisesDegree_zero_left {T : Module.End R (MvPolynomial ℕ R)} {c : YoungDiagram → R}
    (hT : ∀ μ, T (schur R μ) = c μ • schur R μ) : RaisesDegree T 0 := by
  intro f D hf
  have key : T ∘ₗ weightedHomogeneousComponent partWeight D =
      weightedHomogeneousComponent partWeight D ∘ₗ T := by
    refine LinearMap.ext_on (span_range_schur R) ?_
    rintro - ⟨μ, rfl⟩
    simp only [LinearMap.comp_apply]
    rw [hT, map_smul]
    have hhom := isWeightedHomogeneous_schur R μ
    rcases eq_or_ne μ.card D with rfl | hne
    · rw [hhom.weightedHomogeneousComponent_same, hT]
    · rw [hhom.weightedHomogeneousComponent_ne _ hne.symm, map_zero, smul_zero]
  have h := LinearMap.congr_fun key f
  simp only [LinearMap.comp_apply, hf.weightedHomogeneousComponent_same] at h
  rw [h, add_zero]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- The normalised horizontal operator multiplies by `s p₁`. -/
theorem qDiff_smul_one_zero
    (hU10 : ∀ a, (((s : R) ^ 2)⁻¹ - 1) • U (1, 0) a = SymmetricFunction.powerSum R 1 * a)
    (a : MvPolynomial ℕ R) :
    (qDiff s (-1) • U (1, 0)) a = (s : R) • (SymmetricFunction.powerSum R 1 * a) := by
  rw [LinearMap.smul_apply, ← hU10, smul_smul]
  refine congrArg (· • U (1, 0) a) ?_
  simp only [qDiff, neg_neg, zpow_one, zpow_neg, Units.val_inv_eq_inv_val]
  field_simp

variable (ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s)
  (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum R k) = FramedAnnulus.powerSum v s k)
  {T : ℤ × ℤ → TorusAlgebra v s} (hT : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = T x)

include hι hT

/-- The gluing of `P_(1,0)` is `s⁻¹` times the normalised horizontal operator. -/
theorem boundaryAction_one_zero (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1)
    (hU10 : ∀ a, (((s : R) ^ 2)⁻¹ - 1) • U (1, 0) a = SymmetricFunction.powerSum R 1 * a)
    (a : MvPolynomial ℕ R) :
    boundaryAction v s (T (1, 0)) (ι a) =
      ((s⁻¹ : Rˣ) : R) • ι ((qDiff s (-1) • U (1, 0)) a) := by
  rw [← hT _ _ (isSlopePowerSum_decorate_one v s hs), boundaryAction_longitude,
    qDiff_smul_one_zero hU10, map_smul, smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul, map_mul, hι 1 one_pos, SkeinStructure.powerSum_one]

/-- The gluing of `P_(0,k)` is `v^k` times the normalised vertical operator up to a constant, when
the family has the relations of the triangles and the images of the Schur functions are the closed
idempotents. -/
theorem exists_boundaryAction_zero_left (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (τ : ∀ n, SkeinAlgebra R ((1⁻¹ : Rˣ) : R) ((s : R) - ↑s⁻¹) n →ₗ[R] AnnulusAlgebra v s)
    (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      τ n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur R μ)))
    (hbracket : ∀ x y, SatisfiesBracket s T x y)
    (htri : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 →
      U y * U x - U x * U y = ((Int.sign (EllipticHall.det x y) : R) *
        QuantumGroup.qInt s (deg (x + y) : ℤ) ^ 2) • U (x + y))
    (hU10 : ∀ a, (((s : R) ^ 2)⁻¹ - 1) • U (1, 0) a = SymmetricFunction.powerSum R 1 * a)
    (hU0 : ∀ k : ℤ, k ≠ 0 → ∀ μ, U (0, k) (schur R μ) =
      verticalEigenvalue ((s : R) ^ 2) ((s : R) ^ 2) μ k • schur R μ)
    {k : ℤ} (hk : k ≠ 0) :
    ∃ e : R, ∀ a, boundaryAction v s (T (0, k)) (ι a) =
      ((v ^ k : Rˣ) : R) • ι ((qDiff s (-(k.natAbs : ℤ)) • U (0, k)) a) + e • ι a := by
  classical
  set W : ℤ × ℤ → Module.End R (MvPolynomial ℕ R) := fun z => qDiff s (-(deg z : ℤ)) • U z
    with hWdef
  have hcore : ι (complete R 1) = closure _ _ _ (n := 1) [] := by
    rw [← powerSum_one_eq_complete, hι 1 one_pos, SkeinStructure.powerSum_one]
  -- the weights of the vertical line
  set w : ℤ → YoungDiagram → R := fun j μ =>
    qDiff s (-j) * ∑ a ∈ μ.cells, (((s ^ (-2 : ℤ)) ^ (((a.2 : ℤ) - a.1) * j) : Rˣ) : R) with hw
  have hdeg0 : ∀ j : ℤ, deg ((0 : ℤ), j) = j.natAbs := fun j => by simp [deg]
  have hdiag : ∀ j : ℤ, j ≠ 0 → ∀ μ, W (0, j) (schur R μ) = w j μ • schur R μ := by
    intro j hj μ
    simp only [hWdef, hw, LinearMap.smul_apply, hU0 j hj μ, smul_smul, hdeg0,
      verticalEigenvalue_sq_sq, ← mul_assoc]
    congr 2
    rcases hj.lt_or_gt with h | h
    · rw [show (j.natAbs : ℤ) = -j by omega, neg_neg, Int.sign_eq_neg_one_of_neg h, qDiff_neg]
      push_cast
      ring
    · rw [show (j.natAbs : ℤ) = j by omega, Int.sign_eq_one_of_pos h]
      push_cast
      ring
  have hq : ∀ n : ℤ, n ≠ 0 → (s ^ (-2 : ℤ)) ^ n ≠ 1 := fun n hn h =>
    hs ((-2) * n) (by omega) (by rw [zpow_mul, h])
  have hq1 : qDiff s (-1) ≠ 0 := qDiff_ne_zero s hs (by omega)
  have hw1 : ∀ μ, ∀ ν ∈ YoungDiagram.upperCovers μ, ∃ c : ℕ × ℕ, c ∉ μ.cells ∧
      ν.cells = insert c μ.cells ∧
      w 1 ν = w 1 μ + qDiff s (-1) * (((s ^ (-2 : ℤ)) ^ ((c.2 : ℤ) - c.1) : Rˣ) : R) := by
    intro μ ν hν
    obtain ⟨hle, hcard⟩ := YoungDiagram.mem_upperCovers.1 hν
    obtain ⟨c, hc, hins, -, -⟩ := YoungDiagram.exists_cell_of_le_of_card hle hcard
    have hc' : c ∉ μ.cells := by simpa using hc
    refine ⟨c, hc', hins, ?_⟩
    simp only [hw, mul_one]
    rw [hins, Finset.sum_insert hc']
    ring
  have hne : ∀ μ, ∀ ν ∈ YoungDiagram.upperCovers μ, w 1 ν ≠ w 1 μ := fun μ ν hν e => by
    obtain ⟨c, -, -, h⟩ := hw1 μ ν hν
    rw [e, left_eq_add] at h
    exact mul_ne_zero hq1 (Units.ne_zero _) h
  have hinj : ∀ μ, ∀ ν ∈ YoungDiagram.upperCovers μ, ∀ ν' ∈ YoungDiagram.upperCovers μ,
      w 1 ν = w 1 ν' → ν = ν' := fun μ ν hν ν' hν' e => by
    obtain ⟨c, hc, hins, h⟩ := hw1 μ ν hν
    obtain ⟨c', hc', hins', h'⟩ := hw1 μ ν' hν'
    rw [h, h', add_right_inj] at e
    have hcc : (c.2 : ℤ) - c.1 = (c'.2 : ℤ) - c'.1 := by
      by_contra hne'
      refine hq _ (sub_ne_zero.2 hne') ?_
      rw [zpow_sub, Units.ext (mul_left_cancel₀ hq1 e), mul_inv_cancel]
    refine (Meridian.content_eq_iff_of_upperCovers hν hν').1 ?_
    rw [YoungDiagram.contentSum, YoungDiagram.contentSum, hins, hins', Finset.sum_insert hc,
      Finset.sum_insert hc']
    exact congrArg (· + _) hcc
  -- the meridian
  have hB01 : ∀ a, boundaryAction v s (T (0, 1)) (ι a) = (v : R) • ι (W (0, 1) a) +
      (((↑v⁻¹ : R) - v) / ((s : R) - ↑s⁻¹)) • ι a := by
    suffices h : (boundaryAction v s (T (0, 1))) ∘ₗ ι.toLinearMap =
        (v : R) • (ι.toLinearMap ∘ₗ W (0, 1)) +
          (((↑v⁻¹ : R) - v) / ((s : R) - ↑s⁻¹)) • ι.toLinearMap from
      fun a => LinearMap.congr_fun h a
    refine LinearMap.ext_on (span_range_schur R) ?_
    rintro - ⟨μ, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply]
    rw [Meridian.boundaryAction_meridian_schur τ hτ hs hT hbracket ι hcore hschur μ,
      hdiag 1 one_ne_zero, map_smul, smul_smul, ← add_smul]
    refine congrArg (· • ι (schur R μ)) ?_
    simp only [hw, mul_one, qDiff_neg]
    ring
  -- the bottom vector
  have hbot : ∃ c : R, boundaryAction v s (T (0, k)) (ι (schur R ⊥)) = c • ι (schur R ⊥) := by
    rw [SmallDiagrams.schur_bot, map_one]
    obtain ⟨σ, hσ, hkσ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (k.natAbs : ℤ) * σ = k := by
      rcases hk.lt_or_gt with h | h
      · exact ⟨-1, Or.inr rfl, by omega⟩
      · exact ⟨1, Or.inl rfl, by omega⟩
    let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![0, -σ; σ, 0], by rcases hσ with rfl | rfl <;> simp [Matrix.det_fin_two]⟩
    have hslope : TorusAlgebra.IsSlopePowerSum v s (0, k)
        (TorusAlgebra.decorate _ _ _ γ (FramedAnnulus.powerSum v s k.natAbs)) :=
      isSlopePowerSum_decorate v s γ (Int.natAbs_pos.2 hk) (by simpa [γ] using hkσ.symm)
        fun j hj _ => pow_two_mul_ne_one hs j hj
    rw [← hT _ _ hslope, boundaryAction_eq_collarAction]
    exact exists_smul_collarAction_decorate_meridian _ _ _
      (UnknotEvaluation.exists_eq_smul_mk_empty (Units.isUnit v⁻¹)) hσ rfl rfl rfl rfl _
  obtain ⟨ρ, hρ⟩ := exists_algHom_collarAction (↑v⁻¹ : R) ((s : R) - ↑s⁻¹)
    (((↑v⁻¹ : R) - v) / ((s : R) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell
  have hB : ∀ x y, SatisfiesBracket s (fun z => boundaryAction v s (T z)) x y := by
    intro x y
    have hρ' : ∀ z, ρ z = boundaryAction v s z := fun z => by
      rw [boundaryAction_eq_collarAction]
      exact LinearMap.congr_fun hρ z
    have h := congrArg ρ (hbracket x y)
    rw [map_sub, map_mul, map_mul, map_smul] at h
    simp only [hρ'] at h
    exact h
  have hW10 : ∀ a, W (1, 0) a = (s : R) • (SymmetricFunction.powerSum R 1 * a) := fun a => by
    simpa [hWdef, deg] using qDiff_smul_one_zero hU10 a
  obtain ⟨d, hd⟩ := exists_vertical_intertwines (l := s⁻¹) (m := v)
    (B := fun z => boundaryAction v s (T z)) (W := W) (b := schur R) hs ι.toLinearMap hB
    (fun x y hx he hx0 hy0 => satisfiesBracket_of_triangle s hx he (htri x y hx he hx0 hy0))
    (fun a => by
      simpa [hWdef, deg] using boundaryAction_one_zero ι hι hT hs hU10 a)
    ⟨_, hB01⟩ (span_range_schur R) (f := fun _ _ => (s : R)) (fun _ _ _ => s.ne_zero)
    (fun μ => by rw [hW10, powerSum_one_eq_complete, complete_one_mul_schur, Finset.smul_sum])
    (fun j hj μ => hdiag j hj μ) hne hinj hk hbot
  refine ⟨d, fun a => ?_⟩
  simpa [hWdef, hdeg0] using hd a

end SkeinStructure.Deformation

end
