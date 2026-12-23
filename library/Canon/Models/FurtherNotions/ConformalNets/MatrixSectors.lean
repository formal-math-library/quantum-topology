/-
Sectors of a defect with a noncommutative algebra.
-/
import Canon.Lemmas.ConformalNet.Dual.ConstantDualizable
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Expectation
import Canon.Lemmas.VonNeumann.MatrixStandardForm
import Canon.Models.ConformalNet.SmallDefects

/-!
# Sectors of the operators on a plane

The operators on a plane are a defect between trivial nets. Their representations are sectors to
the identity defect: the plane itself is dualisable and infinitely many copies of it are not.

## Main definitions

* `FurtherNotions.planeSector`, `FurtherNotions.planesSector`: the two sectors.

## Main results

* `FurtherNotions.isDualizable_planeSector`, `FurtherNotions.not_isDualizable_planesSector`.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.Constant ConformalNet.SmallNets
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The value of the defect `full` on an interval as the algebra of operators on the plane:
transposed on negative intervals. -/
def fullValue (I : BiInterval) : planeAlg.Elements →ₗ[ℂ] planeAlg.Elements :=
  transposeMap !I.positive

/-- The value on an interval is a homomorphism if the interval is positive and an antihomomorphism
otherwise. -/
theorem isOrientedHom_fullValue (I : BiInterval) :
    IsOrientedHom (I.positive = true) (fullValue I) := by
  refine ⟨Subtype.ext (transposePower_one _), fun x => Subtype.ext (transposePower_star _ x.1),
    fun h x y => ?_, fun h x y => ?_, isNormalMap_of_finiteDimensional (H := Plane.Space)
      (K := Plane.Space) ((transposePower _).comp
        (allOperators Plane.Space).toStarSubalgebra.subtype.toAlgHom.toLinearMap)
      fun x => norm_transposePower_le _ x.1⟩
  · rw [fullValue, h]
    rfl
  · rw [fullValue, Bool.eq_false_of_not_eq_true h]
    exact Subtype.ext (Plane.transpose_mul x.1 y.1)

/-- Taking the value on an interval twice gives the operator back. -/
theorem fullValue_fullValue (I : BiInterval) (x : planeAlg.Elements) :
    fullValue I (fullValue I x) = x := Subtype.ext <|
  (transposePower_transposePower _ _ x.1).trans (by rw [Bool.xor_self]; rfl)

/-- The values on two intervals agree along an embedding. -/
theorem fullValue_map {I J : BiInterval} (f : BiInterval.Emb I J) (x : planeAlg.Elements) :
    fullValue J (full.map f x) = fullValue I x := Subtype.ext <|
  (transposePower_transposePower _ _ x.1).trans (by
    show transposePower _ x.1 = transposePower _ x.1
    cases I.positive <;> cases J.positive <;> rfl)

/-- The plane as a sector of the operators on it. -/
def planeSector : Sector full (BicolouredNet.identity Net.trivial) :=
  BicolouredNet.constantSector fullValue isOrientedHom_fullValue
    (allOperators Plane.Space).toStarSubalgebra.subtype fullValue_map (isNormalMap_subtype _)

/-- Infinitely many copies of the plane as a sector of the operators on it. -/
def planesSector : Sector full (BicolouredNet.identity Net.trivial) :=
  BicolouredNet.constantSector fullValue isOrientedHom_fullValue
    ((Bicommutant.ampStarAlgHom ℕ).comp (allOperators Plane.Space).toStarSubalgebra.subtype)
    fullValue_map (isNormalMap_ampCLM _ ℕ)

/-- **The plane is dualisable.** -/
theorem isDualizable_planeSector : planeSector.IsDualizable := by
  obtain ⟨S⟩ := Plane.nonempty_standardForm_allOperators
  refine BicolouredNet.isDualizable_constantSector (θ := fullValue) isOrientedHom_fullValue
    isOrientedHom_fullValue fullValue_fullValue fullValue_fullValue fullValue_map _ _ S
    (n := 1) (fun _ => 1) (fun _ => .one _) (fun i j h => absurd (Subsingleton.elim i j) h)
    (by simp) fun b => ⟨fun _ _ => Commute.one_left b, fun _ => ⟨⟨b, mem_allOperators b⟩, rfl⟩⟩

/-- The matrix unit that moves the copy `j` of the plane to the copy `i`. -/
def moveCopy (i j : ℕ) : lp (fun _ : ℕ => Plane.Space) 2 →L[ℂ] lp (fun _ : ℕ => Plane.Space) 2 :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => Plane.Space) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => Plane.Space) 2 j)

/-- The matrix unit sends a family to its entry `j` in the place `i`. -/
theorem moveCopy_apply (i j : ℕ) (v : lp (fun _ : ℕ => Plane.Space) 2) :
    moveCopy i j v = lp.single 2 i (v j) := rfl

/-- It is a contraction. -/
theorem norm_moveCopy_le (i j : ℕ) : ‖moveCopy i j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, moveCopy_apply, lp.norm_single (by norm_num)]
    exact lp.norm_apply_le_norm (by norm_num) v j

/-- A contraction onto the operators that act alike on all copies satisfies no inequality of Pimsner
and Popa. -/
theorem false_of_bound
    {E : (lp (fun _ : ℕ => Plane.Space) 2 →L[ℂ] lp (fun _ : ℕ => Plane.Space) 2) →
      lp (fun _ : ℕ => Plane.Space) 2 →L[ℂ] lp (fun _ : ℕ => Plane.Space) 2} {C : ℝ} (hC : 0 < C)
    (hE : ∀ x, ∃ m : Plane.Space →L[ℂ] Plane.Space, E x = ampCLM m) (hn : ∀ x, ‖E x‖ ≤ ‖x‖)
    (h : ∀ (n : ℕ) (a : Fin n → lp (fun _ : ℕ => Plane.Space) 2 →L[ℂ]
        lp (fun _ : ℕ => Plane.Space) 2) (v : Fin n → lp (fun _ : ℕ => Plane.Space) 2),
      ‖∑ i, a i (v i)‖ ^ 2 ≤ C * (∑ i, ∑ j, ⟪v i, E (star (a i) * a j) (v j)⟫_ℂ).re) : False := by
  let w : Plane.Space := EuclideanSpace.single 0 1
  have hw : ‖w‖ = 1 := (PiLp.norm_single 2 (fun _ => ℂ) (0 : Fin 2) (1 : ℂ)).trans norm_one
  have hs : ∀ i : ℕ, ‖(lp.single 2 i w : lp (fun _ : ℕ => Plane.Space) 2)‖ = 1 := fun i => by
    rw [lp.norm_single (by norm_num), hw]
  obtain ⟨n, hCn⟩ := exists_nat_gt C
  have h1 := h n (fun i => moveCopy 0 i) fun i => lp.single 2 (i : ℕ) w
  have hL : ‖∑ i : Fin n, moveCopy 0 i (lp.single 2 (i : ℕ) w)‖ ^ 2 = (n : ℝ) ^ 2 := by
    simp_rw [moveCopy_apply, lp.single_apply_self]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      hs, mul_one, Real.norm_natCast]
  have hij : ∀ i j : Fin n, (⟪(lp.single 2 (i : ℕ) w : lp (fun _ : ℕ => Plane.Space) 2),
      E (star (moveCopy 0 i) * moveCopy 0 j) (lp.single 2 (j : ℕ) w)⟫_ℂ).re ≤
        if i = j then 1 else 0 := fun i j => by
    split_ifs with hne
    · subst hne
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hs, one_mul]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hs, mul_one])).trans
        ((hn _).trans ((norm_mul_le _ _).trans ?_))
      exact mul_le_one₀ ((ContinuousLinearMap.adjoint.norm_map _).trans_le (norm_moveCopy_le 0 i))
        (norm_nonneg _) (norm_moveCopy_le 0 i)
    · obtain ⟨m, hm⟩ := hE (star (moveCopy 0 i) * moveCopy 0 j)
      rw [hm, Bicommutant.ampCLM_single, lp.inner_single_left,
        lp.single_apply_ne _ _ _ (Fin.val_ne_of_ne hne), inner_zero_right, Complex.zero_re]
  have hR : (∑ i : Fin n, ∑ j : Fin n, ⟪(lp.single 2 (i : ℕ) w : lp (fun _ : ℕ => Plane.Space) 2),
      E (star (moveCopy 0 i) * moveCopy 0 j) (lp.single 2 (j : ℕ) w)⟫_ℂ).re ≤ n := by
    rw [Complex.re_sum]
    refine (Finset.sum_le_sum fun i _ => (Complex.re_sum _ _).trans_le
      (Finset.sum_le_sum fun j _ => hij i j)).trans_eq ?_
    simp
  rw [hL] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hR hC.le)
  nlinarith

/-- **Infinitely many copies of the plane are not dualisable.** -/
theorem not_isDualizable_planesSector : ¬ planesSector.IsDualizable := by
  rintro ⟨K, S, T, ⟨a⟩⟩
  obtain ⟨E, C, hE, -, -, hC, h⟩ := a.triangle.exists_expectation_leftImage
  have hmem : ∀ x : lp (fun _ : ℕ => Plane.Space) 2 →L[ℂ] lp (fun _ : ℕ => Plane.Space) 2,
      x ∈ planesSector.toBimodule.rightCommutant := fun x =>
    Bimodule.mem_rightCommutant.2 fun y => ContinuousLinearMap.ext fun v => map_smul x _ v
  refine false_of_bound (E := E) hC (fun x => ?_) (fun x => hE.norm_map_le (hmem x))
    fun n a v => h n a (fun i => hmem _) v
  obtain ⟨m, hm⟩ := IsNormalMap.mem_range.1 (hE.2.1 _ (hmem x))
  exact ⟨_, hm.symm⟩

end FurtherNotions

end
