/-
The bracket of a horizontal ray element with that of the vertical unit vector.
-/
import Canon.Lemmas.SkeinStructure.Deformation.SymmetricKernel

/-!
# The bracket `[R_(k,0), R_(0,1)]`

Moving `π` through `∑ X_j ^ k` changes one variable, and `τ₊ ^ k` takes `π` to a multiple of
`X_1 ^ k π`; so the bracket is `(r^k - r^(-k)) R_(k,1)` in the algebra itself.

## Main results

* `SkeinStructure.Deformation.rayElement_horizontal_bracket`: the bracket.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA EllipticHall

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- The matrix of a power of `τ₊` shears along the first axis. -/
theorem moveVec_plusWord (k : ℤ) (x : ℤ × ℤ) :
    moveVec (modularImage (FreeGroup.of 0 ^ k)) x = (x.1 + k * x.2, x.2) := by
  have h : ∀ l : ℤ, ((upperLetter ^ l : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, l; 0, 1] := by
    intro l
    induction l using Int.induction_on with
    | zero => simp [Matrix.one_fin_two]
    | succ l ih =>
      rw [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, ih, coe_upperLetter]
      simp [add_comm]
    | pred l ih =>
      rw [zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, ih,
        Matrix.SpecialLinearGroup.coe_inv, coe_upperLetter]
      simp [Matrix.adjugate_fin_two_of]
      ring
  have hg : modularImage (FreeGroup.of 0 ^ k) = upperLetter ^ k := by simp [modularImage]
  simp [moveVec, hg, h]

/-- The conjugate of `X_(j+1) ^ k` by `π`, one variable at a time. -/
theorem piUnit_x_zpow (k : ℤ) :
    (∀ j < n, piUnit * x j ^ k = x (j + 1) ^ k * (piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ)) ∧
      piUnit * x n ^ k = scalar _ ((r ^ 2)⁻¹ ^ k) * (x 0 ^ k * (piUnit :
        (ScaledAlgebra n (r ^ 2) 1 v)ˣ)) := by
  have hR := rels (n := n) (q := r ^ 2) (e := 1) (v := v)
  refine ⟨fun j hj => ?_, ?_⟩
  · have h : piUnit * x j = x (j + 1) * (piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) := by
      refine (hR.p_lift hj).trans ?_
      rw [scalar, map_one, one_mul]
      rfl
    exact SemiconjBy.zpow_right h k
  · have h : SemiconjBy (piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) (x n)
        (scalar _ (r ^ 2)⁻¹ * x 0) := by
      refine hR.p_last.trans ?_
      rw [one_mul, x, Words.lift_zero]
    have h' := (h.zpow_right k).eq
    rw [(scalar_central _ _).mul_zpow] at h'
    rw [h', scalar, scalar, map_zpow, mul_assoc]

/-- `∑ X_j ^ k` as a sum of powers. -/
theorem ofLaurent_powerSumVars (k : ℤ) :
    (scaledOfLaurent (powerSumVars K n k) : ScaledAlgebra n (r ^ 2) 1 v) =
      ∑ j ∈ Finset.range (n + 1),
        ((x j ^ k : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) := by
  rw [Finset.sum_range, powerSumVars, map_sum]
  exact Finset.sum_congr rfl fun j _ => ofLaurent_mon_zsmul_eps j k

/-- Moving `π` through `∑ X_j ^ k`. -/
theorem powerSumVars_mul_piUnit (k : ℤ) :
    (scaledOfLaurent (powerSumVars K n k) : ScaledAlgebra n (r ^ 2) 1 v) *
          ((piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) -
        ((piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) *
          scaledOfLaurent (powerSumVars K n k) =
      (1 - (((r ^ 2)⁻¹ ^ k : Kˣ) : K)) •
        ((xUnit ^ k * piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) := by
  obtain ⟨h1, h2⟩ := piUnit_x_zpow (n := n) (r := r) (v := v) k
  rw [ofLaurent_powerSumVars, Finset.sum_mul, Finset.mul_sum, Finset.sum_range_succ',
    Finset.sum_range_succ (fun j => ((piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) :
      ScaledAlgebra n (r ^ 2) 1 v) * _)]
  simp only [← Units.val_mul]
  rw [Finset.sum_congr rfl fun j hj => congrArg Units.val (h1 j (Finset.mem_range.1 hj)), h2,
    Units.val_mul (scalar _ _), x, Words.lift_zero, sub_smul, one_smul, Algebra.smul_def]
  exact add_sub_add_left_eq_sub _ _ _

/-- `τ₊ ^ k` on `π`. -/
theorem plusWord_piUnit (k : ℤ) :
    scalarTauWord n (r ^ 2) 1 v r (FreeGroup.of 0 ^ k) (piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) =
      ((r⁻¹ ^ k : Kˣ) : K) •
        ((xUnit ^ k * piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) := by
  obtain ⟨hx, hp, -⟩ := piHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) r⁻¹
  set f := scalarTauWord n (r ^ 2) 1 v r
  have hf : ∀ a, f (FreeGroup.of 0) a = piHom r⁻¹ a := fun a => rfl
  have hX : ∀ l : ℤ, f (FreeGroup.of 0) ((xUnit ^ l : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) :
      ScaledAlgebra n (r ^ 2) 1 v) = ((xUnit ^ l : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : _) := fun l => by
    rw [hf]
    refine Eq.trans ?_ (congrArg (fun w => (w ^ l).val) hx)
    rw [← map_zpow]
    rfl
  have hP : f (FreeGroup.of 0) (piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) =
      ((r⁻¹ : Kˣ) : K) • ((xUnit * piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) :
        ScaledAlgebra n (r ^ 2) 1 v) := by
    rw [hf]
    refine (congrArg Units.val hp).trans ?_
    rw [mul_assoc, Units.val_mul (scalar _ _), Algebra.smul_def]
    rfl
  set G : ℤ → ScaledAlgebra n (r ^ 2) 1 v := fun l => ((r⁻¹ ^ l : Kˣ) : K) •
    ((xUnit ^ l * piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v)
  have step : ∀ l, f (FreeGroup.of 0) (G l) = G (l + 1) := fun l => by
    simp only [G, map_smul]
    rw [Units.val_mul, map_mul, hX, hP, mul_smul_comm, smul_smul, ← Units.val_mul,
      ← Units.val_mul, ← mul_assoc, ← zpow_add_one, ← zpow_add_one]
  show f (FreeGroup.of 0 ^ k) (piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) = G k
  induction k using Int.induction_on with
  | zero => simp [G]
  | succ k ih =>
    rw [zpow_add_one, (Commute.self_zpow _ _).symm.eq, map_mul, AlgEquiv.mul_apply, ih, step]
  | pred k ih =>
    rw [zpow_sub_one, (Commute.inv_left (Commute.self_zpow _ _)).symm.eq, map_mul,
      AlgEquiv.mul_apply, ih, map_inv]
    refine (AlgEquiv.symm_apply_eq _).2 ?_
    rw [step, sub_add_cancel]

/-- **The bracket**: `[R_(k,0), R_(0,1)] = (r^k - r^(-k)) R_(k,1)` in the algebra. -/
theorem rayElement_horizontal_bracket {k : ℤ} (hk : k ≠ 0) :
    rayElement n r v (k, 0) * rayElement n r v (0, 1) -
        rayElement n r v (0, 1) * rayElement n r v (k, 0) =
      (((r ^ k : Kˣ) : K) - ((r ^ (-k) : Kˣ) : K)) • rayElement n r v (k, 1) := by
  have hcol : moveVec (modularImage (FreeGroup.of 0 ^ k)) (0, 1) = (k, 1) := by
    rw [moveVec_plusWord]
    simp
  rw [rayElement_horizontal hk, ← hcol, ← scalarTauWord_rayElement _ (by simp),
    rayElement_vertical one_ne_zero]
  set F := scalarTauWord n (r ^ 2) 1 v r (FreeGroup.of 0 ^ k)
  set P : ScaledAlgebra n (r ^ 2) 1 v := scaledOfLaurent (powerSumVars K n k)
  have hY : (yLaurent (powerSumVars K n 1) : ScaledAlgebra n (r ^ 2) 1 v) =
      ∑ j : Fin (n + 1), ((y j : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) := by
    simp only [powerSumVars, one_smul, map_sum, yLaurent_mon_eps]
  rw [hY, map_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- the words around `π` in `Y_(j+1)`
  set A : ScaledAlgebra n (r ^ 2) 1 v := ((Words.up tUnit (j : ℕ))⁻¹ : (ScaledAlgebra n (r ^ 2) 1 v)ˣ).val
  set B : ScaledAlgebra n (r ^ 2) 1 v :=
    (Words.down tUnit n * (Words.down tUnit (j : ℕ))⁻¹ : (ScaledAlgebra n (r ^ 2) 1 v)ˣ).val
  have hy : ((y (j : ℕ) : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) =
      A * ((piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) * B := by
    rw [y_eq, y, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have hc : ∀ m, Commute P ((Words.up tUnit m : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) :
      ScaledAlgebra n (r ^ 2) 1 v) ∧ Commute P ((Words.down tUnit m : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) :
      ScaledAlgebra n (r ^ 2) 1 v) := fun m => by
    induction m with
    | zero => simp [Words.up, Words.down]
    | succ m ih =>
      have hT := (commute_tUnit_ofLaurent (q := r ^ 2) (e := 1) (v := v)
        (simpleSwap_powerSumVars (K := K) (n := n) k) m).symm
      rw [Words.up, Words.down, Units.val_mul, Units.val_mul]
      exact ⟨ih.1.mul_right hT, hT.mul_right ih.2⟩
  have hA : Commute P A := (hc _).1.units_inv_right
  have hB : Commute P B := by
    simp only [B, Units.val_mul]
    exact (hc _).2.mul_right (hc _).2.units_inv_right
  have hFB : F B = B := by
    simp only [B, Units.val_mul, map_mul, F]
    rw [(scalarTauWord_words _ _).1]
    refine congrArg _ (left_inv_eq_right_inv (a := ((Words.down tUnit (j : ℕ) :
      (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v)) ?_ (Units.mul_inv _))
    rw [← (scalarTauWord_words (c := r) (FreeGroup.of 0 ^ k) j).1, ← map_mul, Units.inv_mul,
      map_one]
  have hFA : F A = A := by
    refine left_inv_eq_right_inv (a := ((Words.up tUnit (j : ℕ) :
      (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v)) ?_ (Units.mul_inv _)
    rw [← (scalarTauWord_words (c := r) (FreeGroup.of 0 ^ k) j).2, ← map_mul, Units.inv_mul,
      map_one]
  rw [hy, map_mul, map_mul, hFA, hFB, plusWord_piUnit, mul_smul_comm, smul_mul_assoc, smul_smul,
    show P * (A * _ * B) = A * (P * (piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ)) * B by
      rw [← mul_assoc, ← mul_assoc, hA.eq, mul_assoc A P],
    show A * _ * B * P = A * (((piUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v) * P) * B
      by rw [mul_assoc, ← hB.eq, ← mul_assoc, mul_assoc A],
    ← sub_mul, ← mul_sub, powerSumVars_mul_piUnit, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [sub_mul, ← Units.val_mul, ← Units.val_mul]
  simp only [inv_zpow', ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [← zpow_natCast r 2, ← zpow_mul]
  congr 3
  ring

end SkeinStructure.Deformation

end
