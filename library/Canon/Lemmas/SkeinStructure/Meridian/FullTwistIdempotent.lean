/-
The full twist on the elements of Aiston and Morton.
-/
import Canon.Combinatorics.Young.ContentSum
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.Hecke.Seminormal.RevTrace
import Canon.Lemmas.Hecke.Seminormal.TorusBundle
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists

/-!
# The full twist on the elements of Aiston and Morton

In the skein algebra of braids at `x = 1`, `z = s - s⁻¹`, with `s²` admissible, the full twist
multiplies the element `e_μ` of Aiston and Morton by `s ^ (2 c(μ))`, `c(μ)` the content sum.

## Main results

* `SkeinStructure.heckeToSkeinHom_braidHom`: the image of a braid of the Hecke algebra.
* `SkeinStructure.rev_braidHom_halfTwist_sq`: reversal fixes the full twist.
* `SkeinStructure.ofBraid_fullTwist_mul_aistonMortonElement`: the eigenvalue.
* `SkeinStructure.ofBraid_fullTwist_zpow_mul_aistonMortonElement`: any number of full twists.
-/

noncomputable section

namespace SkeinStructure

open Braid HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram Homfly

variable {R : Type*} [CommRing R]

/-- The image of a braid of the Hecke algebra in the skein algebra is the class of the braid times
`(x⁻¹ s) ^ e`, `e` its exponent sum. -/
theorem heckeToSkeinHom_braidHom (x s : Rˣ) {z : R} (hz : z = (s : R) - ((s⁻¹ : Rˣ) : R)) {n : ℕ}
    (g : BraidGroup n) :
    heckeToSkeinHom x s hz n (braidHom (((s * s : Rˣ) : R) - 1) ((s * s : Rˣ) : R) n g) =
      (((x⁻¹ * s) ^ Multiplicative.toAdd (BraidGroup.exponentSum n g) : Rˣ) : R) •
        Homfly.SkeinAlgebra.ofBraid ((x⁻¹ : Rˣ) : R) z g := by
  let S := Homfly.SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n
  let c : BraidGroup n →* Sˣ := (Units.map (algebraMap R S).toMonoidHom).comp
    ((zpowersHom Rˣ (x⁻¹ * s)).comp (BraidGroup.exponentSum n))
  let o : BraidGroup n →* Sˣ := (Homfly.SkeinAlgebra.ofBraid ((x⁻¹ : Rˣ) : R) z).toHomUnits
  have hco : ∀ g h, Commute (c g) (o h) := fun g h => Units.ext (Algebra.commutes _ _)
  let r : BraidGroup n →* Sˣ :=
    { toFun := fun g => c g * o g
      map_one' := by rw [map_one, map_one, one_mul]
      map_mul' := fun g h => by
        rw [map_mul, map_mul, mul_assoc, ← mul_assoc (c h), (hco h g).eq, mul_assoc, ← mul_assoc] }
  let l : BraidGroup n →* Sˣ := (Units.map (heckeToSkeinHom x s hz n).toMonoidHom).comp
    (braidUnitHom (((s * s : Rˣ) : R) - 1) ((s * s : Rˣ) : R) n)
  have h : l = r := BraidGroup.hom_ext fun i => Units.ext <| by
    refine Eq.trans ?_ (Eq.trans (heckeToSkeinHom_T x s hz i) ?_)
    · simp [l, braidUnitHom, unitT, BraidGroup.lift_σ]
    · simp [r, c, o, BraidGroup.exponentSum_σ, zpowersHom_apply, Algebra.smul_def, S]
  have := congrArg Units.val (DFunLike.congr_fun h g)
  rw [Algebra.smul_def]
  exact this

variable {t : Rˣ}

/-- Reversal fixes the full twist of the first `k + 1` strands. -/
theorem rev_braidHom_halfTwist_sq (ht : Admissible t) {N k : ℕ} (hk : k < N) :
    rev ((t : R) - 1) (t : R)
        (braidHom ((t : R) - 1) (t : R) N (Garside.halfTwist (BraidGroup.σNat N) k ^ 2)) =
      braidHom ((t : R) - 1) (t : R) N (Garside.halfTwist (BraidGroup.σNat N) k ^ 2) := by
  induction k with
  | zero => rw [Garside.halfTwist_zero, one_pow, map_one, rev_one]
  | succ k ih =>
    rw [(artinFamily_σNat N).halfTwist_succ_sq (k := k) (by omega), map_mul, rev_mul,
      ih (by omega), braidHom_jucysMurphy t (show k + 1 < N from hk), map_smul, map_add, rev_one,
      map_smul, rev_jm, ← braidHom_jucysMurphy t (show k + 1 < N from hk)]
    apply seminormalRep_injective ht
    rw [map_mul, map_mul, seminormalRep_braidHom_halfTwist_sq ht (show k < N by omega),
      seminormalRep_braidHom_jucysMurphy ht ⟨k + 1, hk⟩, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp_rw [mul_comm]

/-- The full twist multiplies the element of Aiston and Morton of `μ` by `s ^ (2 c(μ))`, for
`s²` admissible. -/
theorem ofBraid_fullTwist_mul_aistonMortonElement (s : Rˣ) (ht : Admissible (s * s))
    (μ : YoungDiagram) :
    Homfly.SkeinAlgebra.ofBraid ((1⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R))
        (torusBraid μ.cells.card μ.cells.card) * aistonMortonElement 1 s μ =
      ((s ^ (2 * μ.contentSum) : Rˣ) : R) • aistonMortonElement 1 s μ := by
  suffices key : ∀ (n : ℕ) (h : μ.cells.card = n),
      Homfly.SkeinAlgebra.ofBraid ((1⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R)) (torusBraid n n) *
          braidSkeinClass _ _ n (aistonMortonAt 1 s μ h) =
        ((s ^ (2 * μ.contentSum) : Rˣ) : R) • braidSkeinClass _ _ n (aistonMortonAt 1 s μ h) by
    have := key _ rfl
    rwa [aistonMortonAt_self, ← mkAlgHom_eq_skeinClass] at this
  intro n h
  cases n with
  | zero =>
    rw [torusBraid_of_le_one (Nat.zero_le 1), map_one, one_mul,
      show μ.contentSum = 0 by simp [YoungDiagram.contentSum, Finset.card_eq_zero.1 h]]
    simp
  | succ m =>
    obtain ⟨P, Q, β, Y, hPμ, hPQ, hP, hQ, -, -, he⟩ := exists_youngElt 1 s rfl μ h
    set F := braidHom (((s * s : Rˣ) : R) - 1) ((s * s : Rˣ) : R) (m + 1)
      (Garside.halfTwist (BraidGroup.σNat (m + 1)) m ^ 2) with hF
    set E := youngElt (s * s) P Q β Y
    set e : ℤ := ((m + 1).choose 2 : ℤ) + μ.contentSum with he'
    have hd : seminormalRep ht (m + 1) F = Matrix.diagonal fun U : Std (m + 1) =>
        zp (s * s) (((m + 1).choose 2 : ℤ) + HeckeAlgebraB.ContentRep.contentSum U.shape) := by
      rw [hF, seminormalRep_braidHom_halfTwist_sq ht (Nat.lt_succ_self m)]
      exact congrArg Matrix.diagonal (funext fun U => congrArg _ (sum_val_add_content U))
    have hleft : F * E = zp (s * s) e • E := by
      apply seminormalRep_injective ht
      rw [map_mul, map_smul, hd]
      ext U V
      rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
      by_cases hU : U = P
      · rw [hU, hPμ]
        rfl
      · rw [seminormalRep_youngElt_of_ne ht hP hQ hPQ β Y hU V, mul_zero, mul_zero]
    have hcomm : F * rev _ _ E = rev _ _ E * F := by
      apply seminormalRep_injective ht
      rw [map_mul, map_mul, hd]
      ext U V
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hs : U.shape = V.shape
      · rw [hs, mul_comm]
      · rw [seminormalRep_apply_of_shape_ne ht _ U V hs, mul_zero, zero_mul]
    have hright : F * rev _ _ E = zp (s * s) e • rev _ _ E := by
      rw [hcomm]
      conv_lhs => rw [hF, ← rev_braidHom_halfTwist_sq ht (Nat.lt_succ_self m), ← hF, ← rev_mul,
        hleft, map_smul]
    have hT : torusBraid (m + 1) (m + 1 : ℕ) =
        Garside.halfTwist (BraidGroup.σNat (m + 1)) m ^ 2 := by
      rw [torusBraid_self, garside_eq_halfTwist]
      rfl
    have hw : Multiplicative.toAdd
        (BraidGroup.exponentSum (m + 1) (torusBraid (m + 1) (m + 1 : ℕ))) =
        2 * (((m + 1).choose 2 : ℕ) : ℤ) := by
      rw [toAdd_exponentSum_torusBraid]
      have h2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel,
          Nat.mul_div_cancel' (by rw [Nat.mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd)]
      exact_mod_cast h2.symm
    have hmap := congrArg (heckeToSkeinHom 1 s rfl (m + 1)) hright
    rw [map_mul, map_smul, hF, ← hT, heckeToSkeinHom_braidHom, hw, he, smul_mul_assoc] at hmap
    simp only [inv_one, one_mul] at hmap
    simp only [inv_one, one_mul, aistonMortonAt]
    refine (IsUnit.smul_left_cancel (Units.isUnit (s ^ (2 * ((m + 1).choose 2 : ℤ))))).1 ?_
    rw [hmap, smul_smul, ← Units.val_mul, ← zpow_add, zp, ← zpow_two, ← zpow_mul]
    congr 2
    rw [he', mul_add]

/-- Any number `j` of full twists multiplies the element of Aiston and Morton of `μ` by
`s ^ (2 j c(μ))`. -/
theorem ofBraid_fullTwist_zpow_mul_aistonMortonElement (s : Rˣ) (ht : Admissible (s * s))
    (μ : YoungDiagram) (j : ℤ) :
    Homfly.SkeinAlgebra.ofBraid ((1⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R))
        (torusBraid μ.cells.card μ.cells.card ^ j) * aistonMortonElement 1 s μ =
      ((s ^ (2 * μ.contentSum * j) : Rˣ) : R) • aistonMortonElement 1 s μ := by
  have h1 := ofBraid_fullTwist_mul_aistonMortonElement s ht μ
  set T := torusBraid μ.cells.card μ.cells.card
  have h2 : Homfly.SkeinAlgebra.ofBraid ((1⁻¹ : Rˣ) : R) ((s : R) - ((s⁻¹ : Rˣ) : R)) T⁻¹ *
      aistonMortonElement 1 s μ =
      ((s ^ (-(2 * μ.contentSum)) : Rˣ) : R) • aistonMortonElement 1 s μ := by
    refine (IsUnit.smul_left_cancel (Units.isUnit (s ^ (2 * μ.contentSum)))).1 ?_
    rw [← mul_smul_comm, ← h1, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul,
      smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  induction j using Int.induction_on with
  | zero => rw [zpow_zero, map_one, one_mul, mul_zero, zpow_zero, Units.val_one, one_smul]
  | succ i ih =>
    rw [zpow_add_one, map_mul, mul_assoc, h1, mul_smul_comm, ih, smul_smul, ← Units.val_mul,
      ← zpow_add, mul_add, mul_one, add_comm]
  | pred i ih =>
    rw [zpow_sub_one, map_mul, mul_assoc, h2, mul_smul_comm, ih, smul_smul, ← Units.val_mul,
      ← zpow_add, mul_sub, mul_one, neg_add_eq_sub]

end SkeinStructure
