/-
Tangent vectors of the root subgroups of a split reductive group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Frame
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Canon.Lemmas.StatementNotions.GenusOne.ConjugationField
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Root vectors

The derivative at `0` of a root homomorphism is a tangent vector of the group at the unit, the root
vector. In a representation the root subgroup is its exponential.

## Main definition

* `HopfAlgebra.CellDatum.rootDerivation`: the root vector.

## Main results

* `HopfAlgebra.CellDatum.apply_conjugationField_rootDerivation`: the conjugation by a root vector
  fixes the points of the torus where the root is `1`.
* `HopfAlgebra.CellDatum.exists_lie_eq_rootDerivation`: a root vector is a bracket.
* `HopfAlgebra.CellDatum.mat_x_eq_exp`: the matrix of a root point is the exponential of a multiple
  of the nilpotent matrix of the root vector.
-/

noncomputable section

open Coalgebra WithConv
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The root vector: the derivative at `0` of a root homomorphism. -/
def rootDerivation (i : ι) : PointDerivation k H :=
  PointDerivation.mk (Polynomial.lcoeff k 1 ∘ₗ (D.root i).toLinearMap) fun a b ↦ by
    simp [Polynomial.mul_coeff_one, (D.isRootHom i).coeff_zero]

/-- The value of a root vector is the derivative at `0` along the root subgroup. -/
theorem toForm_rootDerivation (i : ι) (f : H) :
    PointDerivation.toForm k H (D.rootDerivation i) f = (D.root i f).coeff 1 :=
  rfl

/-- The derivation along the conjugation by a root vector vanishes at the points of the torus where
the root is `1`. -/
theorem apply_conjugationField_rootDerivation {s : Multiplicative X →* k} {i : ι}
    (hi : s (ofAdd (D.P.root i)) = 1) (f : H) :
    (D.tor s).toAlgHom (PointDerivation.conjugationField (D.rootDerivation i) f) = 0 := by
  let S := pointsMap k H (Algebra.ofId k (Polynomial k)) (D.tor s)
  let x : Points k H (Polynomial k) := D.x i Polynomial.X
  have hS (a : H) : S.toAlgHom a = Polynomial.C ((D.tor s).toAlgHom a) := by
    rw [Points.toAlgHom_pointsMap]
    rfl
  have hx (a : H) : x.toAlgHom a = D.root i a := by
    simp [x, CellDatum.x, rootPoint, Points.toAlgHom_ofAlgHom]
  have h : S * x = x * S := by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    rw [show S = _ from D.map_tor _ _, D.tor_x]
    simp [x, hi]
  have h := congrArg (fun g ↦ (g.ofConv f).coeff 1) (congrArg Points.toConvForm h)
  simp only [Points.toConvForm_mul, LinearMap.convMul_apply] at h
  refine (PointDerivation.apply_conjugationField (D.tor s).toAlgHom.toLinearMap _ f).trans ?_
  rw [ofConv_sub, LinearMap.sub_apply, sub_eq_zero, LinearMap.convMul_apply,
    LinearMap.convMul_apply]
  refine Eq.trans ?_ (h.symm.trans ?_) <;>
  · induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Polynomial.coeff_add, hx, hy]
    | tmul a b => simp [Points.toConvForm, hS, hx, toForm_rootDerivation]

/-- A root vector is a bracket of two tangent vectors. -/
theorem exists_lie_eq_rootDerivation [CharZero k] (i : ι) :
    ∃ v w : PointDerivation k H, D.rootDerivation i = ⁅v, w⁆ := by
  refine ⟨torusLie D.torus (corootMap k D.P i), (2⁻¹ : k) • D.rootDerivation i, ?_⟩
  rw [lie_smul, (D.isRootHom i).lie_torusLie (D.toForm_rootDerivation i), corootMap_apply]
  simp

/-- In a representation a root vector acts by a nilpotent matrix, and the root point at `a` by the
exponential of `a` times this matrix. -/
theorem mat_x_eq_exp [CharZero k] {d : ℕ} {c : Fin d → Fin d → H}
    (hc : FDComod.IsComatrix (k := k) c) (i : ι) (a : k) :
    IsNilpotent (Matrix.of fun l m ↦ PointDerivation.toForm k H (D.rootDerivation i) (c l m)) ∧
      Matrix.of (fun l m ↦ (D.x i a).toAlgHom (c l m)) = IsNilpotent.exp
        (a • Matrix.of fun l m ↦ PointDerivation.toForm k H (D.rootDerivation i) (c l m)) := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  set A := Matrix.of fun l m ↦ PointDerivation.toForm k H (D.rootDerivation i) (c l m)
  let N (n : ℕ) := Matrix.of fun l m ↦ (D.root i (c l m)).coeff n
  have hs (n : ℕ) : N n * A = (n + 1 : ℚ) • N (n + 1) := by
    ext l m
    have e : invariantDerivation k H (D.rootDerivation i) (c l m) = ∑ j, A j m • c l j := by
      rw [invariantDerivation_apply]
      change TensorProduct.rid k H (LinearMap.lTensor H _ (comul (c l m))) = _
      simp [hc.1, A]
    have h := (D.isRootHom i).apply_invariantDerivation (D.toForm_rootDerivation i) (c l m)
    rw [e, map_sum] at h
    have h := congrArg (Polynomial.coeff · n) h
    simp only [map_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
      Polynomial.coeff_derivative] at h
    simpa [Matrix.mul_apply, N, Rat.smul_def, mul_comm] using h
  have hN (n : ℕ) : N n = (n.factorial : ℚ)⁻¹ • A ^ n := by
    induction n with
    | zero =>
      ext l m
      simp [N, (D.isRootHom i).coeff_zero, hc.2, Matrix.one_apply]
    | succ n ih =>
      have h := hs n
      have hn : (n + 1 : ℚ) ≠ 0 := by positivity
      rw [ih, smul_mul_assoc, ← pow_succ, eq_comm, ← eq_inv_smul_iff₀ hn, smul_smul] at h
      rw [h, Nat.factorial_succ]
      push_cast
      rw [mul_inv]
  let b := (∑ l, ∑ m, (D.root i (c l m)).natDegree) + 1
  have hb (l m) : (D.root i (c l m)).natDegree < b :=
    Nat.lt_succ_of_le ((Finset.single_le_sum (f := fun m ↦ (D.root i (c l m)).natDegree)
      (fun _ _ ↦ zero_le) (Finset.mem_univ m)).trans
      (Finset.single_le_sum (f := fun l ↦ ∑ m, (D.root i (c l m)).natDegree)
        (fun _ _ ↦ zero_le) (Finset.mem_univ l)))
  have h0 : A ^ b = 0 := by
    have h : N b = 0 := by
      ext l m
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hb l m)
    rw [hN, smul_eq_zero] at h
    exact h.resolve_left (by positivity)
  refine ⟨⟨b, h0⟩, ?_⟩
  rw [IsNilpotent.exp_eq_sum (k := b) (by rw [smul_pow, h0, smul_zero])]
  ext l m
  have hx : (D.x i a).toAlgHom (c l m) = (D.root i (c l m)).eval a := by
    simp [CellDatum.x, rootPoint, Points.toAlgHom_ofAlgHom, Polynomial.coe_aeval_eq_eval]
  rw [Matrix.of_apply, hx, Polynomial.eval_eq_sum_range' (hb l m), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_pow, smul_comm, ← hN]
  simp [N, mul_comm]

end HopfAlgebra.CellDatum

end
