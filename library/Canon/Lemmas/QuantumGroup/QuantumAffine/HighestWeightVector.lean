/-
Highest weight vectors in finite-dimensional type 1 modules over quantum affine algebras.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.Lemmas.QuantumLoop.HighestWeight
import Canon.Lemmas.RootSystem.CartanDet
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Highest weight vectors of type 1 modules

For a Cartan datum of finite type and `q` not a root of unity, a nonzero finite-dimensional type
1 module over the quantum affine algebra has a weight vector that all `x^+_{i,r}` kill and that is
an eigenvector of all `φ^±_{i,n}`; if the module is simple this vector generates it.

## Main statements

* `QuantumAffine.exists_highest_weight_vector`.
-/

namespace QuantumGroup

namespace QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- The powers of `q_i` are distinct when `q` is not a root of unity. -/
theorem qPow_zpow_injective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    Function.Injective fun m : ℤ => ((qPow C q i : ℂ)) ^ m := fun a b h => by
  have hinf : ¬IsOfFinOrder q := fun hf => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    exact hq n hn.ne' h1
  have h' : q ^ ((C.d i : ℤ) * a) = q ^ ((C.d i : ℤ) * b) := by
    simp only [zpow_mul, zpow_natCast]
    exact Units.ext (by simpa [qPow] using h)
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne')
    (injective_zpow_iff_not_isOfFinOrder.2 hinf h')

/-- A nonzero finite-dimensional type 1 module has a weight vector killed by all `x^+_{i,r}` that
is an eigenvector of all `φ^±_{i,n}`. -/
theorem exists_highest_weight_vector [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V]
    [Nontrivial V] (hV : IsTypeOne C q V) :
    ∃ (μ : I → ℤ) (v : V), v ≠ 0 ∧ v ∈ weightSpace C q V μ ∧
      (∀ i r, x C q 1 i r • v = 0) ∧ ∀ s i n, ∃ c : ℂ, phi C q s i n • v = c • v := by
  classical
  have hspan : ⨆ μ : I → ℤ, ⨅ i,
      (Algebra.lsmul ℂ ℂ V (k C q 1 i)).eigenspace ((qPow C q i : ℂ) ^ μ i) = ⊤ := by
    rw [← hV.2]
    congr 1
    ext μ v
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Algebra.lsmul_apply,
      weightSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Units.val_zpow_eq_zpow_val]
  obtain ⟨μ, v, hv0, hk, hx, hH⟩ := QuantumLoop.exists_highest_lweight_vector
    (a := C.cartan) hC.det_cartan_pos.ne' (qPow_zpow_injective hq) (fun i => (qPow C q i).ne_zero)
    (k := fun i => Algebra.lsmul ℂ ℂ V (k C q 1 i)) hspan
    (xp := fun j r => Algebra.lsmul ℂ ℂ V (x C q 1 j r))
    (fun i j r => by
      rw [← map_mul, k_mul_x, map_smul, map_mul]
      simp)
    (H := fun b : ℤˣ × I × ℤ => Algebra.lsmul ℂ ℂ V (phi C q b.1 b.2.1 b.2.2))
    (fun i b => commute_lsmul_k_phi hV.1 i _ _ _) (fun b c => commute_lsmul_phi_phi hV.1 _ _ _ _ _ _)
  exact ⟨μ, v, hv0, fun i => by simpa using hk i, fun i r => hx i r,
    fun s i n => hH (s, i, n)⟩

end QuantumAffine

end QuantumGroup
