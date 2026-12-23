import Canon.OblomkovRozansky.FreeHilbertComplex
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Basic

/-!
# The tautological bundle of the free flag Hilbert scheme

The tautological bundle is the trivial bundle with fibre `V = ℂⁿ` on the stable locus, with its
action of `B × T_sc`.  Tensoring a periodic complex with an exterior power of its dual gives the
complexes whose hypercohomology is the link homology of Oblomkov and Rozansky.

## Main definitions

* `OblomkovRozansky.tautologicalRep n`: the representation on `V`.
* `OblomkovRozansky.exteriorDualRep n k`: that on the `k`-th exterior power of the dual of `V`.
* `OblomkovRozansky.PeriodicComplex.tensorExteriorDual P k`: the tensor product with that bundle.
-/

noncomputable section

open MatrixFactorization
open scoped TensorProduct

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

/-- The fibre `V = ℂⁿ` of the tautological bundle, with `(b, λ, μ) v = λ b v`.

See more: oblomkov-rozansky-knot-homology-sheaves p.6 -/
def tautologicalRep (n : ℕ) : Representation ℂ (EquivGroup Unit n 1) (Fin n → ℂ) where
  toFun h := (h.2.2.1 : ℂ) • Matrix.mulVecLin (matrixPart h : Matrix (Fin n) (Fin n) ℂ)
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp [matrixPart]
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp [matrixPart, smul_smul, Matrix.mulVec_mulVec, mul_comm]

/-- The fibre of the `k`-th exterior power of the dual of the tautological bundle.

See more: oblomkov-rozansky-knot-homology-sheaves p.6; p.18 -/
def exteriorDualRep (n k : ℕ) :
    Representation ℂ (EquivGroup Unit n 1) (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))) where
  toFun h := exteriorPower.map k ((tautologicalRep n).dual h)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp _ _

theorem matrixPart_apply_mem (i j : Fin n) :
    (fun h : EquivGroup Unit n 1 => (matrixPart h : Matrix (Fin n) (Fin n) ℂ) i j) ∈
      equivGroupRing unitFunctions n 1 :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))

theorem isRationalRep_tautologicalRep : IsRationalRep unitFunctions (tautologicalRep n) := by
  intro v
  have hl : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)) ∈ equivGroupRing unitFunctions n 1 :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
  convert Submodule.sum_mem (regularMaps (equivGroupRing unitFunctions n 1) (Fin n → ℂ))
    fun i (_ : i ∈ Finset.univ) => Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) =>
      smul_vec_mem_regularMaps (Subalgebra.mul_mem _ hl (matrixPart_apply_mem i j))
        (Pi.single i (v j) : Fin n → ℂ) using 1
  funext h r
  simp [tautologicalRep, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply,
    Finset.mul_sum, mul_assoc]

theorem isRationalRep_dual_tautologicalRep :
    IsRationalRep unitFunctions (tautologicalRep n).dual := by
  intro φ
  let L : Fin n → ((Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ)) := fun j =>
    LinearMap.smulRight (φ : (Fin n → ℂ) →ₗ[ℂ] ℂ) (LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ)
  have h : ∀ j, (fun g : EquivGroup Unit n 1 => tautologicalRep n g⁻¹ (Pi.single j 1)) ∈
      regularMaps (equivGroupRing unitFunctions n 1) (Fin n → ℂ) := fun j =>
    comp_mem_regularMaps (fun g : EquivGroup Unit n 1 => g⁻¹)
      (fun a ha => inv_mem_equivGroupRing ha) (isRationalRep_tautologicalRep (Pi.single j 1))
  convert Submodule.sum_mem (regularMaps (equivGroupRing unitFunctions n 1)
      (Module.Dual ℂ (Fin n → ℂ))) fun j (_ : j ∈ Finset.univ) =>
    linearMap_comp_mem_regularMaps (L j) (h j) using 1
  funext g
  refine LinearMap.ext fun w => ?_
  simp only [L, Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    Finset.sum_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]

theorem isRationalRep_exteriorDualRep (k : ℕ) :
    IsRationalRep unitFunctions (exteriorDualRep n k) := by
  intro x
  have hspan : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    let b := Module.finBasis ℂ (Module.Dual ℂ (Fin n → ℂ))
    convert Submodule.sum_mem (regularMaps (equivGroupRing unitFunctions n 1)
        (⋀[ℂ]^k (Module.Dual ℂ (Fin n → ℂ))))
      fun (r : Fin k → Fin (Module.finrank ℂ (Module.Dual ℂ (Fin n → ℂ)))) (_ : r ∈ Finset.univ) =>
        smul_vec_mem_regularMaps (R := equivGroupRing unitFunctions n 1)
          (Subalgebra.prod_mem _ fun i (_ : i ∈ Finset.univ) =>
            regularMaps_complex.1 (linearMap_comp_mem_regularMaps (b.coord (r i))
              (isRationalRep_dual_tautologicalRep (f i))))
          (exteriorPower.ιMulti ℂ k fun i => b (r i)) using 1
    funext h
    simp only [exteriorDualRep, MonoidHom.coe_mk, OneHom.coe_mk, exteriorPower.map_apply_ιMulti,
      Finset.sum_apply, Finset.prod_apply]
    conv_lhs => rw [show (⇑((tautologicalRep n).dual h) ∘ f) =
      fun i => ∑ l, b.coord l ((tautologicalRep n).dual h (f i)) • b l from
        funext fun i => (b.sum_repr _).symm]
    show (exteriorPower.ιMulti ℂ k).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => by
      rw [MultilinearMap.map_smul_univ]; rfl
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => simpa [Pi.add_def] using add_mem hy hz
  | smul c y _ hy => simpa [Pi.smul_def] using Submodule.smul_mem _ c hy

namespace PeriodicComplex

variable (P : PeriodicComplex n) {U : Type} [AddCommGroup U] [Module ℂ U]

/-- The tensor product with the equivariant bundle of a rational representation, which is even. -/
def tensorRep (ρ : Representation ℂ (EquivGroup Unit n 1) U)
    (hρ : IsRationalRep unitFunctions ρ) : PeriodicComplex n where
  carrier := P.carrier ⊗[ℂ] U
  rep := P.rep.tprod ρ
  rational x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact Submodule.zero_mem _
    | tmul m u =>
      simpa using bilinear_mem_regularMaps (TensorProduct.mk ℂ P.carrier U) (P.rational m) (hρ u)
    | add x y hx hy => simpa [Pi.add_def] using add_mem hx hy
  rep_smul h f x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m u => simp [TensorProduct.smul_tmul', P.rep_smul]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  sign := TensorProduct.AlgebraTensorModule.map P.sign LinearMap.id
  sign_sign x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m u => simp [P.sign_sign]
    | add x y hx hy => simp [hx, hy]
  sign_rep h x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m u => simp [P.sign_rep]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  differential := TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id
  differential_differential x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m u => simp [P.differential_differential]
    | add x y hx hy => simp [hx, hy]
  sign_differential x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m u => simp [P.sign_differential, TensorProduct.neg_tmul]
    | add x y hx hy => simp [hx, hy, add_comm]
  differential_rep h x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m u => simp [P.differential_rep, TensorProduct.smul_tmul']
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, smul_add]

/-- The tensor product `P ⊗ Λᵏ ℬ` with an exterior power of the dual `ℬ` of the tautological
bundle, the trivial bundle with fibre `V` carrying the action of `B × T_sc`.

See more: oblomkov-rozansky-knot-homology-sheaves p.18; the bundle p.6
Convention: the bundle is even; for `k` above `n` it is zero. -/
def tensorExteriorDual (k : ℕ) : PeriodicComplex n :=
  P.tensorRep (exteriorDualRep n k) (isRationalRep_exteriorDualRep k)

end PeriodicComplex

end OblomkovRozansky
