/-
Transport of the braid elements and of the product formula along algebra equivalences.
-/
import Canon.QuantumGroup.WeightBraiding
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Transport of the product formula for the R-matrix

The data of `QuantumGroup.rMatrixFormula` live in two algebras.  Algebra equivalences of these algebras
carry Lusztig's braid elements (`map_braidElt`), the sums of weight projections
(`map_coordProj`), the conjugation along a word (`map_braidConj`) and the product formula itself
(`map_rMatrix`) to those of the transported data, and they commute with the contraction
`∑ α ⊗ β ↦ ∑ β α` of the twist (`map_mul'_comm`).  This is how a computation with matrices is
read on the endomorphisms of a module.
-/

namespace QuantumGroup

open TensorProduct

variable {k : Type*} [CommRing k] {B B' D D' : Type*} [Ring B] [Algebra k B] [Ring B']
  [Algebra k B'] [Ring D] [Algebra k D] [Ring D'] [Algebra k D'] {I : Type*}

/-- Algebra equivalences commute with Lusztig's braid element. -/
theorem map_braidElt (φ : B ≃ₐ[k] B') (v : kˣ) (e f : ℕ → B) (P : ℤ → B) :
    φ (braidElt v e f P) =
      braidElt v (fun n => φ (e n)) (fun n => φ (f n)) (fun n => φ (P n)) := by
  unfold braidElt
  rw [AddEquivClass.map_finsum]
  refine finsum_congr fun x => ?_
  simp only [braidTerm, map_smul, map_mul]

/-- Algebra equivalences commute with the sums of weight projections. -/
theorem map_coordProj (φ : B ≃ₐ[k] B') (P : (I → ℤ) → B) (i : I) (n : ℤ) :
    φ (coordProj P i n) = coordProj (fun μ => φ (P μ)) i n := by
  unfold coordProj
  rw [AddEquivClass.map_finsum]
  refine finsum_congr fun μ => ?_
  rw [AddEquivClass.map_finsum]

/-- Algebra equivalences commute with conjugation by braid elements along a word. -/
theorem map_braidConj (φ : B ≃ₐ[k] B') (v : I → kˣ) (e f : I → ℕ → B) (P : (I → ℤ) → B)
    (w : List I) (x : B) :
    φ (braidConj v e f P w x) =
      braidConj v (fun i n => φ (e i n)) (fun i n => φ (f i n)) (fun μ => φ (P μ)) w (φ x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h : ∀ (e f : I → ℕ → B) (P : (I → ℤ) → B) (x : B),
        braidConj v e f P (i :: w) x = braidElt (v i) (e i) (f i) (coordProj P i) *
          braidConj v e f P w x * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) :=
      fun _ _ _ _ => rfl
    have h' : ∀ (e f : I → ℕ → B') (P : (I → ℤ) → B') (x : B'),
        braidConj v e f P (i :: w) x = braidElt (v i) (e i) (f i) (coordProj P i) *
          braidConj v e f P w x * braidElt (v i)⁻¹ (f i) (e i) fun n => coordProj P i (-n) :=
      fun _ _ _ _ => rfl
    rw [h, h', map_mul, map_mul, ih, map_braidElt, map_braidElt]
    simp only [map_coordProj]

/-- Algebra equivalences of the two factors commute with the product formula for the
R-matrix. -/
theorem map_rMatrix (φ : B ≃ₐ[k] B') (ψ : D ≃ₐ[k] D') (χ : (I → ℤ) → (I → ℤ) → k) (v : I → kˣ)
    (e f : I → ℕ → B) (P : (I → ℤ) → B) (e' f' : I → ℕ → D) (P' : (I → ℤ) → D) (w : List I) :
    Algebra.TensorProduct.congr φ ψ (rMatrixFormula χ v e f P e' f' P' w) =
      rMatrixFormula χ v (fun i n => φ (e i n)) (fun i n => φ (f i n)) (fun μ => φ (P μ))
        (fun i n => ψ (e' i n)) (fun i n => ψ (f' i n)) (fun μ => ψ (P' μ)) w := by
  unfold rMatrixFormula
  rw [map_mul, AddEquivClass.map_finsum, map_list_prod, List.map_ofFn]
  congr 1
  · refine finsum_congr fun x => ?_
    rw [map_smul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    rfl
  · congr 2
    funext r
    rw [Function.comp_apply, AddEquivClass.map_finsum]
    refine finsum_congr fun t => ?_
    rw [map_smul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    congr 2
    · exact map_braidConj φ v e f P _ _
    · exact map_braidConj ψ v e' f' P' _ _

/-- Algebra equivalences commute with the contraction `∑ α ⊗ β ↦ ∑ β α` of a two-tensor. -/
theorem map_mul'_comm {A A' : Type*} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    (φ : A ≃ₐ[k] A') (Z : A ⊗[k] A) :
    LinearMap.mul' k A' (TensorProduct.comm k A' A' (Algebra.TensorProduct.congr φ φ Z)) =
      φ (LinearMap.mul' k A (TensorProduct.comm k A A Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply,
      LinearMap.mul'_apply, map_mul]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add, map_add]

end QuantumGroup
