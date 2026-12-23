/-
The tensor powers of an odd line as a field theory.
-/
import Canon.Lemmas.ChainFactorization.OnePointModules
import Canon.Models.OddLinePowers
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor powers of an odd line

The objects of the category `OddPow` are the natural numbers, added by the tensor product; the
module here takes `n` to the `n`th tensor power of a line placed in degree one, so to `ℚ` in
degree `n`, with the pairing by multiplication.  The Koszul signs of the category are those of
exchanging powers of the line.

## Main results

* `ChainFactorization.OddLineTheory.isHSplit_powers`: the powers are h-split.
* `ChainFactorization.OddLineTheory.isUnital_powers_iff`: they are unital up to homology exactly
  at the object `0`.
-/

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open CategoryTheory.OddLineModel
open scoped TensorProduct CategoryTheory.OddLineModel.OddPow

namespace OddLineTheory

/-- `ℚ` placed in degree `m`. -/
def lineDeg (m n : ℤ) : Submodule ℚ ℚ := if n = m then ⊤ else ⊥

/-- Membership in the pieces of a line. -/
theorem mem_lineDeg {m n : ℤ} {x : ℚ} : x ∈ lineDeg m n ↔ n = m ∨ x = 0 := by
  rcases eq_or_ne n m with rfl | h
  · simp [lineDeg]
  · simp [lineDeg, h]

/-- The decomposition of a line. -/
@[instance_reducible]
def lineDecomposition (m : ℤ) : DirectSum.Decomposition (lineDeg m) :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℚ ℤ (fun n => lineDeg m n) m ∘ₗ
      LinearMap.id.codRestrict (lineDeg m m) fun _ => by simp [lineDeg])
    (by ext; simp)
    (by
      refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun x => ?_
      obtain ⟨x, hx⟩ := x
      rcases mem_lineDeg.1 hx with rfl | rfl
      · simp; rfl
      · have h0 : (⟨0, hx⟩ : lineDeg m i) = 0 := rfl
        rw [h0, map_zero, map_zero])

/-- Multiplication of numbers. -/
def times : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun a b => a * b) add_mul smul_mul_assoc mul_add mul_smul_comm

/-- A sign acts on numbers as multiplication by its value. -/
theorem unit_smul_eq (k : ℤ) (x : ℚ) : k.negOnePow • x = sgn k * x := by
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- The tensor powers of the odd line. -/
def powers : LeftModule.{0, 0, 0, 0} ℚ OddPow where
  obj _ := ModuleCat.of ℚ ℚ
  deg a := lineDeg a.n
  decomposition a := lineDecomposition a.n
  d _ := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  act := times
  act_mem := fun {a a' p q φ x} hφ hx => by
    show OddPow.q φ * (show ℚ from x) ∈ lineDeg a'.n (q + p)
    rcases OddPow.eq_or_zero hφ with rfl | h
    · rcases mem_lineDeg.1 (show (show ℚ from x) ∈ lineDeg a.n q from hx) with rfl | h'
      · exact mem_lineDeg.2 (Or.inl (by simp only [OddPow.shift]; ring))
      · rw [h', mul_zero]; exact zero_mem _
    · rw [h, zero_mul]; exact zero_mem _
  d_act := fun {a a' p φ} x _ => by
    show (0 : ℚ) = OddPow.q (ChainDGCategory.d a a' φ) * (show ℚ from x) +
      p.negOnePow • (OddPow.q φ * (0 : ℚ))
    rw [OddPow.d_eq, OddPow.q_zero]
    simp
  act_id x := one_mul (show ℚ from x)
  act_comp φ ψ x := by
    show OddPow.q φ * OddPow.q ψ * (show ℚ from x) = OddPow.q ψ * (OddPow.q φ * (show ℚ from x))
    ring
  μ _ _ := TensorProduct.lift times
  μ_mem := fun {a a' p q x y} hx hy => by
    show (show ℚ from x) * (show ℚ from y) ∈ lineDeg ((a.n + a'.n : ℕ) : ℤ) (p + q)
    rcases mem_lineDeg.1 (show (show ℚ from x) ∈ lineDeg a.n p from hx) with rfl | h
    · rcases mem_lineDeg.1 (show (show ℚ from y) ∈ lineDeg a'.n q from hy) with rfl | h'
      · exact mem_lineDeg.2 (Or.inl (by push_cast; ring))
      · rw [h', mul_zero]; exact zero_mem _
    · rw [h, zero_mul]; exact zero_mem _
  d_μ := fun {a a' p x} y _ => by simp
  μ_act := fun {a b a' b' p q} φ {ψ x} y hx hψ => by
    show OddPow.q φ * (show ℚ from x) * (OddPow.q ψ * (show ℚ from y)) =
      (p * q).negOnePow • (sgn (OddPow.shift a' b' * a.n) * (OddPow.q φ * OddPow.q ψ) *
        ((show ℚ from x) * (show ℚ from y)))
    rw [unit_smul_eq]
    rcases mem_lineDeg.1 (show (show ℚ from x) ∈ lineDeg a.n p from hx) with rfl | h
    · rcases OddPow.eq_or_zero hψ with rfl | h'
      · rw [mul_comm (OddPow.shift a' b') (a.n : ℤ), ← mul_assoc (sgn _) (sgn _ * _),
          ← mul_assoc (sgn _) (sgn _), sgn_mul_self]
        ring
      · rw [h']; ring
    · rw [h]; ring
  μ_assoc x y z := by
    show (1 : ℚ) * ((show ℚ from x) * (show ℚ from y) * (show ℚ from z)) =
      (show ℚ from x) * ((show ℚ from y) * (show ℚ from z))
    ring
  μ_braiding := fun {a a' p q x y} hx hy => by
    show sgn (a.n * a'.n) * ((show ℚ from x) * (show ℚ from y)) =
      (p * q).negOnePow • ((show ℚ from y) * (show ℚ from x))
    rw [unit_smul_eq]
    rcases mem_lineDeg.1 (show (show ℚ from x) ∈ lineDeg a.n p from hx) with rfl | h
    · rcases mem_lineDeg.1 (show (show ℚ from y) ∈ lineDeg a'.n q from hy) with rfl | h'
      · ring
      · rw [h']; ring
    · rw [h]; ring

/-- The powers are h-split: the power `m` times the power `n` is the power `m + n`. -/
theorem isHSplit_powers : IsHSplit powers := fun a a' => by
  have hd : ∀ b, powers.d b = 0 := fun _ => rfl
  have h0 : tensorD powers.toComplexFamily powers.toComplexFamily a a' = 0 :=
    TensorProduct.ext' fun x y => by simp [tensorD, hd]
  rw [h0]
  refine OnePoint.isHomologyIso_of_bijective ?_
  change Function.Bijective (TensorProduct.lift times)
  rw [show TensorProduct.lift times = (TensorProduct.lid ℚ ℚ).toLinearMap from
    TensorProduct.ext' fun x y => by simp [times]]
  exact (TensorProduct.lid ℚ ℚ).bijective

/-- The powers are unital up to homology exactly at the object `0`. -/
theorem isUnital_powers_iff (a : OddPow) : HasUnitHomology powers a ↔ a.n = 0 := by
  constructor
  · rintro ⟨x, hx, hiso⟩
    rcases mem_lineDeg.1 (show (show ℚ from x) ∈ lineDeg a.n 0 from hx) with h | h
    · exact_mod_cast h.symm
    · obtain ⟨y, hy⟩ := hiso.2.1 (1 : ℚ) rfl ⟨0, by
        show (0 : ℚ) = (1 : ℚ) * (show ℚ from x)
        rw [h, mul_zero]⟩
      exact absurd (hy : (0 : ℚ) = 1) zero_ne_one
  · intro h
    refine ⟨(1 : ℚ), mem_lineDeg.2 (Or.inl (by simp [h])), OnePoint.isHomologyIso_of_bijective ?_⟩
    exact ⟨fun u v huv => (mul_one u).symm.trans ((huv : u * 1 = v * 1).trans (mul_one v)),
      fun z => ⟨z, mul_one (show ℚ from z)⟩⟩

end OddLineTheory

end ChainFactorization

end
