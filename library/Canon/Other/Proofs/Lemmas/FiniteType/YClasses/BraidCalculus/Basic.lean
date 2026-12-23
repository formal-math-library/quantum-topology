import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Artin.Combing
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Group
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPairLoop
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Values of surgeries on closed braids

A surgery valuation gives a value in a commutative monoid with zero to a braid with one number at
each position, and has the properties shared by the invariants of surgery on the closed braid that
deep commutators of pure braids do not change: the Markov moves, the slide over a strand, the
deletion of a component with a meridian, multiplicativity for braids side by side, and zero exactly
when the numbers vary along a component or the matrix is not unimodular. The value of the closure
up to `Y_n`-equivalence is one.

## Main definitions

* `Canon.BraidGroup.SurgeryValuation`: the properties.
* `Canon.BraidGroup.SurgeryValuation.Negligible`: deep pure braids change a value by a unit.
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement

/-- The properties of the value of surgery on closed braids with numbers at the positions, when
pure braids of depth `K` change nothing. -/
structure SurgeryValuation (K : ℕ) (Q : Type*) [CommMonoidWithZero Q] where
  /-- The value. -/
  val : ∀ {n : ℕ}, BraidGroup n → (Fin n → ℤ) → Q
  val_conj : ∀ {n : ℕ} (β g : BraidGroup n) (φ : Fin n → ℤ),
    val (g⁻¹ * β * g) (φ ∘ toPerm g) = val β φ
  val_stabilization : ∀ {n : ℕ} (β : BraidGroup (n + 1)) (φ : Fin (n + 1) → ℤ) (o : Bool),
    val (stabilization n.succ_pos β o) (Fin.snoc φ (φ (Fin.last n))) = val β φ
  val_slide : ∀ {n : ℕ} (X : BraidGroup (n + 1)) (u : FreeGroup (Fin n)) (φ : Fin (n + 2) → ℤ),
    val (inclusion (n + 1).le_succ X * pairLoop n u *
        natGen (n + 2) n ^ (2 * φ (Fin.last (n + 1)))) (slideFraming X u φ) =
      val (inclusion (n + 1).le_succ X * outerLoop n u) φ
  val_pair : ∀ {m : ℕ} (β : BraidGroup m) (φ : Fin m → ℤ) (v : FreeGroup (Fin m)) (f : ℤ),
    val (inclusion (m + 1).le_succ
        (inclusion m.le_succ β * FreeGroup.lift (lastLoop m) v) * natGen (m + 2) m ^ 2)
      (Fin.snoc (Fin.snoc φ f) 0) = val β φ
  val_sideBySide : ∀ {m k : ℕ} (β : BraidGroup m) (φ : Fin m → ℤ) (γ : BraidGroup k)
    (ψ : Fin k → ℤ),
    val (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ) (Fin.append φ ψ) =
      val β φ * val γ ψ
  val_empty : val (1 : BraidGroup 0) Fin.elim0 = 1
  val_one_strand : val (1 : BraidGroup 1) (fun _ => 1) = 1
  val_ne_zero_iff : ∀ {n : ℕ} {β : BraidGroup n}, β ∈ pureBraidGroup n → ∀ {φ : Fin n → ℤ}
    {A : Matrix (Fin n) (Fin n) ℤ}, (∀ p, A p p = φ p) →
    (∀ p q, p ≠ q → 2 * A p q = crossingCount β id s(p, q)) →
    (val β φ ≠ 0 ↔ IsUnit A.det)
  val_eq_zero : ∀ {n : ℕ} {β : BraidGroup n} {φ : Fin n → ℤ}, φ ∘ toPerm β ≠ φ → val β φ = 0
  val_mul_deep : ∀ {n : ℕ} (β : BraidGroup n) {x : BraidGroup n},
    x ∈ (pureBraidGroup n).lowerCentralSeries K → ∀ φ : Fin n → ℤ, val (β * x) φ = val β φ

namespace SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] (V : SurgeryValuation K Q) {n k : ℕ}

/-- Pure braids of depth `k` change every value by a unit only. -/
def Negligible (k : ℕ) : Prop :=
  ∀ {n : ℕ} (β : BraidGroup n) {x : BraidGroup n},
    x ∈ (pureBraidGroup n).lowerCentralSeries k → ∀ φ : Fin n → ℤ,
      Associated (V.val (β * x) φ) (V.val β φ)

theorem negligible_depth : V.Negligible K := fun β _ hx φ => by rw [V.val_mul_deep β hx φ]

/-- Conjugation by a pure braid keeps the numbers. -/
theorem val_conj_pure (β : BraidGroup n) {g : BraidGroup n} (hg : toPerm g = 1) (φ : Fin n → ℤ) :
    V.val (g⁻¹ * β * g) φ = V.val β φ := by
  simpa [hg] using V.val_conj β g φ

/-- A factor moves around the closure, the numbers following it. -/
theorem val_mul_comm (a b : BraidGroup n) (φ : Fin n → ℤ) :
    V.val (b * a) (φ ∘ toPerm a) = V.val (a * b) φ := by
  rw [← V.val_conj (a * b) a φ]
  group

/-- A pure factor moves around the closure. -/
theorem val_mul_comm_pure {a : BraidGroup n} (ha : toPerm a = 1) (b : BraidGroup n)
    (φ : Fin n → ℤ) : V.val (b * a) φ = V.val (a * b) φ := by
  simpa [ha] using V.val_mul_comm a b φ

/-- The value of a conjugate with the numbers left where they are. -/
theorem val_conj_comp (β g : BraidGroup n) (φ : Fin n → ℤ) :
    V.val (g * β * g⁻¹) φ = V.val β (φ ∘ toPerm g) := by
  rw [← V.val_conj (g * β * g⁻¹) g φ]
  group

variable {V}

/-- A negligible factor may stand anywhere in a product. -/
theorem Negligible.mul_mul (hV : V.Negligible k) (a b : BraidGroup n) {x : BraidGroup n}
    (hx : x ∈ (pureBraidGroup n).lowerCentralSeries k) (φ : Fin n → ℤ) :
    Associated (V.val (a * x * b) φ) (V.val (a * b) φ) := by
  have h := hV (a * b) (conj_mem_lowerCentralSeries hx b⁻¹) φ
  rwa [show a * b * (b⁻¹ * x * b⁻¹⁻¹) = a * x * b by group] at h

/-- Pure braids one step less deep commute with pure braids up to units. -/
theorem Negligible.comm (hV : V.Negligible (k + 1)) (a b : BraidGroup n) {x y : BraidGroup n}
    (hx : x ∈ (pureBraidGroup n).lowerCentralSeries k) (hy : y ∈ pureBraidGroup n)
    (φ : Fin n → ℤ) :
    Associated (V.val (a * x * y * b) φ) (V.val (a * y * x * b) φ) := by
  have h : ⁅x⁻¹, y⁻¹⁆ ∈ (pureBraidGroup n).lowerCentralSeries (k + 1) := by
    simpa using commutator_mem_lowerCentralSeries_pure (j := 0) (inv_mem hx)
      (b := y⁻¹) (by simpa using inv_mem hy)
  have := hV.mul_mul (a * y * x) b h φ
  rwa [show a * y * x * ⁅x⁻¹, y⁻¹⁆ * b = a * x * y * b by
    rw [commutatorElement_def]; group] at this

/-- A braid that differs from another one step deeper has an associated value. -/
theorem Negligible.congr (hV : V.Negligible k) (a b : BraidGroup n) {x y : BraidGroup n}
    (h : x * y⁻¹ ∈ (pureBraidGroup n).lowerCentralSeries k) (φ : Fin n → ℤ) :
    Associated (V.val (a * x * b) φ) (V.val (a * y * b) φ) := by
  have := hV.mul_mul a (y * b) h φ
  rwa [show a * (x * y⁻¹) * (y * b) = a * x * b by group, ← mul_assoc a y b] at this

end SurgeryValuation

end Canon.BraidGroup

end
