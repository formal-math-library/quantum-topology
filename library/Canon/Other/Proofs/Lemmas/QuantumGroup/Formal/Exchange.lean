import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Representation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio

/-!
# Exchanging the symbols of the quantum group over formal power series

The map `H i ↦ -H i`, `E i ↦ F i`, `F i ↦ E i` of the free algebra sends relators to relators up to
sign. Composed with it, a representation with a highest weight vector becomes one with a lowest
weight vector.

## Main definitions

* `Canon.FormalQuantumGroup.exchangeSymbols`: the map on the symbols.
* `Canon.FormalQuantumGroup.MatrixRep.exchange`: the composed representation.
-/

noncomputable section

open PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k]

variable (I k) in
/-- The map `H i ↦ -H i`, `E i ↦ F i`, `F i ↦ E i` of the free algebra on the symbols. -/
def exchangeSymbols : Free I k →ₐ[k] Free I k :=
  FreeAlgebra.lift k (Sum.elim (fun i ↦ -freeH i) (Sum.elim freeF freeE))

/-- The exchange sends `H i` to `-H i`. -/
@[simp] theorem exchangeSymbols_freeH (i : I) :
    exchangeSymbols I k (freeH i) = -freeH i := by simp [exchangeSymbols, freeH]

/-- The exchange sends `E i` to `F i`. -/
@[simp] theorem exchangeSymbols_freeE (i : I) : exchangeSymbols I k (freeE i) = freeF i := by
  simp [exchangeSymbols, freeE]

/-- The exchange sends `F i` to `E i`. -/
@[simp] theorem exchangeSymbols_freeF (i : I) : exchangeSymbols I k (freeF i) = freeE i := by
  simp [exchangeSymbols, freeF]

/-- Exchanging twice does nothing. -/
theorem exchangeSymbols_exchangeSymbols (x : Free I k) :
    exchangeSymbols I k (exchangeSymbols I k x) = x := by
  refine AlgHom.congr_fun (φ₁ := (exchangeSymbols I k).comp (exchangeSymbols I k))
    (φ₂ := AlgHom.id k _) (FreeAlgebra.hom_ext (funext fun g ↦ ?_)) x
  rcases g with i | i | i <;> simp [exchangeSymbols, freeH, freeE, freeF]

variable [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (d : I → kˣ)

/-- The series `(K - K⁻¹) / (q - q⁻¹)` is odd. -/
theorem kRatio_neg_arg (i : I) (h : A) : kRatio d i (-h) = -kRatio d i h := by
  rw [kRatio, kRatio, neg_neg, ← mul_neg]
  congr 1
  refine PowerSeries.ext fun N ↦ ?_
  simp [divX]

/-- Exchanging the symbols turns each Serre element into the other one. -/
theorem mapAlgHom_serre (g : A →ₐ[k] B) (a : I → I → ℤ) (x : I → A) (i j : I) :
    mapAlgHom g (serre d a (fun l ↦ PowerSeries.C (x l)) i j) =
      serre d a (fun l ↦ PowerSeries.C (g (x l))) i j := by
  simp only [serre, map_sum, map_mul, map_pow, mapAlgHom_scalarSeries]
  simp [mapAlgHom_apply]

/-- The exchanged relators lie among the relators and their negatives. -/
theorem rel_exchangeSymbols {a : I → I → ℤ} {r : PowerSeries (Free I k)} (h : Rel d a r) :
    Rel d a (mapAlgHom (exchangeSymbols I k) r) ∨
      Rel d a (-mapAlgHom (exchangeSymbols I k) r) := by
  have hC : ∀ x : Free I k, mapAlgHom (exchangeSymbols I k) (PowerSeries.C x) =
      PowerSeries.C (exchangeSymbols I k x) := fun x ↦ by simp [mapAlgHom_apply]
  cases h with
  | H_H i j =>
    left
    convert Rel.H_H (a := a) (d := d) i j using 1
    simp [hC]
  | H_E i j =>
    right
    convert Rel.H_F (a := a) (d := d) i j using 1
    rw [hC, ← map_neg]
    congr 1
    simp
    abel
  | H_F i j =>
    right
    convert Rel.H_E (a := a) (d := d) i j using 1
    rw [hC, ← map_neg]
    congr 1
    simp
    abel
  | E_F i j =>
    right
    convert Rel.E_F (a := a) (d := d) j i using 1
    rcases eq_or_ne i j with rfl | hij
    · simp [hC, mapAlgHom_kRatio, kRatio_neg_arg]
      abel
    · simp [hC, hij, hij.symm]
  | serre_E i j hij =>
    left
    convert Rel.serre_F (a := a) (d := d) i j hij using 1
    simp [mapAlgHom_serre]
  | serre_F i j hij =>
    left
    convert Rel.serre_E (a := a) (d := d) i j hij using 1
    simp [mapAlgHom_serre]

/-- A representation composed with the exchange of the symbols. -/
def MatrixRep.exchange {a : I → I → ℤ} {d : I → kˣ} {n : ℕ} (φ : MatrixRep a d n) :
    MatrixRep a d n where
  action := φ.action.comp (exchangeSymbols I k)
  rel r hr := by
    rw [← HAdic.extend_map_right]
    rcases rel_exchangeSymbols d hr with h | h
    · exact φ.rel _ h
    · simpa using φ.rel _ h

/-- The exchanged representation acts by the exchanged symbols. -/
@[simp] theorem MatrixRep.exchange_action_apply {a : I → I → ℤ} {d : I → kˣ} {n : ℕ}
    (φ : MatrixRep a d n) (x : Free I k) :
    φ.exchange.action x = φ.action (exchangeSymbols I k x) := rfl

end Canon.FormalQuantumGroup

end
