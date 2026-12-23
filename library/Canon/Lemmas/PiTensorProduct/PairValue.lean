/-
The pairings of a contraction in pairs with products of functionals.
-/
import Canon.Lemmas.PiTensorProduct.PairContraction

/-!
# The values of a contraction in pairs

The pairing of a contraction with a product of functionals is the sum of the pairings of the given
vector with products of functionals, when the contracting forms are sums of products of
functionals, as they are for dual bases.

## Main results

* `PiTensorProduct.dualDistrib_pairContraction`: the sum.
* `PiTensorProduct.dualDistrib_sigmaProd`: the pairings of a product of products.
-/

universe w v

namespace PiTensorProduct

open Module
open scoped TensorProduct

variable {k : Type w} [Field k]

/-- A product over a set with an involution, in pairs and fixed elements. -/
theorem prod_eq_prod_pairs {ι R : Type*} [Fintype ι] [CommMonoid R] (σ : ι → ι) (S : Set ι)
    (hσ : Function.Involutive σ) (hS₀ : ∀ i ∈ S, σ i ≠ i) (hS : ∀ i, σ i ≠ i → (i ∈ S ↔ σ i ∉ S))
    [Fintype S] [Fintype {i // σ i = i}] (g : ι → R) :
    ∏ i, g i = (∏ s : S, g s.1 * g (σ s.1)) * ∏ t : {i // σ i = i}, g t.1 := by
  let e : (S ⊕ S) ⊕ {i // σ i = i} → ι :=
    Sum.elim (Sum.elim (fun s => s.1) fun s => σ s.1) fun t => t.1
  have hne : ∀ s t : S, s.1 ≠ σ t.1 := fun s t h => (hS t.1 (hS₀ t.1 t.2)).1 t.2 (h ▸ s.2)
  have hfix : ∀ (s : S) (t : {i // σ i = i}), s.1 ≠ t.1 ∧ σ s.1 ≠ t.1 := fun s t =>
    ⟨fun h => hS₀ s.1 s.2 (h ▸ t.2), fun h => hS₀ s.1 s.2 (by rw [← hσ s.1, h, t.2, t.2])⟩
  have he : Function.Bijective e := by
    refine ⟨?_, fun i => ?_⟩
    · rintro ((s | s) | s) ((t | t) | t) h
      · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext h)
      · exact absurd h (hne s t)
      · exact absurd h (hfix s t).1
      · exact absurd h.symm (hne t s)
      · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (hσ.injective h))
      · exact absurd h (hfix s t).2
      · exact absurd h.symm (hfix t s).1
      · exact absurd h.symm (hfix t s).2
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases hi : σ i = i
      · exact ⟨.inr ⟨i, hi⟩, rfl⟩
      · by_cases hS' : i ∈ S
        · exact ⟨.inl (.inl ⟨i, hS'⟩), rfl⟩
        · exact ⟨.inl (.inr ⟨σ i, not_not.1 (mt (hS i hi).2 hS')⟩), hσ i⟩
  rw [← Fintype.prod_equiv (Equiv.ofBijective e he) (fun i => g (e i)) g fun i => rfl,
    Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rfl

/-- The pairing of a renumbered vector with a product of functionals. -/
theorem dualDistrib_reindex {ι κ : Type*} [Finite ι] [Finite κ] {V : ι → Type v}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (e : ι ≃ κ) (φ : ∀ t, Dual k (V (e.symm t)))
    (φ' : ∀ i, Dual k (V i)) (h : ∀ t, φ t = φ' (e.symm t)) (z : ⨂[k] i, V i) :
    dualDistrib (⨂ₜ[k] t, φ t) (reindex k V e z) = dualDistrib (⨂ₜ[k] i, φ' i) z := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain rfl : φ = fun t => φ' (e.symm t) := funext h
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    rw [map_smul, map_smul, map_smul, reindex_tprod, dualDistrib_apply, dualDistrib_apply]
    exact congrArg _ (Fintype.prod_equiv e.symm _ (fun i => φ' i (u i)) fun t => rfl)
  | add z z' hz hz' => simp only [map_add, hz, hz']

section Contraction

variable {ι : Type*} [Finite ι] {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (σ : ι → ι) (S : Set ι) (hσ : Function.Involutive σ) (hS₀ : ∀ i ∈ S, σ i ≠ i)
  (hS : ∀ i, σ i ≠ i → (i ∈ S ↔ σ i ∉ S)) (B : ∀ s : S, V s →ₗ[k] V (σ s) →ₗ[k] k)

/-- The pairing of a contraction with a product of functionals, when every contracting form is a
weighted sum of products of functionals. -/
theorem dualDistrib_pairContraction {T : Type*} [Fintype T] [DecidableEq T] (e : T ≃ S)
    {J : T → Type*} [∀ t, Fintype (J t)] (w : ∀ t, J t → k)
    (Φ : (∀ t, J t) → ∀ i, Dual k (V i)) (φ : ∀ t : {i // σ i = i}, Dual k (V t.1))
    (F : ∀ t, J t → Dual k (V (e t))) (G : ∀ t, J t → Dual k (V (σ (e t))))
    (hB : ∀ t u v, B (e t) u v = ∑ a, w t a * (F t a u * G t a v))
    (hφ : ∀ a (t : {i // σ i = i}), Φ a t.1 = φ t) (hF : ∀ a t, Φ a (e t).1 = F t (a t))
    (hG : ∀ a t, Φ a (σ (e t).1) = G t (a t)) (x : ⨂[k] i, V i) :
    dualDistrib (⨂ₜ[k] t, φ t) (pairContraction σ S hσ hS₀ hS B x) =
      ∑ a, (∏ t, w t (a t)) * dualDistrib (⨂ₜ[k] i, Φ a i) x := by
  have := Fintype.ofFinite ι
  have : Fintype {i // σ i = i} := Fintype.ofFinite _
  have : Fintype S := Fintype.ofEquiv T e
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    rw [map_smul, map_smul, pairContraction_tprod, map_smul, dualDistrib_apply,
      finprod_eq_prod_of_fintype, smul_eq_mul, ← e.prod_comp]
    simp only [hB, map_smul, smul_eq_mul, dualDistrib_apply]
    rw [Finset.prod_univ_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr (by simp [Fintype.piFinset_univ]) fun a _ => ?_
    rw [prod_eq_prod_pairs σ S hσ hS₀ hS fun i => Φ a i (u i), ← e.prod_comp]
    simp only [hφ, hF, hG, Finset.prod_mul_distrib]
    ring
  | add a b ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]

end Contraction

section Sigma

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ p, Finite (κ p)] {V : (Σ p, κ p) → Type v}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

/-- The pairing of a product of products with a product of functionals. -/
theorem dualDistrib_sigmaProd (x : ∀ p, ⨂[k] f : κ p, V ⟨p, f⟩) (φ : ∀ i, Dual k (V i)) :
    dualDistrib (⨂ₜ[k] i, φ i) (sigmaProd x) =
      ∏ p, dualDistrib (⨂ₜ[k] f : κ p, φ ⟨p, f⟩) (x p) :=
  ofPairing_spec _ _

end Sigma

end PiTensorProduct
