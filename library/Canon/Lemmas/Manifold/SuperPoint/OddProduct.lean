import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
# Products of anticommuting elements

For a family of pairwise anticommuting elements of a real algebra, a product of linear
combinations with commuting coefficients expands over all index sequences, permuting an index
sequence multiplies the product by the sign, and so a combination whose coefficients have
vanishing alternating sums is zero.

## Main results

* `List.prod_ofFn_sum_mul`: the expansion.
* `List.sum_prod_ofFn_mul_eq_zero`: the vanishing.
-/

namespace List

variable {A : Type*} [Ring A] [Algebra ℝ A] {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]

omit [Algebra ℝ A] in
/-- An element commuting with the factors commutes with a product along a tuple. -/
theorem commute_prod_ofFn {k : ℕ} {a : A} {d : Fin k → A} (h : ∀ i, Commute a (d i)) :
    Commute a (List.ofFn d).prod := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact h i

omit [Algebra ℝ A] in
/-- A product of linear combinations, the coefficients coming from a commutative ring by a
homomorphism commuting with the elements, expands over all index sequences. -/
theorem prod_ofFn_sum_mul (φ : R →+* A) (δ : ι → A) (h : ∀ r i, Commute (φ r) (δ i)) :
    ∀ {k : ℕ} (c : Fin k → ι → R), (List.ofFn fun a => ∑ i, δ i * φ (c a i)).prod =
      ∑ J : Fin k → ι, (List.ofFn fun a => δ (J a)).prod * φ (∏ a, c a (J a))
  | 0, c => by simp
  | k + 1, c => by
    have ih := prod_ofFn_sum_mul φ δ h fun a => c a.succ
    rw [List.ofFn_succ, List.prod_cons, ih, Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun J _ => ?_
    have h1 : ((List.ofFn fun a : Fin (k + 1) => δ (Fin.cons (α := fun _ => ι) i J a)).prod) =
        δ i * (List.ofFn fun a => δ (J a)).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      simp
    have h2 : (∏ a : Fin (k + 1), c a (Fin.cons (α := fun _ => ι) i J a)) =
        c 0 i * ∏ a, c a.succ (J a) := by
      rw [Fin.prod_univ_succ]
      simp
    show _ = (List.ofFn fun a => δ (Fin.cons (α := fun _ => ι) i J a)).prod *
      φ (∏ a, c a (Fin.cons (α := fun _ => ι) i J a))
    rw [h1, h2, map_mul, mul_assoc (δ i), ← mul_assoc (φ _),
      (commute_prod_ofFn fun a => h (c 0 i) (J a)).eq]
    simp only [mul_assoc]

/-- Permuting the indices of a product of pairwise anticommuting elements multiplies it by the
sign. -/
theorem prod_ofFn_comp_perm [DecidableEq ι] (δ : ι → A) (h : ∀ i j, δ i * δ j = -(δ j * δ i))
    {k : ℕ} (J : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    (List.ofFn fun a => δ (J (σ a))).prod =
      Equiv.Perm.sign σ • (List.ofFn fun a => δ (J a)).prod := by
  let L : (ι → ℝ) →ₗ[ℝ] A := Fintype.linearCombination ℝ δ
  have hsq : ∀ w, L w * L w = 0 := fun w => by
    have e : L w * L w = -(L w * L w) := by
      simp only [L, Fintype.linearCombination_apply, Finset.sum_mul_sum, smul_mul_smul_comm]
      conv_rhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib, ← smul_neg]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (w j) (w i), ← h]
    have e2 : (2 : ℝ) • (L w * L w) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 e
    exact (smul_eq_zero.1 e2).resolve_left two_ne_zero
  let Ψ := ExteriorAlgebra.lift ℝ (A := A) ⟨L, hsq⟩
  have hL : ∀ i, L (Pi.single i 1) = δ i := fun i => by
    simp [L, Fintype.linearCombination_apply_single]
  have key : ∀ K : Fin k → ι, (List.ofFn fun a => δ (K a)).prod =
      Ψ (ExteriorAlgebra.ιMulti ℝ k fun a => Pi.single (K a) 1) := fun K => by
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun a => ?_)
    rw [Function.comp_apply, ExteriorAlgebra.lift_ι_apply]
    exact (hL _).symm
  rw [key, key]
  have h1 := (ExteriorAlgebra.ιMulti ℝ k).map_perm (fun a => (Pi.single (J a) 1 : ι → ℝ)) σ
  rw [show (fun a => (Pi.single (J (σ a)) 1 : ι → ℝ)) =
    (fun a => (Pi.single (J a) 1 : ι → ℝ)) ∘ σ from rfl, h1]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

/-- A combination of products of pairwise anticommuting elements is zero when the alternating
sums of its coefficients are. -/
theorem sum_prod_ofFn_mul_eq_zero [DecidableEq ι] (δ : ι → A)
    (h : ∀ i j, δ i * δ j = -(δ j * δ i)) {k : ℕ} (c : (Fin k → ι) → A)
    (hc : ∀ J, ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • c (J ∘ σ) = 0) :
    ∑ J, (List.ofFn fun a => δ (J a)).prod * c J = 0 := by
  set S := ∑ J, (List.ofFn fun a => δ (J a)).prod * c J with hS
  have hp : ∀ σ : Equiv.Perm (Fin k),
      S = ∑ J, (List.ofFn fun a => δ (J a)).prod * (Equiv.Perm.sign σ • c (J ∘ σ)) := fun σ => by
    rw [hS]
    refine (Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl ι)).symm _ _ fun J => ?_).symm
    show _ = (List.ofFn fun a => δ ((J ∘ σ) a)).prod * c (J ∘ σ)
    rw [show (List.ofFn fun a => δ ((J ∘ σ) a)).prod =
      (List.ofFn fun a => δ (J (σ a))).prod from rfl, prod_ofFn_comp_perm δ h, smul_mul_assoc,
      mul_smul_comm]
  have h0 : ∑ _σ : Equiv.Perm (Fin k), S = 0 := by
    rw [Finset.sum_congr rfl fun σ _ => hp σ, Finset.sum_comm]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [← Finset.mul_sum, hc J, mul_zero]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at h0
  exact h0.resolve_left (by exact_mod_cast Fintype.card_ne_zero)

end List
