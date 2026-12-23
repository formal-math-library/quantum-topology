import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Elements with integral spectrum

Let `θ` be an element of a ring `A`. The elements of a module that are killed by a product of
elements `θ - d`, for integers `d` of a given set, form a subgroup. If it is everything for the
integers other than `d`, then `θ - d` acts bijectively.

## Main definitions

* `DerivedCategory.rootProduct`: the products of the `θ - d`.
* `DerivedCategory.rootTorsion`: the elements killed by a product.

## Main results

* `DerivedCategory.bijective_smul_of_rootTorsion`
-/

namespace DerivedCategory

variable {A : Type*} [Ring A]

/-- The product of the elements `θ - d`, for `d` in a list of integers. -/
def rootProduct (θ : A) (s : List ℤ) : A := (s.map fun d : ℤ => θ - d).prod

theorem rootProduct_nil (θ : A) : rootProduct θ [] = 1 := rfl

theorem rootProduct_cons (θ : A) (d : ℤ) (s : List ℤ) :
    rootProduct θ (d :: s) = (θ - d) * rootProduct θ s := List.prod_cons

theorem rootProduct_append (θ : A) (s t : List ℤ) :
    rootProduct θ (s ++ t) = rootProduct θ s * rootProduct θ t := by
  rw [rootProduct, List.map_append, List.prod_append]
  rfl

theorem commute_rootProduct (θ : A) (s t : List ℤ) :
    Commute (rootProduct θ s) (rootProduct θ t) := by
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hy
  exact ((Commute.refl θ).sub_right (Int.commute_cast θ e)).sub_left
    ((Int.cast_commute d θ).sub_right (Int.cast_commute d (e : A)))

variable (θ : A) (P : Set ℤ) (M : Type*) [AddCommGroup M] [Module A M]

/-- The elements killed by a product of elements `θ - d` for integers `d` of a set. -/
def rootTorsion : AddSubgroup M where
  carrier := {m | ∃ s : List ℤ, (∀ d ∈ s, d ∈ P) ∧ rootProduct θ s • m = 0}
  zero_mem' := ⟨[], by simp, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s ++ t, fun d hd => (List.mem_append.1 hd).elim (hs d) (ht d), ?_⟩
    have h : rootProduct θ (s ++ t) • a = 0 := by
      rw [rootProduct_append, (commute_rootProduct θ s t).eq, mul_smul, ha, smul_zero]
    rw [smul_add, h, rootProduct_append, mul_smul, hb, smul_zero, add_zero]
  neg_mem' := by
    rintro a ⟨s, hs, ha⟩
    exact ⟨s, hs, by rw [smul_neg, ha, neg_zero]⟩

variable {θ P M}

theorem mem_rootTorsion {m : M} : m ∈ rootTorsion θ P M ↔
    ∃ s : List ℤ, (∀ d ∈ s, d ∈ P) ∧ rootProduct θ s • m = 0 := Iff.rfl

theorem mem_rootTorsion_of_sub_smul {d : ℤ} (hd : d ∈ P) {m : M}
    (h : (θ - d) • m ∈ rootTorsion θ P M) : m ∈ rootTorsion θ P M := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s ++ [d], fun e he => (List.mem_append.1 he).elim (hs e) fun h => ?_, ?_⟩
  · rwa [List.mem_singleton.1 h]
  · rwa [rootProduct_append, rootProduct_cons, rootProduct_nil, mul_one, mul_smul]

/-- Where all eigenvalues are different from `d`, the element `θ - d` acts bijectively. -/
theorem bijective_smul_of_rootTorsion (k : Type*) [Field k] [CharZero k] [Algebra k A] {d : ℤ}
    (h : ∀ m : M, m ∈ rootTorsion θ {d}ᶜ M) : Function.Bijective fun m : M => (θ - d) • m := by
  have hc {Q : AddSubgroup M} (hQ : ∀ c : k, ∀ m ∈ Q, algebraMap k A c • m ∈ Q) {e : ℤ}
      (he : e ≠ d) {u : M} (h₁ : (θ - d) • u ∈ Q) (h₂ : (θ - e) • u ∈ Q) : u ∈ Q := by
    have hk : ((e - d : ℤ) : k) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 he)
    have := hQ ((e - d : ℤ) : k)⁻¹ _ (Q.sub_mem h₁ h₂)
    rwa [← sub_smul, sub_sub_sub_cancel_left, ← Int.cast_sub, ← map_intCast (algebraMap k A),
      smul_smul, ← map_mul, inv_mul_cancel₀ hk, map_one, one_smul] at this
  have hd (s : List ℤ) : Commute (θ - d) (rootProduct θ s) := by
    simpa [rootProduct_cons, rootProduct_nil] using commute_rootProduct θ [d] s
  let T : M →+ M := DistribSMul.toAddMonoidHom M (θ - d)
  refine ⟨(injective_iff_map_eq_zero T).2 fun v (hv : (θ - d) • v = 0) => ?_, fun v => ?_⟩
  · obtain ⟨s, hs, hsv⟩ := h v
    induction s with
    | nil => rwa [rootProduct_nil, one_smul] at hsv
    | cons e s ih =>
      refine ih (fun f hf => hs f (List.mem_cons_of_mem e hf)) (hc (Q := ⊥) ?_
        (hs e List.mem_cons_self) ?_ ?_)
      · rintro c m rfl
        exact smul_zero _
      · rw [← mul_smul, (hd s).eq, mul_smul, hv, smul_zero]
        exact zero_mem _
      · rw [← mul_smul, ← rootProduct_cons, hsv]
        exact zero_mem _
  · obtain ⟨s, hs, hsv⟩ := h v
    replace hsv : rootProduct θ s • v ∈ T.range := hsv ▸ zero_mem _
    induction s with
    | nil => rwa [rootProduct_nil, one_smul] at hsv
    | cons e s ih =>
      refine ih (fun f hf => hs f (List.mem_cons_of_mem e hf)) (hc ?_ (hs e List.mem_cons_self)
        ⟨_, rfl⟩ ?_)
      · rintro c _ ⟨m, rfl⟩
        refine ⟨algebraMap k A c • m, ?_⟩
        change (θ - d) • algebraMap k A c • m = algebraMap k A c • (θ - d) • m
        rw [← mul_smul, ← Algebra.commutes, mul_smul]
      · rwa [← mul_smul, ← rootProduct_cons]

end DerivedCategory
