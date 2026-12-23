/-
Multilinear forms on a vector space with a weighted basis.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Order
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# The order of a multilinear form for a weighted basis

A multilinear form has order at least `w` if it is zero on vectors of the levels `u j` as soon as
`∑ u j > - w`.  The endomorphism that multiplies the members of the basis by their weights raises
the order of the forms of order zero: it multiplies the values on vectors of total weight zero by
zero.

## Main definitions

* `SatakeTheory.CoarseFunctor.Lambda.derive`: the action of endomorphisms on a form.
* `SatakeTheory.CoarseFunctor.Lambda.formOrderGE`: the forms of order at least `w`.
* `SatakeTheory.CoarseFunctor.Lambda.coordForm`: the products of coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.derive_mem_formOrderGE`
* `SatakeTheory.CoarseFunctor.Lambda.sum_smul_coordForm`
-/

open Module

namespace SatakeTheory.CoarseFunctor.Lambda

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype κ] [DecidableEq κ]

/-- The action of endomorphisms on a multilinear form: the sum over the arguments of the form with
the endomorphism applied to this argument. -/
def derive (β : MultilinearMap K (fun _ : κ => V) K) :
    (V →ₗ[K] V) →ₗ[K] MultilinearMap K (fun _ : κ => V) K :=
  ∑ j, LinearMap.applyₗ β ∘ₗ (MultilinearMap.compLinearMapMultilinear (R := K)
    (M₁ := fun _ : κ => V) (M₁' := fun _ => V) (M₂ := K)).toLinearMap (fun _ => LinearMap.id) j

theorem derive_apply (β : MultilinearMap K (fun _ : κ => V) K) (X : V →ₗ[K] V) (v : κ → V) :
    derive β X v = ∑ j, β (Function.update v j (X (v j))) := by
  rw [derive, LinearMap.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change β (fun i => Function.update (fun _ => LinearMap.id) j X i (v i)) = _
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

variable (b : Basis ι K V) (p : ι → ℤ)

/-- The forms that are zero on vectors of the levels `u j` if `∑ u j > - w`. -/
def formOrderGE (κ : Type*) [Fintype κ] (w : ℤ) :
    Submodule K (MultilinearMap K (fun _ : κ => V) K) where
  carrier := {γ | ∀ (u : κ → ℤ) (v : κ → V), (∀ j, v j ∈ level b p (u j)) →
    0 < w + ∑ j, u j → γ v = 0}
  add_mem' h h' u v hv hu := by rw [add_apply, h u v hv hu, h' u v hv hu, add_zero]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c γ h u v hv hu := by rw [smul_apply, h u v hv hu, smul_zero]

variable {b p}

/-- **The weights raise the order of a form.** -/
theorem derive_mem_formOrderGE {β : MultilinearMap K (fun _ : κ => V) K}
    (hβ : β ∈ formOrderGE b p κ 0) {D : V →ₗ[K] V} (hD : D - weightMap b p ∈ orderGE b p 1) :
    derive β D ∈ formOrderGE b p κ 1 := fun u v hv hu => by
  have h1 : ∀ j, β (Function.update v j (D (v j))) = u j * β v := fun j => by
    have h2 : β (Function.update v j (D (v j) - u j • v j)) = 0 := by
      refine hβ (Function.update u j (u j + 1)) _ (fun i => ?_) ?_
      · by_cases h : i = j
        · subst h
          simpa using apply_sub_mem_level hD (hv i)
        · simpa [h] using hv i
      · rw [zero_add, Finset.sum_update_of_mem (Finset.mem_univ j)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.sdiff_singleton_eq_erase] at hu
        omega
    rw [← Int.cast_smul_eq_zsmul K, MultilinearMap.map_update_sub, MultilinearMap.map_update_smul,
      Function.update_eq_self, sub_eq_zero] at h2
    exact h2
  rw [derive_apply, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_mul, ← Int.cast_sum]
  rcases (Int.add_one_le_iff.2 hu).lt_or_eq with h | h
  · rw [hβ u v hv (by omega), mul_zero]
  · rw [show ∑ j, u j = 0 by omega, Int.cast_zero, zero_mul]

variable (b) in
/-- The product of the coordinates `I j`. -/
noncomputable def coordForm (I : κ → ι) : MultilinearMap K (fun _ : κ => V) K :=
  (MultilinearMap.mkPiAlgebra K κ K).compLinearMap fun j => b.coord (I j)

omit [DecidableEq κ] in
theorem coordForm_apply (I : κ → ι) (v : κ → V) : coordForm b I v = ∏ j, b.repr (v j) (I j) :=
  rfl

/-- A form is a combination of products of coordinates. -/
theorem sum_smul_coordForm [Fintype ι] (γ : MultilinearMap K (fun _ : κ => V) K) :
    ∑ I : κ → ι, γ (fun j => b (I j)) • coordForm b I = γ := by
  classical
  refine Basis.ext_multilinear (fun _ => b) fun J => ?_
  rw [sum_apply, Finset.sum_eq_single J]
  · simp [coordForm_apply]
  · intro I _ hI
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hI
    rw [smul_apply, coordForm_apply, Finset.prod_eq_zero (Finset.mem_univ j),
      smul_zero]
    rw [b.repr_self, Finsupp.single_eq_of_ne hj]
  · simp

omit [DecidableEq κ] in
/-- The order of a form is that of its values on the basis. -/
theorem sum_le_of_mem_formOrderGE {γ : MultilinearMap K (fun _ : κ => V) K} {w : ℤ}
    (hγ : γ ∈ formOrderGE b p κ w) {I : κ → ι} (hI : γ (fun j => b (I j)) ≠ 0) :
    w ≤ -∑ j, p (I j) :=
  not_lt.1 fun h => hI (hγ (fun j => p (I j)) _ (fun j => basis_mem_level _ le_rfl) (by omega))

/-- The order of a form is that of its values on the basis. -/
theorem mem_formOrderGE [Fintype ι] {γ : MultilinearMap K (fun _ : κ => V) K} {w : ℤ}
    (hγ : ∀ I : κ → ι, γ (fun j => b (I j)) ≠ 0 → w ≤ -∑ j, p (I j)) :
    γ ∈ formOrderGE b p κ w := fun u v hv hu => by
  rw [← sum_smul_coordForm (b := b) γ, sum_apply]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [smul_apply, coordForm_apply, smul_eq_mul]
  by_contra hne
  have h1 := hγ I (left_ne_zero_of_mul hne)
  have h2 : ∑ j, u j ≤ ∑ j, p (I j) := Finset.sum_le_sum fun j hj =>
    hv j _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) j hj)
  omega

end SatakeTheory.CoarseFunctor.Lambda
