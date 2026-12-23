/-
Multiplication of a form by a coordinate covector.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Fock
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FormBasic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The product with a coordinate covector

The product of `dx_a` with a form is the wedge operator of `HodgeRiemann.Coord`: at the monomial
of a set not containing `a` it puts `a` in its place, with the sign of that move.

## Main results

* `HodgeRiemann.Form.basis_eq_prod`: the basis vectors are ordered products.
* `HodgeRiemann.Form.coordForm_mul_eq_wedgeOne`: `dx_a * f = wedgeOne a f`.
-/

open Finset Module

noncomputable section

namespace HodgeRiemann

namespace Form

variable {R M σ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder σ]
  (b : Basis σ R M)

/-- A basis vector of the exterior algebra is the product of the vectors in increasing order. -/
theorem basis_eq_prod (s : Finset σ) :
    b.ExteriorAlgebra s = (s.sort.map fun a => ExteriorAlgebra.ι R (b a)).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (n := #(s)) rfl, ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_apply]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, Set.powersetCard.ofCard]
  exact congrArg b (Finset.orderEmbOfFin_apply _ _ _)

/-- The product of a basis vector of degree one with a basis vector. -/
theorem ι_mul_basis (s : Finset σ) (a : σ) :
    ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra s =
      if a ∈ s then 0 else Coord.placeSign a s • b.ExteriorAlgebra (insert a s) := by
  induction s using Finset.induction_on_min generalizing a with
  | empty => simp [basis_eq_prod, Coord.placeSign]
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => lt_irrefl m (hm m h)
    have hcons : ∀ x (t : Finset σ), (∀ y ∈ t, x < y) → x ∉ t →
        b.ExteriorAlgebra (insert x t) = ExteriorAlgebra.ι R (b x) * b.ExteriorAlgebra t :=
      fun x t hx hxt => by
        rw [basis_eq_prod, basis_eq_prod,
          Finset.sort_insert (r := fun u v => u ≤ v) (fun y hy => (hx y hy).le) hxt,
          List.map_cons, List.prod_cons]
    rw [hcons m s hm hms]
    rcases lt_trichotomy a m with h | rfl | h
    · have has : ∀ y ∈ insert m s, a < y := by
        simp only [mem_insert, forall_eq_or_imp]
        exact ⟨h, fun y hy => h.trans (hm y hy)⟩
      have hns : a ∉ insert m s := fun ha => lt_irrefl a (has a ha)
      have hsign : Coord.placeSign a (insert m s) = 1 := by
        rw [Coord.placeSign, filter_false_of_mem fun y hy => (has y hy).not_gt, card_empty,
          pow_zero]
      rw [if_neg hns, hsign, one_smul, hcons a _ has hns, hcons m s hm hms]
    · rw [if_pos (mem_insert_self a s), ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hanti : ExteriorAlgebra.ι R (b a) * ExteriorAlgebra.ι R (b m) =
          -(ExteriorAlgebra.ι R (b m) * ExteriorAlgebra.ι R (b a)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [← mul_assoc, hanti, neg_mul, mul_assoc, ih a]
      by_cases has : a ∈ s
      · rw [if_pos has, if_pos (mem_insert_of_mem has), mul_zero, neg_zero]
      · have hns : a ∉ insert m s := by simp [has, h.ne']
        rw [if_neg has, if_neg hns, Coord.placeSign_insert hms, if_pos h, neg_one_mul, neg_smul,
          mul_smul_comm, Finset.insert_comm a m]
        rw [hcons m (insert a s) (by simpa [h] using hm) (by simp [hms, h.ne])]

variable {d : ℕ}

theorem exteriorEquiv_basis (s : Finset (Coord d)) :
    exteriorEquiv d ((Pi.basisFun ℝ (Coord d)).ExteriorAlgebra s) = monomial s :=
  ((exteriorEquiv d).symm_apply_eq.1 (exteriorEquiv_symm_monomial s)).symm

omit [AddCommGroup M] [Module R M] in
/-- The wedge operator on the indicator of a set. -/
theorem wedgeOne_single (a : σ) (s : Finset σ) :
    Coord.wedgeOne ℝ a (Pi.single s (1 : ℝ)) =
      if a ∈ s then 0 else Coord.placeSign a s • Pi.single (insert a s) (1 : ℝ) := by
  funext t
  rw [Coord.wedgeOne_apply]
  by_cases has : a ∈ s
  · rw [if_pos has, Pi.zero_apply]
    split_ifs with hat
    · rw [Pi.single_eq_of_ne fun h : t.erase a = s => notMem_erase a t (h ▸ has), smul_zero]
    · rfl
  · rw [if_neg has, Pi.smul_apply]
    by_cases hat : a ∈ t
    · rw [if_pos hat]
      by_cases he : t = insert a s
      · subst he
        rw [erase_insert has, Pi.single_eq_same, Pi.single_eq_same, Coord.placeSign_insert has,
          if_neg (lt_irrefl a), one_mul]
      · rw [Pi.single_eq_of_ne fun h : t.erase a = s => he (by rw [← h, insert_erase hat]),
          Pi.single_eq_of_ne he, smul_zero, smul_zero]
    · rw [if_neg hat, Pi.single_eq_of_ne fun h : t = insert a s => hat (h ▸ mem_insert_self a s),
        smul_zero]

/-- The product with a coordinate covector is the wedge operator. -/
theorem coordForm_mul_eq_wedgeOne (a : Coord d) (f : Form d) :
    coordForm a * f = Coord.wedgeOne ℝ a f := by
  let lhs : Form d →ₗ[ℝ] Form d := LinearMap.mulLeft ℝ (coordForm a)
  let rhs : Form d →ₗ[ℝ] Form d := Coord.wedgeOne ℝ a
  suffices lhs = rhs from LinearMap.congr_fun this f
  refine ((Pi.basisFun ℝ (Coord d)).ExteriorAlgebra.map (exteriorEquiv d)).ext fun s => ?_
  rw [Basis.map_apply, exteriorEquiv_basis]
  change coordForm a * monomial s = Coord.wedgeOne ℝ a (Pi.single s (1 : ℝ))
  have ha : coordForm a = exteriorEquiv d (ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Coord d) a)) := by
    rw [coordForm, ← exteriorEquiv_basis, basis_eq_prod]
    simp
  rw [ha, ← exteriorEquiv_basis s, mul_def, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, ι_mul_basis, wedgeOne_single]
  split_ifs
  · exact map_zero _
  · rw [map_zsmul, exteriorEquiv_basis]
    rfl

end Form

end HodgeRiemann
