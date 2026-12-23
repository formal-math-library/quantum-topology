import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Solutions
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The surgered matrix at one

At one the relations make all colours of a component equal and each longitude becomes the framing
times the colour of its component, so the determinant of the surgered matrix is the product of the
framings.

## Main results

* `Canon.det_eq_prod_mul_det`
* `Canon.LinkDiagram.eval₂_det_surgeredMatrix`
-/

noncomputable section

open scoped LaurentPolynomial Matrix
open LaurentPolynomial (T eval₂)
open Function Finset

namespace Canon

/-- A matrix whose rows in a set are combinations of the rows of another, with coefficient zero at
the other rows of the set, the remaining rows unchanged. -/
theorem det_eq_prod_mul_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (E A : Matrix n n R) (s : Finset n) (c : n → n → R) (hA : ∀ i ∉ s, A i = E i)
    (hrow : ∀ i ∈ s, A i = ∑ k, c i k • E k) (hc : ∀ i ∈ s, ∀ k ∈ s, k ≠ i → c i k = 0) :
    A.det = (∏ i ∈ s, c i i) * E.det := by
  induction s using Finset.induction_on generalizing A with
  | empty => rw [prod_empty, one_mul, show A = E from funext fun i => hA i (notMem_empty i)]
  | insert a s ha ih =>
    set A' := A.updateRow a (E a) with hA'
    have hA'ne : ∀ i, i ≠ a → A' i = A i := fun i hi => Matrix.updateRow_ne hi
    have h' := ih A' (fun i hi => by
        rcases eq_or_ne i a with rfl | hia
        · rw [hA', Matrix.updateRow_self]
        · rw [hA'ne i hia, hA i (by simp [hi, hia])])
      (fun i hi => by
        rw [hA'ne i fun e => ha (e ▸ hi)]
        exact hrow i (mem_insert_of_mem hi))
      fun i hi k hk hne => hc i (mem_insert_of_mem hi) k (mem_insert_of_mem hk) hne
    have hAeq : A = A'.updateRow a (∑ k, c a k • A' k) := by
      rw [hA', Matrix.updateRow_idem]
      conv_lhs => rw [← Matrix.updateRow_eq_self A a]
      refine congrArg (A.updateRow a) ((hrow a (mem_insert_self a s)).trans ?_)
      refine sum_congr rfl fun k _ => ?_
      rcases eq_or_ne k a with rfl | hka
      · rw [Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hka]
        by_cases hk : k ∈ s
        · rw [hc a (mem_insert_self a s) k (mem_insert_of_mem hk) hka, zero_smul, zero_smul]
        · rw [hA k (by simp [hk, hka])]
    rw [hAeq, Matrix.det_updateRow_sum, h', smul_eq_mul, prod_insert ha, mul_assoc]

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The relations at one, with the colour at one visit of each component zero. -/
def cycleMatrix (b : D.Component → Fin D.numCrossings × Bool) :
    Matrix (Fin D.numCrossings × Bool) (Fin D.numCrossings × Bool) ℤ :=
  Matrix.of fun w => if b (D.componentAt w) = w then Pi.single w 1
    else Pi.single w 1 - Pi.single (D.nextVisit.symm w) 1

variable {D} {b : D.Component → Fin D.numCrossings × Bool}
  (hb : ∀ v, D.componentAt (b (D.componentAt v)) = D.componentAt v)
include hb

/-- The relations at one are unipotent along each component. -/
theorem det_cycleMatrix : (D.cycleMatrix b).det = 1 := by
  classical
  have hr : ∀ w, ∃ n, D.nextVisit^[n] (b (D.componentAt w)) = w := fun w =>
    D.exists_iterate_nextVisit (hb w)
  let r : Fin D.numCrossings × Bool → ℕ := fun w => Nat.find (hr w)
  have hdec : ∀ w, b (D.componentAt w) ≠ w → r (D.nextVisit.symm w) < r w := fun w hw => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (n := r w) fun h0 => hw (by
      simpa [r, h0] using Nat.find_spec (hr w))
    have hspec := Nat.find_spec (hr w)
    rw [show Nat.find (hr w) = m + 1 from hm, iterate_succ_apply'] at hspec
    have hle : r (D.nextVisit.symm w) ≤ m := Nat.find_le (by
      rw [componentAt_symm_nextVisit, Equiv.eq_symm_apply]; exact hspec)
    omega
  have hrow : ∀ i j, r i ≤ r j → D.cycleMatrix b i j = if i = j then 1 else 0 := by
    intro i j hij
    by_cases hi : b (D.componentAt i) = i
    · simp only [cycleMatrix, Matrix.of_apply, if_pos hi, Pi.single_apply]
      simp [eq_comm]
    · have hne : j ≠ D.nextVisit.symm i := fun e => by
        have := hdec i hi
        rw [← e] at this
        omega
      simp only [cycleMatrix, Matrix.of_apply, if_neg hi, Pi.sub_apply, Pi.single_apply, if_neg hne,
        sub_zero]
      simp [eq_comm]
  have htri : (D.cycleMatrix b).BlockTriangular (OrderDual.toDual ∘ r) := fun i j h => by
    have h' : r i < r j := h
    rw [hrow i j h'.le, if_neg fun e => h'.ne (congrArg r e)]
  rw [htri.det]
  refine prod_eq_one fun a _ => ?_
  rw [show (D.cycleMatrix b).toSquareBlock (OrderDual.toDual ∘ r) a = 1 from ?_, Matrix.det_one]
  ext ⟨i, hi⟩ ⟨j, hj⟩
  have hij : r i = r j := OrderDual.toDual.injective (hi.trans hj.symm)
  rw [Matrix.toSquareBlock_def, Matrix.of_apply, hrow i j hij.le, Matrix.one_apply]
  simp [Subtype.ext_iff]

omit hb in
/-- The colours of one component at one, summed: the longitude has the framing at its own. -/
theorem sum_eval₂_longitudeRow {K : D.Component} (f : D.Component → ℤ)
    (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0) {v : Fin D.numCrossings × Bool}
    (hv : D.componentAt v ≠ K) (d : D.Component) :
    ∑ u ∈ univ.filter (fun u => D.componentAt u = d),
        eval₂ (RingHom.id ℤ) (1 : ℤˣ) (D.longitudeRow K f v u) =
      if D.componentAt v = d then f d else 0 := by
  have hcoeff : ∀ w, eval₂ (RingHom.id ℤ) (1 : ℤˣ) (D.upperCoeff K w) = D.longitudeExponent w :=
    fun w => by
    simp only [upperCoeff, longitudeExponent, sign]
    split_ifs <;> simp
  have hsingle : ∀ a, ∑ u ∈ univ.filter (fun u => D.componentAt u = d),
      (Pi.single a 1 : Fin D.numCrossings × Bool → ℤ) u = if D.componentAt a = d then 1 else 0 :=
    fun a => by simp
  have hrow : ∀ u, eval₂ (RingHom.id ℤ) (1 : ℤˣ) (D.longitudeRow K f v u) =
      (f (D.componentAt v) - D.selfWrithe (D.componentAt v)) *
          (Pi.single v 1 : Fin D.numCrossings × Bool → ℤ) u +
        ∑ i ∈ range (minimalPeriod D.nextVisit v), D.longitudeExponent (D.nextVisit^[i + 1] v) *
          (Pi.single (D.upperStart (D.nextVisit^[i + 1] v).1) 1 :
            Fin D.numCrossings × Bool → ℤ) u := fun u => by
    rw [longitudeRow, framedLongitude_visitColouring hlk _ f hv, degreeColour_left]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, zsmul_eq_mul,
      smul_eq_mul, Pi.mul_apply, Pi.intCast_apply, map_mul, map_intCast, hcoeff,
      LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, one_mul, Int.cast_id, Pi.single_apply,
      apply_ite (eval₂ _ _), map_one, map_zero]
  simp only [hrow, sum_add_distrib]
  rw [sum_comm]
  simp only [← mul_sum, hsingle, componentAt_upperStart]
  rw [← sum_image
      (f := fun w => D.longitudeExponent w * if D.componentAt (w.1, true) = d then (1 : ℤ) else 0)
      (D.injOn_iterate_nextVisit v), D.image_iterate_nextVisit v,
    sum_filter, Fintype.sum_prod_type]
  have hunder : ∑ c : Fin D.numCrossings, ∑ y : Bool,
      (if D.componentAt (c, y) = D.componentAt v then
        D.longitudeExponent (c, y) * (if D.componentAt (c, true) = d then (1 : ℤ) else 0) else 0) =
      D.underMatrix (D.componentAt v) d := by
    refine sum_congr rfl fun c _ => ?_
    simp [longitudeExponent, ← ite_and]
  rw [hunder]
  split_ifs with h
  · rw [← h, underMatrix, selfWrithe, sum_filter]
    ring
  · rw [hlk _ _ h]
    ring

/-- At one the determinant of the surgered matrix is the product of the framings of the components
that are not cut. -/
theorem eval₂_det_surgeredMatrix {K : D.Component} (f : D.Component → ℤ)
    (hlk : ∀ i j, i ≠ j → D.underMatrix i j = 0) {S : Finset D.Component} (hK : K ∈ S) :
    eval₂ (RingHom.id ℤ) (1 : ℤˣ) (D.surgeredMatrix K f b S).det =
      ∏ w ∈ univ.filter (fun w => b (D.componentAt w) = w ∧ D.componentAt w ∉ S),
        f (D.componentAt w) := by
  set ev := eval₂ (RingHom.id ℤ) (1 : ℤˣ) with hev
  set E := D.cycleMatrix b
  have hE : E.det = 1 := det_cycleMatrix hb
  set s := univ.filter (fun w => b (D.componentAt w) = w ∧ D.componentAt w ∉ S)
  let c : (Fin D.numCrossings × Bool) → (Fin D.numCrossings × Bool) → ℤ := fun i =>
    (fun u => ev (D.longitudeRow K f i u)) ᵥ* E⁻¹
  have hci : ∀ i, c i ᵥ* E = fun u => ev (D.longitudeRow K f i u) := fun i => by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul E (hE ▸ isUnit_one), Matrix.vecMul_one]
  have hcoef : ∀ i ∈ s, ∀ k ∈ s, c i k = if i = k then f (D.componentAt i) else 0 := by
    intro i hi k hk
    simp only [s, mem_filter, mem_univ, true_and] at hi hk
    let χ : Fin D.numCrossings × Bool → ℤ :=
      fun u => if D.componentAt u = D.componentAt k then 1 else 0
    have hχ : E *ᵥ χ = Pi.single k 1 := funext fun w => by
      show (if b (D.componentAt w) = w then Pi.single w 1
        else Pi.single w 1 - Pi.single (D.nextVisit.symm w) 1) ⬝ᵥ χ = _
      by_cases hw : b (D.componentAt w) = w
      · rw [if_pos hw, single_dotProduct, one_mul, Pi.single_apply]
        exact if_congr ⟨fun e => by rw [← hw, e, hk.1], fun e => e ▸ rfl⟩ rfl rfl
      · rw [if_neg hw, sub_dotProduct, single_dotProduct, single_dotProduct,
          Pi.single_eq_of_ne (show w ≠ k from fun e => hw (e ▸ hk.1))]
        simp [χ, componentAt_symm_nextVisit]
    have h := Matrix.dotProduct_mulVec (c i) E χ
    rw [hχ, hci, dotProduct_single, mul_one] at h
    rw [h]
    simp only [dotProduct, χ, mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [hev, sum_eval₂_longitudeRow f hlk (fun e : D.componentAt i = K => hi.2 (e ▸ hK))]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg hik, if_neg fun e => hik (by rw [← hi.1, e, hk.1])]
  rw [RingHom.map_det, det_eq_prod_mul_det E _ s c ?_ ?_ ?_, hE, mul_one]
  · exact prod_congr rfl fun i hi => by rw [hcoef i hi i hi, if_pos rfl]
  · intro i hi
    simp only [s, mem_filter, mem_univ, true_and, not_and, not_not] at hi
    funext u
    show ev (D.surgeredMatrix K f b S i u) = D.cycleMatrix b i u
    by_cases hbi : b (D.componentAt i) = i
    · rw [D.surgeredMatrix_apply_of_mem K f b S hbi (hi hbi)]
      simp [hev, cycleMatrix, hbi, Pi.single_apply, apply_ite (eval₂ _ _)]
    · rw [D.surgeredMatrix_apply_of_ne K f b S hbi, relationRow_eq]
      simp [hev, cycleMatrix, hbi, Pi.single_apply, apply_ite (eval₂ _ _)]
  · intro i hi
    simp only [s, mem_filter, mem_univ, true_and] at hi
    rw [← Matrix.vecMul_eq_sum, hci]
    funext u
    show ev (D.surgeredMatrix K f b S i u) = ev (D.longitudeRow K f i u)
    rw [D.surgeredMatrix_apply_of_notMem K f b S hi.1 hi.2]
  · intro i hi k hk hne
    rw [hcoef i hi k hk, if_neg hne.symm]

end LinkDiagram

end Canon
