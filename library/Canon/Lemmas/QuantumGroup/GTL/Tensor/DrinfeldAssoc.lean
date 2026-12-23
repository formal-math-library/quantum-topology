/-
Shifts, pole bounds and associativity for the Drinfeld tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Drinfeld

/-!
# Properties of the Drinfeld tensor product of current data

The tensor product of current data does not depend on the bounds of the poles, commutes with
shifts and with maps of algebras, and is associative.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

variable {I : Type*} {A : Type*} [Ring A] [Algebra ℂ A] {ħ : ℂ}

/-- The series of the sequence `c(v - s - t)`. -/
theorem shiftedSeq_shiftedSeq (c : ℕ → A) (s t : ℂ) :
    shiftedSeq (shiftedSeq c s) t = shiftedSeq c (s + t) := by
  funext r
  rw [shiftedSeq, evalSeq_shiftedSeq, shiftedSeq]
  congr 1
  simp [add_assoc]

/-- Shifting by zero. -/
@[simp]
theorem shiftedSeq_zero (c : ℕ → A) : shiftedSeq c 0 = c := by
  funext r
  simp [shiftedSeq]

/-- The residues form a sequence with the poles of the second series. -/
theorem isAdapted_dressed {z : ℕ → A} {P Q : Finset ℂ} {K : ℕ} (hz : IsAdapted z Q K)
    (c : ℕ → A) : IsAdapted (fun r => dressed ħ c z P Q K (X ^ r)) Q K := fun h => by
  rw [evalSeq_linearMap, dressed_polesPoly hz]

/-- The residues do not depend on the bounds of the poles. -/
theorem dressed_congr_poles {c z : ℕ → A} {P P' Q Q' : Finset ℂ} {K K' : ℕ}
    (hc : IsAdapted c P K) (hz : IsAdapted z Q K) (hPQ : Disjoint P Q) (hc' : IsAdapted c P' K')
    (hz' : IsAdapted z Q' K') (hPQ' : Disjoint P' Q') :
    dressed ħ c z P Q K = dressed ħ c z P' Q' K' := by
  have hd : Disjoint (P ∩ P') (Q ∩ Q') := hPQ.mono inter_subset_left inter_subset_left
  rw [dressed_mono (hc.inter hc') (hz.inter hz') inter_subset_left inter_subset_left le_rfl hPQ,
    ← dressed_mono (hc.inter hc') (hz.inter hz') Subset.rfl Subset.rfl (le_max_left K K') hd,
    inter_comm P, inter_comm Q,
    dressed_mono (hc'.inter hc) (hz'.inter hz) Subset.rfl Subset.rfl (le_max_right K K')
      (by rwa [inter_comm P', inter_comm Q']),
    dressed_mono (hc'.inter hc) (hz'.inter hz) inter_subset_left inter_subset_left le_rfl hPQ']

variable {Ξ Θ Λ : I → ℕ → A} {Y Z W : Bool → I → ℕ → A} {P Q S : I → Finset ℂ} {K : ℕ}

/-- The tensor product does not depend on the bounds of the poles. -/
theorem tensorX_congr_poles {P' Q' : I → Finset ℂ} {K' : ℕ}
    (hΞ : ∀ i, IsAdapted (Ξ i) (P i) K) (hΘ : ∀ i, IsAdapted (Θ i) (Q i) K)
    (hY : ∀ ε i, IsAdapted (Y ε i) (P i) K) (hZ : ∀ ε i, IsAdapted (Z ε i) (Q i) K)
    (hPQ : ∀ i, Disjoint (P i) (Q i))
    (hΞ' : ∀ i, IsAdapted (Ξ i) (P' i) K') (hΘ' : ∀ i, IsAdapted (Θ i) (Q' i) K')
    (hY' : ∀ ε i, IsAdapted (Y ε i) (P' i) K') (hZ' : ∀ ε i, IsAdapted (Z ε i) (Q' i) K')
    (hPQ' : ∀ i, Disjoint (P' i) (Q' i)) :
    tensorX ħ Ξ Y Θ Z P Q K = tensorX ħ Ξ Y Θ Z P' Q' K' := by
  funext ε i r
  cases ε
  · simp only [tensorX, Bool.false_eq_true, if_false, dressed_congr_poles (hΘ i) (hY false i)
      (hPQ i).symm (hΘ' i) (hY' false i) (hPQ' i).symm]
  · simp only [tensorX, if_true, dressed_congr_poles (hΞ i) (hZ true i) (hPQ i) (hΞ' i)
      (hZ' true i) (hPQ' i)]

/-- Shifting the product of two series. -/
theorem shiftedSeq_tensorXi {c z : ℕ → A} {P Q : Finset ℂ} (hc : IsAdapted c P K)
    (hz : IsAdapted z Q K) (hPQ : Disjoint P Q) (hcz : ∀ r s, Commute (c r) (z s)) (s : ℂ) :
    shiftedSeq (tensorXi ħ c z) s = tensorXi ħ (shiftedSeq c s) (shiftedSeq z s) := by
  funext r
  rw [shiftedSeq, evalSeq_tensorXi hc hz hPQ hcz, ← evalSeq_X_pow (tensorXi ħ (shiftedSeq c s) _),
    evalSeq_tensorXi (hc.shiftedSeq s) (hz.shiftedSeq s)
      ((disjoint_image fun x y => add_right_cancel).2 hPQ)
      (fun _ _ => commute_evalSeq hcz _ _), dressed_shiftedSeq hc hz hPQ,
    dressed_shiftedSeq hz hc hPQ.symm]
  simp

/-- Shifting the currents of the tensor product. -/
theorem shiftedSeq_tensorX (hΞ : ∀ i, IsAdapted (Ξ i) (P i) K)
    (hΘ : ∀ i, IsAdapted (Θ i) (Q i) K) (hY : ∀ ε i, IsAdapted (Y ε i) (P i) K)
    (hZ : ∀ ε i, IsAdapted (Z ε i) (Q i) K) (hPQ : ∀ i, Disjoint (P i) (Q i)) (s : ℂ) (ε : Bool)
    (i : I) :
    shiftedSeq (tensorX ħ Ξ Y Θ Z P Q K ε i) s =
      tensorX ħ (fun i => shiftedSeq (Ξ i) s) (fun ε i => shiftedSeq (Y ε i) s)
        (fun i => shiftedSeq (Θ i) s) (fun ε i => shiftedSeq (Z ε i) s)
        (fun i => (P i).image (· + s)) (fun i => (Q i).image (· + s)) K ε i := by
  funext r
  cases ε
  · rw [shiftedSeq, evalSeq_tensorX_false, tensorX, if_neg Bool.false_ne_true,
      dressed_shiftedSeq (hΘ i) (hY false i) (hPQ i).symm]
    simp [shiftedSeq]
  · rw [shiftedSeq, evalSeq_tensorX_true, tensorX, if_pos rfl,
      dressed_shiftedSeq (hΞ i) (hZ true i) (hPQ i)]
    simp [shiftedSeq]

section Map

variable {B : Type*} [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)

/-- Maps of algebras commute with shifts. -/
theorem map_shiftedSeq (c : ℕ → A) (s : ℂ) (r : ℕ) :
    φ (shiftedSeq c s r) = shiftedSeq (fun r => φ (c r)) s r :=
  map_evalSeq φ.toLinearMap c _

/-- Maps of algebras commute with products of series. -/
theorem map_tensorXi (c z : ℕ → A) (r : ℕ) :
    φ (tensorXi ħ c z r) = tensorXi ħ (fun r => φ (c r)) (fun r => φ (z r)) r := by
  simp [tensorXi]

/-- Maps of algebras commute with the tensor product. -/
theorem map_tensorX (ε : Bool) (i : I) (r : ℕ) :
    φ (tensorX ħ Ξ Y Θ Z P Q K ε i r) =
      tensorX ħ (fun i r => φ (Ξ i r)) (fun ε i r => φ (Y ε i r)) (fun i r => φ (Θ i r))
        (fun ε i r => φ (Z ε i r)) P Q K ε i r := by
  have h : ∀ (c : ℕ → A) f, φ (evalSeq c f) = evalSeq (fun r => φ (c r)) f :=
    map_evalSeq φ.toLinearMap
  cases ε <;> simp [tensorX, dressed_apply, xiJet, h, apply_ite φ]

end Map

/-- The product of series is associative. -/
theorem tensorXi_assoc (hħ : ħ ≠ 0) (c z d : ℕ → A) :
    tensorXi ħ (tensorXi ħ c z) d = tensorXi ħ c (tensorXi ħ z d) := by
  have hmul : ∀ a b : ℕ → A, PowerSeries.mk (unitSeries ħ (tensorXi ħ a b)) =
      PowerSeries.mk (unitSeries ħ a) * PowerSeries.mk (unitSeries ħ b) := fun a b => by
    refine PowerSeries.ext fun n => ?_
    simp [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, unitSeries_tensorXi]
  funext r
  refine smul_right_injective A hħ ?_
  show ħ • _ = ħ • _
  rw [← unitSeries_succ, ← unitSeries_succ ħ (tensorXi ħ c _)]
  simp only [← PowerSeries.coeff_mk (R := A) (r + 1), hmul, mul_assoc]

/-- **The tensor product of current data is associative.** -/
theorem tensorX_assoc (hΞ : ∀ i, IsAdapted (Ξ i) (P i) K) (hΘ : ∀ i, IsAdapted (Θ i) (Q i) K)
    (hΛ : ∀ i, IsAdapted (Λ i) (S i) K) (hY : ∀ ε i, IsAdapted (Y ε i) (P i) K)
    (hZ : ∀ ε i, IsAdapted (Z ε i) (Q i) K) (hW : ∀ ε i, IsAdapted (W ε i) (S i) K)
    (hPQ : ∀ i, Disjoint (P i) (Q i)) (hPS : ∀ i, Disjoint (P i) (S i))
    (hQS : ∀ i, Disjoint (Q i) (S i)) (hΘΛ : ∀ i r s, Commute (Θ i r) (Λ i s)) :
    tensorX ħ (fun i => tensorXi ħ (Ξ i) (Θ i)) (tensorX ħ Ξ Y Θ Z P Q K) Λ W
        (fun i => P i ∪ Q i) S K =
      tensorX ħ Ξ Y (fun i => tensorXi ħ (Θ i) (Λ i)) (tensorX ħ Θ Z Λ W Q S K) P
        (fun i => Q i ∪ S i) K := by
  funext ε i r
  cases ε
  · have h : tensorX ħ Ξ Y Θ Z P Q K false i =
        Z false i + fun r => dressed ħ (Θ i) (Y false i) (Q i) (P i) K (X ^ r) := by
      funext r
      simp [tensorX]
    have hd := isAdapted_dressed (ħ := ħ) (P := Q i) (hY false i) (Θ i)
    simp only [tensorX, Bool.false_eq_true, if_false]
    rw [h, dressed_add, LinearMap.add_apply,
      dressed_mono (hΛ i) (hZ false i) Subset.rfl subset_union_right le_rfl
        (disjoint_union_right.2 ⟨(hPS i).symm, (hQS i).symm⟩),
      dressed_mono (hΛ i) hd Subset.rfl subset_union_left le_rfl
        (disjoint_union_right.2 ⟨(hPS i).symm, (hQS i).symm⟩),
      dressed_dressed (hΛ i) (hΘ i) (hQS i).symm (hY false i) (hPS i).symm (hPQ i).symm,
      tensorXi_comm (c := Θ i) (hΘΛ i), union_comm (S i) (Q i)]
    abel
  · have h : tensorX ħ Θ Z Λ W Q S K true i =
        Z true i + fun r => dressed ħ (Θ i) (W true i) (Q i) (S i) K (X ^ r) := by
      funext r
      simp [tensorX]
    have hd := isAdapted_dressed (ħ := ħ) (P := Q i) (hW true i) (Θ i)
    simp only [tensorX, if_true]
    rw [h, dressed_add, LinearMap.add_apply,
      dressed_mono (hΞ i) (hZ true i) Subset.rfl subset_union_left le_rfl
        (disjoint_union_right.2 ⟨hPQ i, hPS i⟩),
      dressed_mono (hΞ i) hd Subset.rfl subset_union_right le_rfl
        (disjoint_union_right.2 ⟨hPQ i, hPS i⟩),
      dressed_dressed (hΞ i) (hΘ i) (hPQ i) (hW true i) (hPS i) (hQS i)]
    abel

end QuantumGroup.GTL

end
