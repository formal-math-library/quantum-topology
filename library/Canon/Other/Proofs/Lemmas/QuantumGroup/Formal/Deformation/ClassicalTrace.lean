import Canon.Other.Proofs.Lemmas.Algebra.Lie.Whitehead
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalSymmetry
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Commutators and weights in the classical limit

Every element of the classical limit is a sum of weight vectors for the `H i`. An element that
changes sign under the symmetry `σ i` is a sum of commutators, so the odd polynomials in `H i` are:
in particular the coefficients of `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)`.

## Main statements

* `Canon.FormalQuantumGroup.Classical.iSup_weightSpace`
* `Canon.FormalQuantumGroup.Classical.coeff_kRatio_mem_commutatorSpan`
-/

noncomputable section

open Finset

namespace Canon.FormalQuantumGroup.Classical

open ExpAdjoint

variable {I : Type*} (D : CartanDatum I) (k : Type*) [CommRing k]

/-- The vectors of weight `β` for the commutators with the `H i`. -/
def weightSpace (β : I → ℤ) : Submodule k (Classical D.a k) :=
  ⨅ i, LinearMap.ker (adjoint k (H D.a k i) - (β i : k) • LinearMap.id)

/-- The span of the commutators. -/
def commutatorSpan : Submodule k (Classical D.a k) :=
  Submodule.span k {z | ∃ x y, z = x * y - y * x}

variable {D k}

/-- The defining property of weight vectors. -/
theorem mem_weightSpace {β : I → ℤ} {x : Classical D.a k} :
    x ∈ weightSpace D k β ↔ ∀ i, H D.a k i * x - x * H D.a k i = (β i : k) • x := by
  simp [weightSpace, sub_eq_zero]

/-- The product of weight vectors. -/
theorem mul_mem_weightSpace {β γ : I → ℤ} {x y : Classical D.a k} (hx : x ∈ weightSpace D k β)
    (hy : y ∈ weightSpace D k γ) : x * y ∈ weightSpace D k (β + γ) := by
  refine mem_weightSpace.2 fun i ↦ ?_
  have e : H D.a k i * (x * y) - x * y * H D.a k i =
      (H D.a k i * x - x * H D.a k i) * y + x * (H D.a k i * y - y * H D.a k i) := by noncomm_ring
  rw [e, mem_weightSpace.1 hx, mem_weightSpace.1 hy, Pi.add_apply, Int.cast_add, add_smul,
    smul_mul_assoc, mul_smul_comm]

/-- The commutator of weight vectors. -/
theorem commutator_mem_weightSpace {β γ : I → ℤ} {x y : Classical D.a k}
    (hx : x ∈ weightSpace D k β) (hy : y ∈ weightSpace D k γ) :
    x * y - y * x ∈ weightSpace D k (β + γ) :=
  sub_mem (mul_mem_weightSpace hx hy) (add_comm γ β ▸ mul_mem_weightSpace hy hx)

/-- The generator `E j` has weight `α j`. -/
theorem E_mem_weightSpace (j : I) :
    E D.a k j ∈ weightSpace D k (fun i ↦ D.a i j) :=
  mem_weightSpace.2 fun i ↦ ad_H_E i j

/-- The generator `F j` has weight `-α j`. -/
theorem F_mem_weightSpace (j : I) :
    F D.a k j ∈ weightSpace D k (fun i ↦ -D.a i j) :=
  mem_weightSpace.2 fun i ↦ by simpa using ad_H_F (a := D.a) (k := k) i j

/-- The generator `H j` has weight zero. -/
theorem H_mem_weightSpace (j : I) : H D.a k j ∈ weightSpace D k 0 :=
  mem_weightSpace.2 fun i ↦ by simp [H_mul_H i j]

/-- Every element is a sum of weight vectors. -/
theorem iSup_weightSpace : ⨆ β, weightSpace D k β = ⊤ := by
  set W := ⨆ β, weightSpace D k β with hW
  have h1 : ∀ r : k, algebraMap k (Classical D.a k) r ∈ W := fun r ↦
    (le_iSup (weightSpace D k) 0 : _ ≤ W)
      (mem_weightSpace.2 fun i ↦ by simp [(Algebra.commutes r _).symm])
  have hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := fun x hx y hy ↦ by
    induction hx using Submodule.iSup_induction' with
    | mem β u hu =>
      induction hy using Submodule.iSup_induction' with
      | mem γ v hv => exact (le_iSup (weightSpace D k) _ : _ ≤ W) (mul_mem_weightSpace hu hv)
      | zero => simp
      | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
    | zero => simp
    | add u w _ _ hu hw => rw [add_mul]; exact add_mem hu hw
  let S : Subalgebra k (Classical D.a k) :=
    { carrier := W
      mul_mem' := fun {x y} hx hy ↦ hmul x hx y hy
      add_mem' := fun {x y} hx hy ↦ W.add_mem hx hy
      algebraMap_mem' := h1 }
  have hS := eq_top_of_generators S
    (fun i ↦ (le_iSup (weightSpace D k) _ : _ ≤ W) (H_mem_weightSpace i))
    (fun i ↦ (le_iSup (weightSpace D k) _ : _ ≤ W) (E_mem_weightSpace i))
    (fun i ↦ (le_iSup (weightSpace D k) _ : _ ≤ W) (F_mem_weightSpace i))
  exact eq_top_iff.2 fun x _ ↦ show x ∈ S from hS ▸ Algebra.mem_top

/-- Weight spaces of different weights are independent. -/
theorem iSupIndep_weightSpace [IsDomain k] [CharZero k]
    [Module.IsTorsionFree k (Classical D.a k)] : iSupIndep (weightSpace D k) := by
  classical
  rw [iSupIndep_iff_dfinsupp_lsum_injective, injective_iff_map_eq_zero]
  intro f hf
  induction hn : f.support.card using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_contra hne
    obtain ⟨β, hβ⟩ := Finset.nonempty_iff_ne_empty.2 (DFinsupp.support_eq_empty.not.2 hne)
    by_cases hcase : f.support = {β}
    · refine (DFinsupp.mem_support_iff.1 hβ) (Subtype.ext ?_)
      have hfs : f = DFinsupp.single β (f β) := by
        refine DFinsupp.ext fun γ ↦ ?_
        rcases eq_or_ne β γ with rfl | h
        · simp
        · rw [DFinsupp.single_eq_of_ne (Ne.symm h)]
          exact DFinsupp.notMem_support_iff.1 (by simp [hcase, Ne.symm h])
      rw [hfs] at hf
      simpa using hf
    · obtain ⟨γ, hγ, hγβ⟩ : ∃ γ ∈ f.support, γ ≠ β := by
        by_contra hc
        push Not at hc
        exact hcase (Finset.eq_singleton_iff_unique_mem.2 ⟨hβ, hc⟩)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hγβ
      let g : Π₀ δ, weightSpace D k δ :=
        DFinsupp.mapRange (fun δ (v : weightSpace D k δ) ↦ ((δ i : k) - (β i : k)) • v)
          (fun δ ↦ smul_zero _) f
      have hg : DFinsupp.lsum ℕ (fun δ ↦ (weightSpace D k δ).subtype) g = 0 := by
        have e : ∀ δ, ∀ v : weightSpace D k δ, (((δ i : k) - (β i : k)) • v : Classical D.a k) =
            adjoint k (H D.a k i) v - (β i : k) • (v : Classical D.a k) := fun δ v ↦ by
          rw [adjoint_apply, mem_weightSpace.1 v.2 i, sub_smul]
        have h2 : DFinsupp.lsum ℕ (fun δ ↦ (weightSpace D k δ).subtype) g =
            adjoint k (H D.a k i) (DFinsupp.lsum ℕ (fun δ ↦ (weightSpace D k δ).subtype) f) -
              (β i : k) • DFinsupp.lsum ℕ (fun δ ↦ (weightSpace D k δ).subtype) f := by
          simp only [DFinsupp.lsum_apply_apply, g, DFinsupp.sumAddHom_apply]
          rw [DFinsupp.sum_mapRange_index (fun _ ↦ map_zero _), DFinsupp.sum, DFinsupp.sum, map_sum,
            Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun δ _ ↦ e δ _
        rw [h2, hf, map_zero, smul_zero, sub_zero]
      have hsub : g.support ⊆ f.support.erase β := fun δ hδ ↦ by
        rw [DFinsupp.mem_support_iff] at hδ
        refine Finset.mem_erase.2 ⟨fun h ↦ hδ (by simp [g, h]),
          DFinsupp.mem_support_iff.2 fun h ↦ hδ (by simp [g, h])⟩
      have hg0 := ih _ (hn ▸ (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hβ))
        g hg rfl
      have hγ0 := congrArg (fun v : weightSpace D k γ ↦ (v : Classical D.a k))
        (DFinsupp.ext_iff.1 hg0 γ)
      simp only [g, DFinsupp.mapRange_apply, Submodule.coe_smul, DFinsupp.zero_apply,
        ZeroMemClass.coe_zero, smul_eq_zero, sub_eq_zero, Int.cast_inj] at hγ0
      exact (DFinsupp.mem_support_iff.1 hγ) (Subtype.ext (hγ0.resolve_left hi))

section Symmetry

variable [Algebra ℚ k]

/-- An exponential of a commutator moves elements by commutators. -/
theorem expAd_sub_mem {x : Classical D.a k} (a : Classical D.a k)
    (h : a ∈ adNilSubalgebra k x) : expAd k x a - a ∈ commutatorSpan D k := by
  obtain ⟨N, hN⟩ := h
  rw [expAd_eq_sum (Module.End.pow_map_zero_of_le (Nat.le_succ N) hN), sum_range_succ']
  simp only [pow_zero, Module.End.one_apply, invFact, Nat.factorial_zero, Nat.cast_one, inv_one,
    map_one, one_smul, add_sub_cancel_right]
  exact sum_mem fun n _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨x, (adjoint k x ^ n) a, by rw [pow_succ', Module.End.mul_apply,
      adjoint_apply]⟩)

/-- The symmetry moves elements by commutators. -/
theorem symmetry_sub_mem (i : I) (a : Classical D.a k) :
    symmetry D k i a - a ∈ commutatorSpan D k := by
  have hE : ∀ b, b ∈ adNilSubalgebra k (E D.a k i) := fun b ↦
    adNilSubalgebra_E D k i ▸ Algebra.mem_top
  have hF : ∀ b, b ∈ adNilSubalgebra k (-F D.a k i) := fun b ↦
    adNilSubalgebra_neg_F D k i ▸ Algebra.mem_top
  rw [symmetry_apply]
  set b := expAd k (E D.a k i) a
  set c := expAd k (-F D.a k i) b
  rw [show expAd k (E D.a k i) c - a =
    (expAd k (E D.a k i) c - c) + ((c - b) + (b - a)) by abel]
  exact add_mem (expAd_sub_mem _ (hE c))
    (add_mem (expAd_sub_mem _ (hF b)) (expAd_sub_mem _ (hE a)))

variable (d : I → kˣ)

/-- The coefficients of `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` at `H_i` are sums of commutators. -/
theorem coeff_kRatio_mem_commutatorSpan (i : I) (m : ℕ) :
    PowerSeries.coeff m (kRatio d i (H D.a k i)) ∈ commutatorSpan D k := by
  have hneg : symmetry D k i (H D.a k i) = -H D.a k i := by
    rw [symmetry_H, D.a_self]; push_cast; module
  have hmap := congrArg (PowerSeries.coeff m)
    (mapAlgHom_kRatio d (symmetry D k i).toAlgHom i (H D.a k i))
  simp only [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, RingHom.coe_coe] at hmap
  replace hmap : symmetry D k i (PowerSeries.coeff m (kRatio d i (H D.a k i))) =
      PowerSeries.coeff m (kRatio d i (symmetry D k i (H D.a k i))) := hmap
  rw [hneg] at hmap
  have hodd : kRatio d i (-H D.a k i) = -kRatio d i (H D.a k i) := by
    rw [kRatio, kRatio, neg_neg, ← mul_neg]
    congr 1
    ext n
    simp [divX]
  rw [hodd, map_neg] at hmap
  set w := PowerSeries.coeff m (kRatio d i (H D.a k i))
  have hw := symmetry_sub_mem (k := k) (D := D) i w
  rw [hmap] at hw
  have e : w = algebraMap ℚ k (-1 / 2) • (-w - w) := by
    rw [show -w - w = (-2 : k) • w by module, smul_smul]
    conv_lhs => rw [← one_smul k w]
    congr 1
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_neg, ← map_mul]
    norm_num
  rw [e]
  exact Submodule.smul_mem _ _ hw

end Symmetry

end Canon.FormalQuantumGroup.Classical

end
