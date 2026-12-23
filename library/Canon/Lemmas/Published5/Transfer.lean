import Canon.Analysis.VonNeumannAlgebra.Subfactor.Bimodule
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

/-!
# Transfer of representations along a finite family of operators

Let `T j : H → K` be finitely many operators with `∑ T j (T j)* = 1`. An operator `c` on `H` that
commutes with all `(T i)* (T j)` is transferred to the operator `∑ T j c (T j)*` on `K`. This is
multiplicative and normal.

## Main definitions

* `VonNeumannAlgebra.transfer`: the operator on `K`.

## Main results

* `VonNeumannAlgebra.transfer_mul`, `VonNeumannAlgebra.transfer_comp`
* `VonNeumannAlgebra.isNormalMap_transfer`
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

universe u

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] K)

/-- The operator `∑ T j c (T j)*`. -/
def transfer (c : H →L[ℂ] H) : K →L[ℂ] K :=
  ∑ j, T j ∘L c ∘L ContinuousLinearMap.adjoint (T j)

/-- `c` commutes with the operators `(T i)* (T j)`. -/
def CommutesWith (c : H →L[ℂ] H) : Prop :=
  ∀ i j, c ∘L ContinuousLinearMap.adjoint (T i) ∘L T j =
    ContinuousLinearMap.adjoint (T i) ∘L T j ∘L c

variable {T}

theorem transfer_apply (c : H →L[ℂ] H) (v : K) :
    transfer T c v = ∑ j, T j (c (ContinuousLinearMap.adjoint (T j) v)) := by
  simp [transfer]

theorem inner_transfer (c : H →L[ℂ] H) (u v : K) : ⟪u, transfer T c v⟫_ℂ =
    ∑ j, ⟪ContinuousLinearMap.adjoint (T j) u, c (ContinuousLinearMap.adjoint (T j) v)⟫_ℂ := by
  rw [transfer_apply, inner_sum]
  exact Finset.sum_congr rfl fun j _ => (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

theorem transfer_star (c : H →L[ℂ] H) : transfer T (star c) = star (transfer T c) := by
  rw [transfer, transfer, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

theorem transfer_zero : transfer T 0 = 0 := by
  simp only [transfer, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    Finset.sum_const_zero]

theorem transfer_add (c d : H →L[ℂ] H) : transfer T (c + d) = transfer T c + transfer T d := by
  simp only [transfer, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    Finset.sum_add_distrib]

theorem transfer_smul (r : ℂ) (c : H →L[ℂ] H) : transfer T (r • c) = r • transfer T c := by
  simp only [transfer, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    Finset.smul_sum]

variable (hT : transfer T 1 = 1)

include hT

/-- The transferred operator is `c` seen through every operator that `c` respects. -/
theorem transfer_comp {c : H →L[ℂ] H} {S : H →L[ℂ] K}
    (h : ∀ j, c ∘L ContinuousLinearMap.adjoint (T j) ∘L S =
      ContinuousLinearMap.adjoint (T j) ∘L S ∘L c) : transfer T c ∘L S = S ∘L c := by
  ext v
  have h2 := congrArg (fun A : K →L[ℂ] K => A (S (c v))) hT
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, transfer_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) ((transfer_apply 1 _).symm.trans h2)
  exact congrArg (T j) (DFunLike.congr_fun (h j) v)

theorem transfer_mul {c : H →L[ℂ] H} (hc : CommutesWith T c) (d : H →L[ℂ] H) :
    transfer T (c * d) = transfer T c * transfer T d := by
  ext v
  rw [mul_apply_eq_comp, transfer_apply, transfer_apply (c := d), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (DFunLike.congr_fun (transfer_comp hT fun i => hc i j)
    (d (ContinuousLinearMap.adjoint (T j) v))).symm

theorem norm_transfer_le {c : H →L[ℂ] H} (hc : CommutesWith T (star c)) :
    ‖transfer T c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : ‖transfer T c v‖ ^ 2 = ∑ j, ‖c (ContinuousLinearMap.adjoint (T j) v)‖ ^ 2 := by
    have h2 : ⟪transfer T c v, transfer T c v⟫_ℂ = ⟪v, transfer T (star c * c) v⟫_ℂ := by
      rw [transfer_mul hT hc, transfer_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2, inner_transfer, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq]
  have h3 : ‖v‖ ^ 2 = ∑ j, ‖ContinuousLinearMap.adjoint (T j) v‖ ^ 2 := by
    have h2 := inner_transfer (T := T) 1 v v
    rw [hT, one_apply_eq_self] at h2
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, h2, map_sum]
    exact Finset.sum_congr rfl fun j _ => inner_self_eq_norm_sq _
  rw [h1, mul_pow, h3, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (c.le_opNorm _) 2

/-- The transfer of a normal map is normal. -/
theorem isNormalMap_transfer {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {M : VonNeumannAlgebra L} {f : M.toStarSubalgebra → (H →L[ℂ] H)}
    (hf : IsNormalMap f) (hc : ∀ x, CommutesWith T (star (f x))) :
    IsNormalMap fun x => transfer T (f x) := by
  refine ⟨fun x => (norm_transfer_le hT (hc x)).trans (hf.1 x), fun x hx => ?_⟩
  refine ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun v u => ?_
  have h := hf.2 x hx
  have e : ∀ y, ⟪u, ContinuousLinearMapWOT.ofCLM (transfer T (f y)) v⟫_ℂ = ∑ j,
      ⟪ContinuousLinearMap.adjoint (T j) u, ContinuousLinearMapWOT.ofCLM (f y)
        (ContinuousLinearMap.adjoint (T j) v)⟫_ℂ := fun y => inner_transfer (f y) u v
  simp only [e]
  exact tendsto_finsetSum _ fun j _ =>
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 h _ _

end VonNeumannAlgebra
