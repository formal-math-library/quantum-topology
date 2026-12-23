/-
The form on the weights of an invariant form on the Lie algebra of a root datum.
-/
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraWeights

/-!
# The form on the weights of an invariant form

A nondegenerate invariant symmetric form `κ` on the Lie algebra of a root datum identifies the
weights with members `w x` of the Cartan subalgebra, and gives the form `(x, y) = κ (w x) (w y)` on
the weights.  This form is nondegenerate and invariant under the simple reflections.

## Main results

* `Published3.ReductiveLie.form_weightVector_root`: the products with the simple roots.
* `Published3.ReductiveLie.form_weightVector_reflection`: the invariance.
* `Published3.ReductiveLie.liftBaseChange_form_injective`: the nondegeneracy.
-/

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.ReductiveDatum.lieAlgebra Module

namespace Published3.ReductiveLie

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [Field k] [CharZero k]
  {κ : LinearMap.BilinForm k (G.lieAlgebra k)} (hi : κ.lieInvariant (G.lieAlgebra k))
  (hs : κ.IsSymm) {w : Λ →+ G.lieAlgebra k}
  (hw : ∀ x, w x ∈ Submodule.span k (Set.range (h G k)))
  (hwμ : ∀ (x : Λ) (μ : Λ →+ ℤ), κ (w x) (h G k μ) = (μ x : k))

include hi hs in
/-- The form of a simple coroot with a member of the Cartan subalgebra is a multiple of the value of
the simple root. -/
theorem form_coroot (i : I) (μ : Λ →+ ℤ) :
    κ (h G k (G.coroot i)) (h G k μ) = κ (e G k i) (f G k i) * (μ (G.root i) : k) := by
  rw [← lie_e_f, hi, ← lie_skew, map_neg, neg_neg, lie_h_e, map_smul, smul_eq_mul, hs.eq, mul_comm]

include hi hs hw hwμ in
/-- The products with a simple root are the values of the simple coroot, up to a factor. -/
theorem form_weightVector_root (hκ : κ.Nondegenerate) (i : I) (x : Λ) :
    κ (e G k i) (f G k i) * κ (w (G.root i)) (w x) = (G.coroot i x : k) := by
  have h1 : h G k (G.coroot i) = κ (e G k i) (f G k i) • w (G.root i) :=
    eq_of_form_eq hκ hi hs (Submodule.subset_span ⟨_, rfl⟩) (Submodule.smul_mem _ _ (hw _))
      fun μ => by
        rw [form_coroot hi hs, map_smul, LinearMap.smul_apply, hwμ, smul_eq_mul]
  rw [← hwμ, h1, map_smul, smul_eq_mul, hs.eq (w x)]

include hi hs hw hwμ in
/-- The form on the weights is invariant under the simple reflections. -/
theorem form_weightVector_reflection (hκ : κ.Nondegenerate) (i : I) (x y : Λ) :
    κ (w (x - G.coroot i x • G.root i)) (w (y - G.coroot i y • G.root i)) = κ (w x) (w y) := by
  have h1 := form_weightVector_root hi hs hw hwμ hκ i
  have h2 := h1 (G.root i)
  rw [G.coroot_root, G.cartan.cartan_diag, Int.cast_ofNat] at h2
  have hc : κ (e G k i) (f G k i) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h2
    exact two_ne_zero h2.symm
  refine mul_left_cancel₀ hc ?_
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, ← Int.cast_smul_eq_zsmul k, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rw [show κ (w x) (w (G.root i)) = κ (w (G.root i)) (w x) from hs.eq _ _]
  linear_combination (-(G.coroot i x : k)) * h1 y - (G.coroot i y : k) * h1 x +
    (G.coroot i x : k) * (G.coroot i y : k) * h2

variable (G k) in
/-- The members `h μ` of the Cartan subalgebra as combinations of those of a dual basis. -/
theorem h_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℤ Λ) (μ : Λ →+ ℤ) :
    h G k μ = ∑ j, (μ (b j) : k) • h G k (b.coord j).toAddMonoidHom := by
  have h1 : μ = ∑ j, μ (b j) • (b.coord j).toAddMonoidHom := AddMonoidHom.ext fun x => by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, smul_eq_mul, mul_comm]; rfl
  conv_lhs => rw [h1, ← hHom_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hHom_apply, h_zsmul]

include hwμ in
/-- A member of the Cartan subalgebra that is orthogonal to the weights is zero. -/
theorem eq_zero_of_form_weightVector {t : G.lieAlgebra k}
    (ht : t ∈ Submodule.span k (Set.range (h G k))) (h0 : ∀ x, κ (w x) t = 0) : t = 0 := by
  let b := Module.Free.chooseBasis ℤ Λ
  have h1 : ∑ j, κ (w (b j)) t • h G k (b.coord j).toAddMonoidHom = t := by
    clear h0
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨μ, rfl⟩ := ht
      rw [h_eq_sum G k b μ]
      exact Finset.sum_congr rfl fun j _ => by rw [← h_eq_sum, hwμ]
    | zero => simp
    | add t u _ _ ht hu =>
      conv_rhs => rw [← ht, ← hu, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_add, add_smul]
    | smul c t _ ht =>
      conv_rhs => rw [← ht, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_assoc]
  rw [← h1]
  exact Finset.sum_eq_zero fun j _ => by rw [h0, zero_smul]

include hs hw hwμ in
/-- The form on the weights is nondegenerate over the field. -/
theorem liftBaseChange_form_injective {B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] k}
    (hB : ∀ x y, B x y = κ (w x) (w y)) : Function.Injective (B.liftBaseChange k) := by
  let b := Module.Free.chooseBasis ℤ Λ
  let W := w.toIntLinearMap.liftBaseChange k
  have h1 (z : TensorProduct ℤ k Λ) (y : Λ) : B.liftBaseChange k z y = κ (W z) (w y) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c x => simp [W, hB]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  have h2 (z : TensorProduct ℤ k Λ) : W z ∈ Submodule.span k (Set.range (h G k)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c x => simpa [W] using Submodule.smul_mem _ c (hw x)
    | add z z' hz hz' => rw [map_add]; exact add_mem hz hz'
  have h3 (z : TensorProduct ℤ k Λ) (j) :
      κ (W z) (h G k (b.coord j).toAddMonoidHom) = (b.baseChange k).repr z j := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c x => simp [W, hwμ, mul_comm]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', Finsupp.add_apply]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have h4 : W z = 0 := eq_zero_of_form_weightVector hwμ (h2 z) fun x => by
    rw [hs.eq, ← h1, hz, LinearMap.zero_apply]
  refine (b.baseChange k).ext_elem fun j => ?_
  rw [← h3, h4, map_zero, map_zero, LinearMap.zero_apply, Finsupp.zero_apply]

end Published3.ReductiveLie
