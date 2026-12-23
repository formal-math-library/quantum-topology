/-
An invariant element of the square of a quasitriangular Hopf algebra between copies of the R-matrix.
-/
import Canon.Lemmas.Hopf.Drinfeld

/-!
# Reflection of an invariant element

Let an element `z` of an algebra over `H ⊗ H` absorb the coproducts of `H` on both sides.  Then the
factors of `H ⊗ H` beside `z` pass from one leg to the other through the antipode.  So a reflection
of `z` by the R-matrix in the first leg is one in the second leg, turned by the Drinfeld element.

## Main results

* `StatementNotions.TwistedTrace.map_drinfeldElement_mul_sum`: the two reflections.
-/

open TensorProduct

noncomputable section

namespace StatementNotions.TwistedTrace

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

open HopfAlgebra (antipode)

section Absorb

variable {E : Type*} [Ring E] [Algebra k E] (σ : H ⊗[k] H →ₐ[k] E) {z : E}

/-- An element that absorbs `H` on the left carries the second factor to the first. -/
theorem map_one_tmul_mul
    (hz : ∀ h : H, σ (Coalgebra.comul h) * z = Coalgebra.counit (R := k) h • z) (h : H) :
    σ (1 ⊗ₜ[k] h) * z = σ (antipode k h ⊗ₜ[k] 1) * z := by
  have h1 (X : H ⊗[k] H) : σ (Hopf.antipodeMulFst k H ((TensorProduct.assoc k H H H).symm
      ((Coalgebra.comul (R := k) (A := H)).lTensor H X))) * z =
      σ (antipode k (Hopf.counitRight k H X) ⊗ₜ[k] 1) * z := by
    have h2 (a : H) (Y : H ⊗[k] H) : Hopf.antipodeMulFst k H
        ((TensorProduct.assoc k H H H).symm (a ⊗ₜ[k] Y)) = antipode k a ⊗ₜ[k] 1 * Y := by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, mul_add, hx, hy]
      | tmul a b => simp
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, add_tmul, hx, hy]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, h2, map_mul, mul_assoc, hz, Hopf.counitRight_tmul, map_smul,
        ← smul_tmul', map_smul, smul_mul_assoc, mul_smul_comm]
  have h3 := h1 (Coalgebra.comul h)
  rwa [Coalgebra.coassoc_symm_apply, Hopf.antipodeMulFst_rTensor_comul, Hopf.counitLeft_comul,
    Hopf.counitRight_comul] at h3

/-- An element that absorbs `H` on the right carries the first factor to the second. -/
theorem mul_map_tmul_one
    (hz : ∀ h : H, z * σ (Coalgebra.comul h) = Coalgebra.counit (R := k) h • z) (h : H) :
    z * σ (h ⊗ₜ[k] 1) = z * σ (1 ⊗ₜ[k] antipode k h) := by
  have h1 (X : H ⊗[k] H) : z * σ (Hopf.mulAntipodeSnd k H
      ((Coalgebra.comul (R := k) (A := H)).rTensor H X)) =
      z * σ (1 ⊗ₜ[k] antipode k (Hopf.counitLeft k H X)) := by
    have h2 (Y : H ⊗[k] H) (b : H) : Hopf.mulAntipodeSnd k H (Y ⊗ₜ[k] b) =
        Y * 1 ⊗ₜ[k] antipode k b := by
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
      | tmul a b => simp
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, h2, map_mul, ← mul_assoc, hz, Hopf.counitLeft_tmul, map_smul,
        tmul_smul, map_smul, smul_mul_assoc, mul_smul_comm]
  have h3 := h1 (Coalgebra.comul h)
  rwa [← Coalgebra.coassoc_symm_apply, Hopf.mulAntipodeSnd_assoc_symm_lTensor_comul,
    Hopf.counitLeft_comul, Hopf.counitRight_comul] at h3

end Absorb

/-- An element that absorbs `H` on both sides, between two copies of an R-matrix. -/
theorem map_drinfeldElement_mul_sum {E : Type*} [Ring E] [Algebra k E] {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) (σ : H ⊗[k] H →ₐ[k] E) {z : E}
    (hz : ∀ h : H, σ (Coalgebra.comul h) * z = Coalgebra.counit (R := k) h • z)
    (hz' : ∀ h : H, z * σ (Coalgebra.comul h) = Coalgebra.counit (R := k) h • z)
    {ι : Type*} (s : Finset ι) (a b : ι → H) (hs : R = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    σ (Hopf.drinfeldElement k R ⊗ₜ[k] 1) *
        ∑ i ∈ s, σ (1 ⊗ₜ[k] HopfAlgebra.antipode k (b i)) * σ R * z * σ (a i ⊗ₜ[k] 1) =
      (∑ i ∈ s, σ (HopfAlgebra.antipode k (b i) ⊗ₜ[k] 1) * σ (TensorProduct.comm k H H R) * σ R *
        z * σ ((HopfAlgebra.antipode k).rTensor H R) * σ (1 ⊗ₜ[k] a i)) *
        σ (Hopf.drinfeldElement k R ⊗ₜ[k] 1) := by
  set u := Hopf.drinfeldElement k R
  let c := u * antipode k u
  let T : H ⊗[k] H →ₗ[k] E := TensorProduct.lift (LinearMap.mk₂ k
    (fun a b => σ ((c * antipode k b) ⊗ₜ[k] 1) * z * σ (1 ⊗ₜ[k] a))
    (fun a a' b => by simp only [tmul_add, map_add, mul_add])
    (fun r a b => by simp only [tmul_smul, map_smul, mul_smul_comm])
    (fun a b b' => by simp only [mul_add, map_add, add_tmul, add_mul])
    (fun r a b => by simp only [mul_smul_comm, map_smul, ← smul_tmul', smul_mul_assoc]))
  have hT (a b : H) : T (a ⊗ₜ[k] b) = σ ((c * antipode k b) ⊗ₜ[k] 1) * z * σ (1 ⊗ₜ[k] a) := rfl
  -- the two products of the legs
  have hp : LinearMap.mul' k H ((antipode k).lTensor H R) = antipode k u := by
    have h (X : H ⊗[k] H) : LinearMap.mul' k H ((antipode k).lTensor H
        (TensorProduct.map (antipode k) (antipode k) X)) = antipode k (Hopf.drinfeldMap k X) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp [HopfAlgebra.antipode_mul_antidistrib]
    rw [← hR.map_antipode, h]
    rfl
  have hw : antipode k u * LinearMap.mul' k H ((antipode k ∘ₗ antipode k).rTensor H R) = 1 := by
    have h (X : H ⊗[k] H) : LinearMap.mul' k H ((antipode k ∘ₗ antipode k).rTensor H
        (TensorProduct.map (antipode k) (antipode k) X)) =
        antipode k (Hopf.drinfeldInvMap k X) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp [HopfAlgebra.antipode_mul_antidistrib]
    rw [← hR.map_antipode, h, ← HopfAlgebra.antipode_mul_antidistrib]
    exact (congrArg _ hR.drinfeldInvMap_mul_drinfeldMap).trans HopfAlgebra.antipode_one
  have h1 (y : H) (X : H ⊗[k] H) : σ (1 ⊗ₜ[k] y) * σ X * z =
      σ ((LinearMap.mul' k H ((antipode k).lTensor H X) * antipode k y) ⊗ₜ[k] 1) * z := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, add_mul, add_tmul, hx, hy]
    | tmul a b =>
      rw [← map_mul, show 1 ⊗ₜ[k] y * a ⊗ₜ[k] b = a ⊗ₜ[k] 1 * 1 ⊗ₜ[k] (y * b) by simp, map_mul,
        mul_assoc, map_one_tmul_mul σ hz, ← mul_assoc, ← map_mul]
      simp [HopfAlgebra.antipode_mul_antidistrib, mul_assoc]
  have h2 (X : H ⊗[k] H) : z * σ ((antipode k).rTensor H X) =
      z * σ (1 ⊗ₜ[k] LinearMap.mul' k H ((antipode k ∘ₗ antipode k).rTensor H X)) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, tmul_add, hx, hy]
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, show antipode k a ⊗ₜ[k] b = antipode k a ⊗ₜ[k] 1 * 1 ⊗ₜ[k] b by
        simp, map_mul, ← mul_assoc, mul_map_tmul_one σ hz', mul_assoc, ← map_mul]
      simp
  have h3 : σ (TensorProduct.comm k H H R) * σ R * z = σ (c ⊗ₜ[k] 1) * z := by
    have h := congrArg (σ · * z) hR.comm_mul_mul_comul_drinfeldElement
    simp only [map_mul, mul_assoc, hz, hR.counit_drinfeldElement, one_smul] at h
    rw [mul_assoc, h, show u ⊗ₜ[k] u = u ⊗ₜ[k] 1 * 1 ⊗ₜ[k] u by simp, map_mul, mul_assoc,
      map_one_tmul_mul σ hz, ← mul_assoc, ← map_mul]
    simp [c]
  have hsum (F : H ⊗[k] H →ₗ[k] E) : F R = ∑ i ∈ s, F (a i ⊗ₜ[k] b i) := by rw [hs, map_sum]
  trans T R
  · refine Eq.trans ?_ (congrArg T hR.map_antipode)
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (hsum (T ∘ₗ TensorProduct.map (antipode k) (antipode k))).symm
    rw [h1, hp, LinearMap.comp_apply, TensorProduct.map_tmul, hT, mul_assoc _ z,
      mul_map_tmul_one σ hz', ← mul_assoc, ← mul_assoc, ← map_mul]
    simp [c, mul_assoc]
  · rw [hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : z * σ ((antipode k).rTensor H R) * σ (1 ⊗ₜ[k] a i) * σ (u ⊗ₜ[k] 1) =
        z * σ (1 ⊗ₜ[k] a i) := by
      set w := LinearMap.mul' k H ((antipode k ∘ₗ antipode k).rTensor H R)
      rw [h2, mul_assoc, mul_assoc, ← map_mul, ← map_mul, show 1 ⊗ₜ[k] w * (1 ⊗ₜ[k] a i *
        u ⊗ₜ[k] 1) = u ⊗ₜ[k] 1 * 1 ⊗ₜ[k] (w * a i) by simp, map_mul, ← mul_assoc,
        mul_map_tmul_one σ hz', mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        ← mul_assoc, hw, one_mul, one_mul]
    have h5 : σ (antipode k (b i) ⊗ₜ[k] 1) * σ (TensorProduct.comm k H H R) * σ R * z =
        σ ((c * antipode k (b i)) ⊗ₜ[k] 1) * z := by
      have hc : c * antipode k (b i) = antipode k (b i) * c :=
        hR.drinfeldElement_mul_antipode_central _
      rw [mul_assoc, mul_assoc, ← mul_assoc _ _ z, h3, ← mul_assoc, ← map_mul, hc]
      simp
    rw [hT, h5]
    simp only [mul_assoc] at h4 ⊢
    rw [h4]

end StatementNotions.TwistedTrace

end
