/-
Partial traces of product operators on finite sets of sites.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Quantum.PartialTrace

/-!
# Partial traces of product operators

The operators `⊗ u x` of a finite volume span all operators. The partial trace, tensored with the
identity, replaces the factors that are traced out by their traces.

* `Published3.SpinSystem.localOpOn_partialTraceOut_productOp`: the partial trace of a product.
* `Published3.SpinSystem.ext_productOp`: linear maps that agree on products are equal.
* `Published3.SpinSystem.includeOp_productOp`: the inclusion of a product in a larger volume.
-/

open Quantum Quantum.Lattice

namespace Published3.SpinSystem

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Λ : Finset V}

/-- The matrix of an operator tensored with the identity. -/
theorem opMatrix_localOpOn (A : Finset Λ) (M : Matrix (∀ i : A, Fin (d i)) (∀ i : A, Fin (d i)) ℂ)
    (u v : ∀ x : Λ, Fin (d x)) :
    opMatrix (localOpOn A M) u v =
      if ∀ i, i ∉ A → u i = v i then M (fun i => u i) (fun i => v i) else 0 := by
  rw [opMatrix, localOpOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]

/-- A partial trace tensored with the identity is additive. -/
theorem localOpOn_partialTraceOut_add (A : Finset Λ) (a b : VolumeOp d Λ) :
    localOpOn A (partialTraceOut A (a + b)) =
      localOpOn A (partialTraceOut A a) + localOpOn A (partialTraceOut A b) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [show opMatrix (localOpOn A (partialTraceOut A a) + localOpOn A (partialTraceOut A b)) =
    opMatrix (localOpOn A (partialTraceOut A a)) + opMatrix (localOpOn A (partialTraceOut A b))
    from map_add _ _ _, Matrix.add_apply]
  simp only [opMatrix_localOpOn, partialTraceOut, map_add, Matrix.of_apply, Matrix.add_apply,
    Finset.sum_add_distrib]
  split_ifs <;> simp

/-- A partial trace tensored with the identity is homogeneous. -/
theorem localOpOn_partialTraceOut_smul (A : Finset Λ) (c : ℂ) (a : VolumeOp d Λ) :
    localOpOn A (partialTraceOut A (c • a)) = c • localOpOn A (partialTraceOut A a) := by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  rw [show opMatrix (c • localOpOn A (partialTraceOut A a)) =
    c • opMatrix (localOpOn A (partialTraceOut A a)) from map_smul _ _ _, Matrix.smul_apply]
  simp only [opMatrix_localOpOn, partialTraceOut, map_smul, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.mul_sum]
  split_ifs <;> simp

/-- The partial trace of a product operator, tensored with the identity: the factors that are traced
out are replaced by their traces. -/
theorem localOpOn_partialTraceOut_productOp (A : Finset Λ)
    (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    localOpOn A (partialTraceOut A (productOp u)) =
      productOp fun x => if x ∈ A then u x else (u x).trace • 1 := by
  have split : ∀ f : Λ → ℂ, ∏ x, f x = (∏ x ∈ A, f x) * ∏ x : {x // x ∉ A}, f x := fun f => by
    rw [← Finset.prod_mul_prod_compl A, Finset.prod_subtype Aᶜ fun x => Finset.mem_compl]
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_localOpOn, opMatrix_productOp]
  split_ifs with h
  · calc partialTraceOut A (productOp u) (fun i => a i) (fun i => b i)
        = ∑ z : ∀ i : {x // x ∉ A}, Fin (d i),
            (∏ x ∈ A, u x (a x) (b x)) * ∏ x : {x // x ∉ A}, u x (z x) (z x) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          refine (opMatrix_productOp u _ _).trans ?_
          rw [split]
          refine congrArg₂ _ (Finset.prod_congr rfl fun x hx => ?_)
            (Finset.prod_congr rfl fun x _ => ?_)
          · simp [Equiv.piEquivPiSubtypeProd, hx]
          · simp [Equiv.piEquivPiSubtypeProd, x.2]
      _ = (∏ x ∈ A, u x (a x) (b x)) * ∏ x : {x // x ∉ A}, (u x).trace := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Fintype.prod_sum fun (x : {x // x ∉ A}) j => u x j j).symm
      _ = _ := by
          rw [split]
          refine congrArg₂ _ (Finset.prod_congr rfl fun x hx => ?_)
            (Finset.prod_congr rfl fun x _ => ?_)
          · rw [if_pos hx]
          · simp [h x x.2, if_neg x.2]
  · obtain ⟨i, hi, hab⟩ : ∃ i, i ∉ A ∧ a i ≠ b i := by simpa using h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hab])).symm

/-- Scalars come out of a product operator. -/
theorem productOp_smul (c : Λ → ℂ) (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productOp (fun x => c x • u x) = (∏ x, c x) • productOp u := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, show opMatrix ((∏ x, c x) • productOp u) =
    (∏ x, c x) • opMatrix (productOp u) from map_smul _ _ _, Matrix.smul_apply, opMatrix_productOp]
  simp [Finset.prod_mul_distrib]

/-- The matrix units of a finite volume are the products of matrix units. -/
theorem toEuclideanCLM_single (u v : ∀ x : Λ, Fin (d x)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single u v 1) =
      (productOp fun x => Matrix.single (u x) (v x) 1 : VolumeOp d Λ) := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, opMatrix, StarAlgEquiv.symm_apply_apply]
  simp only [Matrix.single_apply, Fintype.prod_boole, funext_iff, forall_and]

/-- Linear maps that agree on the product operators of a finite volume are equal. -/
theorem ext_productOp {M : Type*} [AddCommMonoid M] [Module ℂ M] {f g : VolumeOp d Λ →ₗ[ℂ] M}
    (h : ∀ u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ, f (productOp u) = g (productOp u)) :
    f = g := by
  let e : Matrix (∀ x : Λ, Fin (d x)) (∀ x : Λ, Fin (d x)) ℂ →ₗ[ℂ] VolumeOp d Λ :=
    (Matrix.toEuclideanCLM (n := ∀ x : Λ, Fin (d x)) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  have key : f ∘ₗ e = g ∘ₗ e := Matrix.ext_linearMap ℂ fun u v => LinearMap.ext_ring <| by
    change f (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single u v 1)) =
      g (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single u v 1))
    rw [toEuclideanCLM_single, h]
  refine LinearMap.ext fun a => ?_
  have h := LinearMap.congr_fun key (opMatrix a)
  exact (congrArg f ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply a).symm).trans
    (h.trans (congrArg g ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply a)))

/-- In a larger volume a product operator has the identity at the new sites. -/
theorem includeOp_productOp {X : Finset V} (h : X ⊆ Λ)
    (u : ∀ x : X, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    includeOp h (productOp u) =
      productOp fun x : Λ => if hx : (x : V) ∈ X then u ⟨x, hx⟩ else 1 := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_includeOp, opMatrix_productOp, opMatrix_productOp]
  split_ifs with hc
  · refine Finset.prod_of_injOn (fun x : X => (⟨x.1, h x.2⟩ : Λ))
      (fun x _ y _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun i _ hi => ?_) fun x _ => ?_
    · have hi' : (i : V) ∉ X := fun hx => hi ⟨⟨i, hx⟩, by simp, rfl⟩
      rw [dif_neg hi', hc i hi', Matrix.one_apply_eq]
    · rw [dif_pos x.2]
  · obtain ⟨i, hi, hab⟩ : ∃ i : Λ, (i : V) ∉ X ∧ a i ≠ b i := by simpa using hc
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [dif_neg hi, Matrix.one_apply_ne hab])).symm

end Published3.SpinSystem
