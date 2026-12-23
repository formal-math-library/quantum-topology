import Canon.Lemmas.Soergel.Singular.BalancedRing

/-!
# Tensor products of complexes whose terms are rings

If the terms of two complexes of bimodules are rings on which the middle variables act by
multiplication, then the terms of the tensor product are the balanced tensor products of these
rings.

## Main results

* `Soergel.exists_tensor_equiv`: the terms of the tensor product.
-/

open TensorProduct

noncomputable section

namespace Soergel

open GradedBimoduleComplex

variable {k : Type} [CommRing k] {α κ β : Type} {wl : α → ℤ} {wm : κ → ℤ} {wr : β → ℤ}
  {M : GradedBimoduleComplex k wl wm} {N : GradedBimoduleComplex k wm wr}

/-- The terms of the tensor product of two complexes whose terms are rings. -/
theorem exists_tensor_equiv {ι ι' Ξ : Type} [Finite ι] [Finite ι'] {p : Ξ → ι} {q : Ξ → ι'}
    (hpq : Function.Bijective fun I ↦ (p I, q I)) {R : ι → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra k (R i)] {S : ι' → Type} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)]
    {U : Ξ → Type} [∀ I, CommRing (U I)] [∀ I, Algebra k (U I)] (e : M.carrier ≃ₗ[k] ∀ i, R i)
    (e' : N.carrier ≃ₗ[k] ∀ i, S i) {r : ∀ i, κ → R i} {l : ∀ i, κ → S i}
    (hr : ∀ y m i, e (M.xr y m) i = r i y * e m i) (hl : ∀ y m i, e' (N.xl y m) i = l i y * e' m i)
    (E : ∀ I, Balanced k (r (p I)) (l (q I)) ≃ₐ[k] U I) :
    ∃ E' : (M.tensor N).carrier ≃ₗ[k] ∀ I, U I, ∀ m n I, E' (tmul M N m n) I =
      E I (Balanced.left _ _ (e m (p I)) * Balanced.right _ _ (e' n (q I))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype ι' := Fintype.ofFinite ι'
  have : Fintype Ξ := Fintype.ofInjective _ hpq.1
  let a (i : ι) : R i →ₗ[k] M.carrier := e.symm.toLinearMap ∘ₗ LinearMap.single k R i
  let b (i : ι') : S i →ₗ[k] N.carrier := e'.symm.toLinearMap ∘ₗ LinearMap.single k S i
  have ha (i y x) : M.xr y (a i x) = a i (r i y * x) := e.injective (funext fun j ↦ by
    obtain rfl | hj := eq_or_ne j i
    · simp [a, hr]
    · simp [a, hr, hj])
  have hb (i y x) : N.xl y (b i x) = b i (l i y * x) := e'.injective (funext fun j ↦ by
    obtain rfl | hj := eq_or_ne j i
    · simp [b, hl]
    · simp [b, hl, hj])
  let T (I) := Balanced.toTensor (r (p I)) (l (q I)) (a (p I)) (b (q I)) (ha _) (hb _)
  let F (I) := Balanced.fromTensor (r (p I)) (l (q I)) (LinearMap.proj (p I) ∘ₗ e.toLinearMap)
    (LinearMap.proj (q I) ∘ₗ e'.toLinearMap) (fun y m ↦ hr y m _) (fun y m ↦ hl y m _)
  have hFT (I J x y) : F J (T I (Balanced.left _ _ x * Balanced.right _ _ y)) =
      Balanced.left _ _ (Pi.single (p I) x (p J)) * Balanced.right _ _ (Pi.single (q I) y (q J)) :=
    (congrArg (F J) (Balanced.toTensor_left_mul_right ..)).trans (congrArg₂ (fun x y ↦
      Balanced.left (k := k) (r (p J)) (l (q J)) x * Balanced.right (r (p J)) (l (q J)) y)
        (congrFun (e.apply_symm_apply _) _) (congrFun (e'.apply_symm_apply _) _))
  let f : (M.tensor N).carrier →ₗ[k] ∀ I, U I := LinearMap.pi fun I ↦ (E I).toLinearMap ∘ₗ F I
  let g : (∀ I, U I) →ₗ[k] (M.tensor N).carrier :=
    ∑ I, T I ∘ₗ (E I).symm.toLinearMap ∘ₗ LinearMap.proj I
  refine ⟨.ofLinearMap f g (LinearMap.ext fun u ↦ funext fun J ↦ ?_) ?_, fun m n I ↦ rfl⟩
  · have h₀ (z) : F J (T J z) = z := by
      induction z using Balanced.induction with
      | mul x y => rw [hFT, Pi.single_eq_same, Pi.single_eq_same]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have h₁ (I) (hI : I ≠ J) (z) : F J (T I z) = 0 := by
      induction z using Balanced.induction with
      | mul x y =>
        rw [hFT]
        by_cases h : p J = p I
        · rw [Pi.single_eq_of_ne (i := q I) fun h' ↦ hI (hpq.1 (Prod.ext h h').symm), map_zero,
            mul_zero]
        · rw [Pi.single_eq_of_ne h, map_zero, zero_mul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    refine (congrArg (E J) ?_).trans ((E J).apply_symm_apply (u J))
    rw [LinearMap.sum_apply, map_sum]
    exact (Finset.sum_eq_single J (fun I _ hI ↦ h₁ I hI _) fun h ↦
      (h (Finset.mem_univ _)).elim).trans (h₀ _)
  · refine tensor_ext M N fun m n ↦ ?_
    have hm : m = ∑ i, a i (e m i) := e.injective (by
      rw [map_sum]
      simp [a, Finset.univ_sum_single])
    have hn : n = ∑ i, b i (e' n i) := e'.injective (by
      rw [map_sum]
      simp [b, Finset.univ_sum_single])
    have h (I) : T I ((E I).symm (f (tmul M N m n) I)) =
        tmul M N (a (p I) (e m (p I))) (b (q I) (e' n (q I))) :=
      (congrArg (T I) ((E I).symm_apply_apply _)).trans (Balanced.toTensor_left_mul_right ..)
    refine (LinearMap.sum_apply ..).trans ((Finset.sum_congr rfl fun I _ ↦ h I).trans ?_)
    rw [hpq.sum_comp fun i ↦ tmul M N (a i.1 (e m i.1)) (b i.2 (e' n i.2)), Fintype.sum_prod_type]
    conv_rhs => rw [LinearMap.id_apply, hm, hn]
    simp only [GradedBimoduleComplex.tmul, map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm

end Soergel
