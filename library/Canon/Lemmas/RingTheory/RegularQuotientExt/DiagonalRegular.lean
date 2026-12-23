import Canon.Lemmas.RingTheory.RegularQuotientExt.Diagonal
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Flat algebras over a polynomial ring

Let `F` be an algebra over the polynomial ring `k[z]` which is flat as a module. Then the central
elements `z i ⊗ 1 - 1 ⊗ z i` of `F ⊗[k] Fᵐᵒᵖ` are a regular family: each is regular modulo any set
of the others. For `k[z] ⊗[k] k[z]` this is a statement about monomials, and tensor products with
flat modules keep it.

## Main results

* `CentralRegular.isRegularFamily_diagonal`
-/

noncomputable section

universe u

open TensorProduct

namespace CentralRegular

section Endomorphisms

variable {ι P Q : Type*} [AddCommGroup P] [AddCommGroup Q]

/-- Each of the maps is injective modulo the images of any set of the others. -/
def IsRegularOn (f : ι → P → P) : Prop :=
  ∀ s : Finset ι, ∀ i, i ∉ s → ∀ (x : P) (y : ι → P), f i x = ∑ j ∈ s, f j (y j) →
    ∃ z : ι → P, x = ∑ j ∈ s, f j (z j)

theorem IsRegularOn.of_equiv {f : ι → P → P} {g : ι → Q → Q} (h : IsRegularOn f) (e : P ≃+ Q)
    (he : ∀ i x, e (f i x) = g i (e x)) : IsRegularOn g := fun s i hi x y hxy => by
  obtain ⟨z, hz⟩ := h s i hi (e.symm x) (fun j => e.symm (y j)) (e.injective (by
    simp only [map_sum, he, AddEquiv.apply_symm_apply, hxy]))
  exact ⟨fun j => e (z j), by rw [← e.apply_symm_apply x, hz, map_sum]; simp only [he]⟩

/-- Tensor products with flat modules keep regular families. -/
theorem IsRegularOn.lTensor {R : Type*} [CommRing R] [Module R P] (M : Type*) [AddCommGroup M]
    [Module R M] [Module.Flat R M] {f : ι → P →ₗ[R] P} (h : IsRegularOn fun i => f i) :
    IsRegularOn fun i => (f i).lTensor M := fun s i hi x y hxy => by
  let J : Submodule R P := ⨆ j ∈ s, (f j).range
  have hJ : ∀ j ∈ s, J.mkQ ∘ₗ f j = 0 := fun j hj => LinearMap.ext fun p =>
    (Submodule.Quotient.mk_eq_zero J).2
      ((le_iSup₂_of_le j hj le_rfl : (f j).range ≤ J) (LinearMap.mem_range_self _ p))
  have h₀ : (J.mkQ ∘ₗ f i).lTensor M x = 0 := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
    refine (congrArg (J.mkQ.lTensor M) hxy).trans ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hJ j hj, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  obtain ⟨t, rfl⟩ := (Module.Flat.lTensor_exact M
    (LinearMap.exact_subtype_ker_map (J.mkQ ∘ₗ f i)) x).1 h₀
  clear hxy h₀
  induction t with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨z, hz⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨z + w, by simp only [map_add, hz, hw, Pi.add_apply, Finset.sum_add_distrib]⟩
  | tmul m p =>
    have hp : f i p ∈ J := (Submodule.Quotient.mk_eq_zero J).1 p.2
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hp
    choose q hq using fun j => (μ j).2
    obtain ⟨z, hz⟩ := h s i hi p q (hμ.symm.trans (Finset.sum_congr rfl fun j _ => (hq j).symm))
    exact ⟨fun j => m ⊗ₜ z j, by
      simp only [LinearMap.lTensor_tmul, ← tmul_sum, Submodule.subtype_apply, ← hz]⟩

end Endomorphisms

/-- Differences of coefficients and of the variables are a regular family. -/
theorem isRegularOn_polynomial {σ R : Type*} [CommRing R] (a : σ → R) :
    IsRegularOn fun (i : σ) (p : MvPolynomial σ R) => (.C (a i) - .X i) * p := by
  have h : IsRegularOn fun (i : σ) (p : MvPolynomial σ R) => .X i * p := fun s i hi x y hxy => by
    have hx : x ∈ Ideal.span (MvPolynomial.X '' (s : Set σ)) := by
      rw [MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      have hmem : MvPolynomial.X i * x ∈ Ideal.span (MvPolynomial.X '' (s : Set σ)) := by
        rw [show MvPolynomial.X i * x = _ from hxy]
        exact sum_mem fun j hj => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
      rw [MvPolynomial.mem_ideal_span_X_image] at hmem
      obtain ⟨j, hj, hm'⟩ := hmem (Finsupp.single i 1 + m) (by
        rwa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul,
          ← MvPolynomial.mem_support_iff])
      refine ⟨j, hj, fun h0 => hm' ?_⟩
      rw [Finsupp.add_apply, h0, add_zero, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hi hj
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 hx
    exact ⟨c, by simp only [← hc, smul_eq_mul, mul_comm]⟩
  refine h.of_equiv (AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => .C (a i) - .X i)
    (MvPolynomial.aeval fun i => .C (a i) - .X i) ?_ ?_ :
      MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R).toAddEquiv fun i x => ?_
  · ext i : 1
    simp
  · ext i : 1
    simp
  · simp

variable (k : Type u) [Field k] (σ : Type*)

/-- The differences of the two actions of the variables on a tensor product. -/
def actionDiff (M N : Type*) [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
    [IsScalarTower k (MvPolynomial σ k) M] [AddCommGroup N] [Module k N]
    [Module (MvPolynomial σ k) N] [IsScalarTower k (MvPolynomial σ k) N] (i : σ) :
    M ⊗[k] N →ₗ[MvPolynomial σ k] M ⊗[k] N :=
  (.X i : MvPolynomial σ k) • .id -
    AlgebraTensorModule.lTensor (MvPolynomial σ k) M
      (Module.toModuleEnd k (S := MvPolynomial σ k) N (.X i))

section

variable {k σ} {M N : Type*} [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
  [IsScalarTower k (MvPolynomial σ k) M] [AddCommGroup N] [Module k N]
  [Module (MvPolynomial σ k) N] [IsScalarTower k (MvPolynomial σ k) N]

@[simp]
theorem actionDiff_tmul (i : σ) (m : M) (n : N) : actionDiff k σ M N i (m ⊗ₜ n) =
    ((.X i : MvPolynomial σ k) • m) ⊗ₜ n - m ⊗ₜ ((.X i : MvPolynomial σ k) • n) :=
  rfl

theorem isRegularOn_actionDiff_swap (h : IsRegularOn fun i => actionDiff k σ M N i) :
    IsRegularOn fun i => actionDiff k σ N M i := by
  have he (i : σ) (x : M ⊗[k] N) : TensorProduct.comm k M N (actionDiff k σ M N i x) =
      -actionDiff k σ N M i (TensorProduct.comm k M N x) := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
    | tmul m n => simp
  intro s i hi x y hxy
  have hneg : IsRegularOn fun i x => -actionDiff k σ N M i x :=
    h.of_equiv (TensorProduct.comm k M N).toAddEquiv he
  obtain ⟨z, hz⟩ := hneg s i hi x y (by simp only [hxy, Finset.sum_neg_distrib])
  exact ⟨-z, by simpa only [Pi.neg_apply, map_neg] using hz⟩

theorem isRegularOn_actionDiff_of_flat [Module.Flat (MvPolynomial σ k) M]
    (h : IsRegularOn fun i => actionDiff k σ (MvPolynomial σ k) N i) :
    IsRegularOn fun i => actionDiff k σ M N i :=
  (h.lTensor M).of_equiv (AlgebraTensorModule.cancelBaseChange k (MvPolynomial σ k)
    (MvPolynomial σ k) M N).toAddEquiv fun i x => by
      induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
      | tmul m x =>
        induction x with
        | zero => simp
        | add x y hx hy => rw [tmul_add, map_add, map_add, hx, hy, map_add, map_add]
        | tmul a n => simp [tmul_sub, smul_smul, mul_comm]

end

/-- **Central coordinates over which the algebra is flat give a regular family.** -/
theorem isRegularFamily_diagonal [DecidableEq σ] (F : Type u) [Ring F] [Algebra k F]
    [Algebra (MvPolynomial σ k) F] [IsScalarTower k (MvPolynomial σ k) F]
    [Module.Flat (MvPolynomial σ k) F] : IsRegularFamily (diagonal k σ F) := by
  have : Module.Flat (MvPolynomial σ k) Fᵐᵒᵖ :=
    .of_linearEquiv (MulOpposite.opLinearEquiv (MvPolynomial σ k)).symm
  have h₀ : IsRegularOn fun i => actionDiff k σ (MvPolynomial σ k) (MvPolynomial σ k) i := by
    refine (isRegularOn_polynomial (R := MvPolynomial σ k) .X).of_equiv
      (MvPolynomial.algebraTensorAlgEquiv k (MvPolynomial σ k)).symm.toAddEquiv fun i x => ?_
    have h := (MvPolynomial.algebraTensorAlgEquiv (σ := σ) k (MvPolynomial σ k)).symm.commutes
      (.X i)
    rw [MvPolynomial.algebraMap_eq] at h
    have hmul (x : MvPolynomial σ k ⊗[k] MvPolynomial σ k) :
        actionDiff k σ (MvPolynomial σ k) (MvPolynomial σ k) i x =
          (.X i ⊗ₜ 1 - 1 ⊗ₜ .X i) * x := by
      induction x with
      | zero => simp
      | add x y hx hy => rw [map_add, mul_add, hx, hy]
      | tmul a b => simp [sub_mul]
    simp [h, hmul]
  have h : IsRegularOn fun i => actionDiff k σ F Fᵐᵒᵖ i :=
    isRegularOn_actionDiff_of_flat <| isRegularOn_actionDiff_swap <|
      isRegularOn_actionDiff_of_flat h₀
  have hmul (i : σ) (x : F ⊗[k] Fᵐᵒᵖ) :
      actionDiff k σ F Fᵐᵒᵖ i x = (diagonal k σ F i : F ⊗[k] Fᵐᵒᵖ) * x := by
    induction x with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, hx, hy]
    | tmul a b =>
      rw [coe_diagonal, actionDiff_tmul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, Algebra.smul_def, Algebra.smul_def]
  have hmem (s : Finset σ) (x : F ⊗[k] Fᵐᵒᵖ) : x ∈ centralSpan (diagonal k σ F) s ↔
      ∃ z : σ → F ⊗[k] Fᵐᵒᵖ, x = ∑ j ∈ s, actionDiff k σ F Fᵐᵒᵖ j (z j) := by
    rw [centralSpan, Submodule.mem_span_image_finset_iff_exists_fun']
    simp only [hmul, smul_eq_mul, commute_coe, eq_comm]
  intro s i hi a ha
  rw [hmem] at ha ⊢
  obtain ⟨y, hy⟩ := ha
  exact h s i hi a y ((hmul i a).trans hy)

end CentralRegular

end
