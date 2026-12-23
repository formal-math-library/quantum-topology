import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureReduction
import Canon.Other.Proofs.Manifold.IntegralForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The signature along a subspace and its polar complement

For a quadratic form on a finite-dimensional real space, degenerate or not, the signature is the
sum of those of the restrictions to a subspace and to its polar complement. For a symmetric
matrix this splits off a principal block, and when the matrix is unimodular the other summand is
the complementary block of the inverse.

## Main results

* `QuadraticForm.sigPos_sub_sigNeg_add_polar`
* `Canon.IntegralForm.signature_eq_add_polar`
* `Canon.IntegralForm.signature_eq_add_submatrix_inv`
-/

open Module QuadraticMap Matrix

namespace QuadraticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The signature is the sum of those on a subspace and on its polar complement. -/
theorem sigPos_sub_sigNeg_add_polar (Q : QuadraticForm ℝ V) (U W : Submodule ℝ V)
    (hW : ∀ v, v ∈ W ↔ ∀ u ∈ U, QuadraticMap.polar Q v u = 0) :
    (sigPos (Q.restrict U) : ℤ) - sigNeg (Q.restrict U) +
      ((sigPos (Q.restrict W) : ℤ) - sigNeg (Q.restrict W)) = (sigPos Q : ℤ) - sigNeg Q := by
  set S : Submodule ℝ V := U ⊔ W with hS'
  have hsplit : ∀ u ∈ U, ∀ w ∈ W, Q (u + w) = Q u + Q w := fun u hu w hw => by
    have h := (hW w).1 hw u hu
    rw [QuadraticMap.polar, add_comm w u] at h
    linarith
  -- the sum covers the form on `U + W`
  let f : U × W →ₗ[ℝ] S := LinearMap.coprod (Submodule.inclusion le_sup_left)
    (Submodule.inclusion le_sup_right)
  have hf : Function.Surjective f := fun ⟨v, hv⟩ => by
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
    exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), Subtype.ext rfl⟩
  have hcomp : (Q.restrict S).comp f = (Q.restrict U).prod (Q.restrict W) := by
    ext ⟨u, w⟩
    exact hsplit u u.2 w w.2
  have hp := sigPos_comp_of_surjective (Q.restrict S) f hf
  have hn := sigNeg_comp_of_surjective (Q.restrict S) f hf
  rw [hcomp, (sigPos_prod_and_sigNeg_prod _ _).1] at hp
  rw [hcomp, (sigPos_prod_and_sigNeg_prod _ _).2] at hn
  -- `U + W` is the polar complement of the isotropic subspace `U ∩ W`
  have hI : ∀ x ∈ U ⊓ W, Q x = 0 := fun x hx => by
    have h := (hW x).1 hx.2 x hx.1
    rw [QuadraticMap.polar_self, smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  have hmem : ∀ v, v ∈ S ↔ ∀ x ∈ U ⊓ W, QuadraticMap.polar Q v x = 0 := fun v => by
    refine ⟨fun hv x hx => ?_, fun hv => ?_⟩
    · obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
      rw [polar_add_left, (hW w).1 hw x hx.1, QuadraticMap.polar_comm Q u x,
        (hW x).1 hx.2 u hu, add_zero]
    · let b : U →ₗ[ℝ] Dual ℝ U := (LinearMap.lcomp ℝ ℝ U.subtype).comp (Q.polarBilin.comp U.subtype)
      let φ : Dual ℝ U := (Q.polarBilin v).comp U.subtype
      have hker : φ ∈ (LinearMap.ker b).dualAnnihilator := by
        refine (Submodule.mem_dualAnnihilator φ).2 fun u hu => ?_
        refine hv u ⟨u.2, (hW u).2 fun w hw => ?_⟩
        exact LinearMap.congr_fun (LinearMap.mem_ker.1 hu) ⟨w, hw⟩
      have hb : b.dualMap.comp (Module.evalEquiv ℝ U).toLinearMap = b := by
        ext u w
        simp [b, QuadraticMap.polar_comm]
      rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
      obtain ⟨ψ, hψ⟩ := hker
      obtain ⟨u, rfl⟩ := (Module.evalEquiv ℝ U).surjective ψ
      refine Submodule.mem_sup.2 ⟨u, u.2, v - u, (hW _).2 fun w hw => ?_, add_sub_cancel _ _⟩
      have h := LinearMap.congr_fun ((LinearMap.congr_fun hb u).symm.trans hψ) ⟨w, hw⟩
      simp only [b, φ, LinearMap.comp_apply, LinearMap.lcomp_apply, Submodule.coe_subtype,
        QuadraticMap.polarBilin_apply_apply] at h
      rw [sub_eq_add_neg, polar_add_left, polar_neg_left, h, add_neg_cancel]
  rw [← sigPos_sub_sigNeg_restrict Q (U ⊓ W) S hI hmem]
  omega

end QuadraticForm

namespace Canon.IntegralForm

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma realForm_eq_dotProduct (A : Matrix n n ℤ) (x : n → ℝ) :
    realForm A x = x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
  simp [realForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

lemma polar_realForm {A : Matrix n n ℤ} (hA : A.IsSymm) (x y : n → ℝ) :
    QuadraticMap.polar (realForm A) x y = 2 * (x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ y)) := by
  have hs : ((A.map (Int.cast : ℤ → ℝ)))ᵀ = A.map (Int.cast : ℤ → ℝ) := by
    rw [← Matrix.transpose_map, hA.eq]
  have h : y ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  simp only [QuadraticMap.polar, realForm_eq_dotProduct, mulVec_add, dotProduct_add,
    add_dotProduct, h]
  ring

/-- The vectors that a matrix carries to vectors vanishing on a set of indices. -/
def polarSubspace (A : Matrix n n ℤ) (s : Finset n) : Submodule ℝ (n → ℝ) where
  carrier := {x | ∀ i ∈ s, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy i hi := by simp [mulVec_add, hx i hi, hy i hi]
  smul_mem' c x hx i hi := by simp [mulVec_smul, hx i hi]

lemma sum_dite_mem {M : Type*} [AddCommMonoid M] (s : Finset n) (f : s → ℝ) (g : n → ℝ → M)
    (hg : ∀ i, g i 0 = 0) :
    (∑ i, g i (if h : i ∈ s then f ⟨i, h⟩ else 0)) = ∑ i : s, g i (f i) := by
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [dif_neg hi, hg],
    ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]

/-- The signature is that of a principal block plus that of the form on the vectors which the
matrix carries to vectors vanishing on the block. -/
theorem signature_eq_add_polar {A : Matrix n n ℤ} (hA : A.IsSymm) (s : Finset n) :
    signature A = signature (A.submatrix (fun i : s => i.1) fun i => i.1) +
      ((sigPos ((realForm A).restrict (polarSubspace A s)) : ℤ) -
        sigNeg ((realForm A).restrict (polarSubspace A s))) := by
  let U : Submodule ℝ (n → ℝ) :=
    { carrier := {x | ∀ i ∉ s, x i = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
      smul_mem' := fun c x hx i hi => by simp [hx i hi] }
  have hW : ∀ v, v ∈ polarSubspace A s ↔
      ∀ u ∈ U, QuadraticMap.polar (realForm A) v u = 0 := fun v => by
    refine ⟨fun hv u hu => ?_, fun hv i hi => ?_⟩
    · rw [QuadraticMap.polar_comm, polar_realForm hA, dotProduct,
        Finset.sum_eq_zero fun i _ => ?_, mul_zero]
      by_cases hi : i ∈ s
      · rw [hv i hi, mul_zero]
      · rw [hu i hi, zero_mul]
    · have h := hv (Pi.single i (1 : ℝ)) fun j hj =>
        Pi.single_eq_of_ne (fun e : j = i => hj (e.symm ▸ hi)) _
      rw [QuadraticMap.polar_comm, polar_realForm hA, single_one_dotProduct] at h
      linarith
  rw [signature, ← QuadraticForm.sigPos_sub_sigNeg_add_polar (realForm A) U _ hW]
  congr 1
  let e : U ≃ₗ[ℝ] (s → ℝ) :=
    { toFun := fun x i => x.1 i
      invFun := fun y => ⟨fun i => if h : i ∈ s then y ⟨i, h⟩ else 0,
        fun i hi => dif_neg hi⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun i => by
        by_cases hi : i ∈ s
        · exact dif_pos hi
        · exact (dif_neg hi).trans (x.2 i hi).symm)
      right_inv := fun y => funext fun i => dif_pos i.2 }
  have heq : ((realForm A).restrict U).Equivalent
      (realForm (A.submatrix (fun i : s => i.1) fun i => i.1)) := ⟨⟨e, fun x => by
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    show realForm (A.submatrix (fun i : s => i.1) fun i => i.1) (e (e.symm y)) =
      realForm A (fun i => if h : i ∈ s then y ⟨i, h⟩ else 0)
    rw [e.apply_symm_apply]
    simp only [realForm_eq_dotProduct, dotProduct, mulVec, Matrix.map_apply, Matrix.submatrix_apply]
    refine Eq.trans ?_ (sum_dite_mem s y (fun i c => c * ∑ j, (A i j : ℝ) *
      if h : j ∈ s then y ⟨j, h⟩ else 0) fun i => zero_mul _).symm
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    exact (sum_dite_mem s y (fun j c => (A i j : ℝ) * c) fun j => mul_zero _).symm⟩⟩
  rw [signature, heq.sigPos_eq, heq.sigNeg_eq]

/-- For a unimodular matrix the second summand is the signature of the complementary block of the
inverse. -/
theorem signature_eq_add_submatrix_inv {A : Matrix n n ℤ} (hA : A.IsSymm) (hu : IsUnit A.det)
    (s : Finset n) :
    signature A = signature (A.submatrix (fun i : s => i.1) fun i => i.1) +
      signature (A⁻¹.submatrix (fun i : (sᶜ : Finset n) => i.1) fun i => i.1) := by
  rw [signature_eq_add_polar hA s]
  congr 1
  set B : Matrix n n ℝ := A.map (Int.cast : ℤ → ℝ) with hB
  set C : Matrix n n ℝ := A⁻¹.map (Int.cast : ℤ → ℝ) with hC
  have hBC : B * C = 1 := by
    show A.map (Int.castRingHom ℝ) * A⁻¹.map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, mul_nonsing_inv A hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have hCB : C * B = 1 := mul_eq_one_comm.1 hBC
  let ext : ((sᶜ : Finset n) → ℝ) → n → ℝ := fun y i => if h : i ∈ sᶜ then y ⟨i, h⟩ else 0
  have hext : ∀ y i, i ∈ s → ext y i = 0 := fun y i hi => dif_neg (by simpa using hi)
  let e : ((sᶜ : Finset n) → ℝ) ≃ₗ[ℝ] polarSubspace A s :=
    { toFun := fun y => ⟨C *ᵥ ext y, fun i hi => by
        rw [mulVec_mulVec, ← hB, hBC, one_mulVec, hext y i hi]⟩
      invFun := fun x i => (B *ᵥ x.1) i
      map_add' := fun y z => Subtype.ext (by
        show C *ᵥ ext (y + z) = C *ᵥ ext y + C *ᵥ ext z
        rw [show ext (y + z) = ext y + ext z from funext fun i => by
          by_cases h : i ∈ sᶜ <;> simp only [ext, h, dite_true, dite_false, Pi.add_apply,
            add_zero], mulVec_add])
      map_smul' := fun c y => Subtype.ext (by
        show C *ᵥ ext (c • y) = c • (C *ᵥ ext y)
        rw [show ext (c • y) = c • ext y from funext fun i => by
          by_cases h : i ∈ sᶜ <;> simp only [ext, h, dite_true, dite_false, Pi.smul_apply,
            smul_zero], mulVec_smul])
      left_inv := fun y => funext fun i => by
        simp only [mulVec_mulVec, hBC, one_mulVec]
        exact dif_pos i.2
      right_inv := fun x => Subtype.ext (by
        show C *ᵥ ext (fun i => (B *ᵥ x.1) i) = x.1
        rw [show ext (fun i => (B *ᵥ x.1) i) = B *ᵥ x.1 from funext fun i => by
          by_cases h : i ∈ sᶜ
          · exact dif_pos h
          · exact (dif_neg h).trans (x.2 i (by simpa using h)).symm, mulVec_mulVec, hCB,
          one_mulVec]) }
  have heq : (realForm (A⁻¹.submatrix (fun i : (sᶜ : Finset n) => i.1) fun i => i.1)).Equivalent
      ((realForm A).restrict (polarSubspace A s)) := ⟨⟨e, fun y => by
    show realForm A (C *ᵥ ext y) = _
    rw [realForm_eq_dotProduct, mulVec_mulVec, ← hB, hBC, one_mulVec, dotProduct_comm,
      realForm_eq_dotProduct]
    simp only [dotProduct, mulVec, hC, Matrix.map_apply, Matrix.submatrix_apply, ext]
    refine (sum_dite_mem (sᶜ) y (fun i c => c * ∑ j, (A⁻¹ i j : ℝ) *
      if h : j ∈ sᶜ then y ⟨j, h⟩ else 0) fun i => zero_mul _).trans ?_
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    exact sum_dite_mem (sᶜ) y (fun j c => (A⁻¹ i j : ℝ) * c) fun j => mul_zero _⟩⟩
  rw [signature, heq.sigPos_eq, heq.sigNeg_eq]

end Canon.IntegralForm
