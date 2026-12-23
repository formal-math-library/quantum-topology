/-
One step in lifting the coproduct of a Hopf algebra to a higher power of the uniformiser.
-/
import Canon.Lemmas.StandardForms.FrobeniusSchur.Reduction
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Lifting a coproduct one step

Let `r : A → H` be a reduction of algebras along `W → k`, where `H` is a Hopf algebra. A linear
map `Δ : A → A ⊗ A` over the coproduct of `H` that is multiplicative and coassociative modulo `t`
is corrected to one that is so modulo `ϖ t`: a separability element of `H` removes the
multiplicative error, and the vanishing of third coalgebra cohomology the coassociative one.

* `MulMod`: multiplicative modulo `t`.
* `exists_mul_step`, `exists_coassoc_step`: the two corrections.
-/

open Coalgebra
open scoped TensorProduct

namespace StandardForms.FrobeniusSchur

section MulMod

variable {W A B C : Type*} [CommRing W] [Ring A] [Algebra W A] [Ring B] [Algebra W B]
  [Ring C] [Algebra W C] {t : W}

/-- The map `f` is multiplicative modulo `t`. -/
def MulMod (t : W) (f : A →ₗ[W] B) : Prop :=
  ∀ a b, ∃ y, f (a * b) - f a * f b = t • y

theorem mulMod_of_map_mul (f : A →ₗ[W] B) (hf : ∀ a b, f (a * b) = f a * f b) : MulMod t f :=
  fun a b => ⟨0, by simp [hf]⟩

theorem MulMod.comp {g : B →ₗ[W] C} {f : A →ₗ[W] B} (hg : MulMod t g) (hf : MulMod t f) :
    MulMod t (g ∘ₗ f) := by
  intro a b
  obtain ⟨y, hy⟩ := hf a b
  obtain ⟨z, hz⟩ := hg (f a) (f b)
  refine ⟨g y + z, ?_⟩
  rw [smul_add, ← map_smul, ← hy, ← hz, map_sub]
  simp

theorem mulMod_assoc :
    MulMod t (TensorProduct.assoc W A B C).toLinearMap := by
  refine mulMod_of_map_mul _ fun x y => ?_
  exact map_mul (Algebra.TensorProduct.assoc W W W A B C) x y

theorem MulMod.rTensor {f : A →ₗ[W] B} (hf : MulMod t f) : MulMod t (f.rTensor C) := by
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv =>
    obtain ⟨z, hz⟩ := hu
    obtain ⟨z', hz'⟩ := hv
    exact ⟨z + z', by rw [smul_add, ← hz, ← hz', add_mul, map_add, map_add, add_mul]; abel⟩
  | tmul a c =>
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨z, hz⟩ := hu
      obtain ⟨z', hz'⟩ := hv
      exact ⟨z + z', by rw [smul_add, ← hz, ← hz', mul_add, map_add, map_add, mul_add]; abel⟩
    | tmul a' c' =>
      obtain ⟨z, hz⟩ := hf a a'
      refine ⟨z ⊗ₜ (c * c'), ?_⟩
      rw [TensorProduct.smul_tmul', ← hz, TensorProduct.sub_tmul]
      simp

theorem MulMod.lTensor {f : A →ₗ[W] B} (hf : MulMod t f) : MulMod t (f.lTensor C) := by
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add u v hu hv =>
    obtain ⟨z, hz⟩ := hu
    obtain ⟨z', hz'⟩ := hv
    exact ⟨z + z', by rw [smul_add, ← hz, ← hz', add_mul, map_add, map_add, add_mul]; abel⟩
  | tmul c a =>
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨z, hz⟩ := hu
      obtain ⟨z', hz'⟩ := hv
      exact ⟨z + z', by rw [smul_add, ← hz, ← hz', mul_add, map_add, map_add, mul_add]; abel⟩
    | tmul c' a' =>
      obtain ⟨z, hz⟩ := hf a a'
      refine ⟨(c * c') ⊗ₜ z, ?_⟩
      rw [← TensorProduct.tmul_smul, ← hz, TensorProduct.tmul_sub]
      simp

end MulMod

section Coassoc

variable {W A : Type*} [CommRing W] [AddCommGroup A] [Module W A]

/-- The two iterations of a coproduct: `(Δ ⊗ 1) Δ - (1 ⊗ Δ) Δ`. -/
noncomputable def coassocDefect (Δ : A →ₗ[W] A ⊗[W] A) : A →ₗ[W] A ⊗[W] (A ⊗[W] A) :=
  (TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ - Δ.lTensor A ∘ₗ Δ

/-- The coboundary of a map `A → A ⊗ A` along a coproduct `Δ`. -/
noncomputable def coboundaryTwo (Δ E : A →ₗ[W] A ⊗[W] A) : A →ₗ[W] A ⊗[W] (A ⊗[W] A) :=
  E.lTensor A ∘ₗ Δ - (TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ E +
    Δ.lTensor A ∘ₗ E - (TensorProduct.assoc W A A A).toLinearMap ∘ₗ E.rTensor A ∘ₗ Δ

/-- The coboundary of a map `A → A ⊗ (A ⊗ A)` along a coproduct `Δ`. -/
noncomputable def coboundaryThree (Δ : A →ₗ[W] A ⊗[W] A) (D : A →ₗ[W] A ⊗[W] (A ⊗[W] A)) :
    A →ₗ[W] A ⊗[W] (A ⊗[W] (A ⊗[W] A)) :=
  D.lTensor A ∘ₗ Δ -
      (TensorProduct.assoc W A A (A ⊗[W] A)).toLinearMap ∘ₗ Δ.rTensor (A ⊗[W] A) ∘ₗ D +
    ((TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A).lTensor A ∘ₗ D -
    (Δ.lTensor A).lTensor A ∘ₗ D +
    (TensorProduct.assoc W A A A).toLinearMap.lTensor A ∘ₗ
      (TensorProduct.assoc W A (A ⊗[W] A) A).toLinearMap ∘ₗ D.rTensor A ∘ₗ Δ

/-- The coboundary of the coassociativity defect of any linear map is zero. -/
theorem coboundaryThree_coassocDefect (Δ : A →ₗ[W] A ⊗[W] A) :
    coboundaryThree Δ (coassocDefect Δ) = 0 := by
  have hC : ∀ w : A ⊗[W] A,
      ((TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A).lTensor A
          (TensorProduct.assoc W A A A (Δ.rTensor A w)) =
        (TensorProduct.assoc W A A A).toLinearMap.lTensor A
          (TensorProduct.assoc W A (A ⊗[W] A) A ((Δ.lTensor A ∘ₗ Δ).rTensor A w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply]
      generalize Δ x = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul p q =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
  have hD : ∀ w : A ⊗[W] A,
      (Δ.lTensor A).lTensor A (TensorProduct.assoc W A A A (Δ.rTensor A w)) =
        TensorProduct.assoc W A A (A ⊗[W] A) (Δ.rTensor (A ⊗[W] A) (Δ.lTensor A w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      generalize Δ x = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul p q => simp
  have hB : ∀ w : A ⊗[W] A,
      TensorProduct.assoc W A A (A ⊗[W] A)
          (Δ.rTensor (A ⊗[W] A) (TensorProduct.assoc W A A A (Δ.rTensor A w))) =
        (TensorProduct.assoc W A A A).toLinearMap.lTensor A
          (TensorProduct.assoc W A (A ⊗[W] A) A
            (((TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ).rTensor A w)) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      generalize Δ x = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul p q =>
        simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul]
        generalize Δ p = z'
        induction z' using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
        | tmul p' q' => simp
  have hA : ∀ w : A ⊗[W] A,
      ((TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ).lTensor A w =
        ((TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A).lTensor A
          (Δ.lTensor A w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y => simp
  have hE : ∀ w : A ⊗[W] A,
      (Δ.lTensor A ∘ₗ Δ).lTensor A w = (Δ.lTensor A).lTensor A (Δ.lTensor A w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x y => simp
  ext a
  simp only [coboundaryThree, coassocDefect, LinearMap.lTensor_sub, LinearMap.rTensor_sub,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    LinearEquiv.coe_coe, LinearMap.zero_apply]
  rw [hA, hE, hB, hC, hD]
  abel

end Coassoc

section Step

variable {W k A H : Type*} [CommRing W] [Field k] [Algebra W k] {ϖ : W}
  [Ring A] [Algebra W A] [Ring H] [HopfAlgebra k H] [Algebra W H] [IsScalarTower W k H]
  {ι : Type*}

/-- The reduction of `A ⊗ A`. -/
noncomputable def reduceTwo (r : A →ₐ[W] H) : A ⊗[W] A →ₗ[W] H ⊗[k] H :=
  tensorReduce r.toLinearMap r.toLinearMap

/-- The reduction of `A ⊗ (A ⊗ A)`. -/
noncomputable def reduceThree (r : A →ₐ[W] H) : A ⊗[W] (A ⊗[W] A) →ₗ[W] H ⊗[k] (H ⊗[k] H) :=
  tensorReduce r.toLinearMap (reduceTwo r)

/-- The reduction of `A ⊗ (A ⊗ (A ⊗ A))`. -/
noncomputable def reduceFour (r : A →ₐ[W] H) :
    A ⊗[W] (A ⊗[W] (A ⊗[W] A)) →ₗ[W] H ⊗[k] (H ⊗[k] (H ⊗[k] H)) :=
  tensorReduce r.toLinearMap (reduceThree r)

variable (r : A →ₐ[W] H)

@[simp]
theorem reduceTwo_tmul (x y : A) : reduceTwo (k := k) r (x ⊗ₜ[W] y) = r x ⊗ₜ[k] r y := by
  simp [reduceTwo]

@[simp]
theorem reduceThree_tmul (x : A) (y : A ⊗[W] A) :
    reduceThree (k := k) r (x ⊗ₜ[W] y) = r x ⊗ₜ[k] reduceTwo r y := by
  simp [reduceThree]

@[simp]
theorem reduceFour_tmul (x : A) (y : A ⊗[W] (A ⊗[W] A)) :
    reduceFour (k := k) r (x ⊗ₜ[W] y) = r x ⊗ₜ[k] reduceThree r y := by
  simp [reduceFour]

theorem reduceTwo_mul (x y : A ⊗[W] A) :
    reduceTwo (k := k) r (x * y) = reduceTwo r x * reduceTwo r y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [add_mul, map_add, hu, hv]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [mul_add, map_add, hu, hv]
    | tmul a' b' => simp

theorem reduceThree_mul (x y : A ⊗[W] (A ⊗[W] A)) :
    reduceThree (k := k) r (x * y) = reduceThree r x * reduceThree r y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [add_mul, map_add, hu, hv]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [mul_add, map_add, hu, hv]
    | tmul a' b' => simp [reduceTwo_mul]

theorem reduceThree_assoc (x : A ⊗[W] A) (y : A) :
    reduceThree (k := k) r (TensorProduct.assoc W A A A (x ⊗ₜ y)) =
      TensorProduct.assoc k H H H (reduceTwo r x ⊗ₜ r y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
  | tmul a b => simp

variable {r} {g : A →ₗ[W] A ⊗[W] A} {g' : H →ₗ[k] H ⊗[k] H}

theorem reduce_rTensor (hg : ∀ x, reduceTwo r (g x) = g' (r x)) (z : A ⊗[W] A) :
    reduceThree (k := k) r (TensorProduct.assoc W A A A (g.rTensor A z)) =
      TensorProduct.assoc k H H H (g'.rTensor H (reduceTwo r z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [reduceThree_assoc, hg]

theorem reduce_lTensor (hg : ∀ x, reduceTwo r (g x) = g' (r x)) (z : A ⊗[W] A) :
    reduceThree (k := k) r (g.lTensor A z) = g'.lTensor H (reduceTwo r z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a b => simp [hg]

theorem reduce_coboundaryTwo {Δ E : A →ₗ[W] A ⊗[W] A} {Δ' E' : H →ₗ[k] H ⊗[k] H}
    (hΔ : ∀ x, reduceTwo r (Δ x) = Δ' (r x)) (hE : ∀ x, reduceTwo r (E x) = E' (r x)) (x : A) :
    reduceThree r (coboundaryTwo Δ E x) = coboundaryTwo Δ' E' (r x) := by
  simp only [coboundaryTwo, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_add, map_sub, reduce_rTensor hΔ, reduce_rTensor hE,
    reduce_lTensor hΔ, reduce_lTensor hE, hΔ, hE]

theorem reduce_coboundaryThree {Δ : A →ₗ[W] A ⊗[W] A} {Δ' : H →ₗ[k] H ⊗[k] H}
    {D : A →ₗ[W] A ⊗[W] (A ⊗[W] A)} {D' : H →ₗ[k] H ⊗[k] (H ⊗[k] H)}
    (hΔ : ∀ x, reduceTwo r (Δ x) = Δ' (r x)) (hD : ∀ x, reduceThree r (D x) = D' (r x)) (x : A) :
    reduceFour r (coboundaryThree Δ D x) = coboundaryThree Δ' D' (r x) := by
  have h1 : ∀ z, reduceFour (k := k) r (D.lTensor A z) = D'.lTensor H (reduceTwo r z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp [hD]
  have h2 : ∀ z : A ⊗[W] (A ⊗[W] A),
      reduceFour (k := k) r (TensorProduct.assoc W A A _ (Δ.rTensor (A ⊗[W] A) z)) =
        TensorProduct.assoc k H H _ (Δ'.rTensor (H ⊗[k] H) (reduceThree r z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, reduceThree_tmul, ← hΔ]
      generalize Δ a = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul p q => simp
  have h3 : ∀ z : A ⊗[W] (A ⊗[W] A),
      reduceFour (k := k) r
          (((TensorProduct.assoc W A A A).toLinearMap ∘ₗ Δ.rTensor A).lTensor A z) =
        ((TensorProduct.assoc k H H H).toLinearMap ∘ₗ Δ'.rTensor H).lTensor H
          (reduceThree r z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp [reduce_rTensor hΔ]
  have h4 : ∀ z : A ⊗[W] (A ⊗[W] A),
      reduceFour (k := k) r ((Δ.lTensor A).lTensor A z) =
        (Δ'.lTensor H).lTensor H (reduceThree r z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b => simp [reduce_lTensor hΔ]
  have h5 : ∀ z : A ⊗[W] A,
      reduceFour (k := k) r ((TensorProduct.assoc W A A A).toLinearMap.lTensor A
          (TensorProduct.assoc W A (A ⊗[W] A) A (D.rTensor A z))) =
        (TensorProduct.assoc k H H H).toLinearMap.lTensor H
          (TensorProduct.assoc k H (H ⊗[k] H) H (D'.rTensor H (reduceTwo r z))) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, reduceTwo_tmul, ← hD]
      generalize D a = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | tmul p q => simp [reduceThree_assoc]
  simp only [coboundaryThree, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    map_add, map_sub]
  simp only [← LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, LinearMap.comp_apply, h1, h2, h3, h4, h5, hΔ, hD]

variable [IsDomain W] [Finite ι] (h : IsResidueField ϖ k) (b : Module.Basis ι W A) (c : Module.Basis ι k H)
  (hr : ∀ i, r (b i) = c i)

include h b c hr in
/-- The multiplicative error of a lifted coproduct is removed one power higher. -/
theorem exists_mul_step (e : H ⊗[k] H) (he1 : LinearMap.mul' k H e = 1)
    (hea : ∀ a : H, (a ⊗ₜ[k] (1 : H)) * e = e * ((1 : H) ⊗ₜ[k] a))
    {t u : W} (ht : t = ϖ * u) (ht0 : t ≠ 0) (Δ : A →ₗ[W] A ⊗[W] A)
    (hΔ : ∀ x, reduceTwo r (Δ x) = comul (R := k) (r x)) (hmul : MulMod t Δ) :
    ∃ G : A →ₗ[W] A ⊗[W] A, MulMod (ϖ * t) (Δ + t • G) := by
  have hb2 : ∀ p, reduceTwo r ((b.tensorProduct b) p) = (c.tensorProduct c) p := fun p => by
    simp [Module.Basis.tensorProduct_apply', hr]
  have hsur : Function.Surjective r :=
    (isReduction_of_basis h b c r.toLinearMap hr).1
  have hred2 : IsReduction ϖ (reduceTwo (k := k) r) :=
    isReduction_of_basis h _ _ _ hb2
  -- the error as a bilinear map, and its reduction
  let err : A ⊗[W] A →ₗ[W] A ⊗[W] A :=
    Δ ∘ₗ LinearMap.mul' W A - LinearMap.mul' W (A ⊗[W] A) ∘ₗ TensorProduct.map Δ Δ
  have herr : ∀ x, ∃ y, err x = t • y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a a' =>
      obtain ⟨y, hy⟩ := hmul a a'
      exact ⟨y, by simpa [err] using hy⟩
    | add x x' hx hx' =>
      obtain ⟨y, hy⟩ := hx
      obtain ⟨y', hy'⟩ := hx'
      exact ⟨y + y', by rw [map_add, hy, hy', smul_add]⟩
  obtain ⟨g, hg⟩ := exists_eq_smul_linearMap (b.tensorProduct b) t err herr
  have hg' : ∀ a a' : A, Δ (a * a') - Δ a * Δ a' = t • g (a ⊗ₜ a') := fun a a' => by
    simpa [err] using LinearMap.congr_fun hg (a ⊗ₜ a')
  obtain ⟨C, hC⟩ := exists_descend (b.tensorProduct b) (c.tensorProduct c) hb2
    (reduceTwo (k := k) r ∘ₗ g)
  have hC' : ∀ a a' : A, C (r a ⊗ₜ r a') = reduceTwo r (g (a ⊗ₜ a')) := fun a a' => by
    simpa using hC (a ⊗ₜ a')
  have hco : ∀ x y z : H, comul (R := k) x * C (y ⊗ₜ z) - C ((x * y) ⊗ₜ z) +
      C (x ⊗ₜ (y * z)) - C (x ⊗ₜ y) * comul (R := k) z = 0 := by
    intro x y z
    obtain ⟨x, rfl⟩ := hsur x
    obtain ⟨y, rfl⟩ := hsur y
    obtain ⟨z, rfl⟩ := hsur z
    have h0 : Δ x * g (y ⊗ₜ z) - g ((x * y) ⊗ₜ z) + g (x ⊗ₜ (y * z)) -
        g (x ⊗ₜ y) * Δ z = 0 := by
      refine smul_injective_of_basis (b.tensorProduct b) ht0 ?_
      simp only [smul_sub, smul_add, smul_zero]
      rw [← mul_smul_comm t (Δ x) (g (y ⊗ₜ z)), ← smul_mul_assoc t (g (x ⊗ₜ y)) (Δ z), ← hg',
        ← hg', ← hg', ← hg']
      simp only [sub_mul, mul_sub, ← mul_assoc]
      abel
    have h1 := congrArg (reduceTwo (k := k) r) h0
    simpa only [map_sub, map_add, map_zero, reduceTwo_mul, hΔ, ← hC', map_mul] using h1
  -- the correction on `H`, from the separability element
  let Γ : H ⊗[k] H → H →ₗ[k] H ⊗[k] H := fun w =>
    LinearMap.mul' k (H ⊗[k] H) ∘ₗ TensorProduct.map comul C ∘ₗ
      (TensorProduct.assoc k H H H).toLinearMap ∘ₗ TensorProduct.mk k (H ⊗[k] H) H w
  have hΓ : ∀ p q a : H, Γ (p ⊗ₜ q) a = comul (R := k) p * C (q ⊗ₜ a) := fun p q a => by
    simp [Γ]
  have hΓ0 : ∀ a : H, Γ 0 a = 0 := fun a => by simp [Γ]
  have hΓadd : ∀ (w w' : H ⊗[k] H) (a : H), Γ (w + w') a = Γ w a + Γ w' a := fun w w' a => by
    simp [Γ]
  have hΓl : ∀ (w : H ⊗[k] H) (a a' : H),
      comul (R := k) a * Γ w a' = Γ ((a ⊗ₜ[k] (1 : H)) * w) a' := by
    intro w a a'
    induction w using TensorProduct.induction_on with
    | zero => simp [hΓ0]
    | tmul p q => simp [hΓ, mul_assoc]
    | add w w' hw hw' => simp only [mul_add, hΓadd, hw, hw']
  have hΓr : ∀ (w : H ⊗[k] H) (a a' : H), Γ (w * ((1 : H) ⊗ₜ[k] a)) a' =
      comul (R := k) (LinearMap.mul' k H w) * C (a ⊗ₜ a') + Γ w (a * a') -
        Γ w a * comul (R := k) a' := by
    intro w a a'
    induction w using TensorProduct.induction_on with
    | zero => simp [hΓ0]
    | add w w' hw hw' =>
      simp only [add_mul, hΓadd, map_add, hw, hw']
      abel
    | tmul p q =>
      have h2 := congrArg (comul (R := k) p * ·) (hco q a a')
      simp only [mul_add, mul_sub, mul_zero, ← mul_assoc] at h2
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hΓ, LinearMap.mul'_apply,
        Bialgebra.comul_mul, ← sub_eq_zero (b := _ + _ - _)]
      rw [← neg_eq_zero]
      refine Eq.trans ?_ h2
      abel
  have hker : ∀ a a' : H, C (a ⊗ₜ a') + Γ e (a * a') - comul (R := k) a * Γ e a' -
      Γ e a * comul (R := k) a' = 0 := by
    intro a a'
    rw [hΓl, hea, hΓr, he1, Bialgebra.comul_one, one_mul]
    abel
  obtain ⟨G, hG⟩ := exists_lift b hred2 (r := r.toLinearMap) (Γ e)
  refine ⟨G, fun a a' => ?_⟩
  obtain ⟨y, hy⟩ := hred2.2 (g (a ⊗ₜ a') + G (a * a') - Δ a * G a' - G a * Δ a') (by
    simp only [map_sub, map_add, reduceTwo_mul, ← hC', hG, AlgHom.toLinearMap_apply, map_mul, hΔ,
      hker])
  refine ⟨y - u • (G a * G a'), ?_⟩
  have h3 : (Δ + t • G) (a * a') - (Δ + t • G) a * (Δ + t • G) a' =
      t • (g (a ⊗ₜ a') + G (a * a') - Δ a * G a' - G a * Δ a') -
        (t * t) • (G a * G a') := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_sub, smul_add, ← hg', add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    abel
  rw [h3, hy, smul_sub, smul_smul, smul_smul, mul_comm ϖ t]
  congr 2
  rw [ht]
  ring

include h b c hr in
/-- The coassociativity error of a lifted coproduct is removed one power higher. -/
theorem exists_coassoc_step
    (hcob : ∀ D : H →ₗ[k] H ⊗[k] (H ⊗[k] H),
      (∀ x y, D (x * y) = D x * comul.lTensor H (comul y) +
        comul.lTensor H (comul x) * D y) → coboundaryThree comul D = 0 →
      ∃ E : H →ₗ[k] H ⊗[k] H,
        (∀ x y, E (x * y) = E x * comul y + comul x * E y) ∧ D = coboundaryTwo comul E)
    {t u : W} (ht : t = ϖ * u) (ht0 : t ≠ 0) (Δ : A →ₗ[W] A ⊗[W] A)
    (hΔ : ∀ x, reduceTwo r (Δ x) = comul (R := k) (r x)) (hmul : MulMod (ϖ * t) Δ)
    (hco : ∀ x, ∃ y, coassocDefect Δ x = t • y) :
    ∃ G : A →ₗ[W] A ⊗[W] A, MulMod (ϖ * t) (Δ + t • G) ∧
      ∀ x, ∃ y, coassocDefect (Δ + t • G) x = (ϖ * t) • y := by
  have hb2 : ∀ p, reduceTwo r ((b.tensorProduct b) p) = (c.tensorProduct c) p := fun p => by
    simp [Module.Basis.tensorProduct_apply', hr]
  have hb3 : ∀ p, reduceThree r ((b.tensorProduct (b.tensorProduct b)) p) =
      (c.tensorProduct (c.tensorProduct c)) p := fun p => by
    simp [Module.Basis.tensorProduct_apply', hr]
  have hsur : Function.Surjective r :=
    (isReduction_of_basis h b c r.toLinearMap hr).1
  have hred2 : IsReduction ϖ (reduceTwo (k := k) r) := isReduction_of_basis h _ _ _ hb2
  have hred3 : IsReduction ϖ (reduceThree (k := k) r) := isReduction_of_basis h _ _ _ hb3
  obtain ⟨g, hg⟩ := exists_eq_smul_linearMap b t (coassocDefect Δ) hco
  obtain ⟨D, hD⟩ := exists_descend b c (r := r.toLinearMap) hr (reduceThree (k := k) r ∘ₗ g)
  have hD' : ∀ x, reduceThree r (g x) = D (r x) := fun x => (hD x).symm
  -- the defect is a cocycle
  have hcyc : coboundaryThree comul D = 0 := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := hsur y
    have h0 : t • coboundaryThree Δ g x = 0 := by
      have h1 := LinearMap.congr_fun (coboundaryThree_coassocDefect Δ) x
      rw [hg] at h1
      simpa only [coboundaryThree, LinearMap.lTensor_smul, LinearMap.rTensor_smul,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_add, smul_sub, LinearMap.zero_apply] using h1
    have h1 : coboundaryThree Δ g x = 0 :=
      smul_injective_of_basis (b.tensorProduct (b.tensorProduct (b.tensorProduct b))) ht0
        (h0.trans (smul_zero t).symm)
    rw [← reduce_coboundaryThree hΔ hD', h1, map_zero]
    rfl
  -- the defect is a derivation
  have hF : ∀ x, reduceThree r (TensorProduct.assoc W A A A (Δ.rTensor A (Δ x))) =
      comul.lTensor H (comul (R := k) (r x)) := fun x => by
    rw [reduce_rTensor hΔ, hΔ]
    exact coassoc_apply (R := k) (r x)
  have hG : ∀ x, reduceThree r (Δ.lTensor A (Δ x)) =
      comul.lTensor H (comul (R := k) (r x)) := fun x => by
    rw [reduce_lTensor hΔ, hΔ]
  have hder : ∀ x y, D (x * y) = D x * comul.lTensor H (comul (R := k) y) +
      comul.lTensor H (comul (R := k) x) * D y := by
    intro x y
    obtain ⟨x, rfl⟩ := hsur x
    obtain ⟨y, rfl⟩ := hsur y
    obtain ⟨z, hz⟩ := ((mulMod_assoc (t := ϖ * t)).comp (hmul.rTensor.comp hmul)) x y
    obtain ⟨z', hz'⟩ := ((hmul.lTensor (C := A)).comp hmul) x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hz hz'
    set F := fun x => TensorProduct.assoc W A A A (Δ.rTensor A (Δ x))
    set G' := fun x => Δ.lTensor A (Δ x)
    have hg' : ∀ x, t • g x = F x - G' x := fun x => (LinearMap.congr_fun hg x).symm
    have h2 : g (x * y) - g x * F y - G' x * g y = ϖ • (z - z') := by
      refine smul_injective_of_basis (b.tensorProduct (b.tensorProduct b)) ht0 ?_
      simp only [smul_sub]
      rw [← smul_mul_assoc t (g x) (F y), ← mul_smul_comm t (G' x) (g y), hg', hg', hg', smul_smul,
        smul_smul]
      rw [mul_comm t ϖ, ← hz, ← hz', sub_mul, mul_sub]
      abel
    have h3 := congrArg (reduceThree (k := k) r) h2
    rw [map_smul, h.smul_eq_zero (M' := H ⊗[k] (H ⊗[k] H)), map_sub, map_sub, reduceThree_mul, reduceThree_mul, hD', hD',
      hD', hF, hG, map_mul] at h3
    rw [← sub_eq_zero, ← h3]
    abel
  obtain ⟨E, hE, hDE⟩ := hcob D hder hcyc
  obtain ⟨G, hG'⟩ := exists_lift b hred2 (r := r.toLinearMap) E
  refine ⟨G, fun a a' => ?_, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := hmul a a'
    obtain ⟨y', hy'⟩ := hred2.2 (G (a * a') - Δ a * G a' - G a * Δ a') (by
      simp only [map_sub, reduceTwo_mul, hG', hΔ, AlgHom.toLinearMap_apply, map_mul, hE]
      abel)
    refine ⟨y + y' - u • (G a * G a'), ?_⟩
    have h3 : (Δ + t • G) (a * a') - (Δ + t • G) a * (Δ + t • G) a' =
        Δ (a * a') - Δ a * Δ a' + t • (G (a * a') - Δ a * G a' - G a * Δ a') -
          (t * t) • (G a * G a') := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_sub, smul_add, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      abel
    rw [h3, hy, hy', smul_sub, smul_add, smul_smul, smul_smul, mul_comm t ϖ]
    congr 2
    rw [ht]
    ring
  · obtain ⟨y, hy⟩ := hred3.2 (g x - coboundaryTwo Δ G x) (by
      rw [map_sub, reduce_coboundaryTwo hΔ (fun z => hG' z), hD', hDE, sub_self])
    refine ⟨y + u • (TensorProduct.assoc W A A A (G.rTensor A (G x)) - G.lTensor A (G x)), ?_⟩
    have h3 : coassocDefect (Δ + t • G) x = t • (g x - coboundaryTwo Δ G x) +
        (t * t) • (TensorProduct.assoc W A A A (G.rTensor A (G x)) - G.lTensor A (G x)) := by
      rw [smul_sub, ← LinearMap.smul_apply t g, ← hg]
      simp only [coassocDefect, coboundaryTwo, LinearMap.lTensor_add, LinearMap.rTensor_add,
        LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_smul,
        LinearEquiv.coe_coe, smul_add, smul_sub, smul_smul]
      abel
    rw [h3, hy, smul_smul, mul_comm t ϖ, smul_add, smul_smul]
    congr 2
    rw [ht]
    ring

end Step

end StandardForms.FrobeniusSchur
