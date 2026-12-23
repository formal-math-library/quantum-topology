import Canon.Lemmas.RingTheory.ComoduleFreeness
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
import Mathlib.LinearAlgebra.TensorProduct.Opposite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A Hopf algebra as a comodule module over a Hopf subalgebra

Let `K` be a subalgebra of a Hopf algebra `H` over a field `k` which is closed under the
comultiplication and the antipode.  This file shows that `H` satisfies the three hypotheses of
Skryabin's freeness argument over `K` acting from the left, and over `Kᵐᵒᵖ` acting from the
right: there is a coaction `rA : K → K ⊗ H` that is an algebra map, the corresponding coaction
on `H` is semilinear and generates `H ⊗ H`, and `rA` stays injective after reduction modulo any
proper two-sided ideal.

Only `S(h₁) h₂ = ε h` and `h₁ S(h₂) = ε h` are used; neither bijectivity nor
anti-multiplicativity of the antipode is needed.
-/

universe u v

open scoped TensorProduct

open TensorProduct LinearMap MulOpposite Coalgebra

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] (K : Subalgebra k H)

section Linear

variable {K} {B : Type*} [Ring B] [Algebra k B]

/-- A linear map on a Hopf algebra that is multiplicative and unital on a subalgebra `K` closed
under the antipode sends `S(y₁) ⊗ y₂`, followed by multiplication, to `ε(y) • 1`, for `y` with
comultiplication in `K ⊗ K`. -/
theorem mul_map_antipode_comul_of_multiplicative (hS : ∀ x ∈ K, antipode k x ∈ K)
    (F : H →ₗ[k] B) (hF1 : F 1 = 1) (hF : ∀ a ∈ K, ∀ b ∈ K, F (a * b) = F a * F b) (y : H)
    (hy : comul (R := k) y ∈ (Algebra.TensorProduct.map K.val K.val).range) :
    LinearMap.mul' k B (TensorProduct.map (F ∘ₗ antipode k) F (comul (R := k) y)) =
      counit (R := k) y • 1 := by
  have key : ∀ t : K ⊗[k] K,
      LinearMap.mul' k B
          (TensorProduct.map (F ∘ₗ antipode k) F (Algebra.TensorProduct.map K.val K.val t)) =
        F (LinearMap.mul' k H
          ((antipode k).rTensor H (Algebra.TensorProduct.map K.val K.val t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hF _ (hS _ a.2) _ b.2]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨t, ht⟩ := hy
  rw [← ht]
  refine (key t).trans ?_
  rw [show Algebra.TensorProduct.map K.val K.val t = comul (R := k) y from ht,
    mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, hF1]

/-- A linear map on a Hopf algebra that is anti-multiplicative and unital on a subalgebra `K`
closed under the antipode sends `F(S y₂) F(y₁)` to `ε(y) • 1`, for `y` with comultiplication in
`K ⊗ K`. -/
theorem mul_map_antipode_comul_of_antimultiplicative (hS : ∀ x ∈ K, antipode k x ∈ K)
    (F : H →ₗ[k] B) (hF1 : F 1 = 1) (hF : ∀ a ∈ K, ∀ b ∈ K, F (a * b) = F b * F a) (y : H)
    (hy : comul (R := k) y ∈ (Algebra.TensorProduct.map K.val K.val).range) :
    LinearMap.mul' k B (TensorProduct.comm k B B
        (TensorProduct.map F (F ∘ₗ antipode k) (comul (R := k) y))) =
      counit (R := k) y • 1 := by
  have key : ∀ t : K ⊗[k] K,
      LinearMap.mul' k B (TensorProduct.comm k B B
          (TensorProduct.map F (F ∘ₗ antipode k) (Algebra.TensorProduct.map K.val K.val t))) =
        F (LinearMap.mul' k H
          ((antipode k).lTensor H (Algebra.TensorProduct.map K.val K.val t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hF _ a.2 _ (hS _ b.2)]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨t, ht⟩ := hy
  rw [← ht]
  refine (key t).trans ?_
  rw [show Algebra.TensorProduct.map K.val K.val t = comul (R := k) y from ht,
    mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul, hF1]

end Linear

/-- An algebra map into `A' ⊗ B` with image in the tensor product of a subalgebra `K'` with `B`
lifts to an algebra map into `K' ⊗ B`. -/
theorem exists_algHom_lift_tensor {A A' B : Type*} [Ring A] [Algebra k A] [Ring A']
    [Algebra k A'] [Ring B] [Algebra k B] (K' : Subalgebra k A') (g : A →ₐ[k] A' ⊗[k] B)
    (hg : ∀ a, g a ∈ (Algebra.TensorProduct.map K'.val (AlgHom.id k B)).range) :
    ∃ r : A →ₐ[k] K' ⊗[k] B,
      ∀ a, Algebra.TensorProduct.map K'.val (AlgHom.id k B) (r a) = g a := by
  have hi : Function.Injective (Algebra.TensorProduct.map K'.val (AlgHom.id k B)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) K'.val.toLinearMap
      Subtype.val_injective
  refine ⟨(AlgEquiv.ofInjective _ hi).symm.toAlgHom.comp (g.codRestrict _ hg), fun a => ?_⟩
  exact congrArg Subtype.val ((AlgEquiv.ofInjective _ hi).apply_symm_apply ⟨g a, hg a⟩)

section Left

/-- A Hopf subalgebra `K` has an algebra map `x ↦ x₂ ⊗ x₁` into `K ⊗ H`. -/
theorem exists_leftCoaction
    (hΔ : ∀ x ∈ K, comul (R := k) x ∈ (Algebra.TensorProduct.map K.val K.val).range) :
    ∃ r : K →ₐ[k] K ⊗[k] H, ∀ x : K,
      Algebra.TensorProduct.map K.val (AlgHom.id k H) (r x) =
        TensorProduct.comm k H H (comul (R := k) (x : H)) := by
  refine exists_algHom_lift_tensor K (((Algebra.TensorProduct.comm k H H).toAlgHom.comp
    (Bialgebra.comulAlgHom k H)).comp K.val) fun x => ?_
  obtain ⟨t, ht⟩ := hΔ x x.2
  refine ⟨Algebra.TensorProduct.map (AlgHom.id k K) K.val (Algebra.TensorProduct.comm k K K t),
    ?_⟩
  change _ = TensorProduct.comm k H H (comul (R := k) (x : H))
  rw [← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

/-- `K ⊗ H` acts on `H ⊗ H` componentwise by left multiplication. -/
theorem tensorAct_apply_eq_mul (t : K ⊗[k] H) (y : H ⊗[k] H) :
    SemilinearCoaction.tensorAct H t y =
      Algebra.TensorProduct.map K.val (AlgHom.id k H) t * y := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, mul_add, hx, hz]
    | tmul m n => simp [Subalgebra.smul_def]

/-- The flipped comultiplication of `H` is semilinear over the coaction of `K`. -/
theorem leftCoaction_semilinear (r : K →ₐ[k] K ⊗[k] H)
    (hr : ∀ x : K, Algebra.TensorProduct.map K.val (AlgHom.id k H) (r x) =
      TensorProduct.comm k H H (comul (R := k) (x : H))) (a : K) (m : H) :
    TensorProduct.comm k H H (comul (R := k) (a • m)) =
      SemilinearCoaction.tensorAct H (r a)
        (TensorProduct.comm k H H (comul (R := k) m)) := by
  rw [tensorAct_apply_eq_mul, hr, Subalgebra.smul_def, smul_eq_mul, Bialgebra.comul_mul]
  exact map_mul (Algebra.TensorProduct.comm k H H) _ _

/-- The image of the flipped comultiplication generates `H ⊗ H` over `K ⊗ H`. -/
theorem leftCoaction_span :
    Submodule.span k (Set.range fun p : (K ⊗[k] H) × H =>
      SemilinearCoaction.tensorAct H p.1
        (TensorProduct.comm k H H (comul (R := k) p.2))) = ⊤ := by
  set W := Submodule.span k (Set.range fun p : (K ⊗[k] H) × H =>
      SemilinearCoaction.tensorAct H p.1
        (TensorProduct.comm k H H (comul (R := k) p.2)))
  -- `Ψ (a ⊗ b) = (1 ⊗ S a) * (b₂ ⊗ b₁)`
  let L : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    TensorProduct.lift (((LinearMap.mul k (H ⊗[k] H)).comp
      ((TensorProduct.mk k H H 1).comp (antipode k))).compl₂
        (TensorProduct.comm k H H).toLinearMap)
  have hLassoc : ∀ z : (H ⊗[k] H) ⊗[k] H, L (TensorProduct.assoc k H H H z) =
      TensorProduct.comm k H H ((LinearMap.mul' k H ∘ₗ (antipode k).rTensor H).rTensor H z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul uv w =>
      induction uv using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [L]
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  have hΨ : ∀ m : H, L ((comul (R := k)).lTensor H (comul (R := k) m)) = m ⊗ₜ[k] 1 := by
    intro m
    rw [← Coalgebra.coassoc_apply, hLassoc, ← LinearMap.rTensor_comp_apply,
      show (LinearMap.mul' k H ∘ₗ (antipode k).rTensor H) ∘ₗ comul (R := k) =
          Algebra.linearMap k H ∘ₗ counit from HopfAlgebra.mul_antipode_rTensor_comul,
      LinearMap.rTensor_comp_apply, Coalgebra.rTensor_counit_comul]
    simp
  have hmem : ∀ (h : H) (z : H ⊗[k] H),
      ((1 : H) ⊗ₜ[k] h) * L ((comul (R := k)).lTensor H z) ∈ W := by
    intro h z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add]; exact W.add_mem hx hy
    | tmul a b =>
      apply Submodule.subset_span
      refine ⟨⟨(1 : K) ⊗ₜ[k] (h * antipode k a), b⟩, ?_⟩
      simp only [tensorAct_apply_eq_mul, LinearMap.lTensor_tmul]
      simp [L, ← mul_assoc]
  rw [eq_top_iff]
  intro y hy'
  clear hy'
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => exact W.add_mem hx hy
  | tmul m h => simpa [hΨ] using hmem h (comul (R := k) m)

/-- An algebra map out of `K` into a nontrivial algebra stays injective after composition with
the coaction of `K`. -/
theorem leftCoaction_injective {B : Type*} [Ring B] [Nontrivial B] [Algebra k B]
    (hΔ : ∀ x ∈ K, comul (R := k) x ∈ (Algebra.TensorProduct.map K.val K.val).range)
    (hS : ∀ x ∈ K, antipode k x ∈ K) (r : K →ₐ[k] K ⊗[k] H)
    (hr : ∀ x : K, Algebra.TensorProduct.map K.val (AlgHom.id k H) (r x) =
      TensorProduct.comm k H H (comul (R := k) (x : H)))
    (f : K →ₐ[k] B) (a : K) (ha : f.toLinearMap.rTensor H (r a) = 0) : a = 0 := by
  obtain ⟨F, hF⟩ :=
    LinearMap.exists_extend (p := Subalgebra.toSubmodule K) f.toLinearMap
  have hF' : ∀ x : K, F (x : H) = f x := fun x => LinearMap.congr_fun hF x
  have hF1 : F 1 = 1 := by simpa using hF' 1
  have hFmul : ∀ x ∈ K, ∀ y ∈ K, F (x * y) = F x * F y := fun x hx y hy => by
    rw [hF' ⟨x, hx⟩, hF' ⟨y, hy⟩, ← map_mul, ← hF' (⟨x, hx⟩ * ⟨y, hy⟩)]; rfl
  have hfac : ∀ t : K ⊗[k] H, f.toLinearMap.rTensor H t =
      F.rTensor H (Algebra.TensorProduct.map K.val (AlgHom.id k H) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [hF']
  -- `ψ (b ⊗ y) = F (S y₂) b ⊗ y₁`
  let P : H ⊗[k] H →ₗ[k] B := LinearMap.mul' k B ∘ₗ TensorProduct.map (F ∘ₗ antipode k) F
  let ψ : B ⊗[k] H →ₗ[k] H ⊗[k] B :=
    (LinearMap.mul' k B ∘ₗ (F ∘ₗ antipode k).rTensor B).lTensor H ∘ₗ
      (TensorProduct.assoc k H H B).toLinearMap ∘ₗ (comul (R := k)).rTensor B ∘ₗ
        (TensorProduct.comm k B H).toLinearMap
  have hψ : ∀ z : H ⊗[k] H, ψ (F.rTensor H (TensorProduct.comm k H H z)) =
      P.lTensor H (TensorProduct.assoc k H H H ((comul (R := k)).rTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u w =>
      simp only [ψ, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply]
      generalize comul (R := k) u = d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul p q => simp [P]
  have hP : ∀ z : K ⊗[k] K,
      (P ∘ₗ comul).lTensor H (Algebra.TensorProduct.map K.val K.val z) =
        ((Algebra.linearMap k B) ∘ₗ counit).lTensor H
          (Algebra.TensorProduct.map K.val K.val z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul]
      congr 1
      simpa [P, Algebra.algebraMap_eq_smul_one] using
        mul_map_antipode_comul_of_multiplicative hS F hF1 hFmul y (hΔ y y.2)
  have h0 : (a : H) ⊗ₜ[k] (1 : B) = 0 := by
    obtain ⟨z, hz⟩ := hΔ a a.2
    change Algebra.TensorProduct.map K.val K.val z = comul (R := k) (a : H) at hz
    have := congrArg ψ ha
    rw [map_zero, hfac, hr, hψ, Coalgebra.coassoc_apply, ← LinearMap.lTensor_comp_apply, ← hz] at this
    rw [hP z, hz,
      LinearMap.lTensor_comp_apply, Coalgebra.lTensor_counit_comul] at this
    simpa using this
  exact Subtype.ext (Algebra.TensorProduct.includeLeft_injective (S := k) (A := H)
    (algebraMap k B).injective (h0.trans (map_zero _).symm))

end Left

section Right

/-- `K.op` has an algebra map `op x ↦ op x₁ ⊗ op x₂` into `K.op ⊗ Hᵐᵒᵖ`. -/
theorem exists_rightCoaction
    (hΔ : ∀ x ∈ K, comul (R := k) x ∈ (Algebra.TensorProduct.map K.val K.val).range) :
    ∃ r : K.op →ₐ[k] K.op ⊗[k] Hᵐᵒᵖ, ∀ x : K.op,
      Algebra.TensorProduct.map K.op.val (AlgHom.id k Hᵐᵒᵖ) (r x) =
        TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap
          (comul (R := k) (unop (x : Hᵐᵒᵖ))) := by
  let g : Hᵐᵒᵖ →ₐ[k] Hᵐᵒᵖ ⊗[k] Hᵐᵒᵖ :=
    (Algebra.TensorProduct.opAlgEquiv k k H H).symm.toAlgHom.comp
      (AlgHom.op (Bialgebra.comulAlgHom k H))
  have hg : ∀ h : H, g (op h) =
      TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap
        (comul (R := k) h) := by
    intro h
    change (Algebra.TensorProduct.opAlgEquiv k k H H).symm (op (comul (R := k) h)) = _
    generalize comul (R := k) h = d
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [op_add, map_add, hx, hy]
    | tmul p q => simp
  obtain ⟨r, hr⟩ := exists_algHom_lift_tensor K.op (g.comp K.op.val) fun x => by
    obtain ⟨t, ht⟩ := hΔ (unop (x : Hᵐᵒᵖ)) x.2
    let o : K →ₗ[k] K.op :=
      (opLinearEquiv k).toLinearMap.restrict (p := Subalgebra.toSubmodule K)
        (q := Subalgebra.toSubmodule K.op) fun _ hy => hy
    refine ⟨TensorProduct.map o ((opLinearEquiv k).toLinearMap ∘ₗ K.val.toLinearMap) t, ?_⟩
    refine Eq.trans ?_ (hg (unop (x : Hᵐᵒᵖ))).symm
    rw [← ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  exact ⟨r, fun x => (hr x).trans (hg (unop (x : Hᵐᵒᵖ)))⟩

/-- Identify `H ⊗ Hᵐᵒᵖ` with `H ⊗ H`; `K.op ⊗ Hᵐᵒᵖ` then acts by right multiplication. -/
theorem tensorAct_op_apply_eq_mul (t : K.op ⊗[k] Hᵐᵒᵖ) (y : H ⊗[k] Hᵐᵒᵖ) :
    (opLinearEquiv k).symm.toLinearMap.lTensor H
      (SemilinearCoaction.tensorAct H t y) =
      (opLinearEquiv k).symm.toLinearMap.lTensor H y *
        TensorProduct.map ((opLinearEquiv k).symm.toLinearMap ∘ₗ K.op.val.toLinearMap)
          (opLinearEquiv k).symm.toLinearMap t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp only [map_add, add_mul, hx, hz]
    | tmul m n => simp [Subalgebra.smul_def]

/-- The comultiplication is semilinear over the coaction of `K.op`. -/
theorem rightCoaction_semilinear (r : K.op →ₐ[k] K.op ⊗[k] Hᵐᵒᵖ)
    (hr : ∀ x : K.op, Algebra.TensorProduct.map K.op.val (AlgHom.id k Hᵐᵒᵖ) (r x) =
      TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap
        (comul (R := k) (unop (x : Hᵐᵒᵖ)))) (a : K.op) (m : H) :
    (opLinearEquiv k).toLinearMap.lTensor H (comul (R := k) (a • m)) =
      SemilinearCoaction.tensorAct H (r a)
        ((opLinearEquiv k).toLinearMap.lTensor H (comul (R := k) m)) := by
  apply (LinearEquiv.lTensor H (opLinearEquiv k : H ≃ₗ[k] Hᵐᵒᵖ).symm).injective
  change (opLinearEquiv k).symm.toLinearMap.lTensor H _ =
    (opLinearEquiv k).symm.toLinearMap.lTensor H _
  rw [tensorAct_op_apply_eq_mul]
  have h1 : ∀ z : H ⊗[k] H, (opLinearEquiv k).symm.toLinearMap.lTensor H
      ((opLinearEquiv k).toLinearMap.lTensor H z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q => simp
  have h2 : ∀ t : K.op ⊗[k] Hᵐᵒᵖ,
      TensorProduct.map ((opLinearEquiv k).symm.toLinearMap ∘ₗ K.op.val.toLinearMap)
          (opLinearEquiv k).symm.toLinearMap t =
        TensorProduct.map (opLinearEquiv k).symm.toLinearMap (opLinearEquiv k).symm.toLinearMap
          (Algebra.TensorProduct.map K.op.val (AlgHom.id k Hᵐᵒᵖ) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q => simp
  have h3 : ∀ z : H ⊗[k] H,
      TensorProduct.map (opLinearEquiv k).symm.toLinearMap (opLinearEquiv k).symm.toLinearMap
        (TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap z) = z :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q => simp
  rw [h1, h1, h2, hr, h3, Subalgebra.smul_def, MulOpposite.smul_eq_mul_unop, Bialgebra.comul_mul]

/-- The image of the comultiplication generates `H ⊗ Hᵐᵒᵖ` over `K.op ⊗ Hᵐᵒᵖ`. -/
theorem rightCoaction_span :
    Submodule.span k (Set.range fun p : (K.op ⊗[k] Hᵐᵒᵖ) × H =>
      SemilinearCoaction.tensorAct H p.1
        ((opLinearEquiv k).toLinearMap.lTensor H (comul (R := k) p.2))) = ⊤ := by
  set W := Submodule.span k (Set.range fun p : (K.op ⊗[k] Hᵐᵒᵖ) × H =>
      SemilinearCoaction.tensorAct H p.1
        ((opLinearEquiv k).toLinearMap.lTensor H (comul (R := k) p.2)))
  -- `L ((a ⊗ b) ⊗ c) = a ⊗ b S(c)`
  let L : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H).lTensor H ∘ₗ
      (TensorProduct.assoc k H H H).toLinearMap
  have hΨ : ∀ m : H, L ((comul (R := k)).rTensor H (comul (R := k) m)) = m ⊗ₜ[k] 1 := by
    intro m
    simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Coalgebra.coassoc_apply]
    rw [← LinearMap.lTensor_comp_apply,
      show (LinearMap.mul' k H ∘ₗ (antipode k).lTensor H) ∘ₗ comul (R := k) =
          Algebra.linearMap k H ∘ₗ counit from HopfAlgebra.mul_antipode_lTensor_comul,
      LinearMap.lTensor_comp_apply, Coalgebra.lTensor_counit_comul]
    simp
  have hL : ∀ (d : H ⊗[k] H) (b : H), L (d ⊗ₜ[k] b) = d * ((1 : H) ⊗ₜ[k] antipode k b) := by
    intro d b
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
    | tmul p q => simp [L]
  let e : H ⊗[k] Hᵐᵒᵖ →ₗ[k] H ⊗[k] H := (opLinearEquiv k).symm.toLinearMap.lTensor H
  have hmem : ∀ (h : H) (z : H ⊗[k] H),
      L ((comul (R := k)).rTensor H z) * ((1 : H) ⊗ₜ[k] h) ∈ W.map e := by
    intro h z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul]; exact (W.map e).add_mem hx hy
    | tmul a b =>
      refine ⟨_, Submodule.subset_span ⟨⟨(1 : K.op) ⊗ₜ[k] op (antipode k b * h), a⟩, rfl⟩, ?_⟩
      simp only [e, tensorAct_op_apply_eq_mul, LinearMap.rTensor_tmul, hL, mul_assoc]
      congr 1
      · generalize comul (R := k) a = d
        induction d using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul p q => simp
      · simp
  have hinj : Function.Injective e :=
    (LinearEquiv.lTensor H (opLinearEquiv k : H ≃ₗ[k] Hᵐᵒᵖ).symm).injective
  rw [eq_top_iff]
  intro y hy'
  clear hy'
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => exact W.add_mem hx hy
  | tmul m h =>
    obtain ⟨w, hw, hwe⟩ := hmem (unop h) (comul (R := k) m)
    have : e (m ⊗ₜ[k] h) = e w := by
      rw [hwe, hΨ]; simp [e]
    rwa [hinj this]

/-- An algebra map out of `K.op` into a nontrivial algebra stays injective after composition with
the coaction of `K.op`. -/
theorem rightCoaction_injective {B : Type*} [Ring B] [Nontrivial B] [Algebra k B]
    (hΔ : ∀ x ∈ K, comul (R := k) x ∈ (Algebra.TensorProduct.map K.val K.val).range)
    (hS : ∀ x ∈ K, antipode k x ∈ K) (r : K.op →ₐ[k] K.op ⊗[k] Hᵐᵒᵖ)
    (hr : ∀ x : K.op, Algebra.TensorProduct.map K.op.val (AlgHom.id k Hᵐᵒᵖ) (r x) =
      TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap
        (comul (R := k) (unop (x : Hᵐᵒᵖ))))
    (f : K.op →ₐ[k] B) (a : K.op) (ha : f.toLinearMap.rTensor Hᵐᵒᵖ (r a) = 0) : a = 0 := by
  obtain ⟨F₀, hF₀⟩ :=
    LinearMap.exists_extend (p := Subalgebra.toSubmodule K.op) f.toLinearMap
  have hF' : ∀ x : K.op, F₀ (x : Hᵐᵒᵖ) = f x := fun x => LinearMap.congr_fun hF₀ x
  let F : H →ₗ[k] B := F₀ ∘ₗ (opLinearEquiv k).toLinearMap
  have hF1 : F 1 = 1 := by simpa [F] using hF' 1
  have hFmul : ∀ x ∈ K, ∀ y ∈ K, F (x * y) = F y * F x := fun x hx y hy => by
    change F₀ (op y * op x) = F₀ (op y) * F₀ (op x)
    rw [hF' ⟨op x, hx⟩, hF' ⟨op y, hy⟩, ← map_mul, ← hF' (⟨op y, hy⟩ * ⟨op x, hx⟩)]; rfl
  let d := (opLinearEquiv k : H ≃ₗ[k] Hᵐᵒᵖ).symm.toLinearMap
  have hfac : ∀ t : K.op ⊗[k] Hᵐᵒᵖ, d.lTensor B (f.toLinearMap.rTensor Hᵐᵒᵖ t) =
      F.rTensor H (TensorProduct.map d d
        (Algebra.TensorProduct.map K.op.val (AlgHom.id k Hᵐᵒᵖ) t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [F, d, hF']
  have h3 : ∀ z : H ⊗[k] H, TensorProduct.map d d
      (TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap z) = z :=
    fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p q => simp [d]
  -- `ψ (b ⊗ y) = F (S y₁) b ⊗ y₂`
  let P : H ⊗[k] H →ₗ[k] B := LinearMap.mul' k B ∘ₗ (TensorProduct.comm k B B).toLinearMap ∘ₗ
    TensorProduct.map F (F ∘ₗ antipode k)
  let ψ : B ⊗[k] H →ₗ[k] B ⊗[k] H :=
    (LinearMap.mul' k B ∘ₗ (TensorProduct.comm k B B).toLinearMap ∘ₗ
        (F ∘ₗ antipode k).lTensor B).rTensor H ∘ₗ
      (TensorProduct.assoc k B H H).symm.toLinearMap ∘ₗ (comul (R := k)).lTensor B
  have hψ : ∀ z : H ⊗[k] H, ψ (F.rTensor H z) =
      P.rTensor H ((TensorProduct.assoc k H H H).symm ((comul (R := k)).lTensor H z)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u w =>
      simp only [ψ, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply]
      generalize comul (R := k) w = d
      induction d using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul p q => simp [P]
  have hP : ∀ z : K ⊗[k] K,
      (P ∘ₗ comul).rTensor H (Algebra.TensorProduct.map K.val K.val z) =
        ((Algebra.linearMap k B) ∘ₗ counit).rTensor H
          (Algebra.TensorProduct.map K.val K.val z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
      congr 1
      simpa [P, Algebra.algebraMap_eq_smul_one] using
        mul_map_antipode_comul_of_antimultiplicative hS F hF1 hFmul x (hΔ x x.2)
  have h0 : (1 : B) ⊗ₜ[k] (unop (a : Hᵐᵒᵖ)) = 0 := by
    obtain ⟨z, hz⟩ := hΔ (unop (a : Hᵐᵒᵖ)) a.2
    change Algebra.TensorProduct.map K.val K.val z = comul (R := k) (unop (a : Hᵐᵒᵖ)) at hz
    have := congrArg (ψ ∘ₗ d.lTensor B) ha
    simp only [map_zero, LinearMap.coe_comp, Function.comp_apply] at this
    rw [hfac, hr, h3, hψ, Coalgebra.coassoc_symm_apply, ← LinearMap.rTensor_comp_apply, ← hz] at this
    rw [hP z, hz,
      LinearMap.rTensor_comp_apply, Coalgebra.rTensor_counit_comul] at this
    simpa using this
  exact Subtype.ext (unop_injective (Algebra.TensorProduct.includeRight_injective (B := H)
    (algebraMap k B).injective (h0.trans (map_zero _).symm)))

end Right

section Quotient

/-- A coaction that stays injective under every algebra map to a nontrivial algebra stays
injective after reduction modulo a proper two-sided ideal. -/
theorem eq_zero_of_mkQ_rTensor {A C : Type*} [Ring A] [Algebra k A] [AddCommGroup C]
    [Module k C] (r : A → A ⊗[k] C) (P : Ideal A) [P.IsTwoSided]
    (hr : ∀ a, (Ideal.Quotient.mkₐ k P).toLinearMap.rTensor C (r a) = 0 → a = 0) (a : A)
    (ha : (P.restrictScalars k).mkQ.rTensor C (r a) = 0) : a = 0 := by
  apply hr
  let e := (Submodule.Quotient.restrictScalarsEquiv k P).restrictScalars k
  have he : e.toLinearMap ∘ₗ (P.restrictScalars k).mkQ = (Ideal.Quotient.mkₐ k P).toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [← he, LinearMap.rTensor_comp_apply, ha, map_zero]

/-- The coaction of a Hopf subalgebra from the left is injective modulo a proper ideal. -/
theorem leftCoaction_mkQ_injective
    (hΔ : ∀ x ∈ K, comul (R := k) x ∈ (Algebra.TensorProduct.map K.val K.val).range)
    (hS : ∀ x ∈ K, antipode k x ∈ K) (r : K →ₐ[k] K ⊗[k] H)
    (hr : ∀ x : K, Algebra.TensorProduct.map K.val (AlgHom.id k H) (r x) =
      TensorProduct.comm k H H (comul (R := k) (x : H)))
    (P : Ideal K) [P.IsTwoSided] (hP : P ≠ ⊤) (a : K)
    (ha : (P.restrictScalars k).mkQ.rTensor H (r a) = 0) : a = 0 :=
  have : Nontrivial (K ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP
  eq_zero_of_mkQ_rTensor r P (leftCoaction_injective K hΔ hS r hr (Ideal.Quotient.mkₐ k P)) a ha

/-- The coaction of a Hopf subalgebra from the right is injective modulo a proper ideal. -/
theorem rightCoaction_mkQ_injective
    (hΔ : ∀ x ∈ K, comul (R := k) x ∈ (Algebra.TensorProduct.map K.val K.val).range)
    (hS : ∀ x ∈ K, antipode k x ∈ K) (r : K.op →ₐ[k] K.op ⊗[k] Hᵐᵒᵖ)
    (hr : ∀ x : K.op, Algebra.TensorProduct.map K.op.val (AlgHom.id k Hᵐᵒᵖ) (r x) =
      TensorProduct.map (opLinearEquiv k).toLinearMap (opLinearEquiv k).toLinearMap
        (comul (R := k) (unop (x : Hᵐᵒᵖ))))
    (P : Ideal K.op) [P.IsTwoSided] (hP : P ≠ ⊤) (a : K.op)
    (ha : (P.restrictScalars k).mkQ.rTensor Hᵐᵒᵖ (r a) = 0) : a = 0 :=
  have : Nontrivial (K.op ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP
  eq_zero_of_mkQ_rTensor r P (rightCoaction_injective K hΔ hS r hr (Ideal.Quotient.mkₐ k P)) a ha

/-- The opposite of a subalgebra of a bialgebra has a character, the counit. -/
theorem nonempty_algHom_op : Nonempty (K.op →ₐ[k] k) :=
  ⟨((Bialgebra.counitAlgHom k H).fromOpposite fun _ _ => Commute.all _ _).comp K.op.val⟩

end Quotient

end HopfAlgebra
