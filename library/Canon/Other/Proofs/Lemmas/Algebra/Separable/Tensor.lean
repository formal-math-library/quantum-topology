import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Canon.Other.Proofs.Lemmas.Algebra.Separable.DivisionAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of simple modules over a perfect field

Modules over a separable algebra over a field are semisimple, tensor products of separable algebras
are separable, and so is the algebra of linear endomorphisms of a finite vector space over a
separable division algebra. So, over a perfect field, a tensor product of two finite-dimensional
simple modules is semisimple.

Original citation: Pierce, Associative algebras.
See more: Clark, Noncommutative Algebra, Theorem 3.25, Corollary 3.26; Wikipedia, Separable
algebra; Deligne, Catégories tannakiennes, 5.9.
-/

open scoped TensorProduct
open MulOpposite

namespace Canon

universe w u v

variable {k : Type w} [Field k]

/-- A module over a separable algebra over a field is semisimple: an averaged projection is linear
over the algebra. -/
theorem IsSeparableAlgebra.isSemisimpleModule {A : Type u} [Ring A] [Algebra k A]
    (h : IsSeparableAlgebra k A) (L : Type v) [AddCommGroup L] [Module k L] [Module A L]
    [IsScalarTower k A L] : IsSemisimpleModule A L := by
  obtain ⟨e, hc, he⟩ := h
  refine (isSemisimpleModule_iff A L).2 ⟨fun N ↦ ?_⟩
  obtain ⟨π₀, hπ₀⟩ := (N.restrictScalars k).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let π : L →ₗ[k] L := (N.restrictScalars k).subtype ∘ₗ π₀
  let ρ := Algebra.lsmul k k L (A := A)
  let avg : A ⊗[k] A →ₗ[k] Module.End k L := TensorProduct.lift
    ((LinearMap.mul k (Module.End k L)).compl₁₂ ρ.toLinearMap
      (LinearMap.mulLeft k π ∘ₗ ρ.toLinearMap))
  have happly : ∀ (u v : A) (x : L), avg (u ⊗ₜ[k] v) x = u • π (v • x) := fun _ _ _ ↦ rfl
  have hleft : ∀ (a : A) s x, avg ((a ⊗ₜ[k] 1) * s) x = a • avg s x := fun a s x ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, happly, mul_smul]
    | add s s' hs hs' => simp only [mul_add, map_add, LinearMap.add_apply, hs, hs', smul_add]
  have hright : ∀ (a : A) s x, avg (s * (1 ⊗ₜ[k] a)) x = avg s (a • x) := fun a s x ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, happly, mul_smul]
    | add s s' hs hs' => simp only [add_mul, map_add, LinearMap.add_apply, hs, hs']
  have hmem : ∀ s x, avg s x ∈ N := fun s x ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rw [happly]; exact N.smul_mem u (π₀ (v • x)).2
    | add s s' hs hs' => rw [map_add, LinearMap.add_apply]; exact N.add_mem hs hs'
  have hid : ∀ s, ∀ x ∈ N, avg s x = LinearMap.mul' k A s • x := fun s x hx ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      have hπ : π (v • x) = v • x :=
        congrArg Subtype.val (LinearMap.congr_fun hπ₀ ⟨v • x, N.smul_mem v hx⟩)
      rw [happly, hπ, LinearMap.mul'_apply, mul_smul]
    | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, add_smul, hs, hs']
  let p : L →ₗ[A] N :=
    { toFun := fun x ↦ ⟨avg e x, hmem e x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (avg e) x y)
      map_smul' := fun a x ↦ Subtype.ext (by
        change avg e (a • x) = a • avg e x
        rw [← hright, ← hc a, hleft]) }
  exact ⟨LinearMap.ker p, LinearMap.isCompl_of_proj (f := p) fun x ↦ Subtype.ext (by
    change avg e (x : L) = (x : L)
    rw [hid e _ x.2, he, one_smul])⟩

/-- A tensor product of separable algebras is separable. -/
theorem IsSeparableAlgebra.tensorProduct {A : Type u} [Ring A] [Algebra k A] {B : Type v} [Ring B]
    [Algebra k B] (hA : IsSeparableAlgebra k A) (hB : IsSeparableAlgebra k B) :
    IsSeparableAlgebra k (A ⊗[k] B) := by
  obtain ⟨e, he, he'⟩ := hA
  obtain ⟨f, hf, hf'⟩ := hB
  let Φ := Algebra.TensorProduct.tensorTensorTensorComm k k k k A A B B
  have hmul : ∀ s t, LinearMap.mul' k (A ⊗[k] B) (Φ (s ⊗ₜ[k] t)) =
      LinearMap.mul' k A s ⊗ₜ[k] LinearMap.mul' k B t := fun s t ↦ by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s s' hs hs' => simp only [TensorProduct.add_tmul, map_add, hs, hs']
    | tmul a a' =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
      | tmul b b' => simp [Φ]
  refine ⟨Φ (e ⊗ₜ[k] f), fun x ↦ ?_, by rw [hmul, he', hf', Algebra.TensorProduct.one_def]⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, mul_add,
      hx, hy]
  | tmul a b =>
    have h₁ : (a ⊗ₜ[k] b) ⊗ₜ[k] (1 : A ⊗[k] B) = Φ ((a ⊗ₜ[k] 1) ⊗ₜ[k] (b ⊗ₜ[k] 1)) := by
      simp [Φ, Algebra.TensorProduct.one_def]
    have h₂ : (1 : A ⊗[k] B) ⊗ₜ[k] (a ⊗ₜ[k] b) = Φ ((1 ⊗ₜ[k] a) ⊗ₜ[k] (1 ⊗ₜ[k] b)) := by
      simp [Φ, Algebra.TensorProduct.one_def]
    rw [h₁, h₂, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, he a, hf b]

variable (D : Type u) [DivisionRing D] [Algebra k D] (M : Type v) [AddCommGroup M] [Module k M]
  [Module D M] [IsScalarTower k D M] [Module.Finite D M] [SMulCommClass D k M]

/-- The endomorphisms of a finite vector space over a separable division algebra are separable. -/
theorem isSeparableAlgebra_moduleEnd (hD : IsSeparableAlgebra k Dᵐᵒᵖ) :
    IsSeparableAlgebra k (Module.End D M) := by
  obtain ⟨e, hc, he⟩ := hD
  let b := Module.finBasis D M
  rcases isEmpty_or_nonempty (Fin (Module.finrank D M)) with hι | ⟨⟨j⟩⟩
  · have : Subsingleton M := b.repr.toEquiv.subsingleton
    exact ⟨0, fun f ↦ by simp, LinearMap.ext fun m ↦ Subsingleton.elim _ _⟩
  let G : Fin (Module.finrank D M) → Dᵐᵒᵖ →ₗ[k] Module.End D M := fun a ↦
    { toFun := fun d ↦ ((LinearMap.toSpanSingleton D D (unop d)).comp (b.coord j)).smulRight (b a)
      map_add' := fun d d' ↦ LinearMap.ext fun m ↦ by simp [mul_add, add_smul]
      map_smul' := fun c d ↦ LinearMap.ext fun m ↦ by simp [smul_assoc] }
  let H : Fin (Module.finrank D M) → Dᵐᵒᵖ →ₗ[k] Module.End D M := fun a ↦
    { toFun := fun d ↦ ((LinearMap.toSpanSingleton D D (unop d)).comp (b.coord a)).smulRight (b j)
      map_add' := fun d d' ↦ LinearMap.ext fun m ↦ by simp [mul_add, add_smul]
      map_smul' := fun c d ↦ LinearMap.ext fun m ↦ by simp [smul_assoc] }
  have hG : ∀ a d m, G a d m = (b.repr m j * unop d) • b a := fun _ _ _ ↦ rfl
  have hH : ∀ a d m, H a d m = (b.repr m a * unop d) • b j := fun _ _ _ ↦ rfl
  refine ⟨∑ a, TensorProduct.map (G a) (H a) e, fun f ↦ ?_, ?_⟩
  · have hl : ∀ a s, (f ⊗ₜ[k] (1 : Module.End D M)) * TensorProduct.map (G a) (H a) s =
        ∑ c, TensorProduct.map (G c) (H a) ((op (b.repr (f (b a)) c) ⊗ₜ[k] 1) * s) := fun a s ↦ by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => simp only [map_add, mul_add, hs, hs', Finset.sum_add_distrib]
      | tmul x y =>
        simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          ← TensorProduct.sum_tmul]
        refine congrArg (· ⊗ₜ[k] H a y) (LinearMap.ext fun m ↦ ?_)
        simp only [Module.End.mul_apply, hG, map_smul, LinearMap.coe_sum, Finset.sum_apply,
          unop_mul, unop_op]
        conv_lhs => rw [← b.sum_repr (f (b a)), Finset.smul_sum]
        simp only [smul_smul, mul_assoc]
    have hr : ∀ c s, TensorProduct.map (G c) (H c) s * ((1 : Module.End D M) ⊗ₜ[k] f) =
        ∑ a, TensorProduct.map (G c) (H a) (s * (1 ⊗ₜ[k] op (b.repr (f (b a)) c))) := fun c s ↦ by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => simp only [map_add, add_mul, hs, hs', Finset.sum_add_distrib]
      | tmul x y =>
        simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          ← TensorProduct.tmul_sum]
        refine congrArg (G c x ⊗ₜ[k] ·) (LinearMap.ext fun m ↦ ?_)
        simp only [Module.End.mul_apply, hH, LinearMap.coe_sum, Finset.sum_apply, unop_mul,
          unop_op, ← Finset.sum_smul]
        conv_lhs => rw [← b.sum_repr m]
        simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    simp only [Finset.mul_sum, Finset.sum_mul, hl, hr]
    rw [Finset.sum_comm]
    simp only [hc _]
  · have hm : ∀ s a m, LinearMap.mul' k (Module.End D M) (TensorProduct.map (G a) (H a) s) m =
        (b.repr m a * unop (LinearMap.mul' k Dᵐᵒᵖ s)) • b a := fun s a m ↦ by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', unop_add, mul_add,
          add_smul]
      | tmul x y =>
        simp [hG, hH, mul_assoc]
    refine LinearMap.ext fun m ↦ ?_
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, hm, he, unop_one, mul_one]
    exact b.sum_repr m

omit [IsScalarTower k D M] [SMulCommClass D k M] in
/-- A tensor product of simple modules of finite dimension over a perfect field is semisimple. -/
theorem isSemisimpleModule_of_tensorProduct [PerfectField k] {A : Type*} [Ring A] [Algebra k A]
    {B : Type*} [Ring B] [Algebra k B] {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [Module.Finite k M] [IsSimpleModule A M] {N : Type*} [AddCommGroup N]
    [Module k N] [Module B N] [IsScalarTower k B N] [Module.Finite k N] [IsSimpleModule B N]
    {L : Type*} [AddCommGroup L] [Module k L] [Module (A ⊗[k] B) L] (e : M ⊗[k] N ≃ₗ[k] L)
    (he : ∀ (a : A) (b : B) (m : M) (n : N),
      (a ⊗ₜ[k] b) • e (m ⊗ₜ[k] n) = e ((a • m) ⊗ₜ[k] (b • n))) :
    IsSemisimpleModule (A ⊗[k] B) L := by
  classical
  let E₁ := Module.End (Module.End A M) M
  let E₂ := Module.End (Module.End B N) N
  have : Module.Finite k (Module.End A M) := Module.Finite.of_injective
    (LinearMap.restrictScalarsₗ k A M M k) (LinearMap.restrictScalars_injective k)
  have : Module.Finite k (Module.End B N) := Module.Finite.of_injective
    (LinearMap.restrictScalarsₗ k B N N k) (LinearMap.restrictScalars_injective k)
  have : Module.Finite (Module.End A M) M := Module.Finite.of_restrictScalars_finite k _ _
  have : Module.Finite (Module.End B N) N := Module.Finite.of_restrictScalars_finite k _ _
  have : Module.Finite k (Module.End A M)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have : Module.Finite k (Module.End B N)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  have h₁ : IsSeparableAlgebra k E₁ := isSeparableAlgebra_moduleEnd (Module.End A M) M
    (isSeparableAlgebra_of_divisionRing k _)
  have h₂ : IsSeparableAlgebra k E₂ := isSeparableAlgebra_moduleEnd (Module.End B N) N
    (isSeparableAlgebra_of_divisionRing k _)
  let σ := Algebra.TensorProduct.map (Algebra.lsmul k (Module.End A M) M (A := A))
    (Algebra.lsmul k (Module.End B N) N (A := B))
  have hσ : Function.Surjective σ := TensorProduct.map_surjective
    (Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := M))
    (Module.Finite.toModuleEnd_moduleEnd_surjective (R := B) (M := N))
  let τ : E₁ ⊗[k] E₂ →ₐ[k] Module.End k (M ⊗[k] N) :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.map (Algebra.lsmul k k M (A := E₁)) (Algebra.lsmul k k N (A := E₂)))
  let : Module (E₁ ⊗[k] E₂) (M ⊗[k] N) := Module.compHom _ τ.toRingHom
  have : IsScalarTower k (E₁ ⊗[k] E₂) (M ⊗[k] N) :=
    ⟨fun c x m ↦ LinearMap.congr_fun (map_smul τ c x) m⟩
  have hss := (h₁.tensorProduct h₂).isSemisimpleModule (M ⊗[k] N)
  have : RingHomSurjective σ.toRingHom := ⟨hσ⟩
  let l : L →ₛₗ[σ.toRingHom] M ⊗[k] N :=
    { toFun := e.symm
      map_add' := map_add e.symm
      map_smul' := fun x y ↦ by
        obtain ⟨z, rfl⟩ := e.surjective y
        apply e.injective
        rw [e.apply_symm_apply, e.symm_apply_apply]
        change x • e z = e (τ (σ x) z)
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
        | tmul m n =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x x' hx hx' => simp only [map_add, add_smul, LinearMap.add_apply, hx, hx']
          | tmul a b => exact he a b m n }
  exact (l.isSemisimpleModule_iff_of_bijective e.symm.bijective).2 hss

end Canon
