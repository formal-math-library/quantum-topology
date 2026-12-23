import Canon.Models.QuantumSl2H.RibbonComm

noncomputable section

open TensorProduct CompletedTensorProduct
open scoped PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RibbonAB

section Completion

variable {M N P : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N] [Module ℚ⟦X⟧ N]
  [AddCommGroup P] [Module ℚ⟦X⟧ P]

/-- Linear maps out of `M̂` into an h-adically separated module agree if they agree on `M`. -/
theorem ext_completion [IsHausdorff 𝔥 N] {F G : AdicCompletion 𝔥 M →ₗ[ℚ⟦X⟧] N}
    (h : ∀ m, F (ιc M m) = G (ιc M m)) : F = G := by
  refine LinearMap.ext fun x => sub_eq_zero.1 (IsHausdorff.haus' (I := 𝔥) _ fun n => ?_)
  rw [SModEq.zero]
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hx := Completed.sub_of_mem hm.symm
  have e : F x - G x = F (x - ιc M m) - G (x - ιc M m) := by
    rw [map_sub, map_sub, h]; abel
  rw [e]
  exact sub_mem (Completed.map_mem_pow_smul_top F hx) (Completed.map_mem_pow_smul_top G hx)

/-- Pointwise form of `ext_completion`. -/
theorem eq_of_of [IsHausdorff 𝔥 N] (F G : AdicCompletion 𝔥 M →ₗ[ℚ⟦X⟧] N)
    (h : ∀ m, F (ιc M m) = G (ιc M m)) (x : AdicCompletion 𝔥 M) : F x = G x :=
  LinearMap.congr_fun (ext_completion h) x

theorem map_of' (f : M →ₗ[ℚ⟦X⟧] N) (m : M) : map f (ιc M m) = ιc N (f m) :=
  AdicCompletion.map_of _ _ _

theorem map_map' (f : M →ₗ[ℚ⟦X⟧] N) (g : N →ₗ[ℚ⟦X⟧] P) (x : AdicCompletion 𝔥 M) :
    map g (map f x) = map (g ∘ₗ f) x :=
  eq_of_of ((map g) ∘ₗ map f) (map (g ∘ₗ f))
    (fun m => by rw [LinearMap.comp_apply, map_of', map_of', map_of']; rfl) x

theorem map_id' (x : AdicCompletion 𝔥 M) : map LinearMap.id x = x :=
  eq_of_of (map LinearMap.id) LinearMap.id (fun m => by rw [map_of']; rfl) x

theorem tensor_of_of (x : M) (y : N) : tensor M N (ιc M x ⊗ₜ ιc N y) = ιc _ (x ⊗ₜ y) :=
  Completed.tensor_of_tmul_of x y

theorem tensorMap_of' {M' N' : Type*} [AddCommGroup M'] [Module ℚ⟦X⟧ M'] [AddCommGroup N']
    [Module ℚ⟦X⟧ N'] (f : M →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 M')
    (g : N →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 N') (a : M) (b : N) :
    tensorMap f g (ιc _ (a ⊗ₜ b)) = tensor M' N' (f a ⊗ₜ g b) := by
  have := AdicCompletion.isAdicComplete (M := M' ⊗[ℚ⟦X⟧] N')
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  simp only [tensorMap, extend, LinearMap.comp_apply, map_of']
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 _

/-- `tensorMap` of two maps through `ι` is `map` of their tensor product. -/
theorem tensorMap_ι {M' N' : Type*} [AddCommGroup M'] [Module ℚ⟦X⟧ M'] [AddCommGroup N']
    [Module ℚ⟦X⟧ N'] (f : M →ₗ[ℚ⟦X⟧] M') (g : N →ₗ[ℚ⟦X⟧] N')
    (x : AdicCompletion 𝔥 (M ⊗[ℚ⟦X⟧] N)) :
    tensorMap (ιc M' ∘ₗ f) (ιc N' ∘ₗ g) x = map (TensorProduct.map f g) x := by
  refine eq_of_of (tensorMap (ιc M' ∘ₗ f) (ιc N' ∘ₗ g)) (map (TensorProduct.map f g))
    (fun t => ?_) x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => rw [tensorMap_of', map_of', LinearMap.comp_apply, LinearMap.comp_apply,
      tensor_of_of, TensorProduct.map_tmul]

end Completion

section Mul

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]

theorem mulC_of (a b : B) : completedMul B (ιc B a) (ιc B b) = ιc B (a * b) :=
  Completed.completedMul_of B a b

/-- Bilinear identities out of `B̂ × B̂` follow from `B`. -/
theorem mulC_ext {N : Type*} [AddCommGroup N] [Module ℚ⟦X⟧ N] [IsHausdorff 𝔥 N]
    (F G : AdicCompletion 𝔥 B →ₗ[ℚ⟦X⟧] AdicCompletion 𝔥 B →ₗ[ℚ⟦X⟧] N)
    (h : ∀ a b, F (ιc B a) (ιc B b) = G (ιc B a) (ιc B b)) (x y : AdicCompletion 𝔥 B) :
    F x y = G x y := by
  have h1 : ∀ a, F (ιc B a) y = G (ιc B a) y := fun a => eq_of_of _ _ (h a) y
  exact eq_of_of (F.flip y) (G.flip y) h1 x

theorem mulC_assoc (x y z : AdicCompletion 𝔥 B) :
    completedMul B (completedMul B x y) z = completedMul B x (completedMul B y z) := by
  have hz : ∀ c : B, completedMul B (completedMul B x y) (ιc B c) =
      completedMul B x (completedMul B y (ιc B c)) := fun c =>
    mulC_ext ((completedMul B).compr₂ ((completedMul B).flip (ιc B c)))
      ((completedMul B).compl₂ ((completedMul B).flip (ιc B c)))
      (fun a b => by
        simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.flip_apply]
        rw [mulC_of, mulC_of, mulC_of, mulC_of, mul_assoc]) x y
  exact eq_of_of ((completedMul B) (completedMul B x y))
    ((completedMul B x) ∘ₗ (completedMul B y)) hz z

theorem one_mulC (x : AdicCompletion 𝔥 B) : completedMul B (ιc B 1) x = x :=
  eq_of_of (completedMul B (ιc B 1)) LinearMap.id (fun a => by rw [mulC_of, one_mul]; rfl) x

theorem mulC_one (x : AdicCompletion 𝔥 B) : completedMul B x (ιc B 1) = x :=
  eq_of_of ((completedMul B).flip (ιc B 1)) LinearMap.id
    (fun a => by rw [LinearMap.flip_apply, mulC_of, mul_one]; rfl) x

theorem map_mulC {B' : Type*} [Ring B'] [Algebra ℚ⟦X⟧ B'] (f : B →ₐ[ℚ⟦X⟧] B')
    (x y : AdicCompletion 𝔥 B) :
    map f.toLinearMap (completedMul B x y) =
      completedMul B' (map f.toLinearMap x) (map f.toLinearMap y) := by
  refine mulC_ext ((completedMul B).compr₂ (map f.toLinearMap))
    ((completedMul B').compl₁₂ (map f.toLinearMap) (map f.toLinearMap)) (fun a b => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  rw [mulC_of, map_of', map_of', map_of', mulC_of, AlgHom.toLinearMap_apply, map_mul]; rfl

/-- In `B̂`, left multiplication by an element with a left inverse is injective. -/
theorem left_cancel {r r' x y : AdicCompletion 𝔥 B} (h : completedMul B r' r = ιc B 1)
    (hxy : completedMul B r x = completedMul B r y) : x = y := by
  rw [← one_mulC x, ← one_mulC y, ← h, mulC_assoc, mulC_assoc, hxy]

theorem right_cancel {r r' x y : AdicCompletion 𝔥 B} (h : completedMul B r r' = ιc B 1)
    (hxy : completedMul B x r = completedMul B y r) : x = y := by
  rw [← mulC_one x, ← mulC_one y, ← h, ← mulC_assoc, ← mulC_assoc, hxy]

end Mul

end RibbonAB

end UhSl2
