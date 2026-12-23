/-
The diagonal coaction on an extension of scalars.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The diagonal coaction

Let the bialgebra `H` coact on the algebras `A` and `B` and let `A → B` be an equivariant algebra
map.  If `H` coacts on an `A`-module `M` and the coaction is semilinear along that of `A`, then `H`
coacts on `B ⊗[A] M`, by `b ⊗ m ↦ ∑ (b₀ ⊗ m₀) ⊗ b₁ m₁`.

## Main definitions

* `Published5.tensorSMul`: the action of `A ⊗ H` on `M ⊗ H` for an `A`-module `M`.
* `Published5.diagonalCoact`: the diagonal coaction on `B ⊗[A] M`.
-/

open TensorProduct

noncomputable section

namespace Published5

/-- The map of extensions of scalars along an algebra map is semilinear. -/
theorem rTensor_smul {A B B' M : Type*} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B]
    [Algebra A B'] [AddCommGroup M] [Module A M] (φ : B →ₐ[A] B') (b : B) (n : B ⊗[A] M) :
    φ.toLinearMap.rTensor M (b • n) = φ b • φ.toLinearMap.rTensor M n := by
  induction n using TensorProduct.induction_on with
  | zero => simp
  | tmul c m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

section

variable {k H A B M N : Type*} [CommRing k] [CommRing H] [Algebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]

/-- The action of `A ⊗ H` on `M ⊗ H` for a module `M` over the algebra `A`:
`(a ⊗ h) • (m ⊗ g) = (a • m) ⊗ (h * g)`. -/
def tensorSMul : A ⊗[k] H →ₗ[k] M ⊗[k] H →ₗ[k] M ⊗[k] H :=
  TensorProduct.map₂ (Algebra.lsmul k k M).toLinearMap (LinearMap.mul k H)

/-- The action on pure tensors. -/
@[simp]
theorem tensorSMul_tmul (a : A) (h g : H) (m : M) :
    tensorSMul (a ⊗ₜ[k] h) (m ⊗ₜ[k] g) = (a • m) ⊗ₜ[k] (h * g) :=
  rfl

/-- The action of one. -/
@[simp]
theorem tensorSMul_one (z : M ⊗[k] H) : tensorSMul (1 : A ⊗[k] H) z = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m g => simp [Algebra.TensorProduct.one_def]
  | add z w hz hw => rw [map_add, hz, hw]

/-- The action of a product. -/
theorem tensorSMul_mul (x y : A ⊗[k] H) (z : M ⊗[k] H) :
    tensorSMul (x * y) z = tensorSMul x (tensorSMul y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b h' => simp [mul_smul, mul_assoc]
      | add y y' hy hy' => simp only [mul_add, map_add, LinearMap.add_apply, hy, hy']
    | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, hx, hx']
  | add z w hz hw => simp only [map_add, hz, hw]

/-- A map of algebras on the second factors is compatible with the actions. -/
theorem lTensor_tensorSMul {H' : Type*} [CommRing H'] [Algebra k H'] (c : H →ₐ[k] H')
    (x : A ⊗[k] H) (z : M ⊗[k] H) :
    c.toLinearMap.lTensor M (tensorSMul x z) =
      tensorSMul (c.toLinearMap.lTensor A x) (c.toLinearMap.lTensor M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a h => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | add z w hz hw => simp only [map_add, hz, hw]

/-- A semilinear map of modules is compatible with the actions. -/
theorem rTensor_tensorSMul (f : A →ₐ[k] B) (j : M →ₗ[k] N)
    (hj : ∀ (a : A) (m : M), j (a • m) = f a • j m) (x : A ⊗[k] H) (z : M ⊗[k] H) :
    j.rTensor H (tensorSMul x z) =
      tensorSMul (Algebra.TensorProduct.map f (AlgHom.id k H) x) (j.rTensor H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a h => simp [hj]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | add z w hz hw => simp only [map_add, hz, hw]

end

section

variable {k H A B M : Type*} [CommRing k] [CommRing H] [Algebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

variable (k A B M) in
/-- The map `m ↦ 1 ⊗ m` to the extension of scalars. -/
def inclusion : M →ₗ[k] B ⊗[A] M :=
  (TensorProduct.mk A B M 1).restrictScalars k

/-- The value of the inclusion. -/
@[simp]
theorem inclusion_apply (m : M) : inclusion k A B M m = 1 ⊗ₜ m :=
  rfl

/-- A balanced bilinear map over the base ring `k` gives a map out of the tensor product over the
algebra `A`. -/
def liftBalanced {N : Type*} [AddCommGroup N] [Module k N] (φ : B →ₗ[k] M →ₗ[k] N)
    (hφ : ∀ (a : A) (b : B) (m : M), φ (a • b) m = φ b (a • m)) : B ⊗[A] M →ₗ[k] N :=
  let F : B ⊗[A] M →+ N := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => (φ b).toAddMonoidHom) fun b c => AddMonoidHom.ext fun m => by simp)
    hφ
  { F with
    map_smul' := fun c z => by
      change F (c • z) = c • F z
      induction z using TensorProduct.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | tmul b m =>
        rw [TensorProduct.smul_tmul']
        change φ (c • b) m = c • φ b m
        rw [map_smul, LinearMap.smul_apply]
      | add z w hz hw => rw [smul_add, map_add, map_add, smul_add, hz, hw] }

/-- The diagonal coaction is balanced. -/
theorem tensorSMul_smul (coactA : A →ₐ[k] A ⊗[k] H) (coactB : B →ₐ[k] B ⊗[k] H)
    (coactM : M →ₗ[k] M ⊗[k] H)
    (hB : ∀ a : A, coactB (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k H) (coactA a))
    (hM : ∀ (a : A) (m : M), coactM (a • m) = tensorSMul (coactA a) (coactM m)) (a : A) (b : B)
    (m : M) : tensorSMul (coactB (a • b)) ((inclusion k A B M).rTensor H (coactM m)) =
      tensorSMul (coactB b) ((inclusion k A B M).rTensor H (coactM (a • m))) := by
  rw [hM, rTensor_tensorSMul (IsScalarTower.toAlgHom k A B) (inclusion k A B M)
    (fun a m => by simp), ← hB, ← tensorSMul_mul, ← map_mul, mul_comm, Algebra.smul_def]

/-- The **diagonal coaction** on the extension of scalars `B ⊗[A] M` of a module with a coaction
`coactM`, for a coaction `coactB` on `B`: it sends `b ⊗ m` to `∑ (b₀ ⊗ m₀) ⊗ b₁ m₁`, where
`coactB b = ∑ b₀ ⊗ b₁` and `coactM m = ∑ m₀ ⊗ m₁`. -/
def diagonalCoact (coactA : A →ₐ[k] A ⊗[k] H) (coactB : B →ₐ[k] B ⊗[k] H)
    (coactM : M →ₗ[k] M ⊗[k] H)
    (hB : ∀ a : A, coactB (algebraMap A B a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A B) (AlgHom.id k H) (coactA a))
    (hM : ∀ (a : A) (m : M), coactM (a • m) = tensorSMul (coactA a) (coactM m)) :
    B ⊗[A] M →ₗ[k] (B ⊗[A] M) ⊗[k] H :=
  liftBalanced ((tensorSMul ∘ₗ coactB.toLinearMap).compl₂ ((inclusion k A B M).rTensor H ∘ₗ coactM))
    (tensorSMul_smul coactA coactB coactM hB hM)

/-- The diagonal coaction on pure tensors. -/
theorem diagonalCoact_tmul (coactA : A →ₐ[k] A ⊗[k] H) (coactB : B →ₐ[k] B ⊗[k] H)
    (coactM : M →ₗ[k] M ⊗[k] H) (hB hM) (b : B) (m : M) :
    diagonalCoact coactA coactB coactM hB hM (b ⊗ₜ[A] m) =
      tensorSMul (coactB b) ((inclusion k A B M).rTensor H (coactM m)) :=
  rfl

/-- The diagonal coaction is semilinear along the coaction on the algebra. -/
theorem diagonalCoact_smul (coactA : A →ₐ[k] A ⊗[k] H) (coactB : B →ₐ[k] B ⊗[k] H)
    (coactM : M →ₗ[k] M ⊗[k] H) (hB hM) (b : B) (z : B ⊗[A] M) :
    diagonalCoact coactA coactB coactM hB hM (b • z) =
      tensorSMul (coactB b) (diagonalCoact coactA coactB coactM hB hM z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c m =>
    rw [TensorProduct.smul_tmul', diagonalCoact_tmul, diagonalCoact_tmul, smul_eq_mul, map_mul,
      tensorSMul_mul]
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]

end

section

variable {k H B N : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing B] [Algebra k B]
  [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N]

/-- The two ways of acting on a triple tensor product agree. -/
theorem assoc_map₂_tensorSMul (x : (B ⊗[k] H) ⊗[k] H) (z : (N ⊗[k] H) ⊗[k] H) :
    TensorProduct.assoc k N H H
        (TensorProduct.map₂ (tensorSMul (A := B) (M := N)) (LinearMap.mul k H) x z) =
      tensorSMul (TensorProduct.assoc k B H H x) (TensorProduct.assoc k N H H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul z g =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul n g' =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x h =>
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b h' => simp
        | add x x' hx hx' => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hx']
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | add z w hz hw => simp only [add_tmul, map_add, hz, hw]
  | add z w hz hw => simp only [map_add, hz, hw]

variable {β : B →ₐ[k] B ⊗[k] H} {ρ : N →ₗ[k] N ⊗[k] H}
  (hρ : ∀ (b : B) (n : N), ρ (b • n) = tensorSMul (β b) (ρ n))

include hρ

/-- Coacting twice on a product. -/
theorem rTensor_coact_tensorSMul (x : B ⊗[k] H) (z : N ⊗[k] H) :
    ρ.rTensor H (tensorSMul x z) =
      TensorProduct.map₂ (tensorSMul (A := B) (M := N)) (LinearMap.mul k H)
        (β.toLinearMap.rTensor H x) (ρ.rTensor H z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul n g =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b h => simp [hρ]
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The coassociativity of a semilinear coaction at a multiple of an element. -/
theorem coassoc_smul
    (hβ : ∀ b, TensorProduct.assoc k B H H (β.toLinearMap.rTensor H (β b)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor B (β b)) (b : B) {n : N}
    (hn : TensorProduct.assoc k N H H (ρ.rTensor H (ρ n)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor N (ρ n)) :
    TensorProduct.assoc k N H H (ρ.rTensor H (ρ (b • n))) =
      (Coalgebra.comul (R := k) (A := H)).lTensor N (ρ (b • n)) := by
  rw [hρ, rTensor_coact_tensorSMul hρ, assoc_map₂_tensorSMul, hβ, hn]
  exact (lTensor_tensorSMul (Bialgebra.comulAlgHom k H) _ _).symm

/-- The counitality of a semilinear coaction at a multiple of an element. -/
theorem counit_smul
    (hβ : ∀ b, (Coalgebra.counit (R := k) (A := H)).lTensor B (β b) = b ⊗ₜ[k] (1 : k)) (b : B)
    {n : N} (hn : (Coalgebra.counit (R := k) (A := H)).lTensor N (ρ n) = n ⊗ₜ[k] (1 : k)) :
    (Coalgebra.counit (R := k) (A := H)).lTensor N (ρ (b • n)) = (b • n) ⊗ₜ[k] (1 : k) := by
  rw [hρ]
  refine (lTensor_tensorSMul (Bialgebra.counitAlgHom k H) _ _).trans ?_
  change tensorSMul ((Coalgebra.counit (R := k) (A := H)).lTensor B (β b))
    ((Coalgebra.counit (R := k) (A := H)).lTensor N (ρ n)) = _
  rw [hβ, hn, tensorSMul_tmul, mul_one]

end

section

variable {k H A B M : Type*} [CommRing k] [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  (coactA : A →ₐ[k] A ⊗[k] H) (coactB : B →ₐ[k] B ⊗[k] H) (coactM : M →ₗ[k] M ⊗[k] H)

/-- The diagonal coaction on the image of the module. -/
theorem diagonalCoact_inclusion (hB hM) (m : M) :
    diagonalCoact coactA coactB coactM hB hM (inclusion k A B M m) =
      (inclusion k A B M).rTensor H (coactM m) := by
  rw [inclusion_apply, diagonalCoact_tmul, map_one, tensorSMul_one]

/-- An extension of scalars is spanned by the image of the module. -/
theorem tmul_eq_smul_inclusion (b : B) (m : M) : b ⊗ₜ[A] m = b • inclusion k A B M m := by
  rw [inclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The diagonal coaction is coassociative. -/
theorem diagonalCoact_coassoc (hB hM)
    (hβ : ∀ b, TensorProduct.assoc k B H H (coactB.toLinearMap.rTensor H (coactB b)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor B (coactB b))
    (hρ : ∀ m, TensorProduct.assoc k M H H (coactM.rTensor H (coactM m)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor M (coactM m)) (z : B ⊗[A] M) :
    TensorProduct.assoc k (B ⊗[A] M) H H ((diagonalCoact coactA coactB coactM hB hM).rTensor H
        (diagonalCoact coactA coactB coactM hB hM z)) =
      (Coalgebra.comul (R := k) (A := H)).lTensor (B ⊗[A] M)
        (diagonalCoact coactA coactB coactM hB hM z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    rw [tmul_eq_smul_inclusion (k := k)]
    refine coassoc_smul (diagonalCoact_smul coactA coactB coactM hB hM) hβ b ?_
    rw [diagonalCoact_inclusion, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      show diagonalCoact coactA coactB coactM hB hM ∘ₗ inclusion k A B M =
        (inclusion k A B M).rTensor H ∘ₗ coactM from
        LinearMap.ext (diagonalCoact_inclusion coactA coactB coactM hB hM)]
    have h : ∀ v, TensorProduct.assoc k (B ⊗[A] M) H H
        (((inclusion k A B M).rTensor H).rTensor H v) =
          (inclusion k A B M).rTensor (H ⊗[k] H) (TensorProduct.assoc k M H H v) := fun v => by
      rw [LinearMap.rTensor_tensor]
      simp
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h, hρ, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The diagonal coaction is counital. -/
theorem diagonalCoact_counit (hB hM)
    (hβ : ∀ b, (Coalgebra.counit (R := k) (A := H)).lTensor B (coactB b) = b ⊗ₜ[k] (1 : k))
    (hρ : ∀ m, (Coalgebra.counit (R := k) (A := H)).lTensor M (coactM m) = m ⊗ₜ[k] (1 : k))
    (z : B ⊗[A] M) :
    (Coalgebra.counit (R := k) (A := H)).lTensor (B ⊗[A] M)
      (diagonalCoact coactA coactB coactM hB hM z) = z ⊗ₜ[k] (1 : k) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    rw [tmul_eq_smul_inclusion (k := k)]
    refine counit_smul (diagonalCoact_smul coactA coactB coactM hB hM) hβ b ?_
    rw [diagonalCoact_inclusion, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hρ, LinearMap.rTensor_tmul]
  | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]

/-- The diagonal coaction is natural in the module. -/
theorem diagonalCoact_lTensor {N : Type*} [AddCommGroup N] [Module k N] [Module A N]
    [IsScalarTower k A N] {coactN : N →ₗ[k] N ⊗[k] H} (hB hM hN) (f : M →ₗ[A] N)
    (hf : ∀ m, coactN (f m) = (f.restrictScalars k).rTensor H (coactM m)) (z : B ⊗[A] M) :
    diagonalCoact coactA coactB coactN hB hN (f.lTensor B z) =
      ((f.baseChange B).restrictScalars k).rTensor H
        (diagonalCoact coactA coactB coactM hB hM z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    rw [LinearMap.lTensor_tmul, diagonalCoact_tmul, diagonalCoact_tmul,
      rTensor_tensorSMul (AlgHom.id k B) ((f.baseChange B).restrictScalars k)
        (fun b n => map_smul (f.baseChange B) b n), hf, Algebra.TensorProduct.map_id,
      AlgHom.id_apply, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
    congr 3
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The diagonal coaction is natural in the algebra. -/
theorem diagonalCoact_rTensor {B' : Type*} [CommRing B'] [Algebra k B'] [Algebra A B']
    [IsScalarTower k A B'] {coactB' : B' →ₐ[k] B' ⊗[k] H} (hB hB' hM) (φ : B →ₐ[A] B')
    (hφ : ∀ b, coactB' (φ b) =
      Algebra.TensorProduct.map (φ.restrictScalars k) (AlgHom.id k H) (coactB b)) (z : B ⊗[A] M) :
    diagonalCoact coactA coactB' coactM hB' hM (φ.toLinearMap.rTensor M z) =
      ((φ.toLinearMap.rTensor M).restrictScalars k).rTensor H
        (diagonalCoact coactA coactB coactM hB hM z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    rw [LinearMap.rTensor_tmul, diagonalCoact_tmul, diagonalCoact_tmul,
      rTensor_tensorSMul (φ.restrictScalars k) ((φ.toLinearMap.rTensor M).restrictScalars k)
        (rTensor_smul φ), AlgHom.toLinearMap_apply, hφ, ← LinearMap.rTensor_comp_apply]
    congr 3
    ext m
    simp
  | add z w hz hw => simp only [map_add, hz, hw]

end

/-- The universal property of a further extension of scalars: a map out of `B ⊗[A] M` that is
semilinear along an algebra map `φ : B → B'` factors through `B' ⊗[A] M`. -/
theorem existsUnique_lift_rTensor {A B B' M X : Type*} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] [AddCommGroup M] [Module A M] [AddCommGroup X] [Module B' X]
    (φ : B →ₐ[A] B') (g : B ⊗[A] M →+ X)
    (hg : ∀ (b : B) (n : B ⊗[A] M), g (b • n) = φ b • g n) :
    ∃! h : B' ⊗[A] M →ₗ[B'] X, ∀ n, h (φ.toLinearMap.rTensor M n) = g n := by
  let _ : Module A X := Module.compHom X (algebraMap A B')
  have : IsScalarTower A B' X := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let g₁ : M →ₗ[A] X :=
    { toFun := fun m => g (1 ⊗ₜ m)
      map_add' := fun m n => by rw [tmul_add, map_add]
      map_smul' := fun a m => by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul',
          hg, φ.commutes]
        rfl }
  have hg₁ : ∀ (b : B) (m : M), g (b ⊗ₜ m) = φ b • g₁ m := fun b m => by
    change _ = φ b • g (1 ⊗ₜ m)
    rw [← hg, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨g₁.liftBaseChange B', fun n => ?_, fun h hh => ?_⟩
  · induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => simp [hg₁]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  · refine LinearMap.ext fun n => ?_
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul b m =>
      have := hh (1 ⊗ₜ m)
      rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at this
      rw [LinearMap.liftBaseChange_tmul, ← mul_one b, ← smul_eq_mul, ← TensorProduct.smul_tmul',
        map_smul, this, smul_eq_mul, mul_one]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]

end Published5
