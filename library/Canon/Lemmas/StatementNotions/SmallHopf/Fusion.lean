/-
The fusion of an element of a Hopf algebra, on a faithful representation.
-/
import Canon.ChainFactorization.MatrixGenerators
import Canon.Hopf.Representation
import Canon.Lemmas.StatementNotions.SmallHopf.Integral

/-!
# Fusion on a faithful representation

An element `m` of the product of a Hopf algebra and an algebra has a matrix on every
representation.  The fusion `m₁ R m₂ = R Δ(m)` of its first leg with an element `R` holds if it
holds for the matrices on one faithful representation of finite dimension.

## Main results

* `StatementNotions.SmallHopf.fusion_of_matrices`: the fusion of the element.
-/

open TensorProduct ChainFactorization

noncomputable section

namespace StatementNotions.SmallHopf

/-- Pairs of endomorphisms of a finite-dimensional space act faithfully on its square. -/
theorem injective_endTensorEndAlgHom {k P : Type*} [Field k] [AddCommGroup P] [Module k P]
    [Module.Finite k P] : Function.Injective
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := P) (N := P)) := by
  have h : (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := P) (N := P)).toLinearMap =
      (homTensorHomEquiv k P P P P).toLinearMap :=
    TensorProduct.ext' fun f g => TensorProduct.ext' fun u v => by simp [Module.endTensorEndAlgHom]
  intro s t hst
  exact (homTensorHomEquiv k P P P P).injective
    ((LinearMap.congr_fun h s).symm.trans (hst.trans (LinearMap.congr_fun h t)))

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {B : Type*} [Ring B] [Algebra k B]

/-- **The fusion of an element**, from that of its matrices on a faithful representation. -/
theorem fusion_of_matrices {P : Type*} [AddCommGroup P] [Module k P] [Module.Finite k P]
    {ρ : H →ₐ[k] Module.End k P} (hρ : Function.Injective ρ) {R : H ⊗[k] H} {m : H ⊗[k] B}
    (h : (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ ρ R) ⊗ₜ[k] (1 : B)) *
        Algebra.TensorProduct.map (Hopf.tensorRep ρ ρ) (AlgHom.id k B) m =
      leftFactor P (Algebra.TensorProduct.map ρ (AlgHom.id k B) m) *
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ ρ R) ⊗ₜ[k] (1 : B)) *
        rightFactor P (Algebra.TensorProduct.map ρ (AlgHom.id k B) m)) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) m * (R ⊗ₜ[k] (1 : B)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) m =
      (R ⊗ₜ[k] (1 : B)) *
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) m := by
  let Φ : H ⊗[k] H →ₐ[k] Module.End k (P ⊗[k] P) :=
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map ρ ρ)
  have hΦ : Function.Injective Φ := injective_endTensorEndAlgHom.comp
    (TensorProduct.map_injective_of_flat_flat ρ.toLinearMap ρ.toLinearMap hρ hρ)
  have hΨ : Function.Injective (Algebra.TensorProduct.map Φ (AlgHom.id k B)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) Φ.toLinearMap hΦ
  refine hΨ ?_
  have h1 : ∀ x : H ⊗[k] B, Algebra.TensorProduct.map Φ (AlgHom.id k B)
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k B) x) =
        leftFactor P (Algebra.TensorProduct.map ρ (AlgHom.id k B) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      refine congrArg (· ⊗ₜ[k] b) (TensorProduct.ext' fun u v => ?_)
      show Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (ρ a ⊗ₜ[k] ρ 1) (u ⊗ₜ[k] v) = _
      rw [map_one]
      rfl
  have h2 : ∀ x : H ⊗[k] B, Algebra.TensorProduct.map Φ (AlgHom.id k B)
      (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k B) x) =
        rightFactor P (Algebra.TensorProduct.map ρ (AlgHom.id k B) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      refine congrArg (· ⊗ₜ[k] b) (TensorProduct.ext' fun u v => ?_)
      show Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (ρ 1 ⊗ₜ[k] ρ a) (u ⊗ₜ[k] v) = _
      rw [map_one]
      rfl
  have h3 : ∀ x : H ⊗[k] B, Algebra.TensorProduct.map Φ (AlgHom.id k B)
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) x) =
        Algebra.TensorProduct.map (Hopf.tensorRep ρ ρ) (AlgHom.id k B) x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b => rfl
  rw [map_mul, map_mul, map_mul, h1, h2, h3]
  exact h.symm

omit [HopfAlgebra k H] in
/-- An entry of the matrices of an element on a representation. -/
theorem entriesOf_map_rep [Algebra k H] {E : Type*} [Ring E] [Algebra k E] (σ : H →ₐ[k] E)
    (m : H ⊗[k] B) (ξ : Module.Dual k E) :
    entriesOf (Algebra.TensorProduct.map σ (AlgHom.id k B) m) ξ =
      TensorProduct.lid k B ((ξ ∘ₗ σ.toLinearMap).rTensor B m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b => simp [entriesOf_tmul]

omit [HopfAlgebra k H] in
/-- **An element that absorbs `b`** has matrices that absorb it. -/
theorem entriesOf_map_rep_sub_one_mul [Algebra k H] {E : Type*} [Ring E] [Algebra k E]
    (σ : H →ₐ[k] E) {m : H ⊗[k] B} {b : B} (hm : m * (1 ⊗ₜ[k] b) = 1 ⊗ₜ[k] b)
    (η : Module.Dual k E) :
    entriesOf (Algebra.TensorProduct.map σ (AlgHom.id k B) m - 1) η * b = 0 := by
  have h : ∀ x : H ⊗[k] B, entriesOf (Algebra.TensorProduct.map σ (AlgHom.id k B) x) η * b =
      entriesOf (Algebra.TensorProduct.map σ (AlgHom.id k B) (x * (1 ⊗ₜ[k] b))) η := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, add_mul, hx, hy]
    | tmul a c => simp [entriesOf_tmul]
  rw [map_sub, LinearMap.sub_apply, sub_mul, h, hm, sub_eq_zero]
  simp [Algebra.TensorProduct.one_def, entriesOf_tmul]

/-- **The integral absorbs**, for the matrices of an element on representations: it is enough to
have the fusion on a faithful one. -/
theorem entriesOf_sub_one_mul_of_matrices {P : Type*} [AddCommGroup P] [Module k P]
    [Module.Finite k P] {ρ : H →ₐ[k] Module.End k P} (hρ : Function.Injective ρ) {R : H ⊗[k] H}
    (hR : Hopf.IsUniversalRMatrix k R) {l : H →ₗ[k] k} (hl : Hopf.IsRightIntegralOn k l)
    (hl' : ∀ x y, l (x * y) = l (HopfAlgebra.antipode k (HopfAlgebra.antipode k y) * x))
    {m : H ⊗[k] B}
    (h : (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ ρ R) ⊗ₜ[k] (1 : B)) *
        Algebra.TensorProduct.map (Hopf.tensorRep ρ ρ) (AlgHom.id k B) m =
      leftFactor P (Algebra.TensorProduct.map ρ (AlgHom.id k B) m) *
        (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map ρ ρ R) ⊗ₜ[k] (1 : B)) *
        rightFactor P (Algebra.TensorProduct.map ρ (AlgHom.id k B) m))
    {E E' : Type*} [Ring E] [Algebra k E] [Ring E'] [Algebra k E'] (σ : H →ₐ[k] E)
    (η : Module.Dual k E) (τ : H →ₐ[k] E') {ξ : Module.Dual k E'} (hξ : ∀ a, ξ (τ a) = l a) :
    entriesOf (Algebra.TensorProduct.map σ (AlgHom.id k B) m - 1) η *
      entriesOf (Algebra.TensorProduct.map τ (AlgHom.id k B) m) ξ = 0 := by
  rw [entriesOf_map_rep τ, show ξ ∘ₗ τ.toLinearMap = l from LinearMap.ext hξ]
  exact entriesOf_map_rep_sub_one_mul σ (mul_tmul_apply_eq hR hl hl' (fusion_of_matrices hρ h)) η

end StatementNotions.SmallHopf
