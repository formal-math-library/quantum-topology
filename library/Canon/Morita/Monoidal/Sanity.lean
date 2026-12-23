/-
Tests for the monoidal product of the Morita bicategory: the tensor product over the ground
ring of algebras, of bimodules and of maps of bimodules, its unit and its dimension, and the
two structure isomorphisms on pure tensors.
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Algebra.Rat
import Canon.Lemmas.Morita.Monoidal
import Canon.Lemmas.Morita.RightAdjointTensor
import Canon.Morita.HomBimodule

namespace Morita.MonoidalSanity

open CategoryTheory Bicategory MulOpposite Bimodule
open scoped TensorProduct CategoryTheory.Prod

/-- On objects the monoidal product is the tensor product of algebras: the ground ring is a
unit for it, by the isomorphism of algebras `r ⊗ a ↦ r • a`. -/
theorem tensor_obj_unit (k : Type) [CommRing k] (A : Alg2 k) :
    ∃ e : ((Alg2.tensor k).obj (Alg2.of k k, A)).carrier ≃ₐ[k] A,
      ∀ (r : k) (a : A), e (r ⊗ₜ[k] a) = r • a :=
  ⟨Algebra.TensorProduct.lid k A, fun _ _ => rfl⟩

/-- On objects the monoidal product multiplies factor by factor. -/
theorem tensor_obj_mul (k : Type) [CommRing k] (A A' : Alg2 k) (a b : A) (a' b' : A') :
    ((a ⊗ₜ[k] a' : ((Alg2.tensor k).obj (A, A')).carrier) * (b ⊗ₜ[k] b') :
      ((Alg2.tensor k).obj (A, A')).carrier) = (a * b) ⊗ₜ[k] (a' * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a b a' b'

/-- The monoidal product of the rational algebras `ℚ × ℚ` and `ℚ × ℚ × ℚ` has dimension six
(their cartesian product has dimension five). -/
theorem finrank_tensor_obj :
    Module.finrank ℚ ((Alg2.tensor ℚ).obj (Alg2.of ℚ (ℚ × ℚ), Alg2.of ℚ (ℚ × ℚ × ℚ))).carrier =
      6 := by
  show Module.finrank ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ × ℚ)) = 6
  simp [Module.finrank_tensorProduct]

/-- On 1-cells the monoidal product is the tensor product over `k` of the bimodules, with
`(a ⊗ a') · (x ⊗ x') · (b ⊗ b') = (a · x · b) ⊗ (a' · x' · b')`. -/
theorem tensor_map_lsmul_rsmul (k : Type) [CommRing k] (A B A' B' : Alg2 k) (M : A ⟶ B)
    (M' : A' ⟶ B') (a : A) (a' : A') (b : B) (b' : B') (x : M.carrier) (x' : M'.carrier) :
    ((Alg2.tensor k).map (M ×ₘ M')).str.lsmul (a ⊗ₜ[k] a')
        (((Alg2.tensor k).map (M ×ₘ M')).str.rsmul (op (b ⊗ₜ[k] b')) (x ⊗ₜ[k] x')) =
      M.str.lsmul a (M.str.rsmul (op b) x) ⊗ₜ[k] M'.str.lsmul a' (M'.str.rsmul (op b') x') :=
  rfl

/-- On 2-cells the monoidal product is the tensor product of the two maps. -/
theorem tensor_map₂_tmul (k : Type) [CommRing k] (A B A' B' : Alg2 k) (M N : A ⟶ B)
    (M' N' : A' ⟶ B') (f : M ⟶ N) (f' : M' ⟶ N') (x : M.carrier) (x' : M'.carrier) :
    (Alg2.tensor k).map₂ (f ×ₘ f' : (M ×ₘ M' : (A, A') ⟶ (B, B')) ⟶ N ×ₘ N') (x ⊗ₜ[k] x') =
      f x ⊗ₜ[k] f' x' :=
  rfl

/-- The monoidal product of two identity 1-cells is the identity 1-cell, by the identity map. -/
theorem tensor_mapId_hom_apply (k : Type) [CommRing k] (A A' : Alg2 k) (x : A ⊗[k] A') :
    ((Alg2.tensor k).mapId (A, A')).hom x = x :=
  rfl

/-- The monoidal product respects composition of 1-cells by the interchange isomorphism
`(x ⊗ y) ⊗ (x' ⊗ y') ↦ (x ⊗ x') ⊗ (y ⊗ y')`. -/
theorem tensor_mapComp_hom_tmul (k : Type) [CommRing k] (A B C A' B' C' : Alg2 k) (M : A ⟶ B)
    (N : B ⟶ C) (M' : A' ⟶ B') (N' : B' ⟶ C') (x : M.carrier) (y : N.carrier) (x' : M'.carrier)
    (y' : N'.carrier) :
    ((Alg2.tensor k).mapComp (M ×ₘ M') (N ×ₘ N')).hom
        (tmul M.str N.str x y ⊗ₜ[k] tmul M'.str N'.str x' y') =
      tmul (Alg2.tensorHom M M').str (Alg2.tensorHom N N').str (x ⊗ₜ[k] x') (y ⊗ₜ[k] y') :=
  rfl

/-- The monoidal product of two copies of the identity 1-cell of the ground field has dimension
one (their direct sum has dimension two). -/
theorem finrank_tensor_map :
    Module.finrank ℚ ((Alg2.tensor ℚ).map
      ((BimoduleCat.of (regular ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ) ×ₘ
        (BimoduleCat.of (regular ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ))).carrier = 1 := by
  show Module.finrank ℚ (ℚ ⊗[ℚ] ℚ) = 1
  simp [Module.finrank_tensorProduct]

/-- A 1-cell that is not an identity: the bimodule `ℚ × ℚ` of the diagonal `ℚ → ℚ × ℚ`, on which
`ℚ × ℚ` acts on the left and `ℚ` on the right. The monoidal product of two copies of it has
dimension four, and `(1, 0) ⊗ (0, 1)` acts on it by `(a, b) ⊗ (c, d) ↦ (a, 0) ⊗ (0, d)`. -/
theorem tensor_map_ofAlgHom :
    Module.finrank ℚ ((Alg2.tensor ℚ).map
        ((BimoduleCat.ofAlgHom (Algebra.ofId ℚ (ℚ × ℚ)) : Alg2.of ℚ (ℚ × ℚ) ⟶ Alg2.of ℚ ℚ) ×ₘ
          (BimoduleCat.ofAlgHom (Algebra.ofId ℚ (ℚ × ℚ)) :
            Alg2.of ℚ (ℚ × ℚ) ⟶ Alg2.of ℚ ℚ))).carrier = 4 ∧
      ∀ a b c d : ℚ, ((Alg2.tensor ℚ).map
        ((BimoduleCat.ofAlgHom (Algebra.ofId ℚ (ℚ × ℚ)) : Alg2.of ℚ (ℚ × ℚ) ⟶ Alg2.of ℚ ℚ) ×ₘ
          (BimoduleCat.ofAlgHom (Algebra.ofId ℚ (ℚ × ℚ)) :
            Alg2.of ℚ (ℚ × ℚ) ⟶ Alg2.of ℚ ℚ))).str.lsmul
          (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) (((a, b) : ℚ × ℚ) ⊗ₜ[ℚ] ((c, d) : ℚ × ℚ)) =
        ((a, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, d) : ℚ × ℚ) := by
  refine ⟨?_, fun a b c d => ?_⟩
  · show Module.finrank ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) = 4
    simp [Module.finrank_tensorProduct]
  · show (((1, 0) : ℚ × ℚ) * (a, b)) ⊗ₜ[ℚ] (((0, 1) : ℚ × ℚ) * (c, d)) = _
    simp

/-- The two factors keep their places. For two maps `f`, `f'` of one bimodule `M` to itself the
monoidal product of the pair `(f, f')` applies `f` to the first factor of `M ⊗[k] M` and `f'` to
the second, so it tells the product of `(f, f')` from the product of `(f', f)`. -/
theorem tensor_map₂_tmul_self (k : Type) [CommRing k] (A : Alg2 k) (M : A ⟶ A) (f f' : M ⟶ M)
    (x x' : M.carrier) :
    (Alg2.tensor k).map₂ (f ×ₘ f' : (M ×ₘ M : (A, A) ⟶ (A, A)) ⟶ M ×ₘ M) (x ⊗ₜ[k] x') =
      f x ⊗ₜ[k] f' x' :=
  rfl

/-- The comparison of the monoidal product of two identity 1-cells with the identity 1-cell of
`A ⊗[k] A'` is a homomorphism of algebras: it respects the products and the units of
`A ⊗[k] A'`. A map of the regular bimodule to itself is the multiplication by a central element,
so this singles out the element `1`. -/
theorem tensor_mapId_hom_algHom (k : Type) [CommRing k] (A A' : Alg2 k) :
    ∃ e : A ⊗[k] A' →ₐ[k] A ⊗[k] A',
      ∀ x : A ⊗[k] A', ((Alg2.tensor k).mapId (A, A')).hom x = e x :=
  ⟨AlgHom.id k _, fun _ => rfl⟩

/-- The monoidal product is compatible with the bimodules of homomorphisms of algebras: the
product of the bimodules of `h : A → B` and `h' : A' → B'` is the bimodule of
`h ⊗ h' : A ⊗[k] A' → B ⊗[k] B'`, by the identity map of `B ⊗[k] B'`. -/
theorem tensor_map_ofAlgHom_map (k A B A' B' : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [Ring A'] [Algebra k A'] [Ring B'] [Algebra k B'] (h : A →ₐ[k] B)
    (h' : A' →ₐ[k] B') :
    ∃ e : Alg2.tensorHom (BimoduleCat.ofAlgHom h : Alg2.of k B ⟶ Alg2.of k A)
          (BimoduleCat.ofAlgHom h' : Alg2.of k B' ⟶ Alg2.of k A') ≅
        (BimoduleCat.ofAlgHom (Algebra.TensorProduct.map h h') :
          Alg2.of k (B ⊗[k] B') ⟶ Alg2.of k (A ⊗[k] A')),
      (Alg2.tensor k).map ((BimoduleCat.ofAlgHom h : Alg2.of k B ⟶ Alg2.of k A) ×ₘ
          (BimoduleCat.ofAlgHom h' : Alg2.of k B' ⟶ Alg2.of k A')) =
          Alg2.tensorHom (BimoduleCat.ofAlgHom h : Alg2.of k B ⟶ Alg2.of k A)
            (BimoduleCat.ofAlgHom h' : Alg2.of k B' ⟶ Alg2.of k A') ∧
        ∀ x : B ⊗[k] B', e.hom x = x := by
  have key : ∀ (b x : B) (b' x' : B'),
      (b * x) ⊗ₜ[k] (b' * x') = b ⊗ₜ[k] b' * x ⊗ₜ[k] x' :=
    fun b x b' x' => (Algebra.TensorProduct.tmul_mul_tmul b x b' x').symm
  refine ⟨BimoduleCat.isoMk (LinearEquiv.refl k (B ⊗[k] B')) ⟨fun b x => ?_, fun a x => ?_⟩,
    rfl, fun x => rfl⟩
  · induction b using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add b₁ b₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
    | tmul b b' =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul x x' => exact key b x b' x'
  · obtain ⟨a, rfl⟩ := op_surjective a
    induction a using TensorProduct.induction_on with
    | zero => simp only [op_zero, map_zero, LinearMap.zero_apply]
    | add a₁ a₂ h₁ h₂ =>
      simp only [op_add, map_add, LinearMap.add_apply] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | tmul a a' =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x₁ x₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]
      | tmul x x' => exact key x (h a) x' (h' a')

/-- The monoidal product keeps the bimodules that are finitely generated and projective on the
right, the 1-morphisms of the source's `ALG^L`: if `M` and `M'` are so, then `M ⊗[k] M'` is
finitely generated and projective as a right module over `B ⊗[k] B'`. -/
theorem finite_projective_tensor_map (k : Type) [CommRing k] (A B A' B' : Alg2 k) (M : A ⟶ B)
    (M' : A' ⟶ B')
    (hM : @Module.Finite B.carrierᵐᵒᵖ M.carrier _ _
        (Module.compHom M.carrier M.str.rsmul.toRingHom) ∧
      @Module.Projective B.carrierᵐᵒᵖ _ M.carrier _
        (Module.compHom M.carrier M.str.rsmul.toRingHom))
    (hM' : @Module.Finite B'.carrierᵐᵒᵖ M'.carrier _ _
        (Module.compHom M'.carrier M'.str.rsmul.toRingHom) ∧
      @Module.Projective B'.carrierᵐᵒᵖ _ M'.carrier _
        (Module.compHom M'.carrier M'.str.rsmul.toRingHom)) :
    @Module.Finite (B ⊗[k] B')ᵐᵒᵖ ((Alg2.tensor k).map (M ×ₘ M')).carrier _ _
        (Module.compHom _ ((Alg2.tensor k).map (M ×ₘ M')).str.rsmul.toRingHom) ∧
      @Module.Projective (B ⊗[k] B')ᵐᵒᵖ _ ((Alg2.tensor k).map (M ×ₘ M')).carrier _
        (Module.compHom _ ((Alg2.tensor k).map (M ×ₘ M')).str.rsmul.toRingHom) := by
  obtain ⟨b⟩ := (BimoduleCat.isRightAdjoint_tensorLeft_iff M).1
    ((BimoduleCat.isRightAdjoint_tensorLeft_iff_finite_projective M).2 hM)
  obtain ⟨b'⟩ := (BimoduleCat.isRightAdjoint_tensorLeft_iff M').1
    ((BimoduleCat.isRightAdjoint_tensorLeft_iff_finite_projective M').2 hM')
  refine (BimoduleCat.isRightAdjoint_tensorLeft_iff_finite_projective
    (Alg2.tensorHom M M')).1 ((BimoduleCat.isRightAdjoint_tensorLeft_iff _).2 ⟨?_⟩)
  have hf : ∀ (i : Fin b.n) (j : Fin b'.n),
      TensorProduct.map (b.f i).1 (b'.f j).1 ∈ BimoduleCat.rightDual (Alg2.tensorHom M M') := by
    intro i j r m
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add r s hr hs => 
      rw [op_add, map_add, LinearMap.add_apply, map_add, hr, hs, mul_add]
    | tmul r r' =>
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add m n hm hn => rw [map_add, map_add, hm, hn, map_add, add_mul]
      | tmul m m' =>
        rw [Alg2.tensorHom_rsmul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
          (b.f i).2 r m, (b'.f j).2 r' m']
        exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
  exact
    { n := b.n * b'.n
      x := fun p => b.x (finProdFinEquiv.symm p).1 ⊗ₜ[k] b'.x (finProdFinEquiv.symm p).2
      f := fun p => ⟨_, hf (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2⟩
      sum_eq := fun m => by
        rw [finProdFinEquiv.symm.sum_comp fun q : Fin b.n × Fin b'.n =>
            (Alg2.tensorHom M M').str.rsmul (op (TensorProduct.map (b.f q.1).1 (b'.f q.2).1 m))
              (b.x q.1 ⊗ₜ[k] b'.x q.2), Fintype.sum_prod_type]
        induction m using TensorProduct.induction_on with
        | zero => simp
        | add m n hm hn =>
          simp only [map_add, op_add, LinearMap.add_apply, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) hm hn
        | tmul m m' =>
          calc
            _ = ∑ i, ∑ j, M.str.rsmul (op ((b.f i).1 m)) (b.x i) ⊗ₜ[k]
                  M'.str.rsmul (op ((b'.f j).1 m')) (b'.x j) := rfl
            _ = m ⊗ₜ[k] m' := by
              simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, b.sum_eq, b'.sum_eq] }

end Morita.MonoidalSanity
