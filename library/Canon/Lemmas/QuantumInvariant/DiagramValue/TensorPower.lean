/-
The matrices of braids on the tensor powers of a representation of a bialgebra.
-/
import Canon.BraidRep.Basic
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.QuantumInvariant.WordRepresentation
import Canon.ReshetikhinTuraev.Invariant
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Matrices of braids on tensor powers

Let a class of finite-dimensional representations of a bialgebra be closed under tensor products
and have a braiding.  A basis of a representation gives a basis of its tensor powers, and a braid
word acts on them by the operator of the word for the matrix of the braiding.

## Main results

* `Hopf.FDRep.powMatrix_rep`: the matrix of a braid.
-/

open CategoryTheory MonoidalCategory QuantumInvariant IsLinkValue
open scoped TensorProduct Kronecker

universe u v

namespace Hopf.FDRep

section Basis

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The matrix of an endomorphism in a renumbered basis. -/
theorem toMatrix_reindex_apply (b : Module.Basis ι k V) (e : ι ≃ κ) (f : V →ₗ[k] V) (x y : κ) :
    LinearMap.toMatrix (b.reindex e) (b.reindex e) f x y =
      LinearMap.toMatrix b b f (e.symm x) (e.symm y) := by
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply]

/-- The matrix of an endomorphism of a tensor product, when the basis of the second factor is
renumbered. -/
theorem toMatrix_tensorProduct_reindex_apply {μ : Type*} [Fintype μ] [DecidableEq μ]
    (b : Module.Basis ι k V) (c : Module.Basis κ k W) (e : κ ≃ μ) (f : V ⊗[k] W →ₗ[k] V ⊗[k] W)
    (x y : ι × μ) :
    LinearMap.toMatrix (b.tensorProduct (c.reindex e)) (b.tensorProduct (c.reindex e)) f x y =
      LinearMap.toMatrix (b.tensorProduct c) (b.tensorProduct c) f (x.1, e.symm x.2)
        (y.1, e.symm y.2) := by
  have h : b.tensorProduct (c.reindex e) =
      (b.tensorProduct c).reindex ((Equiv.refl ι).prodCongr e) := by
    refine Module.Basis.eq_of_apply_eq fun x => ?_
    rw [Module.Basis.tensorProduct_apply, Module.Basis.reindex_apply, Module.Basis.reindex_apply,
      Module.Basis.tensorProduct_apply]
    rfl
  rw [h, toMatrix_reindex_apply]
  rfl

/-- The matrix of an endomorphism of the first two of three factors. -/
theorem toMatrix_assoc_rTensor (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (f : V ⊗[k] V →ₗ[k] V ⊗[k] V) (x y : ι × ι × κ) :
    LinearMap.toMatrix (b.tensorProduct (b.tensorProduct c)) (b.tensorProduct (b.tensorProduct c))
        ((TensorProduct.assoc k V V W).toLinearMap ∘ₗ f.rTensor W ∘ₗ
          (TensorProduct.assoc k V V W).symm.toLinearMap) x y =
      if x.2.2 = y.2.2 then
        LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) f (x.1, x.2.1) (y.1, y.2.1)
      else 0 := by
  have h : ∀ (z : V ⊗[k] V) (w : W), (b.tensorProduct (b.tensorProduct c)).repr
      (TensorProduct.assoc k V V W (z ⊗ₜ w)) x =
        (b.tensorProduct b).repr z (x.1, x.2.1) * c.repr w x.2.2 := by
    intro z w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      obtain ⟨x₀, x₁, x₂⟩ := x
      rw [TensorProduct.assoc_tmul]
      simp only [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
      ring
    | add p q hp hq => rw [TensorProduct.add_tmul, map_add, map_add, Finsupp.add_apply, hp, hq,
        map_add, Finsupp.add_apply, add_mul]
  obtain ⟨y₀, y₁, y₂⟩ := y
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply,
    Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, h, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm (a := y₂)]
  split_ifs <;> simp

end Basis

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]
  {P : ObjectProperty (FDRep k A)} [P.IsMonoidal] {M : P.FullSubcategory} {ι : Type*}
  (b : Module.Basis ι k M.obj.V)

/-- The basis of a tensor power by the pure tensors of vectors of a basis. -/
noncomputable def powBasis : (n : ℕ) → Module.Basis (Fin n → ι) k (BraidRep.tensorPow M n).obj.V
  | 0 => Module.Basis.singleton (Fin 0 → ι) k
  | n + 1 => (b.tensorProduct (powBasis n)).reindex (Fin.consEquiv fun _ => ι)

variable [Fintype ι] [DecidableEq ι]

/-- The matrix of an endomorphism of a tensor power. -/
noncomputable def powMatrix {n : ℕ} (f : BraidRep.tensorPow M n ⟶ BraidRep.tensorPow M n) :
    Matrix (Fin n → ι) (Fin n → ι) k :=
  LinearMap.toMatrix (powBasis b n) (powBasis b n) f.hom.1

theorem powMatrix_comp {n : ℕ} (f g : BraidRep.tensorPow M n ⟶ BraidRep.tensorPow M n) :
    powMatrix b (f ≫ g) = powMatrix b g * powMatrix b f :=
  LinearMap.toMatrix_comp _ _ _ g.hom.1 f.hom.1

theorem powMatrix_id {n : ℕ} : powMatrix b (𝟙 (BraidRep.tensorPow M n)) = 1 :=
  LinearMap.toMatrix_id _

/-- The matrix of a tensor product of an endomorphism of a representation and one of a tensor
power. -/
theorem toMatrix_map_powBasis {n : ℕ} (f : M.obj.V →ₗ[k] M.obj.V)
    (g : (BraidRep.tensorPow M n).obj.V →ₗ[k] (BraidRep.tensorPow M n).obj.V)
    (x y : Fin (n + 1) → ι) :
    LinearMap.toMatrix (powBasis b (n + 1)) (powBasis b (n + 1)) (TensorProduct.map f g) x y =
      LinearMap.toMatrix b b f (x 0) (y 0) *
        LinearMap.toMatrix (powBasis b n) (powBasis b n) g (Fin.tail x) (Fin.tail y) :=
  (toMatrix_reindex_apply _ _ _ _ _).trans
    (congrFun (congrFun (TensorProduct.toMatrix_map b (powBasis b n) b (powBasis b n) f g)
      (x 0, Fin.tail x)) (y 0, Fin.tail y))

/-- The matrix of an endomorphism of all factors but the first. -/
theorem powMatrix_whiskerLeft {n : ℕ} (f : BraidRep.tensorPow M n ⟶ BraidRep.tensorPow M n)
    (x y : Fin (n + 1) → ι) :
    powMatrix b (n := n + 1) (M ◁ f) x y =
      if x 0 = y 0 then powMatrix b f (Fin.tail x) (Fin.tail y) else 0 := by
  refine (toMatrix_map_powBasis b LinearMap.id f.hom.1 x y).trans ?_
  rw [LinearMap.toMatrix_id, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rfl

/-- The matrix of a tensor product of endomorphisms. -/
theorem powMatrix_tensorPowMap_apply : ∀ {n : ℕ} (p : Fin n → (M ⟶ M)) (x y : Fin n → ι),
    powMatrix b (ReshetikhinTuraev.braidClosureValue.tensorPowMap n p) x y =
      ∏ j, LinearMap.toMatrix b b (p j).hom.1 (x j) (y j)
  | 0, _, x, y => by
    refine (congrFun (congrFun (powMatrix_id b) x) y).trans ?_
    rw [Subsingleton.elim x y, Matrix.one_apply_eq]
    rfl
  | n + 1, p, x, y => by
    refine (toMatrix_map_powBasis b _ _ x y).trans ?_
    rw [Fin.prod_univ_succ]
    exact congrArg (_ * ·) (powMatrix_tensorPowMap_apply (fun j => p j.succ) _ _)

/-- A group-like element acts on a tensor power by the tensor power of its matrix. -/
theorem toMatrix_tensorPow_ρ {a : A} (ha : IsGroupLikeElem k a) : ∀ n : ℕ,
    LinearMap.toMatrix (powBasis b n) (powBasis b n) ((BraidRep.tensorPow M n).obj.ρ a) =
      powOp (LinearMap.toMatrix b b (M.obj.ρ a))
  | 0 => by
    have h : (BraidRep.tensorPow M 0).obj.ρ a = LinearMap.id :=
      (congrArg (Algebra.ofId k (Module.End k k)) ha.counit_eq_one).trans (map_one _)
    rw [h, LinearMap.toMatrix_id]
    ext x y
    rw [Subsingleton.elim x y, Matrix.one_apply_eq]
    rfl
  | n + 1 => by
    ext x y
    refine (congrArg (fun f => LinearMap.toMatrix (powBasis b (n + 1)) (powBasis b (n + 1)) f x y)
      (tensorRep_of_isGroupLikeElem M.obj.ρ (BraidRep.tensorPow M n).obj.ρ ha)).trans ?_
    refine (toMatrix_map_powBasis b _ _ x y).trans ?_
    rw [toMatrix_tensorPow_ρ ha n]
    exact (Fin.prod_univ_succ fun j => LinearMap.toMatrix b b (M.obj.ρ a) (x j) (y j)).symm

variable [BraidedCategory P.FullSubcategory]

/-- The matrix of the braiding of a representation with itself. -/
noncomputable def braidMatrix : Matrix (ι × ι) (ι × ι) k :=
  LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) (β_ M M).hom.hom.1

/-- The matrix of the braiding of the first two factors. -/
theorem powMatrix_braidFirst (n : ℕ) (x y : Fin (n + 2) → ι) :
    powMatrix b (n := n + 2) (BraidRep.braidFirst M (BraidRep.tensorPow M n)).hom x y =
      if Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) then
        braidMatrix b (x 0, x 1) (y 0, y 1) else 0 := by
  refine (toMatrix_reindex_apply _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (toMatrix_assoc_rTensor b (powBasis b n) (β_ M M).hom.hom.1
    (x 0, x 1, Fin.tail (Fin.tail x)) (y 0, y 1, Fin.tail (Fin.tail y)))
  exact toMatrix_tensorProduct_reindex_apply b (b.tensorProduct (powBasis b n))
    (Fin.consEquiv fun _ => ι) _ (x 0, Fin.tail x) (y 0, Fin.tail y)

/-- The braiding of two neighbouring factors acts by its matrix on the two slots. -/
theorem powMatrix_gen : ∀ (n : ℕ) (i : Fin n),
    powMatrix b (n := n + 1) (BraidRep.gen M n i).hom = siteOp (n := n + 1) i (braidMatrix b)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      ext x y
      have h : Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) ↔
          ∀ j : Fin (n + 2), j.val ≠ 0 → j.val ≠ Nat.succ 0 → x j = y j := by
        refine ⟨fun h j h0 h1 => ?_, fun h => funext fun j => h _ (by simp) (by simp)⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h => h0 (congrArg Fin.val h))
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (fun h : j = 0 => h1 (by rw [h]; rfl))
        exact congrFun h j
      exact (powMatrix_braidFirst b n x y).trans (if_congr h rfl rfl)
    | succ i =>
      ext x y
      have h : (x 0 = y 0 ∧ ∀ j : Fin (n + 1), j.val ≠ i.val → j.val ≠ i.val.succ →
          Fin.tail x j = Fin.tail y j) ↔
          ∀ j : Fin (n + 2), j.val ≠ i.succ.val → j.val ≠ i.succ.val.succ → x j = y j := by
        refine ⟨fun h j h0 h1 => ?_, fun h => ⟨h 0 (by simp) (by simp), fun j h0 h1 =>
          h j.succ (by simpa using h0) (by simpa using h1)⟩⟩
        induction j using Fin.cases with
        | zero => exact h.1
        | succ j => exact h.2 j (by simpa using h0) (by simpa using h1)
      refine (powMatrix_whiskerLeft b (BraidRep.gen M n i).hom x y).trans ?_
      rw [powMatrix_gen n i]
      refine Eq.trans ?_ (if_congr h rfl rfl)
      rw [ite_and]
      rfl

/-- **The matrix of a braid.**  The operator of a braid on a tensor power is the operator of its
word, read backwards, for the matrix of the braiding. -/
theorem powMatrix_rep {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    powMatrix b (BraidRep.rep M n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).hom =
      wordOp (braidMatrix b) w := by
  let Φ : End (BraidRep.tensorPow M n) →* Matrix (Fin n → ι) (Fin n → ι) k :=
    { toFun := powMatrix b
      map_one' := powMatrix_id b
      map_mul' := fun f g => powMatrix_comp b g f }
  refine val_mk_reverse_eq_wordOp ((Units.map Φ).comp
    ((Aut.unitsEndEquivAut _).symm.toMonoidHom.comp (BraidRep.rep M n))) ?_ (fun i => ?_) w
  · refine IsUnit.of_mul_eq_one (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
      (β_ M M).inv.hom.1) ?_
    refine (LinearMap.toMatrix_comp _ _ _ (β_ M M).hom.hom.1 (β_ M M).inv.hom.1).symm.trans ?_
    exact (congrArg (fun f : M ⊗ M ⟶ M ⊗ M => LinearMap.toMatrix (b.tensorProduct b)
      (b.tensorProduct b) f.hom.1) (β_ M M).inv_hom_id).trans (LinearMap.toMatrix_id _)
  · cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Eq.trans ?_ (powMatrix_gen b n i)
      exact congrArg (fun z : Aut (BraidRep.tensorPow M (n + 1)) => powMatrix b z.hom)
        (Braid.BraidGroup.lift_σ (n := n + 1) (BraidRep.gen M n) (BraidRep.gen_comm M n)
          (BraidRep.gen_braid M n) i)

end Hopf.FDRep
