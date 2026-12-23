import Canon.Lemmas.Subfactor.BimoduleClasses
import Canon.Lemmas.Subfactor.BimoduleTensor
import Canon.Subfactor.BimodCat
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# An algebra with a finite dual basis over a subalgebra is its own dual

Let `N` be a subalgebra of an algebra `M` over a commutative ring `k`, with a map `E : M → N` of
`N`-`N`-bimodules and a finite dual basis `b`, `bs` of `M` over `N`:
`∑ j, b j * E (bs j * x) = x` and `∑ j, E (x * b j) * bs j = x` for all `x`. Then the bimodule
`M` over `N` is its own dual in the tensor category of bimodules over `N`: the evaluation is
`[x ⊗ y] ↦ E (x * y)` and the coevaluation is `a ↦ ∑ j, [a * b j ⊗ bs j]`. A conditional
expectation of a subfactor of finite index with a Pimsner–Popa basis is such a pair.

## Main definitions and results

* `Subfactor.subalgebraBimod N`: the algebra `M` as an object of the category of bimodules over
  its subalgebra `N`.
* `Subfactor.subalgebraBimod.evaluation`, `Subfactor.subalgebraBimod.coevaluation`: the
  evaluation and the coevaluation.
* `Subfactor.subalgebraBimod.exactPairing`: the bimodule `M` is its own dual.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

section Sums

variable {k : Type w} [CommRing k]

/-- The class of a pure tensor in the tensor product of bimodules is additive in its first
factor, for finite sums. -/
theorem bimodTensor.sum_tmul {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A]
    [Algebra k B] [Algebra k C] {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} {ι : Type*} (s : Finset ι) (x : ι → X) (y : Y) :
    bimodTensor.tmul (∑ j ∈ s, x j) y = ∑ j ∈ s, bimodTensor.tmul (x j) y := by
  have h := LinearMap.congr_fun (map_sum (bimodTensor.tmulₗ X Y) x s) y
  rw [LinearMap.sum_apply] at h
  exact h

/-- The class of a pure tensor in the tensor product of bimodules is additive in its second
factor, for finite sums. -/
theorem bimodTensor.tmul_sum {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A]
    [Algebra k B] [Algebra k C] {X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)}
    {Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} {ι : Type*} (s : Finset ι) (x : X) (y : ι → Y) :
    bimodTensor.tmul x (∑ j ∈ s, y j) = ∑ j ∈ s, bimodTensor.tmul x (y j) :=
  map_sum (bimodTensor.tmulₗ X Y x) y s

/-- A morphism of bimodules is additive on finite sums. -/
theorem BimodCatB.hom_sum {A : Type u} [Ring A] [Algebra k A] {X Y : BimodCatB k A} (f : X ⟶ Y)
    {ι : Type*} (s : Finset ι) (x : ι → X.toModuleCat) :
    (@ModuleCat.Hom.hom _ _ X.toModuleCat Y.toModuleCat f) (∑ j ∈ s, x j) =
      ∑ j ∈ s, (@ModuleCat.Hom.hom _ _ X.toModuleCat Y.toModuleCat f) (x j) :=
  map_sum (@ModuleCat.Hom.hom _ _ X.toModuleCat Y.toModuleCat f) x s

end Sums

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] (N : Subalgebra k M)

/-- The algebra `M` as a bimodule over its subalgebra `N`, as an object of the tensor category
of bimodules over `N`: `a ⊗ₜ op b` acts as `m ↦ a * m * b`. -/
noncomputable abbrev subalgebraBimod : BimodCatB k N :=
  algBimod N.val N.val

namespace subalgebraBimod

/-- The identification of `M` with the underlying additive group of the bimodule `M` over its
subalgebra `N`. -/
noncomputable def equiv : M ≃+ (subalgebraBimod N).toModuleCat :=
  algBimod.equiv N.val N.val

/-- The action of `a ⊗ₜ b` on the bimodule `M` is `m ↦ a * m * b`. -/
theorem smul_equiv (a : N) (b : Nᵐᵒᵖ) (m : M) :
    (a ⊗ₜ[k] b) • equiv N m = equiv N ((a : M) * m * (b.unop : M)) :=
  algBimod.smul_equiv N.val N.val a b m

/-- The action of `a ⊗ₜ b` on the bimodule `M`, read in `M`. -/
theorem equiv_symm_smul (a : N) (b : Nᵐᵒᵖ) (x : (subalgebraBimod N).toModuleCat) :
    (equiv N).symm ((a ⊗ₜ[k] b) • x) = (a : M) * (equiv N).symm x * (b.unop : M) :=
  algBimod.equiv_symm_smul N.val N.val a b x

/-- The action of a scalar on the bimodule `M`, read in `M`. -/
theorem equiv_symm_base_smul (c : k) (x : (subalgebraBimod N).toModuleCat) :
    (equiv N).symm (c • x) = c • (equiv N).symm x :=
  algBimod.equiv_symm_base_smul N.val N.val c x

/-- In `M ⊗_N M` an element of `N` passes from the first factor to the second. -/
theorem tmul_mul_mem (x y : M) {n : M} (hn : n ∈ N) :
    (bimodTensor.tmul (equiv N (x * n)) (equiv N y) :
      bimodTensor (A := N) (B := N) (C := N) (subalgebraBimod N).toModuleCat
        (subalgebraBimod N).toModuleCat) =
      bimodTensor.tmul (equiv N x) (equiv N (n * y)) := by
  have h := bimodTensor.tmul_balanced (A := N) (B := N) (C := N)
    (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
    (equiv N x) ⟨n, hn⟩ (equiv N y)
  rw [smul_equiv, smul_equiv] at h
  simpa using h

variable {E : M →ₗ[k] M} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)

/-- The bilinear map `(x, y) ↦ E (x * y)` on the bimodule `M`, with values in the unit bimodule
`N`. -/
noncomputable def evalₗ :
    (subalgebraBimod N).toModuleCat →ₗ[k] (subalgebraBimod N).toModuleCat →ₗ[k]
      regularBimod k N :=
  LinearMap.mk₂ k
    (fun x y => regularBimod.equiv k N ⟨E ((equiv N).symm x * (equiv N).symm y), hEN _⟩)
    (fun x x' y => by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (by simp [add_mul])))
    (fun c x y => by
      apply (regularBimod.equiv k N).symm.injective
      rw [regularBimod.equiv_symm_base_smul, AddEquiv.symm_apply_apply,
        AddEquiv.symm_apply_apply]
      exact Subtype.ext (by simp [equiv_symm_base_smul]))
    (fun x y y' => by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (by simp [mul_add])))
    (fun c x y => by
      apply (regularBimod.equiv k N).symm.injective
      rw [regularBimod.equiv_symm_base_smul, AddEquiv.symm_apply_apply,
        AddEquiv.symm_apply_apply]
      exact Subtype.ext (by simp [equiv_symm_base_smul]))

/-- The value of the bilinear map `evalₗ` is `E (x * y)`. -/
theorem evalₗ_apply (x y : (subalgebraBimod N).toModuleCat) :
    evalₗ N hEN x y =
      regularBimod.equiv k N ⟨E ((equiv N).symm x * (equiv N).symm y), hEN _⟩ := rfl

/-- The bilinear map `(x, y) ↦ E (x * y)` is balanced over `N`. -/
theorem evalₗ_balanced (x : (subalgebraBimod N).toModuleCat) (b : N)
    (y : (subalgebraBimod N).toModuleCat) :
    evalₗ N hEN (((1 : N) ⊗ₜ[k] op b) • x) y = evalₗ N hEN x ((b ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • y) := by
  rw [evalₗ_apply, evalₗ_apply, equiv_symm_smul, equiv_symm_smul]
  exact congrArg _ (Subtype.ext (by simp [mul_assoc]))

include hEl hEr in
/-- The evaluation `M ⊗_N M ⟶ N`, `[x ⊗ y] ↦ E (x * y)`, for a map `E : M → N` of bimodules
over `N`. -/
noncomputable def evaluation :
    subalgebraBimod N ⊗ subalgebraBimod N ⟶ 𝟙_ (BimodCatB k N) :=
  bimodTensor.homMk (A := N) (B := N) (C := N) (X := (subalgebraBimod N).toModuleCat)
    (Y := (subalgebraBimod N).toModuleCat) (Z := regularBimod k N)
    (bimodTensor.liftK (evalₗ N hEN) (evalₗ_balanced N hEN))
    (fun a c x y => by
      rw [bimodTensor.liftK_tmul, bimodTensor.liftK_tmul, evalₗ_apply, evalₗ_apply,
        equiv_symm_smul, equiv_symm_smul, regularBimod.smul_equiv]
      refine congrArg _ (Subtype.ext ?_)
      have h : E ((equiv N).symm x * ((equiv N).symm y * ((c.unop : N) : M))) =
          E ((equiv N).symm x * (equiv N).symm y) * ((c.unop : N) : M) := by
        rw [← mul_assoc, hEr _ c.unop.2]
      simp [mul_assoc, hEl _ a.2, h])

/-- On a pure tensor of `x` and `y`, the evaluation is `E (x * y)`. -/
theorem evaluation_tmul (x y : M) :
    (evaluation N hEN hEl hEr).hom (bimodTensor.tmul (equiv N x) (equiv N y)) =
      regularBimod.equiv k N ⟨E (x * y), hEN _⟩ := by
  have h : (evaluation N hEN hEl hEr).hom (bimodTensor.tmul (equiv N x) (equiv N y)) =
      evalₗ N hEN (equiv N x) (equiv N y) :=
    bimodTensor.liftK_tmul (evalₗ N hEN) (evalₗ_balanced N hEN) _ _
  rw [h, evalₗ_apply]
  exact congrArg _ (Subtype.ext (by rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]))

variable {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x)

/-- The element `∑ j, [b j ⊗ bs j]` of `M ⊗_N M`. -/
noncomputable def dualBasisElement :
    (subalgebraBimod N ⊗ subalgebraBimod N : BimodCatB k N).toModuleCat :=
  ∑ j, bimodTensor.tmul (A := N) (B := N) (C := N) (X := (subalgebraBimod N).toModuleCat)
    (Y := (subalgebraBimod N).toModuleCat) (equiv N (b j)) (equiv N (bs j))

/-- The left action of `a` on the dual-basis element: the sum of the pure tensors of `a * b j`
and `bs j`. -/
theorem left_smul_dualBasisElement (a : N) :
    (a ⊗ₜ[k] (1 : (↥N)ᵐᵒᵖ)) • dualBasisElement N b bs =
      ∑ j, bimodTensor.tmul (A := N) (B := N) (C := N) (X := (subalgebraBimod N).toModuleCat)
        (Y := (subalgebraBimod N).toModuleCat) (equiv N ((a : M) * b j)) (equiv N (bs j)) := by
  rw [dualBasisElement, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bimodTensor.left_smul_tmul, smul_equiv]
  simp

/-- The right action of `a` on the dual-basis element: the sum of the pure tensors of `b j` and
`bs j * a`. -/
theorem right_smul_dualBasisElement (a : N) :
    ((1 : ↥N) ⊗ₜ[k] op a) • dualBasisElement N b bs =
      ∑ j, bimodTensor.tmul (A := N) (B := N) (C := N) (X := (subalgebraBimod N).toModuleCat)
        (Y := (subalgebraBimod N).toModuleCat) (equiv N (b j)) (equiv N (bs j * (a : M))) := by
  rw [dualBasisElement, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bimodTensor.right_smul_tmul, smul_equiv]
  simp

include hEN hb hbs in
/-- The two actions of `N` agree on the element `∑ j, [b j ⊗ bs j]`. -/
theorem dualBasisElement_central (a : N) :
    (a ⊗ₜ[k] (1 : (↥N)ᵐᵒᵖ)) • dualBasisElement N b bs =
      ((1 : ↥N) ⊗ₜ[k] op a) • dualBasisElement N b bs := by
  rw [left_smul_dualBasisElement, right_smul_dualBasisElement]
  have h1 : ∀ j, bimodTensor.tmul (A := N) (B := N) (C := N)
      (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
      (equiv N ((a : M) * b j)) (equiv N (bs j)) =
      ∑ l, bimodTensor.tmul (equiv N (b l))
        (equiv N (E (bs l * ((a : M) * b j)) * bs j)) := fun j => by
    conv_lhs => rw [← hb ((a : M) * b j), map_sum, bimodTensor.sum_tmul]
    exact Finset.sum_congr rfl fun l _ => tmul_mul_mem N _ _ (hEN _)
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← bimodTensor.tmul_sum, ← map_sum]
  congr 2
  rw [← hbs (bs l * (a : M))]
  exact Finset.sum_congr rfl fun j _ => by rw [_root_.mul_assoc]

include hEN hb hbs in
/-- The coevaluation `N ⟶ M ⊗_N M`, `a ↦ ∑ j, [a * b j ⊗ bs j]`, for a finite dual basis `b`,
`bs` of `M` over `N`. -/
noncomputable def coevaluation :
    𝟙_ (BimodCatB k N) ⟶ subalgebraBimod N ⊗ subalgebraBimod N :=
  centralHom (A := N) (dualBasisElement N b bs) (dualBasisElement_central N hEN b bs hb hbs)

/-- The coevaluation sends `a` to the sum of the pure tensors of `a * b j` and `bs j`. -/
theorem coevaluation_apply (a : N) :
    (coevaluation N hEN b bs hb hbs).hom (regularBimod.equiv k N a) =
      ∑ j, bimodTensor.tmul (A := N) (B := N) (C := N) (X := (subalgebraBimod N).toModuleCat)
        (Y := (subalgebraBimod N).toModuleCat) (equiv N ((a : M) * b j)) (equiv N (bs j)) := by
  rw [← left_smul_dualBasisElement]
  rfl

include hEl hEr in
/-- The first triangle identity of the pairing of `M` with itself: `∑ j, a * b j * E (bs j * m)`
is `a * m`. -/
theorem evaluation_coevaluation :
    (coevaluation N hEN b bs hb hbs ▷ subalgebraBimod N ≫
      (α_ (subalgebraBimod N) (subalgebraBimod N) (subalgebraBimod N)).hom ≫
        subalgebraBimod N ◁ evaluation N hEN hEl hEr) ≫
      (ρ_ (subalgebraBimod N)).hom = (λ_ (subalgebraBimod N)).hom := by
  refine bimodTensor.hom_ext (A := N) (B := N) (C := N) (fun a x => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a
  obtain ⟨m, rfl⟩ := (equiv N).surjective x
  have h1 : (coevaluation N hEN b bs hb hbs ⊗ₘ 𝟙 (subalgebraBimod N)).hom
      (bimodTensor.tmul (regularBimod.equiv k N a) (equiv N m)) =
      ∑ j, bimodTensor.tmul (bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
        (equiv N ((a : M) * b j)) (equiv N (bs j))) (equiv N m) := by
    rw [BimodCatB.tensorHom_tmul, coevaluation_apply]
    exact bimodTensor.sum_tmul (A := N) (B := N) (C := N) _ _ _
  have h2 : (α_ (subalgebraBimod N) (subalgebraBimod N) (subalgebraBimod N)).hom.hom
      (∑ j, bimodTensor.tmul (bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
        (equiv N ((a : M) * b j)) (equiv N (bs j))) (equiv N m)) =
      ∑ j, bimodTensor.tmul (equiv N ((a : M) * b j))
        (bimodTensor.tmul (A := N) (B := N) (C := N)
          (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
          (equiv N (bs j)) (equiv N m)) := by
    refine (BimodCatB.hom_sum _ _ _).trans ?_
    exact Finset.sum_congr rfl fun j _ => BimodCatB.associator_hom_tmul _ _ _ _ _ _
  have h3 : (𝟙 (subalgebraBimod N) ⊗ₘ evaluation N hEN hEl hEr).hom
      (∑ j, bimodTensor.tmul (equiv N ((a : M) * b j))
        (bimodTensor.tmul (A := N) (B := N) (C := N)
          (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
          (equiv N (bs j)) (equiv N m))) =
      ∑ j, bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := (subalgebraBimod N).toModuleCat) (Y := regularBimod k N)
        (equiv N ((a : M) * b j)) (regularBimod.equiv k N ⟨E (bs j * m), hEN _⟩) := by
    refine (BimodCatB.hom_sum _ _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BimodCatB.tensorHom_tmul, evaluation_tmul]
    rfl
  have h4 : (ρ_ (subalgebraBimod N)).hom.hom
      (∑ j, bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := (subalgebraBimod N).toModuleCat) (Y := regularBimod k N)
        (equiv N ((a : M) * b j)) (regularBimod.equiv k N ⟨E (bs j * m), hEN _⟩)) =
      equiv N ((a : M) * m) := by
    refine (BimodCatB.hom_sum _ _ _).trans ?_
    have h : ∀ j, (ρ_ (subalgebraBimod N)).hom.hom
        (bimodTensor.tmul (A := N) (B := N) (C := N)
          (X := (subalgebraBimod N).toModuleCat) (Y := regularBimod k N)
          (equiv N ((a : M) * b j)) (regularBimod.equiv k N ⟨E (bs j * m), hEN _⟩)) =
        equiv N ((a : M) * (b j * E (bs j * m))) := fun j => by
      rw [BimodCatB.rightUnitor_hom_tmul, smul_equiv]
      simp [_root_.mul_assoc]
    have hm : equiv N ((a : M) * m) = ∑ j, equiv N ((a : M) * (b j * E (bs j * m))) := by
      conv_lhs => rw [← hb m, Finset.mul_sum]
      exact map_sum (equiv N) _ _
    rw [hm]
    exact Finset.sum_congr rfl fun j _ => h j
  have h5 := BimodCatB.leftUnitor_hom_tmul (subalgebraBimod N) a (equiv N m)
  rw [smul_equiv, MulOpposite.unop_one, OneMemClass.coe_one, mul_one] at h5
  exact ((congrArg _ ((congrArg _ ((congrArg _ h1).trans h2)).trans h3)).trans h4).trans h5.symm

include hEl hEr in
/-- The second triangle identity of the pairing of `M` with itself:
`∑ j, E (m * a * b j) * bs j` is `m * a`. -/
theorem coevaluation_evaluation :
    (subalgebraBimod N ◁ coevaluation N hEN b bs hb hbs ≫
      (α_ (subalgebraBimod N) (subalgebraBimod N) (subalgebraBimod N)).inv ≫
        evaluation N hEN hEl hEr ▷ subalgebraBimod N) ≫
      (λ_ (subalgebraBimod N)).hom = (ρ_ (subalgebraBimod N)).hom := by
  refine bimodTensor.hom_ext (A := N) (B := N) (C := N) (fun x a => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a
  obtain ⟨m, rfl⟩ := (equiv N).surjective x
  have h1 : (𝟙 (subalgebraBimod N) ⊗ₘ coevaluation N hEN b bs hb hbs).hom
      (bimodTensor.tmul (equiv N m) (regularBimod.equiv k N a)) =
      ∑ j, bimodTensor.tmul (equiv N m)
        (bimodTensor.tmul (A := N) (B := N) (C := N)
          (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
          (equiv N ((a : M) * b j)) (equiv N (bs j))) := by
    rw [BimodCatB.tensorHom_tmul, coevaluation_apply]
    exact bimodTensor.tmul_sum (A := N) (B := N) (C := N) _ _ _
  have h2 : (α_ (subalgebraBimod N) (subalgebraBimod N) (subalgebraBimod N)).inv.hom
      (∑ j, bimodTensor.tmul (equiv N m)
        (bimodTensor.tmul (A := N) (B := N) (C := N)
          (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
          (equiv N ((a : M) * b j)) (equiv N (bs j)))) =
      ∑ j, bimodTensor.tmul (bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
        (equiv N m) (equiv N ((a : M) * b j))) (equiv N (bs j)) := by
    refine (BimodCatB.hom_sum _ _ _).trans ?_
    exact Finset.sum_congr rfl fun j _ => bimodTensor.assocInv_tmul (A := N) (B := N) (C := N)
      (D := N) (subalgebraBimod N).toModuleCat (subalgebraBimod N).toModuleCat
      (subalgebraBimod N).toModuleCat _ _ _
  have h3 : (evaluation N hEN hEl hEr ⊗ₘ 𝟙 (subalgebraBimod N)).hom
      (∑ j, bimodTensor.tmul (bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := (subalgebraBimod N).toModuleCat) (Y := (subalgebraBimod N).toModuleCat)
        (equiv N m) (equiv N ((a : M) * b j))) (equiv N (bs j))) =
      ∑ j, bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := regularBimod k N) (Y := (subalgebraBimod N).toModuleCat)
        (regularBimod.equiv k N ⟨E (m * ((a : M) * b j)), hEN _⟩) (equiv N (bs j)) := by
    refine (BimodCatB.hom_sum _ _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BimodCatB.tensorHom_tmul, evaluation_tmul]
    rfl
  have h4 : (λ_ (subalgebraBimod N)).hom.hom
      (∑ j, bimodTensor.tmul (A := N) (B := N) (C := N)
        (X := regularBimod k N) (Y := (subalgebraBimod N).toModuleCat)
        (regularBimod.equiv k N ⟨E (m * ((a : M) * b j)), hEN _⟩) (equiv N (bs j))) =
      equiv N (m * (a : M)) := by
    refine (BimodCatB.hom_sum _ _ _).trans ?_
    have h : ∀ j, (λ_ (subalgebraBimod N)).hom.hom
        (bimodTensor.tmul (A := N) (B := N) (C := N)
          (X := regularBimod k N) (Y := (subalgebraBimod N).toModuleCat)
          (regularBimod.equiv k N ⟨E (m * ((a : M) * b j)), hEN _⟩) (equiv N (bs j))) =
        equiv N (E (m * (a : M) * b j) * bs j) := fun j => by
      rw [BimodCatB.leftUnitor_hom_tmul, smul_equiv]
      simp [_root_.mul_assoc]
    have hm : equiv N (m * (a : M)) = ∑ j, equiv N (E (m * (a : M) * b j) * bs j) := by
      conv_lhs => rw [← hbs (m * (a : M))]
      exact map_sum (equiv N) _ _
    rw [hm]
    exact Finset.sum_congr rfl fun j _ => h j
  have h5 := BimodCatB.rightUnitor_hom_tmul (subalgebraBimod N) (equiv N m) a
  rw [smul_equiv, MulOpposite.unop_op, OneMemClass.coe_one, one_mul] at h5
  exact ((congrArg _ ((congrArg _ ((congrArg _ h1).trans h2)).trans h3)).trans h4).trans h5.symm

include hEl hEr in
/-- **The bimodule `M` is its own dual.** For a map `E : M → N` of bimodules over `N` and a
finite dual basis `b`, `bs` of `M` over `N`, the bimodule `M` has an exact pairing with itself
in the tensor category of bimodules over `N`: the evaluation is `[x ⊗ y] ↦ E (x * y)` and the
coevaluation is `a ↦ ∑ j, [a * b j ⊗ bs j]`. -/
@[instance_reducible]
noncomputable def exactPairing : ExactPairing (subalgebraBimod N) (subalgebraBimod N) where
  coevaluation' := coevaluation N hEN b bs hb hbs
  evaluation' := evaluation N hEN hEl hEr
  coevaluation_evaluation' := by
    rw [← coevaluation_evaluation N hEN hEl hEr b bs hb hbs]
    simp
  evaluation_coevaluation' := by
    rw [← evaluation_coevaluation N hEN hEl hEr b bs hb hbs]
    simp

end subalgebraBimod

end Subfactor
