/-
Tests for the relative tensor product of bimodules: the balancing relation and what it kills
and keeps over the algebra `ℚ × ℚ`, the universal property for balanced maps and for maps of
bimodules, the two actions, the unit laws `X ⊗_B B ≅ X` and `A ⊗_A X ≅ X`, associativity, and the
comparison with Mathlib's tensor product over a commutative algebra
(`exists_tensor_equiv_tensorProduct`) and with Mathlib's tensor product of bimodule objects
(`exists_iso_tensorBimod`).
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Rat
import Canon.Morita.TensorAssoc
import Canon.Lemmas.Morita.TensorHom
import Canon.Lemmas.Morita.TensorCommutative
import Canon.Lemmas.Morita.ToBimod
import Canon.Lemmas.ComplementaryLemmas.RelativeTensorCommutative
import Canon.Lemmas.Morita.MatrixContext

namespace Morita.RelativeTensorSanity

open MulOpposite Bimodule
open scoped TensorProduct

/-- In `X ⊗_B Y` the element `b` of the middle algebra moves across the tensor sign. -/
theorem tmul_rsmul_eq (k A B C X Y : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (s : Bimodule k A B X) (t : Bimodule k B C Y) (b : B) (x : X) (y : Y) :
    tmul s t (s.rsmul (op b) x) y = tmul s t x (t.lsmul b y) :=
  tmul_rsmul b x y

/-- Over `B = ℚ × ℚ`, the two orthogonal idempotents have tensor product zero in `B ⊗_B B`
(in `B ⊗_ℚ B` this pure tensor is not zero). -/
theorem tmul_idempotents_eq_zero :
    tmul (regular ℚ (ℚ × ℚ)) (regular ℚ (ℚ × ℚ)) (1, 0) (0, 1) = 0 := by
  have h := tmul_rsmul (s := regular ℚ (ℚ × ℚ)) (t := regular ℚ (ℚ × ℚ)) (1, 0) (1, 0) (0, 1)
  simpa [Prod.mk_zero_zero] using h

/-- Over `B = ℚ × ℚ`, the element `1 ⊗ 1` of `B ⊗_B B` is not zero: multiplication
`B ⊗_B B → B` sends it to `1`. -/
theorem tmul_one_one_ne_zero :
    tmul (regular ℚ (ℚ × ℚ)) (regular ℚ (ℚ × ℚ)) 1 1 ≠ 0 := by
  intro h
  have hbal : ∀ b x y : ℚ × ℚ, LinearMap.mul ℚ (ℚ × ℚ) ((regular ℚ (ℚ × ℚ)).rsmul (op b) x) y =
      LinearMap.mul ℚ (ℚ × ℚ) x ((regular ℚ (ℚ × ℚ)).lsmul b y) := by
    intro b x y
    simp only [LinearMap.mul_apply', regular_rsmul_apply, regular_lsmul_apply, unop_op,
      mul_assoc]
  have h' := congrArg (Tensor.lift _ hbal) h
  simp only [Tensor.lift_tmul, LinearMap.mul_apply', mul_one, map_zero] at h'
  exact one_ne_zero h'

/-- The universal property: a `k`-bilinear map that is balanced over `B` factors through
`X ⊗_B Y` in exactly one way. -/
theorem existsUnique_lift (k A B C X Y P : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [AddCommGroup P] [Module k P] (s : Bimodule k A B X) (t : Bimodule k B C Y)
    (f : X →ₗ[k] Y →ₗ[k] P) (hf : ∀ b x y, f (s.rsmul (op b) x) y = f x (t.lsmul b y)) :
    ∃! g : Tensor s t →ₗ[k] P, ∀ x y, g (tmul s t x y) = f x y :=
  ⟨Tensor.lift f hf, fun _ _ => rfl, fun _ hg =>
    Tensor.ext (LinearMap.ext₂ fun x y => (hg x y).trans (Tensor.lift_tmul f hf x y).symm)⟩

/-- The pure tensors span `X ⊗_B Y`. -/
theorem span_range_tmul (k A B C X Y : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (s : Bimodule k A B X) (t : Bimodule k B C Y) :
    Submodule.span k (Set.range fun p : X × Y => tmul s t p.1 p.2) = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun z => ?_
  induction z using Tensor.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul x y => exact Submodule.subset_span ⟨(x, y), rfl⟩
  | add z w hz hw => exact Submodule.add_mem _ hz hw

/-- The two actions on the relative tensor product: `a · (x ⊗ y) · c = (a · x) ⊗ (y · c)`. -/
theorem tensor_lsmul_rsmul_tmul (k A B C X Y : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (s : Bimodule k A B X) (t : Bimodule k B C Y) (a : A) (c : C)
    (x : X) (y : Y) :
    (s.tensor t).lsmul a ((s.tensor t).rsmul (op c) (tmul s t x y)) =
      tmul s t (s.lsmul a x) (t.rsmul (op c) y) :=
  rfl

/-- The unit law: `x ↦ x ⊗ 1` is a bijection from `X` onto `X ⊗_B B`. -/
theorem bijective_tmul_one (k A B X : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) :
    Function.Bijective fun x : X => tmul s (regular k B) x 1 := by
  constructor
  · intro x x' h
    have hbal : ∀ (b : B) (x : X) (b' : B),
        (s.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip (s.rsmul (op b) x) b' =
          (s.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip x
            ((regular k B).lsmul b b') := by
      intro b x b'
      simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        coe_opLinearEquiv, AlgHom.toLinearMap_apply, regular_lsmul_apply, op_mul, map_mul,
        Module.End.mul_apply]
    have h' := congrArg (Tensor.lift _ hbal) h
    simpa only [Tensor.lift_tmul, LinearMap.flip_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coe_opLinearEquiv, AlgHom.toLinearMap_apply, op_one, map_one,
      Module.End.one_apply] using h'
  · intro z
    induction z using Tensor.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x b =>
      refine ⟨s.rsmul (op b) x, ?_⟩
      have h := tmul_rsmul (s := s) (t := regular k B) b x 1
      simpa using h
    | add z w hz hw =>
      obtain ⟨x, rfl⟩ := hz
      obtain ⟨x', rfl⟩ := hw
      exact ⟨x + x', by simp⟩

/-- The unit law respects the two actions: `a · (x ⊗ 1) · b = (a · x · b) ⊗ 1`. -/
theorem tensor_regular_lsmul_rsmul (k A B X : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) (a : A) (b : B)
    (x : X) :
    (s.tensor (regular k B)).lsmul a ((s.tensor (regular k B)).rsmul (op b)
        (tmul s (regular k B) x 1)) =
      tmul s (regular k B) (s.lsmul a (s.rsmul (op b) x)) 1 := by
  have h := tmul_rsmul (s := s) (t := regular k B) b (s.lsmul a x) 1
  rw [← s.lsmul_rsmul] at h
  rw [h]
  simp only [tensor_rsmul_tmul, tensor_lsmul_tmul, regular_rsmul_apply, regular_lsmul_apply,
    unop_op, one_mul, mul_one]

/-- Over `B = ℚ × ℚ` with idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)`, in the bimodule
`B ⊗_B B`: `e₁ · (1 ⊗ 1) · e₂ = 0`, while `e₁ · (1 ⊗ 1) · e₁ ≠ 0`. -/
theorem tensor_smul_idempotents :
    ((regular ℚ (ℚ × ℚ)).tensor (regular ℚ (ℚ × ℚ))).lsmul (1, 0)
        (((regular ℚ (ℚ × ℚ)).tensor (regular ℚ (ℚ × ℚ))).rsmul (op (0, 1))
          (tmul (regular ℚ (ℚ × ℚ)) (regular ℚ (ℚ × ℚ)) 1 1)) = 0 ∧
      ((regular ℚ (ℚ × ℚ)).tensor (regular ℚ (ℚ × ℚ))).lsmul (1, 0)
        (((regular ℚ (ℚ × ℚ)).tensor (regular ℚ (ℚ × ℚ))).rsmul (op (1, 0))
          (tmul (regular ℚ (ℚ × ℚ)) (regular ℚ (ℚ × ℚ)) 1 1)) ≠ 0 := by
  constructor
  · show tmul (regular ℚ (ℚ × ℚ)) (regular ℚ (ℚ × ℚ)) ((1, 0) * 1) (1 * (0, 1)) = 0
    rw [mul_one, one_mul]
    exact tmul_idempotents_eq_zero
  · show tmul (regular ℚ (ℚ × ℚ)) (regular ℚ (ℚ × ℚ)) ((1, 0) * 1) (1 * (1, 0)) ≠ 0
    intro h
    have hbal : ∀ b x y : ℚ × ℚ,
        LinearMap.mul ℚ (ℚ × ℚ) ((regular ℚ (ℚ × ℚ)).rsmul (op b) x) y =
          LinearMap.mul ℚ (ℚ × ℚ) x ((regular ℚ (ℚ × ℚ)).lsmul b y) := by
      intro b x y
      simp only [LinearMap.mul_apply', regular_rsmul_apply, regular_lsmul_apply, unop_op,
        mul_assoc]
    have h' := congrArg (Tensor.lift _ hbal) h
    simp only [Tensor.lift_tmul, LinearMap.mul_apply', mul_one, one_mul, map_zero,
      Prod.mk_mul_mk, mul_zero, Prod.mk_eq_zero, one_ne_zero, false_and] at h'

/-- The universal property among bimodules: a `k`-bilinear map into an `(A, C)`-bimodule `P`
that is balanced over `B`, `A`-linear in the first variable and `C`-linear in the second one
factors through exactly one map of bimodules `X ⊗_B Y → P`. -/
theorem existsUnique_isHom_lift (k A B C X Y P : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup P] [Module k P] (s : Bimodule k A B X)
    (t : Bimodule k B C Y) (u : Bimodule k A C P) (f : X →ₗ[k] Y →ₗ[k] P)
    (hf : ∀ b x y, f (s.rsmul (op b) x) y = f x (t.lsmul b y))
    (hl : ∀ a x y, f (s.lsmul a x) y = u.lsmul a (f x y))
    (hr : ∀ c x y, f x (t.rsmul c y) = u.rsmul c (f x y)) :
    ∃! g : Tensor s t →ₗ[k] P, IsHom (s.tensor t) u g ∧ ∀ x y, g (tmul s t x y) = f x y :=
  ⟨Tensor.lift f hf, ⟨Tensor.isHom_of_tmul hl hr, fun _ _ => rfl⟩, fun _ hg =>
    Tensor.ext (LinearMap.ext₂ fun x y => (hg.2 x y).trans (Tensor.lift_tmul f hf x y).symm)⟩

/-- The right unit law among bimodules: `x ⊗ b ↦ x · b` is an isomorphism of
`(A, B)`-bimodules `X ⊗_B B ≅ X`. -/
theorem exists_isHom_tensor_regular (k A B X : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) :
    ∃ e : Tensor s (regular k B) ≃ₗ[k] X, IsHom (s.tensor (regular k B)) s e.toLinearMap ∧
      ∀ x b, e (tmul s (regular k B) x b) = s.rsmul (op b) x :=
  ⟨Tensor.rid s, Tensor.rid_isHom s, Tensor.rid_tmul s⟩

/-- The left unit law among bimodules: `a ⊗ x ↦ a · x` is an isomorphism of
`(A, B)`-bimodules `A ⊗_A X ≅ X`. -/
theorem exists_isHom_regular_tensor (k A B X : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) :
    ∃ e : Tensor (regular k A) s ≃ₗ[k] X, IsHom ((regular k A).tensor s) s e.toLinearMap ∧
      ∀ a x, e (tmul (regular k A) s a x) = s.lsmul a x :=
  ⟨Tensor.lid s, Tensor.lid_isHom s, Tensor.lid_tmul s⟩

/-- Associativity among bimodules: `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)` is an isomorphism of
`(A, D)`-bimodules `(X ⊗_B Y) ⊗_C Z ≅ X ⊗_B (Y ⊗_C Z)`. -/
theorem exists_isHom_tensor_tensor (k A B C D X Y Z : Type) [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] [Ring C] [Algebra k C] [Ring D] [Algebra k D] [AddCommGroup X]
    [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    (s : Bimodule k A B X) (t : Bimodule k B C Y) (u : Bimodule k C D Z) :
    ∃ e : Tensor (s.tensor t) u ≃ₗ[k] Tensor s (t.tensor u),
      IsHom ((s.tensor t).tensor u) (s.tensor (t.tensor u)) e.toLinearMap ∧
        ∀ x y z, e (tmul (s.tensor t) u (tmul s t x y) z) = tmul s (t.tensor u) x (tmul t u y z) :=
  ⟨Tensor.assoc s t u, Tensor.assoc_isHom s t u, Tensor.assoc_tmul s t u⟩

/-- The map `f ⊗ g` of two equivariant maps acts on pure tensors factor by factor. -/
theorem map_tmul_eq (k A B C X Y X' Y' : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    (s : Bimodule k A B X) (t : Bimodule k B C Y) (s' : Bimodule k A B X')
    (t' : Bimodule k B C Y') (f : X →ₗ[k] X') (g : Y →ₗ[k] Y')
    (hf : ∀ b x, f (s.rsmul b x) = s'.rsmul b (f x))
    (hg : ∀ b y, g (t.lsmul b y) = t'.lsmul b (g y)) (x : X) (y : Y) :
    Tensor.map f g hf hg (tmul s t x y) = tmul s' t' (f x) (g y) :=
  rfl

/-- Comparison with Mathlib: over a commutative algebra `B` the relative tensor product is the
tensor product of the `B`-modules `X` and `Y`, by `x ⊗ y ↦ x ⊗ y`. -/
theorem exists_tensor_equiv_tensorProduct (k A B C X Y : Type) [CommRing k] [Ring A] [Algebra k A]
    [CommRing B] [Algebra k B] [Ring C] [Algebra k C] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Module B X] [Module B Y] [IsScalarTower k B X]
    [IsScalarTower k B Y] (s : Bimodule k A B X) (t : Bimodule k B C Y)
    (hs : ∀ b x, s.rsmul (op b) x = b • x) (ht : ∀ b y, t.lsmul b y = b • y) :
    ∃ e : Tensor s t ≃ₗ[k] X ⊗[B] Y, ∀ x y, e (tmul s t x y) = x ⊗ₜ[B] y :=
  Bimodule.exists_tensor_equiv_tensorProduct s t hs ht

/-- Comparison with Mathlib: the relative tensor product of bimodules is the tensor product of
their bimodule objects in the category of `k`-modules (`Bimod.tensorBimod`, a coequalizer), with its
two actions and the classes of pure tensors. -/
theorem exists_iso_tensorBimod (k : Type) [CommRing k] (A B C : Alg2 k)
    (M : BimoduleCat k A.carrier B.carrier) (N : BimoduleCat k B.carrier C.carrier) :
    ∃ e : (BimoduleCat.toBimod M).tensorBimod (BimoduleCat.toBimod N) ≅
        BimoduleCat.toBimod (BimoduleCat.of (M.str.tensor N.str)),
      ∀ (m : M.carrier) (n : N.carrier),
        e.hom.hom (bimodπ (BimoduleCat.toBimod M) (BimoduleCat.toBimod N) (m ⊗ₜ[k] n)) =
          tmul M.str N.str m n :=
  ⟨BimoduleCat.tensorIso M N, BimoduleCat.tensorIso_hom_bimodπ M N⟩

end Morita.RelativeTensorSanity
