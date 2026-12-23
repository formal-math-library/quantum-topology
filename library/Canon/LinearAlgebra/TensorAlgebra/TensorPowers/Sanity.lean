import Canon.LinearAlgebra.TensorAlgebra.TensorPowers
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Tests for the tensor algebra as the direct sum of the tensor powers

* The underlying module is the direct sum of the tensor powers, with Mathlib's ring structure.
* Product and unit: the product of two pure tensors is their concatenation, the unit is the
  empty tensor, and the scalars are the multiples of the empty tensor.
* Grading: a pure tensor of length `n` lies in degree `n`, the summand `M^{⊗n}` embeds, products
  of pieces of degrees `m` and `n` lie in degree `m + n`, every element has finitely many
  components, and the pure tensors span.
* Mathlib's `TensorAlgebra R M` is this algebra, by an isomorphism that sends a generator to
  the tensor of length one; hence the universal property.
* Values: the scalars embed; `T(0) = R`; for `M = R` every degree is non-zero; for `M` free of
  rank two the algebra is not commutative; over the field with two elements the tensor algebra
  of the zero module is finite and that of the field is countable.
* The source's case, a complex Lie algebra `g`: under the map from `T(g)` to the universal
  enveloping algebra the tensors `x ⊗ y` and `y ⊗ x + [x, y]` have the same image.
-/

namespace TensorPowerAlgebra

open scoped DirectSum TensorProduct

open PiTensorProduct (tprod)

universe u v w

section general

variable (R : Type u) {M : Type v} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The tensor algebra is the direct sum of the tensor powers with the ring structure and the
scalars of Mathlib: the identity map is an isomorphism of algebras. -/
noncomputable def toDirectSum : tensorPowerAlgebra R M ≃ₐ[R] ⨁ n : ℕ, ⨂[R]^n M :=
  AlgEquiv.refl

/-- The inclusion of the tensor power `M^{⊗n}` as the piece of degree `n`. -/
noncomputable def of (n : ℕ) : ⨂[R]^n M →ₗ[R] tensorPowerAlgebra R M :=
  DirectSum.lof R ℕ (fun n => ⨂[R]^n M) n

/-- The pure tensor `x₁ ⊗ ⋯ ⊗ xₙ`, as an element of degree `n` of the tensor algebra. -/
noncomputable def tensor {n : ℕ} (x : Fin n → M) : tensorPowerAlgebra R M :=
  of R n (tprod R x)

/-- The component of degree `n` of an element of the tensor algebra. -/
noncomputable def component (t : tensorPowerAlgebra R M) (n : ℕ) : ⨂[R]^n M :=
  toDirectSum R t n

/-- The product of elements of degrees `m` and `n` is their graded product, of degree
`m + n`. -/
theorem of_mul_of {m n : ℕ} (a : ⨂[R]^m M) (b : ⨂[R]^n M) :
    of R m a * of R n b =
      of R (m + n) (GradedMonoid.GMul.mul (A := fun n => ⨂[R]^n M) a b) := by
  show (DirectSum.of (fun n => ⨂[R]^n M) m a * DirectSum.of (fun n => ⨂[R]^n M) n b :
    ⨁ n : ℕ, ⨂[R]^n M) = DirectSum.of (fun n => ⨂[R]^n M) (m + n) _
  exact DirectSum.of_mul_of (A := fun n => ⨂[R]^n M) a b

/-- The product of two pure tensors is their concatenation:
`(x₁ ⊗ ⋯ ⊗ x_m) · (y₁ ⊗ ⋯ ⊗ y_n) = x₁ ⊗ ⋯ ⊗ x_m ⊗ y₁ ⊗ ⋯ ⊗ y_n`. -/
theorem tensor_mul_tensor {m n : ℕ} (x : Fin m → M) (y : Fin n → M) :
    tensor R x * tensor R y = tensor R (Fin.append x y) := by
  unfold tensor
  rw [of_mul_of, TensorPower.tprod_mul_tprod]

/-- The unit of the tensor algebra is the empty tensor, of degree `0`. -/
theorem one_eq_tensor : (1 : tensorPowerAlgebra R M) = tensor R Fin.elim0 :=
  rfl

/-- The scalars of the tensor algebra are the multiples of the empty tensor. -/
theorem algebraMap_eq_smul_tensor (r : R) :
    algebraMap R (tensorPowerAlgebra R M) r = r • tensor R Fin.elim0 := by
  rw [Algebra.algebraMap_eq_smul_one, one_eq_tensor]

/-- The component of degree `n` of an element of degree `n` is that element. -/
theorem component_of_self (n : ℕ) (a : ⨂[R]^n M) : component R (of R n a) n = a :=
  DirectSum.of_eq_same _ _

/-- An element of degree `n` has no component in the other degrees. -/
theorem component_of_of_ne {n k : ℕ} (a : ⨂[R]^n M) (h : k ≠ n) : component R (of R n a) k = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h

/-- The component of degree `n` of a pure tensor of length `n` is that tensor. -/
theorem component_tensor_self {n : ℕ} (x : Fin n → M) :
    component R (tensor R x) n = tprod R x :=
  component_of_self R n _

/-- The tensor power `M^{⊗n}` is the piece of degree `n`: it embeds in the tensor algebra. -/
theorem of_injective (n : ℕ) : Function.Injective (of R (M := M) n) :=
  DirectSum.of_injective n

/-- The product of elements of degrees `m` and `n` has no component outside degree `m + n`. -/
theorem component_of_mul_of_of_ne {m n k : ℕ} (a : ⨂[R]^m M) (b : ⨂[R]^n M) (h : k ≠ m + n) :
    component R (of R m a * of R n b) k = 0 := by
  rw [of_mul_of]
  exact component_of_of_ne R _ h

/-- An element of the tensor algebra has finitely many non-zero components: the sum of the
tensor powers is direct. -/
theorem exists_forall_component_eq_zero (x : tensorPowerAlgebra R M) :
    ∃ N : ℕ, ∀ n, N ≤ n → component R x n = 0 := by
  classical
  let y : ⨁ n : ℕ, ⨂[R]^n M := toDirectSum R x
  refine ⟨y.support.sup id + 1, fun n hn => ?_⟩
  by_contra h
  have : n ≤ y.support.sup id := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 h)
  omega

/-- An element of the tensor algebra is determined by its components. -/
theorem ext_component {x y : tensorPowerAlgebra R M} (h : ∀ n, component R x n = component R y n) :
    x = y :=
  DFinsupp.ext h

/-- The pure tensors span the tensor algebra. -/
theorem span_tensor :
    Submodule.span R {t : tensorPowerAlgebra R M | ∃ (n : ℕ) (x : Fin n → M), t = tensor R x} =
      ⊤ := by
  have key : ∀ t : ⨁ n : ℕ, ⨂[R]^n M,
      (toDirectSum R).symm t ∈ Submodule.span R {t : tensorPowerAlgebra R M |
        ∃ (n : ℕ) (x : Fin n → M), t = tensor R x} := by
    intro t
    induction t using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of n a =>
      have ha : a ∈ Submodule.span R (Set.range (tprod R (s := fun _ : Fin n => M))) := by
        rw [PiTensorProduct.span_tprod_eq_top]
        trivial
      show of R n a ∈ _
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨x, rfl⟩ := ha
        exact Submodule.subset_span ⟨n, x, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | add a b ha hb => exact Submodule.add_mem _ ha hb
  exact eq_top_iff.2 fun t _ => key (toDirectSum R t)

/-- Mathlib's isomorphism from its tensor algebra `TensorAlgebra R M` to the direct sum of the
tensor powers, with the tensor algebra of this file as its target. -/
noncomputable def equivTensorAlgebra : TensorAlgebra R M ≃ₐ[R] tensorPowerAlgebra R M :=
  TensorAlgebra.equivDirectSum

/-- The isomorphism from Mathlib's tensor algebra sends the generator of `x : M` to the tensor
`x` of length one. -/
theorem equivTensorAlgebra_ι (x : M) :
    equivTensorAlgebra R (TensorAlgebra.ι R x) = tensor R fun _ : Fin 1 => x :=
  TensorAlgebra.toDirectSum_ι x

/-- Under the isomorphism with Mathlib's tensor algebra a pure tensor corresponds to the product
of the generators of its entries. -/
theorem equivTensorAlgebra_symm_tensor {n : ℕ} (x : Fin n → M) :
    (equivTensorAlgebra R).symm (tensor R x) =
      (List.ofFn fun i => TensorAlgebra.ι R (x i)).prod :=
  (TensorAlgebra.ofDirectSum_of_tprod x).trans (TensorAlgebra.tprod_apply R M x)

/-- The universal property: a linear map from `M` to an `R`-algebra `A` extends to exactly one
homomorphism of algebras from the tensor algebra of `M`. -/
theorem existsUnique_algHom {A : Type w} [Semiring A] [Algebra R A] (f : M →ₗ[R] A) :
    ∃! F : tensorPowerAlgebra R M →ₐ[R] A, ∀ x : M, F (tensor R fun _ : Fin 1 => x) = f x := by
  let e : TensorAlgebra R M ≃ₐ[R] tensorPowerAlgebra R M := equivTensorAlgebra R
  have he : ∀ x : M, e.symm (tensor R fun _ : Fin 1 => x) = TensorAlgebra.ι R x := fun x =>
    (AlgEquiv.symm_apply_eq e).2 (equivTensorAlgebra_ι R x).symm
  refine ⟨(TensorAlgebra.lift R f).comp (e.symm : tensorPowerAlgebra R M →ₐ[R] _),
    fun x => ?_, fun G hG => ?_⟩
  · show TensorAlgebra.lift R f (e.symm _) = f x
    rw [he, TensorAlgebra.lift_ι_apply]
  · have h : G.comp (e : TensorAlgebra R M →ₐ[R] _) = TensorAlgebra.lift R f := by
      refine (TensorAlgebra.lift_unique f _).1 (LinearMap.ext fun x => ?_)
      show G (e (TensorAlgebra.ι R x)) = f x
      rw [← hG x, ← he x, AlgEquiv.apply_symm_apply]
    rw [← h]
    refine AlgHom.ext fun t => ?_
    show G t = G (e (e.symm t))
    rw [AlgEquiv.apply_symm_apply]

/-- The scalars embed in the tensor algebra. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap R (tensorPowerAlgebra R M)) := by
  intro r s h
  have h' : algebraMap R (⨁ n : ℕ, ⨂[R]^n M) r = algebraMap R (⨁ n : ℕ, ⨂[R]^n M) s := h
  rw [DirectSum.algebraMap_apply, DirectSum.algebraMap_apply] at h'
  exact (TensorPower.algebraMap₀ (R := R) (M := M)).injective (DirectSum.of_injective 0 h')

/-- The tensor algebra of a module over a non-zero ring is not zero. -/
theorem nontrivial_of_nontrivial [Nontrivial R] : Nontrivial (tensorPowerAlgebra R M) :=
  (algebraMap_injective R (M := M)).nontrivial

/-- The tensor algebra of the zero module is the ring of scalars. -/
theorem bijective_algebraMap_of_subsingleton [Subsingleton M] :
    Function.Bijective (algebraMap R (tensorPowerAlgebra R M)) := by
  refine ⟨algebraMap_injective R, fun t => ?_⟩
  have h : (⊤ : Submodule R (tensorPowerAlgebra R M)) ≤
      LinearMap.range (Algebra.linearMap R (tensorPowerAlgebra R M)) := by
    rw [← span_tensor, Submodule.span_le]
    rintro _ ⟨n, x, rfl⟩
    rcases n with _ | n
    · refine ⟨1, ?_⟩
      rw [Algebra.linearMap_apply, map_one, one_eq_tensor]
      congr 1
      exact Subsingleton.elim _ _
    · refine ⟨0, ?_⟩
      have hx : tprod R x = 0 := (PiTensorProduct.tprod R).map_coord_zero 0 (Subsingleton.elim _ _)
      unfold tensor
      rw [hx, map_zero, map_zero]
  exact h trivial

/-- For `M = R` the tensor `1 ⊗ ⋯ ⊗ 1` of any length is not zero: no degree of the tensor
algebra of a non-zero free module vanishes. -/
theorem tensor_one_ne_zero [Nontrivial R] (n : ℕ) : tensor R (fun _ : Fin n => (1 : R)) ≠ 0 := by
  intro h
  have h₁ : tprod R (fun _ : Fin n => (1 : R)) = 0 := by
    rw [← component_tensor_self, h]
    rfl
  have h₂ := congrArg (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin n) R)) h₁
  rw [PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply, map_zero] at h₂
  simp at h₂

end general

section examples

/-- In the tensor algebra of a free module of rank two, `e₀ ⊗ e₁ ≠ e₁ ⊗ e₀`. -/
theorem tensor_mul_tensor_ne :
    tensor ℚ (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ℚ)) *
        tensor ℚ (fun _ : Fin 1 => (Pi.single 1 1 : Fin 2 → ℚ)) ≠
      tensor ℚ (fun _ : Fin 1 => (Pi.single 1 1 : Fin 2 → ℚ)) *
        tensor ℚ (fun _ : Fin 1 => (Pi.single 0 1 : Fin 2 → ℚ)) := by
  intro h
  rw [tensor_mul_tensor, tensor_mul_tensor] at h
  have h₁ := congrArg (fun t : tensorPowerAlgebra ℚ (Fin 2 → ℚ) => component ℚ t (1 + 1)) h
  simp only [component_tensor_self] at h₁
  let φ : MultilinearMap ℚ (fun _ : Fin (1 + 1) => Fin 2 → ℚ) ℚ :=
    (MultilinearMap.mkPiAlgebra ℚ (Fin (1 + 1)) ℚ).compLinearMap fun i => LinearMap.proj i
  have h₂ := congrArg (PiTensorProduct.lift φ) h₁
  rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod] at h₂
  revert h₂
  simp [φ, Fin.prod_univ_two, Fin.append, Fin.addCases]

/-- The tensor algebra of a free module of rank two is not commutative. -/
theorem not_commutative :
    ¬ ∀ a b : tensorPowerAlgebra ℚ (Fin 2 → ℚ), a * b = b * a :=
  fun h => tensor_mul_tensor_ne (h _ _)

/-- The tensor algebra of the zero module over the field with two elements is finite: it is the
field itself. -/
theorem finite_zmod_two_punit : Finite (tensorPowerAlgebra (ZMod 2) PUnit.{1}) :=
  Finite.of_surjective _ (bijective_algebraMap_of_subsingleton (ZMod 2) (M := PUnit.{1})).2

/-- The tensor algebra of the field with two elements, as a module over itself, is countable:
its elements are the finite sums of elements of the finite summands. -/
theorem countable_zmod_two : Countable (tensorPowerAlgebra (ZMod 2) (ZMod 2)) := by
  have : ∀ n : ℕ, Finite (⨂[ZMod 2]^n (ZMod 2)) := fun n => Module.finite_of_finite (ZMod 2)
  exact inferInstanceAs (Countable (Π₀ n : ℕ, ⨂[ZMod 2]^n (ZMod 2)))

attribute [local instance] LieRing.ofAssociativeRing in
/-- The source's case: for a complex Lie algebra `g`, under the map from the tensor algebra of
`g` to the universal enveloping algebra of `g` the tensors `x ⊗ y` and `y ⊗ x + [x, y]` have the
same image. -/
theorem mkAlgHom_tensor_lie (g : Type v) [LieRing g] [LieAlgebra ℂ g] (x y : g) :
    UniversalEnvelopingAlgebra.mkAlgHom ℂ g ((equivTensorAlgebra ℂ).symm (tensor ℂ ![x, y])) =
      UniversalEnvelopingAlgebra.mkAlgHom ℂ g
        ((equivTensorAlgebra ℂ).symm (tensor ℂ ![y, x] + tensor ℂ (fun _ : Fin 1 => ⁅x, y⁆))) := by
  have h := (UniversalEnvelopingAlgebra.ι ℂ (L := g)).map_lie x y
  rw [LieRing.of_associative_ring_bracket] at h
  rw [map_add, map_add, equivTensorAlgebra_symm_tensor, equivTensorAlgebra_symm_tensor,
    equivTensorAlgebra_symm_tensor]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_mul,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.isValue]
  exact (eq_add_of_sub_eq' h.symm)

end examples

end TensorPowerAlgebra
