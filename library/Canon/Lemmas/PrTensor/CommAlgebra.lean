/-
Lemmas on the category of modules over a commutative algebra over a field, with the tensor
product over the algebra: linearity, cocontinuity, generation by the algebra, duals.
-/
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Finiteness.Projective
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.ModuleCompact

/-!
# Modules over a commutative algebra: supporting lemmas

Let `R` be a commutative algebra over a field `k`. The category of `R`-modules is `k`-linear
and monoidal for the tensor product over `R`.

## Generation by the ring

A module with a basis is a coproduct of copies of the ring, and every module is the cokernel
of a map between free modules. Hence the ring generates the category of modules under small
colimits. This holds over any ring.

## Linearity and cocontinuity

The tensor product over `R` is `k`-linear in each variable and preserves small colimits in
each variable. The linear Hom functor out of `R` is the functor that regards an `R`-module as
a `k`-vector space, which preserves small colimits. So the category of `R`-modules is
generated under small colimits by an object whose linear Hom functor preserves them, and it
is locally presentable. The endomorphisms of the unit object are `R`.

## Duals

A finitely generated projective module over a commutative ring has a finite dual basis, and
forms an exact pairing with its linear dual. A module whose linear Hom functor preserves small
colimits is finitely generated and projective, so it has a right and a left dual.
A module with a right or left dual that is annihilated by a non-zero-divisor of `R` is zero;
so the quotient of `R` by a non-zero-divisor that is not a unit is a finitely presentable
object without dual. It is not projective either, so its linear Hom functor does not preserve
small colimits.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite ModuleCat

/-! ### Generation by the ring -/

section FreeModule

variable {R : Type u} [Ring R]

/-- A module with a basis is the coproduct of copies of the ring indexed by the basis: the
cofan with legs `1 ↦ b i` is a colimit cofan. -/
noncomputable def isColimitCofanBasis {M : ModuleCat.{u} R} {ι : Type u}
    (b : Module.Basis ι R M) :
    IsColimit (Cofan.mk M (fun i => ModuleCat.ofHom (LinearMap.toSpanSingleton R M (b i)))) :=
  Cofan.IsColimit.mk _ (fun s => ModuleCat.ofHom (b.constr ℕ (fun i => (s.inj i).hom 1)))
    (fun s i => by
      ext
      simp)
    (fun s m hm => by
      apply ModuleCat.hom_ext
      refine b.ext (fun i => ?_)
      have := congrArg (fun f => f.hom (1 : R)) (hm i)
      simpa using this)

variable (R) in
/-- The smallest class of modules over a ring that contains the ring and is closed under
isomorphisms and small colimits contains every module: a module is the cokernel of a map
between free modules, and a free module is a coproduct of copies of the ring. -/
theorem colimitsClosure_ofObj_regular_eq_top :
    (ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => ModuleCat.of R R)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  set P := (ObjectProperty.ofObj (fun _ : PUnit.{u + 1} => ModuleCat.of R R)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) with hP
  have hfree : ∀ ι : Type u, P (ModuleCat.of R (ι →₀ R)) := by
    intro ι
    refine ObjectProperty.colimitsClosure.of_colimitPresentation (a := Cat.of (Discrete ι))
      { diag := Discrete.functor (fun _ : ι => ModuleCat.of R R)
        ι := (Cofan.mk (ModuleCat.of R (ι →₀ R)) (fun i => ModuleCat.ofHom
          (LinearMap.toSpanSingleton R (ι →₀ R) (Finsupp.basisSingleOne i)))).ι
        isColimit := isColimitCofanBasis (M := ModuleCat.of R (ι →₀ R)) Finsupp.basisSingleOne }
      (fun j => ?_)
    exact ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply _ PUnit.unit)
  have hshape : P.IsClosedUnderColimitsOfShape WalkingParallelPair := by
    have h1 : P.IsClosedUnderColimitsOfShape (ULiftHom.{u} (ULift.{u} WalkingParallelPair)) := by
      rw [hP]
      exact ObjectProperty.instIsClosedUnderColimitsOfShapeColimitsClosure _ _
        (Cat.of (ULiftHom.{u} (ULift.{u} WalkingParallelPair)))
    exact ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
      (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm
  refine top_unique (fun M _ => ?_)
  let π : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hπ : Function.Surjective π := fun m => ⟨Finsupp.single m 1, by simp [π]⟩
  let g : (LinearMap.ker π →₀ R) →ₗ[R] (M →₀ R) :=
    Finsupp.linearCombination R (Subtype.val : LinearMap.ker π → (M →₀ R))
  have hg : LinearMap.range g = LinearMap.ker π := by
    rw [Finsupp.range_linearCombination, Subtype.range_coe]
    exact Submodule.span_eq _
  have hcoker : P (ModuleCat.of R ((M →₀ R) ⧸ LinearMap.range g)) := by
    refine P.prop_of_isColimit (ModuleCat.cokernelIsColimit (ModuleCat.ofHom g)) (fun j => ?_)
    cases j
    · exact hfree _
    · exact hfree _
  refine ObjectProperty.colimitsClosure.of_isoClosure ?_ hcoker
  exact ((Submodule.quotEquivOfEq _ _ hg).trans (π.quotKerEquivOfSurjective hπ)).toModuleIso

end FreeModule

/-! ### Linearity and cocontinuity -/

section CommAlgebra

variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

/-- On maps of modules over a `k`-algebra `R`, multiplication by a scalar of `k` is
multiplication by its image in `R`. -/
theorem smul_hom_eq_algebraMap_smul {M N : ModuleCat.{u} R} (a : k) (f : M ⟶ N) :
    a • f = algebraMap k R a • f := by
  ext x
  rfl

/-- The tensor product of modules over a commutative `k`-algebra is `k`-linear in each
variable. -/
theorem monoidalLinear_moduleCat_algebra : MonoidalLinear k (ModuleCat.{u} R) where
  whiskerLeft_smul X Y Z a f := by
    rw [smul_hom_eq_algebraMap_smul, smul_hom_eq_algebraMap_smul,
      MonoidalLinear.whiskerLeft_smul]
  smul_whiskerRight a Y Z f X := by
    rw [smul_hom_eq_algebraMap_smul, smul_hom_eq_algebraMap_smul,
      MonoidalLinear.smul_whiskerRight]

/-- The linear Hom functor out of a commutative `k`-algebra `R`, as a module over itself, is
the functor that regards an `R`-module as a `k`-vector space; it preserves small colimits. -/
theorem preservesColimits_linearCoyoneda_regular :
    PreservesColimitsOfSize.{u, u}
      ((linearCoyoneda k (ModuleCat.{u} R)).obj (op (ModuleCat.of R R))) := by
  have e : (linearCoyoneda k (ModuleCat.{u} R)).obj (op (ModuleCat.of R R)) ≅
      ModuleCat.restrictScalars.{u} (algebraMap k R) :=
    NatIso.ofComponents
      (fun M => LinearEquiv.toModuleIso
        { toFun := fun f => f.hom (1 : R)
          map_add' := fun f g => rfl
          map_smul' := fun a f => rfl
          invFun := fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
          left_inv := fun f => by
            ext
            simp
          right_inv := fun m => by simp })
      (by
        intro M N g
        ext f
        rfl)
  exact preservesColimits_of_natIso e.symm

include k in
/-- The category of modules over a commutative `k`-algebra is locally presentable. -/
theorem isLocallyPresentable_moduleCat_algebra :
    IsLocallyPresentable.{u} (ModuleCat.{u} R) := by
  have := isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k
    (fun _ : PUnit.{u + 1} => ModuleCat.of R R)
    (fun _ => preservesColimits_linearCoyoneda_regular k R) (colimitsClosure_ofObj_regular_eq_top R)
  exact ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, this⟩

/-- The endomorphisms of the unit object of the category of modules over a commutative
`k`-algebra `R` form the `k`-vector space `R`: an endomorphism of `R` is determined by its
value at `1`. -/
noncomputable def endUnitLinearEquiv : End (𝟙_ (ModuleCat.{u} R)) ≃ₗ[k] R where
  toFun f := (ModuleCat.Hom.hom (show (ModuleCat.of R R ⟶ ModuleCat.of R R) from f)) (1 : R)
  map_add' _ _ := rfl
  map_smul' a f := (Algebra.smul_def a _).symm
  invFun r := ModuleCat.ofHom (LinearMap.toSpanSingleton R R r)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simp
  right_inv r := by simp

/-- Under the identification of the endomorphisms of the unit object with `R`, the scalars
of `k` go to their images in `R`. -/
theorem endUnitLinearEquiv_algebraMap (a : k) :
    endUnitLinearEquiv k R (algebraMap k (End (𝟙_ (ModuleCat.{u} R))) a) = algebraMap k R a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
  rfl

/-- The endomorphisms of the unit object of the category of modules over a commutative
`k`-algebra `R` are finite-dimensional over `k` exactly when `R` is. -/
theorem finite_end_unit_iff :
    Module.Finite k (End (𝟙_ (ModuleCat.{u} R))) ↔ Module.Finite k R :=
  ⟨fun _ => Module.Finite.equiv (endUnitLinearEquiv k R),
    fun _ => Module.Finite.equiv (endUnitLinearEquiv k R).symm⟩

/-- The endomorphisms of the unit object of the category of modules over a commutative
`k`-algebra `R` are the scalars of `k` exactly when `k → R` is a bijection. -/
theorem bijective_algebraMap_end_unit_iff :
    Function.Bijective (algebraMap k (End (𝟙_ (ModuleCat.{u} R)))) ↔
      Function.Bijective (algebraMap k R) := by
  have h : (algebraMap k R : k → R) =
      (endUnitLinearEquiv k R) ∘ (algebraMap k (End (𝟙_ (ModuleCat.{u} R)))) := by
    funext a
    exact (endUnitLinearEquiv_algebraMap k R a).symm
  rw [h, (endUnitLinearEquiv k R).bijective.of_comp_iff']

end CommAlgebra

/-! ### Duals -/

section ProjectiveDual

open TensorProduct

variable (R : Type u) [CommRing R]

/-- A finitely generated projective module has a finite dual basis: elements `e i` and
functionals `φ i` with `x = ∑ φ i x • e i` for every `x`. -/
theorem exists_dual_basis_of_finite_projective (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (e : Fin n → M) (φ : Fin n → Module.Dual R M), ∀ x, ∑ i, φ i x • e i = x := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine ⟨n, fun i => f (Pi.single i 1), fun i => LinearMap.proj i ∘ₗ g, fun x => ?_⟩
  have h1 : g x = ∑ i, g x i • (Pi.single i 1 : Fin n → R) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : f (g x) = x := by
    have := congrArg (fun h => h x) hfg
    simpa using this
  conv_rhs => rw [← h2, h1]
  simp [map_sum]

variable {R} {M : Type u} [AddCommGroup M] [Module R M]

/-- The coevaluation `1 ↦ ∑ e i ⊗ φ i` of a dual basis and the contraction satisfy the first
zig-zag identity. -/
theorem contractLeft_assoc_toSpanSingleton {n : ℕ} (e : Fin n → M)
    (φ : Fin n → Module.Dual R M) (h : ∀ x, ∑ i, φ i x • e i = x) :
    (contractLeft R M).rTensor _ ∘ₗ (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ
        (LinearMap.toSpanSingleton R (M ⊗[R] Module.Dual R M)
          (∑ i, e i ⊗ₜ[R] φ i)).lTensor (Module.Dual R M) =
      (TensorProduct.lid R _).symm.toLinearMap ∘ₗ (TensorProduct.rid R _).toLinearMap := by
  refine TensorProduct.ext' (fun ψ r => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, rid_tmul, lid_symm_apply]
  rw [TensorProduct.tmul_smul, map_smul, map_smul, TensorProduct.tmul_sum, map_sum, map_sum]
  simp only [assoc_symm_tmul, LinearMap.rTensor_tmul, contractLeft_apply]
  have h3 : ∑ i, ψ (e i) • φ i = ψ := by
    ext x
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    conv_rhs => rw [← h x, map_sum]
    simp [mul_comm]
  calc r • ∑ i, ψ (e i) ⊗ₜ[R] φ i = r • ∑ i, (1 : R) ⊗ₜ[R] (ψ (e i) • φ i) := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = (1 : R) ⊗ₜ[R] (r • ψ) := by
        rw [← TensorProduct.tmul_sum, h3, TensorProduct.tmul_smul]

/-- The coevaluation `1 ↦ ∑ e i ⊗ φ i` of a dual basis and the contraction satisfy the
second zig-zag identity. -/
theorem contractLeft_assoc_toSpanSingleton' {n : ℕ} (e : Fin n → M)
    (φ : Fin n → Module.Dual R M) (h : ∀ x, ∑ i, φ i x • e i = x) :
    (contractLeft R M).lTensor _ ∘ₗ (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        (LinearMap.toSpanSingleton R (M ⊗[R] Module.Dual R M) (∑ i, e i ⊗ₜ[R] φ i)).rTensor M =
      (TensorProduct.rid R _).symm.toLinearMap ∘ₗ (TensorProduct.lid R _).toLinearMap := by
  refine TensorProduct.ext' (fun r x => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, lid_tmul, rid_symm_apply]
  rw [← TensorProduct.smul_tmul', map_smul, map_smul, TensorProduct.sum_tmul, map_sum, map_sum]
  simp only [assoc_tmul, LinearMap.lTensor_tmul, contractLeft_apply]
  calc r • ∑ i, e i ⊗ₜ[R] φ i x = r • ∑ i, (φ i x • e i) ⊗ₜ[R] (1 : R) := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    _ = (r • x) ⊗ₜ[R] (1 : R) := by
        rw [← TensorProduct.sum_tmul, h x, TensorProduct.smul_tmul']

/-- A finitely generated projective module over a commutative ring and its linear dual form
an exact pairing, with the coevaluation of a dual basis and the contraction as evaluation. -/
theorem nonempty_exactPairing_dual_of_finite_projective (V : ModuleCat.{u} R)
    [Module.Finite R V] [Module.Projective R V] :
    Nonempty (ExactPairing V (ModuleCat.of R (Module.Dual R V))) := by
  obtain ⟨n, e, φ, h⟩ := exists_dual_basis_of_finite_projective R V
  exact ⟨{ coevaluation' := ModuleCat.ofHom
             (LinearMap.toSpanSingleton R (V ⊗[R] Module.Dual R V) (∑ i, e i ⊗ₜ[R] φ i))
           evaluation' := ModuleCat.ofHom (contractLeft R V)
           coevaluation_evaluation' := by
             ext : 1
             apply contractLeft_assoc_toSpanSingleton e φ h
           evaluation_coevaluation' := by
             ext : 1
             apply contractLeft_assoc_toSpanSingleton' e φ h }⟩

/-- A finitely generated projective module over a commutative ring has a right dual. -/
theorem nonempty_hasRightDual_of_finite_projective (V : ModuleCat.{u} R) [Module.Finite R V]
    [Module.Projective R V] : Nonempty (HasRightDual V) := by
  obtain ⟨h⟩ := nonempty_exactPairing_dual_of_finite_projective V
  exact ⟨{ rightDual := ModuleCat.of R (Module.Dual R V), exact := h }⟩

/-- A finitely generated projective module over a commutative ring has a left dual. -/
theorem nonempty_hasLeftDual_of_finite_projective (V : ModuleCat.{u} R) [Module.Finite R V]
    [Module.Projective R V] : Nonempty (HasLeftDual V) := by
  obtain ⟨h⟩ := nonempty_hasRightDual_of_finite_projective V
  exact ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩

end ProjectiveDual

section CompactProjective

variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- A module over a commutative `k`-algebra whose linear Hom functor preserves small colimits
is finitely generated. -/
theorem finite_of_preservesColimits_linearCoyoneda_algebra (V : ModuleCat.{u} R)
    (h : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k (ModuleCat.{u} R)).obj (op V))) :
    Module.Finite R V :=
  moduleFinite_of_isFinitelyPresentable V
    (isFinitelyPresentable_of_preservesColimits_linearCoyoneda k V h)

/-- A module over a commutative `k`-algebra whose linear Hom functor preserves small colimits
is projective. -/
theorem projective_of_preservesColimits_linearCoyoneda_algebra (V : ModuleCat.{u} R)
    (h : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k (ModuleCat.{u} R)).obj (op V))) :
    Module.Projective R V :=
  (IsProjective.iff_projective V).2 (projective_of_preservesColimits_linearCoyoneda k V h)

/-- A module over a commutative `k`-algebra whose linear Hom functor preserves small colimits
has a right dual. -/
theorem nonempty_hasRightDual_of_preservesColimits_linearCoyoneda_algebra (V : ModuleCat.{u} R)
    (h : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k (ModuleCat.{u} R)).obj (op V))) :
    Nonempty (HasRightDual V) := by
  have := finite_of_preservesColimits_linearCoyoneda_algebra k V h
  have := projective_of_preservesColimits_linearCoyoneda_algebra k V h
  exact nonempty_hasRightDual_of_finite_projective V

/-- A module over a commutative `k`-algebra whose linear Hom functor preserves small colimits
has a left dual. -/
theorem nonempty_hasLeftDual_of_preservesColimits_linearCoyoneda_algebra (V : ModuleCat.{u} R)
    (h : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k (ModuleCat.{u} R)).obj (op V))) :
    Nonempty (HasLeftDual V) := by
  have := finite_of_preservesColimits_linearCoyoneda_algebra k V h
  have := projective_of_preservesColimits_linearCoyoneda_algebra k V h
  exact nonempty_hasLeftDual_of_finite_projective V

/-- The quotient of a commutative ring by the ideal of a non-zero-divisor that is not a unit
is not a projective module: a section of the quotient map would send the class of `1` to an
element annihilated by the non-zero-divisor. -/
theorem not_projective_quotient_span_singleton (a : R) (ha : a ∈ nonZeroDivisors R)
    (hu : ¬ IsUnit a) : ¬ Module.Projective R (R ⧸ Ideal.span {a}) := by
  intro h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Ideal.span {a}).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  have h1 : a • s (Submodule.Quotient.mk 1) = 0 := by
    rw [← map_smul, ← Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2, map_zero]
    rw [smul_eq_mul, mul_one]
    exact Ideal.mem_span_singleton_self a
  have h2 : s (Submodule.Quotient.mk 1) = 0 := by
    rw [smul_eq_mul, mul_comm] at h1
    exact (mem_nonZeroDivisors_iff_right.1 ha) _ h1
  have h3 : (Submodule.Quotient.mk 1 : R ⧸ Ideal.span {a}) = 0 := by
    have := congrArg (fun f => f (Submodule.Quotient.mk 1)) hs
    simp only [LinearMap.comp_apply, h2, map_zero, LinearMap.id_apply] at this
    exact this.symm
  have h4 : (1 : R) ∈ Ideal.span {a} := (Submodule.Quotient.mk_eq_zero _).1 h3
  exact hu (Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 h4))

/-- The linear Hom functor out of the quotient of a commutative `k`-algebra by the ideal of a
non-zero-divisor that is not a unit does not preserve small colimits. -/
theorem not_preservesColimits_linearCoyoneda_quotient_span_singleton (a : R)
    (ha : a ∈ nonZeroDivisors R) (hu : ¬ IsUnit a) :
    ¬ PreservesColimitsOfSize.{u, u}
      ((linearCoyoneda k (ModuleCat.{u} R)).obj (op (ModuleCat.of R (R ⧸ Ideal.span {a})))) :=
  fun h => not_projective_quotient_span_singleton a ha hu
    (projective_of_preservesColimits_linearCoyoneda_algebra k _ h)

end CompactProjective

section Dual

variable {R : Type u} [CommRing R]

/-- Tensoring on the left with a module over a commutative ring preserves small colimits: it
is a left adjoint. -/
theorem preservesColimits_tensorLeft_moduleCat_commRing (V : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} (tensorLeft V) :=
  (ihom.adjunction V).leftAdjoint_preservesColimits

/-- Tensoring on the right with a module over a commutative ring preserves small colimits. -/
theorem preservesColimits_tensorRight_moduleCat_commRing (V : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{u, u} (tensorRight V) := by
  have := preservesColimits_tensorLeft_moduleCat_commRing V
  exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)

/-- A module over a commutative ring that has a right dual and is annihilated by an element
that is not a zero divisor is zero: tensoring with it preserves monomorphisms, and turns
multiplication by the element on the ring into zero. -/
theorem isZero_of_hasRightDual_of_smul_eq_zero (X : ModuleCat.{u} R) [HasRightDual X] (a : R)
    (ha : a ∈ nonZeroDivisors R) (h : ∀ x : X, a • x = 0) : IsZero X := by
  have hlim : PreservesLimitsOfSize.{0, 0} (tensorLeft X) :=
    (tensorLeftAdjunction X (Xᘁ)).rightAdjoint_preservesLimits
  have hm : Mono (a • 𝟙 (𝟙_ (ModuleCat.{u} R))) := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    change a • x = a • y at hxy
    have h0 : (x - y) * a = 0 := by
      rw [sub_mul, mul_comm x, mul_comm y]
      exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 ha) _ h0)
  have hm' : Mono ((tensorLeft X).map (a • 𝟙 (𝟙_ (ModuleCat.{u} R)))) := by
    have hsh : PreservesLimitsOfShape WalkingCospan (tensorLeft X) :=
      hlim.preservesLimitsOfShape
    have : PreservesLimit (cospan (a • 𝟙 (𝟙_ (ModuleCat.{u} R))) (a • 𝟙 (𝟙_ (ModuleCat.{u} R))))
        (tensorLeft X) := hsh.preservesLimit
    exact preserves_mono_of_preservesLimit (tensorLeft X) _
  have hz : (tensorLeft X).map (a • 𝟙 (𝟙_ (ModuleCat.{u} R))) = 0 := by
    have h1 : a • 𝟙 X = 0 := by
      ext x
      exact h x
    change X ◁ (a • 𝟙 (𝟙_ (ModuleCat.{u} R))) = 0
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, ← id_whiskerRight,
      ← MonoidalLinear.smul_whiskerRight, h1, MonoidalPreadditive.zero_whiskerRight]
  rw [hz] at hm'
  exact (IsZero.of_mono_eq_zero (0 : X ⊗ 𝟙_ (ModuleCat.{u} R) ⟶ X ⊗ 𝟙_ (ModuleCat.{u} R))
    rfl).of_iso (ρ_ X).symm

/-- A module over a commutative ring that has a left dual and is annihilated by an element
that is not a zero divisor is zero. -/
theorem isZero_of_hasLeftDual_of_smul_eq_zero (X : ModuleCat.{u} R) [HasLeftDual X] (a : R)
    (ha : a ∈ nonZeroDivisors R) (h : ∀ x : X, a • x = 0) : IsZero X := by
  have : HasRightDual X := BraidedCategory.hasRightDualOfHasLeftDual
  exact isZero_of_hasRightDual_of_smul_eq_zero X a ha h

/-- The quotient of a commutative ring by a principal ideal is a finitely presentable object
of the category of modules. -/
theorem isFinitelyPresentable_quotient_span_singleton (a : R) :
    IsFinitelyPresentable.{u} (ModuleCat.of R (R ⧸ Ideal.span {a})) := by
  have : Module.FinitePresentation R (R ⧸ Ideal.span {a}) :=
    Module.finitePresentation_of_surjective (Ideal.Quotient.mkₐ R (Ideal.span {a})).toLinearMap
      Ideal.Quotient.mk_surjective (by
        have : LinearMap.ker (Ideal.Quotient.mkₐ R (Ideal.span {a})).toLinearMap =
            Ideal.span {a} := by
          ext x
          simp [Ideal.Quotient.eq_zero_iff_mem]
        rw [this]
        exact Submodule.fg_span_singleton a)
  exact isFinitelyPresentable_of_finitePresentation R _

/-- The quotient of a commutative ring by the ideal of a non-unit is not a zero object. -/
theorem not_isZero_quotient_span_singleton (a : R) (hu : ¬ IsUnit a) :
    ¬ IsZero (ModuleCat.of R (R ⧸ Ideal.span {a})) := by
  intro h
  have h1 : (1 : R ⧸ Ideal.span {a}) = 0 := by
    have := (ModuleCat.isZero_iff_subsingleton.1 h)
    exact Subsingleton.elim _ _
  have h2 : (1 : R) ∈ Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.1 h1
  exact hu (Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2 h2))

/-- The quotient of a commutative ring by the ideal of a non-zero-divisor that is not a unit
has no right dual. -/
theorem isEmpty_hasRightDual_quotient_span_singleton (a : R) (ha : a ∈ nonZeroDivisors R)
    (hu : ¬ IsUnit a) : IsEmpty (HasRightDual (ModuleCat.of R (R ⧸ Ideal.span {a}))) := by
  refine ⟨fun h => not_isZero_quotient_span_singleton a hu
    (isZero_of_hasRightDual_of_smul_eq_zero _ a ha (fun x => ?_))⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (a * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a))

/-- The quotient of a commutative ring by the ideal of a non-zero-divisor that is not a unit
has no left dual. -/
theorem isEmpty_hasLeftDual_quotient_span_singleton (a : R) (ha : a ∈ nonZeroDivisors R)
    (hu : ¬ IsUnit a) : IsEmpty (HasLeftDual (ModuleCat.of R (R ⧸ Ideal.span {a}))) := by
  refine ⟨fun h => not_isZero_quotient_span_singleton a hu
    (isZero_of_hasLeftDual_of_smul_eq_zero _ a ha (fun x => ?_))⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk _ (a * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a))

end Dual

end PrTensorLemmas
