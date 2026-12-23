/-
Finite-dimensional representations of type 1 of a quantum group at a parameter that is not a
root of unity: direct sums of simple modules, the trivial representation, tensor products.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.HighestWeight.TensorCharacter
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.Hopf.Representation
import Canon.Hopf.FDRep.Tensor
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Representations of type 1 as direct sums of simple modules

Let `C` be a Cartan datum of finite type, `q` a nonzero complex number that is not a root of
unity and `U` the quantum group of the root lattice datum of `C` over `ℂ`.

* `QuantumGroup.RepModule.mapOfIsRepHom`, `QuantumGroup.RepModule.equivOfIsRepHom`: a
  homomorphism of representations as a linear map over the algebra.
* `QuantumGroup.IsTypeOne.of_surjective_linearMap`, `QuantumGroup.isTypeOne_pi_of_forall`:
  images and finite products of modules of type 1 are of type 1.
* `QuantumGroup.exists_isRepHom_pi_simpleModule_iff`: a finite-dimensional representation of
  `U` is isomorphic to a finite direct sum of simple modules of dominant highest weights if and
  only if it is of type 1.
* `QuantumGroup.isTypeOne_repModule_trivialRep`, `QuantumGroup.isTypeOne_repModule_tensorRep`:
  the trivial representation is of type 1, and so is the tensor product of two
  finite-dimensional representations of type 1.
* `QuantumGroup.isTypeOne_repModule_dualRep`: the dual of a finite-dimensional representation of
  type 1 is of type 1.
* `QuantumGroup.not_isTypeOne_of_K_eq_neg_one`: a non-zero representation on which some `K μ`
  acts as `-1` is not of type 1.
* `QuantumGroup.units_two_pow_ne_one`: the complex number `2` is not a root of unity.
* `Hopf.FDRep.exists_linearEquiv_isRepHom`: a finite-dimensional representation on a space in
  any universe is isomorphic to the representation of an object of `Hopf.FDRep`.
-/

namespace QuantumGroup

open scoped TensorProduct

namespace RepModule

variable {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- A homomorphism of representations, as a linear map over the algebra between the modules of
the two representations. -/
def mapOfIsRepHom {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W} (g : V →ₗ[k] W)
    (hg : Hopf.IsRepHom ρ σ g) : RepModule ρ →ₗ[A] RepModule σ where
  toFun v := of σ (g ((of ρ).symm v))
  map_add' a b := by rw [map_add, map_add, map_add]
  map_smul' a v := congrArg (of σ) (hg.apply a ((of ρ).symm v))

/-- The linear map over the algebra given by a homomorphism of representations has the same
values. -/
theorem mapOfIsRepHom_apply {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    (g : V →ₗ[k] W) (hg : Hopf.IsRepHom ρ σ g) (v : V) :
    mapOfIsRepHom g hg (of ρ v) = of σ (g v) :=
  rfl

/-- A linear isomorphism from the space of a representation onto a module that commutes with
the two actions, as an isomorphism of modules over the algebra. -/
def equivOfIsRepHom [Module A W] [IsScalarTower k A W] {ρ : A →ₐ[k] Module.End k V}
    (e : V ≃ₗ[k] W) (he : Hopf.IsRepHom ρ (Algebra.lsmul k k W) e.toLinearMap) :
    RepModule ρ ≃ₗ[A] W where
  toFun v := e ((of ρ).symm v)
  map_add' a b := by rw [map_add, map_add]
  map_smul' a v := he.apply a ((of ρ).symm v)
  invFun w := of ρ (e.symm w)
  left_inv v := congrArg (of ρ) (e.symm_apply_apply _)
  right_inv w := e.apply_symm_apply w

/-- The isomorphism of modules given by an isomorphism of representations has the same
values. -/
theorem equivOfIsRepHom_apply [Module A W] [IsScalarTower k A W]
    {ρ : A →ₐ[k] Module.End k V} (e : V ≃ₗ[k] W)
    (he : Hopf.IsRepHom ρ (Algebra.lsmul k k W) e.toLinearMap) (v : V) :
    equivOfIsRepHom e he (of ρ v) = e v :=
  rfl

end RepModule

section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module (Uq k q R) W]
  [IsScalarTower k (Uq k q R) W]

/-- The image of a module of type 1 under a surjective homomorphism is of type 1. -/
theorem IsTypeOne.of_surjective_linearMap (hV : IsTypeOne q R V) (f : V →ₗ[Uq k q R] W)
    (hf : Function.Surjective f) : IsTypeOne q R W := by
  rw [IsTypeOne, eq_top_iff]
  have h : (⊤ : Submodule k W) = Submodule.map (f.restrictScalars k) ⊤ := by
    rw [Submodule.map_top]
    exact (LinearMap.range_eq_top (f := f.restrictScalars k)).mpr hf |>.symm
  rw [h, ← hV, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨v, ⟨wt, hwt, hv⟩, rfl⟩
  exact Submodule.subset_span ⟨wt, hwt, map_mem_weightSpace f hv⟩

/-- A finite product of modules of type 1 is of type 1. -/
theorem isTypeOne_pi_of_forall {ι : Type*} [Finite ι] (M : ι → Type*) [∀ j, AddCommGroup (M j)]
    [∀ j, Module k (M j)] [∀ j, Module (Uq k q R) (M j)]
    [∀ j, IsScalarTower k (Uq k q R) (M j)] (h : ∀ j, IsTypeOne q R (M j)) :
    IsTypeOne q R (∀ j, M j) := by
  classical
  cases nonempty_fintype ι
  rw [IsTypeOne, eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj : v j ∈ Submodule.span k {w : M j | ∃ wt : Λ →+ ℤ,
      (∀ i, (C.d i : ℤ) ∣ wt (R.root i)) ∧ w ∈ weightSpace q R (M j) wt} := by
    rw [h j]
    exact Submodule.mem_top
  have hmap : Submodule.map (LinearMap.single k M j) (Submodule.span k {w : M j | ∃ wt : Λ →+ ℤ,
      (∀ i, (C.d i : ℤ) ∣ wt (R.root i)) ∧ w ∈ weightSpace q R (M j) wt}) ≤
      Submodule.span k {w : ∀ j, M j | ∃ wt : Λ →+ ℤ,
        (∀ i, (C.d i : ℤ) ∣ wt (R.root i)) ∧ w ∈ weightSpace q R (∀ j, M j) wt} := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨w, ⟨wt, hwt, hw⟩, rfl⟩
    refine Submodule.subset_span ⟨wt, hwt, fun μ => ?_⟩
    funext j'
    by_cases hjj : j' = j
    · subst hjj
      simpa using hw μ
    · simp [Pi.single_eq_of_ne hjj]
  exact hmap ⟨v j, hj, rfl⟩

end General

section Rep

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}

/-- The trivial representation of the quantum group, the ground field with the action through
the counit, is of type 1: every vector has weight `0`. -/
theorem isTypeOne_repModule_trivialRep :
    IsTypeOne q R (RepModule (Hopf.trivialRep k (Uq k q R))) := by
  rw [IsTypeOne, eq_top_iff]
  intro v _
  refine Submodule.subset_span ⟨0, fun i => ?_, fun μ => ?_⟩
  · rw [AddMonoidHom.zero_apply]
    exact dvd_zero _
  · rw [AddMonoidHom.zero_apply, zpow_zero, Units.val_one, one_smul]
    have h : Coalgebra.counit (R := k) (Uq.K k q R μ) = (1 : k) := Uq.counit_K μ
    change Coalgebra.counit (R := k) (Uq.K k q R μ) * (show k from v) = (show k from v)
    rw [h, one_mul]

/-- The tensor product of two finite-dimensional representations of type 1 is of type 1, if `q`
is not a root of unity. -/
theorem isTypeOne_repModule_tensorRep {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ρ : Uq k q R →ₐ[k] Module.End k V)
    (σ : Uq k q R →ₐ[k] Module.End k W) (hρ : IsTypeOne q R (RepModule ρ))
    (hσ : IsTypeOne q R (RepModule σ)) : IsTypeOne q R (RepModule (Hopf.tensorRep ρ σ)) := by
  have : FiniteDimensional k (RepModule ρ) := inferInstanceAs (FiniteDimensional k V)
  have : FiniteDimensional k (RepModule σ) := inferInstanceAs (FiniteDimensional k W)
  have h := isTypeOne_tensorRep (V := RepModule ρ) (W := RepModule σ) hq hρ hσ
  exact h

/-- The dual of a finite-dimensional representation of type 1 is of type 1, if `q` is not a
root of unity: the dual basis of a basis of weight vectors consists of weight vectors of the
opposite weights. -/
theorem isTypeOne_repModule_dualRep {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q R →ₐ[k] Module.End k V) (hρ : IsTypeOne q R (RepModule ρ)) :
    IsTypeOne q R (RepModule (Hopf.dualRep ρ)) := by
  classical
  have : FiniteDimensional k (RepModule ρ) := inferInstanceAs (FiniteDimensional k V)
  obtain ⟨n, b, wt, hb⟩ := exists_basis_mem_weightSpace hq
    (S := {wt | ∀ i, (C.d i : ℤ) ∣ wt (R.root i)}) ((isTypeOne_iff_iSup q R (RepModule ρ)).1 hρ)
  let b' : Module.Basis (Fin n) k V := b
  have hK : ∀ (μ : Λ) (j : Fin n), ρ (Uq.K k q R μ) (b' j) = ((q ^ wt j μ : kˣ) : k) • b' j :=
    fun μ j => (hb j).2 μ
  rw [IsTypeOne, eq_top_iff]
  have hspan : (⊤ : Submodule k (RepModule (Hopf.dualRep ρ))) =
      Submodule.span k (Set.range fun i => RepModule.of (Hopf.dualRep ρ) (b'.dualBasis i)) :=
    b'.dualBasis.span_eq.symm
  rw [hspan, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.subset_span ⟨-wt i, fun j => ?_, fun μ => ?_⟩
  · rw [AddMonoidHom.neg_apply]
    exact (dvd_neg.mpr ((hb i).1 j))
  · rw [RepModule.smul_of]
    refine congrArg (RepModule.of (Hopf.dualRep ρ)) (b'.ext fun j => ?_)
    change Hopf.dualRep ρ (Uq.K k q R μ) (b'.dualBasis i) (b' j) =
      ((q ^ (-wt i) μ : kˣ) : k) • (b'.dualBasis i (b' j))
    rw [Hopf.dualRep_apply_apply, Uq.antipode_apply, Uq.antipode_K, MulOpposite.unop_op, hK,
      map_smul, Module.Basis.dualBasis_apply_self, smul_eq_mul, smul_eq_mul]
    by_cases hij : j = i
    · subst hij
      rw [AddMonoidHom.neg_apply, map_neg]
    · rw [if_neg hij, mul_zero, mul_zero]

/-- If `q` is not a root of unity and `2 ≠ 0`, a non-zero representation on which some `K μ`
acts as `-1` is not of type 1: it has no weight vectors other than zero. -/
theorem not_isTypeOne_of_K_eq_neg_one {V : Type*} [AddCommGroup V] [Module k V] [Nontrivial V]
    (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ρ : Uq k q R →ₐ[k] Module.End k V)
    {μ₀ : Λ} (h : ρ (Uq.K k q R μ₀) = -1) : ¬ IsTypeOne q R (RepModule ρ) := by
  intro hV
  have hbot : ∀ wt : Λ →+ ℤ, weightSpace q R (RepModule ρ) wt = ⊥ := by
    intro wt
    rw [eq_bot_iff]
    intro v hv
    have h1 := hv μ₀
    rw [RepModule.smul_def, h] at h1
    have h3 : (((q ^ wt μ₀ : kˣ) : k) + 1) • v = 0 := by
      rw [add_smul, ← h1, one_smul]
      exact neg_add_cancel v
    rcases smul_eq_zero.mp h3 with h4 | h4
    · exfalso
      have h5 : ((q ^ wt μ₀ : kˣ) : k) = -1 := eq_neg_of_add_eq_zero_left h4
      have h6 : q ^ (2 * wt μ₀) = q ^ (0 : ℤ) := by
        refine Units.ext ?_
        rw [two_mul, zpow_add, Units.val_mul, h5, zpow_zero, Units.val_one]
        ring
      have h7 : wt μ₀ = 0 := by
        have := zpow_injective_of_not_root hq h6
        omega
      rw [h7, zpow_zero, Units.val_one] at h5
      exact h2 (by linear_combination h5)
    · rw [h4]
      exact Submodule.zero_mem _
  have : Nontrivial (RepModule ρ) := inferInstanceAs (Nontrivial V)
  rw [isTypeOne_iff_iSup] at hV
  simp only [hbot, iSup_bot] at hV
  exact bot_ne_top hV

end Rep

/-- The complex number `2` is not a root of unity. -/
theorem units_two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : Units.mk0 (2 : ℂ) two_ne_zero ^ n ≠ 1 := by
  intro h
  have h1 : (2 : ℂ) ^ n = 1 := by simpa using congrArg Units.val h
  have h2 : (2 : ℕ) ^ n = 1 := by exact_mod_cast h1
  have h3 := Nat.one_lt_two_pow hn
  omega

section Classification

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] [IsAlgClosed k]
  {q : kˣ}

/-- A finite-dimensional representation of the quantum group of a Cartan datum of finite type,
at a parameter that is not a root of unity, is isomorphic to a finite direct sum of simple
modules of dominant highest weights if and only if it is of type 1. -/
theorem exists_isRepHom_pi_simpleModule_iff (h2 : (2 : k) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V) :
    (∃ (n : ℕ) (x : Fin n → I → ℤ), (∀ j, C.IsDominant (x j)) ∧
      ∃ f : V ≃ₗ[k] ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))),
        Hopf.IsRepHom ρ (Algebra.lsmul k k
          ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (x j))))
          f.toLinearMap) ↔
      IsTypeOne q (RootDatum.rootLattice C) (RepModule ρ) := by
  classical
  constructor
  · rintro ⟨n, x, -, f, hf⟩
    exact IsTypeOne.of_surjective_linearMap
      (isTypeOne_pi_of_forall _ fun j => isTypeOne_simpleModule (C := C) (q := q) (x j))
      (RepModule.equivOfIsRepHom f hf).symm.toLinearMap
      (RepModule.equivOfIsRepHom f hf).symm.surjective
  · intro hV
    have hfin : FiniteDimensional k (RepModule ρ) := inferInstanceAs (FiniteDimensional k V)
    have hss : IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) (RepModule ρ) :=
      Uq.isSemisimpleModule_of_finiteDimensional h2 hC hq
        (addSubgroup_closure_range_single_one I)
    obtain ⟨n, x, hx, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hC hq hV
    refine ⟨n, x, hx, (RepModule.of ρ).trans (e.restrictScalars k), fun u => ?_⟩
    refine LinearMap.ext fun t => ?_
    show e (RepModule.of ρ (ρ u t)) = u • e (RepModule.of ρ t)
    rw [← RepModule.smul_of, map_smul]

end Classification

end QuantumGroup

namespace Hopf.FDRep

universe u v w

/-- A finite-dimensional representation of an algebra, on a space in any universe, is isomorphic
to the representation of an object of `Hopf.FDRep`: the coordinates in a basis carry the action
to a space of functions on a finite set. -/
theorem exists_linearEquiv_isRepHom {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]
    {V : Type w} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : A →ₐ[k] Module.End k V) :
    ∃ (M : Hopf.FDRep k A) (e : M.V ≃ₗ[k] V), Hopf.IsRepHom M.ρ ρ e.toLinearMap := by
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  refine ⟨⟨Fin (Module.finrank k V) → k, ((e.conjAlgEquiv k).toAlgHom).comp ρ⟩, e.symm,
    fun a => LinearMap.ext fun v => ?_⟩
  change e.symm (e (ρ a (e.symm v))) = ρ a (e.symm v)
  rw [LinearEquiv.symm_apply_apply]

end Hopf.FDRep
