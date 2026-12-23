/-
The elements of the quantum function algebra as matrix coefficients of a single representation of
type 1, and the representation that an element spans under translations.
-/
import Canon.QuantumGroup.FunctionAlgebra
import Canon.Lemmas.Hopf.FDRepDualCoend

/-!
# Translates of the elements of `O_q(G)`

The quantum group `U` acts on its linear functionals by right translations,
`(a • ψ) x = ψ (x * a)` (`Hopf.dualMulRightRep`).  For a representation `M` and a linear
functional `φ` on `M`, the matrix coefficients `v ↦ (x ↦ φ (x • v))` are a homomorphism of
representations from `M` to the linear functionals
(`QuantumGroup.functionAlgebra.isRepHom_coeffMap`).

* `QuantumGroup.functionAlgebra.exists_injective_of_mem`: every element of the algebra of
  `O_q(G)` lies in the image of an injective linear map from a finite-dimensional representation
  of type 1 to the linear functionals on `U` that carries the action of `U` to the right
  translations.
* `QuantumGroup.functionAlgebra.eq_zero_of_K_apply_eq_neg`: in a representation of type 1 no
  `K μ` sends a non-zero vector to its negative, if `2 ≠ 0`.
* `QuantumGroup.functionAlgebra.tensor_sum_tmul`: the functional on `U ⊗ U` of a finite sum of
  pure tensors of elements of `O_q(G)`.
-/

open scoped TensorProduct

universe u v

namespace QuantumGroup

namespace functionAlgebra

open CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] (q : kˣ)
  [hC : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The matrix coefficients of a representation `M` at a fixed linear functional `φ`, as a linear
map from the space of `M` to the linear functionals on the algebra: `v ↦ (x ↦ φ (x • v))`. -/
noncomputable def coeffMap {k A : Type*} [Field k] [Ring A] [Algebra k A] (M : Hopf.FDRep k A)
    (φ : Module.Dual k M.V) : M.V →ₗ[k] Module.Dual k A :=
  LinearMap.llcomp k A M.V k φ ∘ₗ M.ρ.toLinearMap.flip

/-- The map of matrix coefficients at a fixed functional carries the action of the algebra on the
representation to the right translations of functionals: `φ (x • (a • v)) = φ ((x * a) • v)`. -/
theorem isRepHom_coeffMap {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (M : Hopf.FDRep k A)
    (φ : Module.Dual k M.V) :
    Hopf.IsRepHom M.ρ (Hopf.dualMulRightRep k A) (coeffMap M φ) := fun a =>
  LinearMap.ext fun w => LinearMap.ext fun x => by
    change φ (M.ρ x (M.ρ a w)) = φ (M.ρ (x * a) w)
    rw [map_mul, Module.End.mul_apply]

/-- Every element `f` of the algebra of `O_q(G)` lies in a finite-dimensional space of linear
functionals that is stable under right translations and is, as a representation, of type 1:
there are a finite-dimensional representation `M` of type 1 and an injective linear map `j` from
`M` to the linear functionals on the quantum group with `j (a • v) x = j v (x * a)` whose image
contains `f`.  A finite sum of matrix coefficients lies in the image of the direct sum of the
representations involved, and that image is of type 1. -/
theorem exists_injective_of_mem {f : WithConv (Uq k q (RootDatum.rootLattice C) →ₗ[k] k)}
    (hf : f ∈ functionAlgebra.subalgebra C q) :
    ∃ (M : Hopf.FDRep k (Uq k q (RootDatum.rootLattice C)))
      (j : M.V →ₗ[k] Module.Dual k (Uq k q (RootDatum.rootLattice C))),
      functionAlgebra.isTypeOne C q M ∧ Function.Injective j ∧
        (∀ a v x, j (M.ρ a v) x = j v (x * a)) ∧ f.ofConv ∈ LinearMap.range j := by
  classical
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.1 hf
  choose M hM v φ hgi using fun i => (g i).2
  have hfinM : ∀ i, Module.Finite k (RepModule (M i).ρ) := fun i =>
    inferInstanceAs (Module.Finite k (M i).V)
  let Ψ : ((i : Fin n) → RepModule (M i).ρ) →ₗ[Uq k q (RootDatum.rootLattice C)]
      RepModule (Hopf.dualMulRightRep k (Uq k q (RootDatum.rootLattice C))) :=
    ∑ i, RepModule.mapOfIsRepHom (coeffMap (M i) (φ i)) (isRepHom_coeffMap (M i) (φ i)) ∘ₗ
      LinearMap.proj i
  let N : Submodule (Uq k q (RootDatum.rootLattice C))
      (RepModule (Hopf.dualMulRightRep k (Uq k q (RootDatum.rootLattice C)))) :=
    LinearMap.range Ψ
  have hNtype : IsTypeOne q (RootDatum.rootLattice C) N :=
    IsTypeOne.of_surjective_linearMap (isTypeOne_pi_of_forall _ hM) Ψ.rangeRestrict
      Ψ.surjective_rangeRestrict
  have hNfin : Module.Finite k N :=
    Module.Finite.of_surjective (Ψ.rangeRestrict.restrictScalars k) Ψ.surjective_rangeRestrict
  obtain ⟨X, e, he⟩ := Hopf.FDRep.exists_linearEquiv_isRepHom (k := k)
    (A := Uq k q (RootDatum.rootLattice C)) (Algebra.lsmul k k N)
  have hX : functionAlgebra.isTypeOne C q X :=
    IsTypeOne.of_surjective_linearMap hNtype (RepModule.equivOfIsRepHom e he).symm.toLinearMap
      (RepModule.equivOfIsRepHom e he).symm.surjective
  refine ⟨X, (RepModule.of _).symm.toLinearMap ∘ₗ (N.subtype.restrictScalars k) ∘ₗ e.toLinearMap,
    hX, ?_, ?_, ?_⟩
  · exact (RepModule.of _).symm.injective.comp (N.injective_subtype.comp e.injective)
  · intro a w x
    have h1 : e (X.ρ a w) = a • e w := he.apply a w
    change (RepModule.of _).symm ((e (X.ρ a w) : N) :
        RepModule (Hopf.dualMulRightRep k (Uq k q (RootDatum.rootLattice C)))) x =
      (RepModule.of _).symm ((e w : N) :
        RepModule (Hopf.dualMulRightRep k (Uq k q (RootDatum.rootLattice C)))) (x * a)
    rw [h1]
    rfl
  · have hΨ : (RepModule.of _).symm (Ψ fun i => c i • RepModule.of (M i).ρ (v i)) = f.ofConv := by
      have h2 : f.ofConv = ∑ i, c i • (M i).coeff (v i) (φ i) := by
        rw [← hg]
        change WithConv.linearEquiv k (Uq k q (RootDatum.rootLattice C) →ₗ[k] k)
          (∑ i, c i • (g i).1) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hgi i]
        rfl
      rw [h2]
      simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul_of_tower, RepModule.mapOfIsRepHom_apply, map_smul]
      rfl
    refine ⟨e.symm ⟨Ψ fun i => c i • RepModule.of (M i).ρ (v i), LinearMap.mem_range_self _ _⟩, ?_⟩
    rw [← hΨ, LinearMap.comp_apply, LinearMap.comp_apply]
    exact congrArg (fun z : N => (RepModule.of _).symm (z : RepModule
      (Hopf.dualMulRightRep k (Uq k q (RootDatum.rootLattice C))))) (e.apply_symm_apply _)

/-- In a representation of type 1, when `q` is not a root of unity and `2 ≠ 0`, no `K μ` sends
a non-zero vector to its negative: the space is spanned by eigenvectors of `K μ` for eigenvalues
`q ^ n`, none of which is `-1`, and eigenspaces for different eigenvalues are independent. -/
theorem eq_zero_of_K_apply_eq_neg {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V]
    [Module k V] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ρ : Uq k q R →ₐ[k] Module.End k V) (hρ : IsTypeOne q R (RepModule ρ)) {μ₀ : Λ} {w : V}
    (hw : ρ (Uq.K k q R μ₀) w = -w) : w = 0 := by
  have hne : ∀ n : ℤ, ((q ^ n : kˣ) : k) ≠ -1 := by
    intro n h5
    have h6 : q ^ (2 * n) = q ^ (0 : ℤ) := by
      refine Units.ext ?_
      rw [two_mul, zpow_add, Units.val_mul, h5, zpow_zero, Units.val_one]
      ring
    have h7 : n = 0 := by
      have := zpow_injective_of_not_root hq h6
      omega
    rw [h7, zpow_zero, Units.val_one] at h5
    exact h2 (by linear_combination h5)
  have hle : (⊤ : Submodule k (RepModule ρ)) ≤ Submodule.comap (RepModule.of ρ).symm.toLinearMap
      (⨆ (c : k) (_ : c ≠ -1), (ρ (Uq.K k q R μ₀)).eigenspace c) := by
    rw [← hρ, Submodule.span_le]
    rintro v ⟨wt, -, hv⟩
    have hv' : ρ (Uq.K k q R μ₀) ((RepModule.of ρ).symm v) =
        ((q ^ wt μ₀ : kˣ) : k) • (RepModule.of ρ).symm v := hv μ₀
    show (RepModule.of ρ).symm v ∈ ⨆ (c : k) (_ : c ≠ -1), (ρ (Uq.K k q R μ₀)).eigenspace c
    exact Submodule.mem_iSup_of_mem ((q ^ wt μ₀ : kˣ) : k)
      (Submodule.mem_iSup_of_mem (hne _) (Module.End.mem_eigenspace_iff.2 hv'))
  have hmem : w ∈ (ρ (Uq.K k q R μ₀)).eigenspace (-1) :=
    Module.End.mem_eigenspace_iff.2 (by rw [hw, neg_one_smul])
  exact Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ρ (Uq.K k q R μ₀)) (-1)) w
    hmem (hle (Submodule.mem_top (x := RepModule.of ρ w)))

/-- The functional on the tensor square of the quantum group that a finite sum of pure tensors
of elements of `O_q(G)` gives: `(∑ aᵢ ⊗ bᵢ) (x ⊗ y) = ∑ aᵢ x * bᵢ y`. -/
theorem tensor_sum_tmul {ι : Type*} (s : Finset ι) (a b : ι → functionAlgebra C q)
    (x y : Uq k q (RootDatum.rootLattice C)) :
    Hopf.DualSubalgebra.tensor (functionAlgebra.subalgebra C q) (∑ i ∈ s, a i ⊗ₜ[k] b i)
      (x ⊗ₜ[k] y) = ∑ i ∈ s, (a i).1 x * (b i).1 y := by
  rw [map_sum, LinearMap.sum_apply]
  rfl

end functionAlgebra

end QuantumGroup
