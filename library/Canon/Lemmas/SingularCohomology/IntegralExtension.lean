/-
Functionals on cycles are values of cocycles, over the integers.
-/
import Canon.Lemmas.Algebra.FreeSubmodule
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Extending functionals from cycles to cochains

The integral chains modulo those carried by a subset form a free group, so the relative cycles
are a direct summand of the chains.  Hence a homomorphism on relative cycles with values in any
abelian group, killing boundaries and chains in the subset, is the evaluation of a relative
cocycle, and every homomorphism on integral homology is the evaluation of a cocycle.

## Main results

* `AlgebraicTopology.exists_mem_relativeCocycles_eq_int`
* `AlgebraicTopology.exists_singularCocycleEval_eq`
-/

open CategoryTheory Simplicial Opposite

universe u v

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {A : Type v} [AddCommGroup A]

/-- **A homomorphism on relative cycles which kills boundaries and chains in the subset is the
evaluation of a relative cocycle.** -/
theorem exists_mem_relativeCocycles_eq_int {S : Set X} {k : ℕ}
    (l : relativeCycles X S k →ₗ[ℤ] A)
    (hS : ∀ z : relativeCycles X S k, (z : singularChain X k) ∈ singularChainsIn X S k → l z = 0)
    (hB : ∀ (w : singularChain X (k + 1)) (z : relativeCycles X S k),
      (z : singularChain X k) = singularChainBoundary X (k + 1) w → l z = 0) :
    ∃ φ ∈ relativeCocycles ℤ X A S k,
      ∀ z : relativeCycles X S k, Finsupp.linearCombination ℤ φ (z : singularChain X k) = l z := by
  classical
  let g : singularChain X k →ₗ[ℤ]
      ({σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k - 1⦌ // ¬∀ t, SingularSimplex.toMap σ t ∈ S}
        →₀ ℤ) :=
    Finsupp.lcomapDomain Subtype.val Subtype.val_injective ∘ₗ singularChainBoundary X k
  have hker : LinearMap.ker g = relativeCycles X S k := by
    ext z
    rw [LinearMap.mem_ker, mem_relativeCycles, mem_singularChainsIn_iff]
    constructor
    · intro h σ hσ
      by_contra hne
      exact Finsupp.mem_support_iff.1 hσ (DFunLike.congr_fun h ⟨σ, hne⟩)
    · intro h
      ext σ
      by_contra hne
      exact σ.2 (h σ.1 (Finsupp.mem_support_iff.2 hne))
  obtain ⟨e, he⟩ := g.exists_comp_subtype_eq_of_free
    (l ∘ₗ (LinearEquiv.ofEq _ _ hker).toLinearMap)
  have he' : ∀ z : relativeCycles X S k, e (z : singularChain X k) = l z := fun z => by
    have h := LinearMap.congr_fun he ⟨z, hker.symm ▸ z.2⟩
    exact h
  refine ⟨cochainOfLinearMap e,
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun τ => ?_⟩, fun z => ?_⟩
  · have hmem := single_mem_singularChainsIn_of_forall_mem σ hσ 1
    exact (he' ⟨_, singularChainsIn_le_relativeCycles S k hmem⟩).trans (hS _ hmem)
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    exact (he' ⟨_, singularChainBoundary_mem_relativeCycles S k (Finsupp.single τ 1)⟩).trans
      (hB (Finsupp.single τ 1) _ rfl)
  · rw [linearCombination_cochainOfLinearMap, he']

/-- The boundary of a cycle of Mathlib's complex, as a finitely supported chain, is zero. -/
theorem singularChainBoundary_eq_zero_of_isCycle {k : ℕ}
    (x : (singularChainComplexB ℤ X).X k) (hx : IsCycle ℤ (singularChainComplexB ℤ X) k x) :
    singularChainBoundary X k (singularChainLinearEquivFinsupp ℤ X k x) = 0 := by
  cases k with
  | zero => rfl
  | succ n =>
    have h := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    rw [h]
    exact (congrArg _ ((isCycle_succ_iff ℤ n x).1 hx)).trans (map_zero _)

/-- **Every homomorphism on integral homology is the evaluation of a cocycle.** -/
theorem exists_singularCocycleEval_eq {k : ℕ}
    (ψ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →ₗ[ℤ] ℤ) :
    ∃ φ : singularCocyclesB ℤ X ℤ k, singularCocycleEval ℤ k φ = ψ := by
  have hd : ∀ z : relativeCycles X (∅ : Set X) k, singularChainBoundary X k z.1 = 0 := fun z =>
    eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) z.2 z.2
  let cls : relativeCycles X (∅ : Set X) k → ℤ := fun z => ψ (cycleClass ℤ
    (singularChainComplexB ℤ X) k ((singularChainLinearEquivFinsupp ℤ X k).symm z.1))
  have hadd : ∀ z z', cls (z + z') = cls z + cls z' := fun z z' => by
    simp only [cls]
    rw [show (singularChainLinearEquivFinsupp ℤ X k).symm (z + z').1 =
        (singularChainLinearEquivFinsupp ℤ X k).symm z.1 +
          (singularChainLinearEquivFinsupp ℤ X k).symm z'.1 from map_add _ _ _,
      cycleClass_add ℤ k _ _ (isCycle_singularChainLinearEquivFinsupp_symm z.1 (hd z))
        (isCycle_singularChainLinearEquivFinsupp_symm z'.1 (hd z'))]
    exact map_add ψ _ _
  have hzero : ∀ z : relativeCycles X (∅ : Set X) k,
      (∃ w, singularChainBoundary X (k + 1) w = z.1 - (0 : singularChain X k)) → cls z = 0 :=
    fun z hw => by
      have h := congrArg ψ ((cycleClass_symm_eq_iff z.1 0 (hd z) (map_zero _)).2 hw)
      rw [map_zero (singularChainLinearEquivFinsupp ℤ X k).symm, cycleClass_zero] at h
      exact h.trans (map_zero ψ)
  obtain ⟨φ, hφ, hev⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' cls hadd).toIntLinearMap
    (fun z hz => hzero z ⟨0, by
      rw [map_zero, sub_zero, eq_zero_of_mem_singularChainsIn_of_disjoint
        (disjoint_bot_left (a := (∅ : Set X))) hz hz]⟩)
    (fun w z hz => hzero z ⟨w, by rw [sub_zero, hz]⟩)
  refine ⟨⟨φ, hφ.2⟩, LinearMap.ext fun y => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ k y
  have hz : singularChainLinearEquivFinsupp ℤ X k x ∈ relativeCycles X (∅ : Set X) k := by
    rw [mem_relativeCycles, singularChainBoundary_eq_zero_of_isCycle x hx]
    exact Submodule.zero_mem _
  have h := hev ⟨_, hz⟩
  rw [← singularChainEval_symm_apply, LinearEquiv.symm_apply_apply] at h
  have hc := iCycles_moduleCatCyclesIso_inv ℤ k x hx
  rw [cycleClass_of_isCycle ℤ k x hx]
  refine (singularCocycleEval_homologyπ ℤ ⟨φ, hφ.2⟩ _).trans ?_
  refine (congrArg (singularChainEval ℤ k φ) hc).trans (h.trans ?_)
  show ψ (cycleClass ℤ _ k ((singularChainLinearEquivFinsupp ℤ X k).symm
    (singularChainLinearEquivFinsupp ℤ X k x))) = _
  rw [LinearEquiv.symm_apply_apply, cycleClass_of_isCycle ℤ k x hx]

end AlgebraicTopology
