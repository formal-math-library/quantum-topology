/-
Weight spaces of representations of the restricted quantum group over a field are independent.
-/
import Canon.Lemmas.Tilting.RankOneWeights
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Separation of weights over a field

Over a field the weight spaces of a representation of the restricted quantum group are joint
eigenspaces with pairwise different systems of eigenvalues.  Hence:

* `Tilting.mem_of_sum_mem_of_separated`: a subspace stable under a family of operators contains
  every term of a sum of joint eigenvectors with pairwise different systems of eigenvalues as
  soon as it contains the sum;
* `QuantumGroup.RestrictedUq.iSupIndep_weightSpace`: the weight spaces are independent;
* `QuantumGroup.RestrictedUq.IsTypeOne.of_injective`: a subrepresentation of a representation of
  type 1 is of type 1;
* `QuantumGroup.RestrictedUq.finite_setOf_weightSpace_ne_bot`: a finite-dimensional
  representation has finitely many weights.
-/

namespace Tilting

/-- Let `T j` be a family of operators on a vector space and let `w y` be joint eigenvectors,
`T j (w y) = χ y j • w y`, whose systems of eigenvalues `χ y` are pairwise different.  A subspace
stable under the `T j` that contains a finite sum of the `w y` contains each term. -/
theorem mem_of_sum_mem_of_separated {k V ι J : Type*} [Field k] [AddCommGroup V] [Module k V]
    [DecidableEq ι] (N : Submodule k V) (T : J → Module.End k V)
    (hN : ∀ j, ∀ w ∈ N, T j w ∈ N) (χ : ι → J → k)
    (hsep : ∀ y y', y ≠ y' → ∃ j, χ y j ≠ χ y' j) (S : Finset ι) :
    ∀ w : ι → V, (∀ y ∈ S, ∀ j, T j (w y) = χ y j • w y) → ∑ y ∈ S, w y ∈ N →
      ∀ y ∈ S, w y ∈ N := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro w hw hsum y₀ hy₀
    by_cases h : ∃ y₁ ∈ S, y₁ ≠ y₀
    · obtain ⟨y₁, hy₁, hne⟩ := h
      obtain ⟨j, hj⟩ := hsep y₀ y₁ hne.symm
      have key := ih (S.erase y₁) (Finset.erase_ssubset hy₁)
        (fun y => (χ y j - χ y₁ j) • w y) ?_ ?_ y₀ (Finset.mem_erase.2 ⟨hne.symm, hy₀⟩)
      · exact (N.smul_mem_iff (sub_ne_zero.2 hj)).1 key
      · intro y hy j'
        rw [map_smul, hw y (Finset.mem_of_mem_erase hy) j', smul_comm]
      · have h1 : ∑ y ∈ S.erase y₁, (χ y j - χ y₁ j) • w y =
            T j (∑ y ∈ S, w y) - χ y₁ j • ∑ y ∈ S, w y := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_erase_add _ _ hy₁, hw y₁ hy₁ j, sub_self, add_zero]
          exact Finset.sum_congr rfl fun y hy => by
            rw [hw y (Finset.mem_of_mem_erase hy) j, sub_smul]
        rw [h1]
        exact N.sub_mem (hN j _ hsum) (N.smul_mem _ hsum)
    · push Not at h
      have hS : S = {y₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hy₀, h⟩
      rw [hS, Finset.sum_singleton] at hsum
      exact hsum

end Tilting

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The operators that cut out the weight spaces: the `K_i` and the binomial elements
`[K_i; 0 choose t]`. -/
noncomputable def cartanOperator
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) :
    I ⊕ I × ℕ → Module.End k V
  | Sum.inl i => ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i))
  | Sum.inr (i, t) => ρ (kBinomial (RootDatum.rootLattice C) k ζ i 0 t)

/-- The eigenvalues of the operators `cartanOperator` on vectors of weight `x`. -/
noncomputable def cartanCharacter (C : CartanDatum I) (ζ : kˣ) (x : I → ℤ) : I ⊕ I × ℕ → k
  | Sum.inl i => (((ζ ^ C.d i) ^ x i : kˣ) : k)
  | Sum.inr (i, t) => qBinomialInt (ζ ^ C.d i) (x i) t

/-- A vector has weight `x` if and only if the operators `cartanOperator` multiply it by the
scalars `cartanCharacter` of `x`. -/
theorem mem_weightSpace_iff_cartanOperator
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) (x : I → ℤ) (v : V) :
    v ∈ weightSpace ρ x ↔ ∀ j, cartanOperator ρ j v = cartanCharacter C ζ x j • v := by
  constructor
  · rintro h (i | ⟨i, t⟩)
    · exact (h i).1
    · exact (h i).2 t
  · intro h i
    exact ⟨h (Sum.inl i), fun t => h (Sum.inr (i, t))⟩

/-- Different weights have different systems of eigenvalues: over a field the scalars by which
the `K_i` and the binomial elements act separate the integer weights. -/
theorem cartanCharacter_separated (C : CartanDatum I) (ζ : kˣ) {x y : I → ℤ} (hxy : x ≠ y) :
    ∃ j, cartanCharacter C ζ x j ≠ cartanCharacter C ζ y j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  by_contra hcon
  push Not at hcon
  refine one_ne_zero (eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq (ζ ^ C.d i) hi (1 : k) ?_
    fun t => ?_)
  · rw [mul_one, mul_one]
    exact hcon (Sum.inl i)
  · rw [mul_one, mul_one]
    exact hcon (Sum.inr (i, t))

variable (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- A subspace stable under the `K_i` and the binomial elements that contains a finite sum of
vectors of pairwise different weights contains each of them. -/
theorem mem_of_sum_weightSpace_mem (N : Submodule k V)
    (hN : ∀ j, ∀ w ∈ N, cartanOperator ρ j w ∈ N) (S : Finset (I → ℤ)) (w : (I → ℤ) → V)
    (hw : ∀ y ∈ S, w y ∈ weightSpace ρ y) (hsum : ∑ y ∈ S, w y ∈ N) : ∀ y ∈ S, w y ∈ N := by
  classical
  exact Tilting.mem_of_sum_mem_of_separated N (cartanOperator ρ) hN (cartanCharacter C ζ)
    (fun _ _ h => cartanCharacter_separated C ζ h) S w
    (fun y hy => (mem_weightSpace_iff_cartanOperator ρ y (w y)).1 (hw y hy)) hsum

/-- Over a field the weight spaces of a representation of the restricted quantum group are
independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum y hy
  have h := mem_of_sum_weightSpace_mem ρ ⊥ (fun j w hw => by
    rw [Submodule.mem_bot] at hw ⊢
    rw [hw, map_zero]) S v hv (by rw [hsum]; exact Submodule.zero_mem _) y hy
  exact (Submodule.mem_bot k).1 h

/-- A finite-dimensional representation of the restricted quantum group over a field has only
finitely many weights. -/
theorem finite_setOf_weightSpace_ne_bot [Module.Finite k V] :
    {x : I → ℤ | weightSpace ρ x ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace ρ)

variable {ρ} {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

/-- Over a field, a representation that embeds in a representation of type 1 is of type 1. -/
theorem IsTypeOne.of_injective {f : V →ₗ[k] W} (hf : Hopf.IsRepHom ρ σ f)
    (hi : Function.Injective f) (h : IsTypeOne σ) : IsTypeOne ρ := by
  classical
  unfold IsTypeOne at h ⊢
  refine top_unique fun v _ => ?_
  have hv : f v ∈ ⨆ x : I → ℤ, weightSpace σ x := by rw [h]; exact Submodule.mem_top
  obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hv
  have hmem : ∀ y ∈ c.support, c y ∈ LinearMap.range f := by
    refine mem_of_sum_weightSpace_mem σ (LinearMap.range f) ?_ c.support c (fun y _ => hc y) ?_
    · rintro j _ ⟨u, rfl⟩
      rcases j with i | ⟨i, t⟩
      · exact ⟨_, hf.apply _ u⟩
      · exact ⟨_, hf.apply _ u⟩
    · change c.sum (fun _ xi => xi) ∈ LinearMap.range f
      rw [hsum]
      exact ⟨v, rfl⟩
  choose! u hu using hmem
  have hv' : v = ∑ y ∈ c.support, u y := by
    apply hi
    rw [map_sum, ← hsum]
    exact Finset.sum_congr rfl fun y hy => (hu y hy).symm
  rw [hv']
  refine Submodule.sum_mem _ fun y hy => Submodule.mem_iSup_of_mem y ?_
  refine mem_weightSpace_of_injective hf hi ?_
  rw [hu y hy]
  exact hc y

end QuantumGroup.RestrictedUq
