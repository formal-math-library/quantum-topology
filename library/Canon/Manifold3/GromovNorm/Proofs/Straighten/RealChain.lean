/-
Straightening of real relative cycles of a hyperbolic 3-manifold.
-/
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Support
import Canon.Lemmas.SingularHomology.Bounded.Duality

/-!
# Straightening of real relative cycles

The operators on integral chains extend linearly to real chains. On a complete hyperbolic
manifold this gives the form of straightening that bounds the volume: a real cycle modulo a set
whose simplices lift into straight convex sets over it has, in its class, a cycle of straight
simplices of no larger norm.

## Main results

* `Manifold3.Straighten.exists_straight_cycle`: straightening of a relative cycle.
-/

open AlgebraicTopology CategoryTheory Finsupp Opposite Simplicial Set Hyperbolic
open SingularSubdivision

noncomputable section

universe u

namespace Manifold3.Straighten

variable {X : Type u} [TopologicalSpace X] {n m : ℕ}

/-- An integral chain of maps as a real chain. -/
def realChain (X : Type u) [TopologicalSpace X] (n : ℕ) :
    SChain X n →+ (singularChainComplexB ℝ (univ : Set X)).X n :=
  (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) n).comp
    (univChain X n).toAddMonoidHom

/-- The real chain of one simplex. -/
theorem realChain_single (σ : C(Splx n, X)) :
    realChain X n (single σ 1) =
      singularChainComplexB.ofSimplex ℝ n (corestrict σ univ fun _ => mem_univ _) := by
  change singularChainComplexB.changeCoeff _ _ n (univChain X n (single σ 1)) = _
  rw [univChain_single, singularChainComplexB.changeCoeff_ofSimplex]

/-- Two linear maps on real chains are equal if they agree on the chains of the simplices. -/
theorem realChain_hom_ext {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f g : (singularChainComplexB ℝ (univ : Set X)).X n →ₗ[ℝ] M}
    (h : ∀ σ : C(Splx n, X), f (realChain X n (single σ 1)) = g (realChain X n (single σ 1))) :
    f = g := by
  refine singularChainComplexB.linearMap_ext ℝ fun s => ?_
  have hs := h ((⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X)).comp s)
  rwa [realChain_single] at hs

/-- The real chain of the boundary. -/
theorem d_realChain (c : SChain X (n + 1)) :
    ((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom (realChain X (n + 1) c) =
      realChain X n (sbdry X n c) := by
  change _ = singularChainComplexB.changeCoeff _ _ n (univChain X n (sbdry X n c))
  rw [← d_univChain, singularChainComplexB.changeCoeff_d]
  rfl

/-- The real chain of a chain in `A` comes from the chains of `A`. -/
theorem realChain_mem_range {A : Set X} {c : SChain X n} (hc : c ∈ chainsIn A n) :
    realChain X n c ∈
      LinearMap.range ((inclusionChainMap ℝ univ A (subset_univ A)).f n).hom := by
  obtain ⟨b, hb⟩ := univChain_mem_range c fun τ hτ => hc hτ
  refine ⟨singularChainComplexB.changeCoeff (Int.castRingHom ℝ) A n b, ?_⟩
  change _ = singularChainComplexB.changeCoeff _ _ n (univChain X n c)
  rw [← hb]
  exact (singularChainComplexB.changeCoeff_map (Int.castRingHom ℝ)
    (restrictPair (ContinuousMap.id X) fun _ hx => subset_univ A hx) b).symm

/-- The linear extension to real chains of an operator on integral chains. -/
def realExtend (T : SChain X n →ₗ[ℤ] SChain X m) :
    (singularChainComplexB ℝ (univ : Set X)).X n →ₗ[ℝ]
      (singularChainComplexB ℝ (univ : Set X)).X m :=
  (exists_linearMap_ofSimplex ℝ n fun s : C(Splx n, (univ : Set X)) => realChain X m
    (T (single ((⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X)).comp s) 1))).choose

/-- The extension on integral chains. -/
theorem realExtend_realChain (T : SChain X n →ₗ[ℤ] SChain X m) (c : SChain X n) :
    realExtend T (realChain X n c) = realChain X m (T c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul, realChain_single]
    refine congrArg (a • ·) ?_
    exact (exists_linearMap_ofSimplex ℝ n _).choose_spec _

/-- The extension of an operator that preserves the chains of `A` does so. -/
theorem realExtend_mem_range {T : SChain X n →ₗ[ℤ] SChain X m} {A : Set X}
    (hT : ∀ σ : C(Splx n, X), range σ ⊆ A → T (single σ 1) ∈ chainsIn A m)
    {c : (singularChainComplexB ℝ (univ : Set X)).X n}
    (hc : c ∈ LinearMap.range ((inclusionChainMap ℝ univ A (subset_univ A)).f n).hom) :
    realExtend T c ∈
      LinearMap.range ((inclusionChainMap ℝ univ A (subset_univ A)).f m).hom := by
  obtain ⟨b, rfl⟩ := hc
  rw [singularChain_eq_sum_smul_ofSimplex ℝ n b, Finsupp.sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [map_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  let s := TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋n⦌) τ
  let σ : C(Splx n, X) := (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)).comp s
  have hσ : ((inclusionChainMap ℝ univ A (subset_univ A)).f n).hom
      (singularChainComplexB.ofSimplex ℝ n s) = realChain X n (single σ 1) := by
    rw [realChain_single]
    exact singularChainComplexB.map_ofSimplex ℝ _ _
  rw [hσ, realExtend_realChain]
  exact realChain_mem_range (hT σ (range_subset_iff.2 fun t => (s t).2))

open Classical in
/-- The relative norm of the chain of one simplex. -/
theorem relativeChainNorm_realChain_single (A : Set X) (σ : C(Splx n, X)) :
    relativeChainNorm univ A n (realChain X n (single σ 1)) = if range σ ⊆ A then 0 else 1 := by
  rw [realChain_single, relativeChainNorm, singularChainLinearEquivFinsupp_ofSimplex,
    Finsupp.sum_single_index (by simp), abs_one, range_subset_iff, Equiv.apply_symm_apply]
  rfl

/-- The boundary of a cycle modulo `A` is a chain of `A`. -/
theorem d_mem_range_of_isCycleModulo {A : Set X}
    {c : (singularChainComplexB ℝ (univ : Set X)).X (n + 1)}
    (hc : IsCycleModulo ℝ univ A (subset_univ A) (n + 1) c) :
    ((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom c ∈
      LinearMap.range ((inclusionChainMap ℝ univ A (subset_univ A)).f n).hom := by
  have hd := (isCycle_succ_iff ℝ n _).1 hc
  have hcomm : ((toRelativeChainComplex ℝ univ A (subset_univ A)).f n).hom
      (((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom c) =
      ((relativeChainComplex ℝ univ A (subset_univ A)).d (n + 1) n).hom
        (((toRelativeChainComplex ℝ univ A (subset_univ A)).f (n + 1)).hom c) :=
    congrArg (fun f => f.hom c)
      ((toRelativeChainComplex ℝ univ A (subset_univ A)).comm (n + 1) n).symm
  rw [range_inclusionChainMap_f, LinearMap.mem_ker, hcomm, hd]

variable (S : CompleteStructure X)

/-- **Straightening of a real relative cycle.** If every singular simplex of `A` lifts into a
straight convex set over `A`, the class of a real cycle modulo `A` has a cycle of no larger norm
all of whose simplices are projections of straight simplices. -/
theorem exists_straight_cycle {A : Set X}
    (hA : ∀ (k : ℕ) (σ : C(Splx k, X)), range σ ⊆ A →
      ∃ K, IsStraightConvex K ∧ MapsTo S.proj K A ∧
        ∃ F : C(Splx k, UpperHalfSpace), range F ⊆ K ∧ (projMap S).comp F = σ)
    (c : (singularChainComplexB ℝ (univ : Set X)).X (n + 1))
    (hc : IsCycleModulo ℝ univ A (subset_univ A) (n + 1) c) :
    ∃ c', IsCycleModulo ℝ univ A (subset_univ A) (n + 1) c' ∧
      relativeHomology.ofChain ℝ univ A (subset_univ A) (n + 1) c' =
        relativeHomology.ofChain ℝ univ A (subset_univ A) (n + 1) c ∧
      relativeChainNorm univ A (n + 1) c' ≤ relativeChainNorm univ A (n + 1) c ∧
      ∀ τ ∈ (singularChainLinearEquivFinsupp ℝ (univ : Set X) (n + 1) c').support,
        ∃ v : Fin (n + 2) → UpperHalfSpace, ∀ t,
          ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋n + 1⦌) τ t :
              (univ : Set X)) : X) =
            S.proj (straightSimplex v t) := by
  classical
  set L := realExtend (straightenBase S (n + 1)) with hL
  set P := realExtend (homotopyBase S (n + 1))
  set Q := realExtend (homotopyBase S n)
  set d := ((singularChainComplexB ℝ (univ : Set X)).d (n + 1) n).hom
  set d' := ((singularChainComplexB ℝ (univ : Set X)).d (n + 2) (n + 1)).hom
  have hid : d' ∘ₗ P + Q ∘ₗ d = L - LinearMap.id := by
    refine realChain_hom_ext fun σ => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      L, P, Q, d, d', realExtend_realChain, d_realChain, ← map_add, ← map_sub, sbdry_homotopyBase]
  have hw : L c - c ∈ negligibleChains A (n + 1) := by
    rw [show L c - c = (L - LinearMap.id : _ →ₗ[ℝ] _) c from rfl, ← hid, LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (realExtend_mem_range
      (fun σ hσ => homotopyBase_mem S (hA n) (single_mem_chainsIn hσ 1))
      (d_mem_range_of_isCycleModulo hc))
  obtain ⟨hcyc, hcls⟩ := isCycle_and_cycleClass_add_of_mem_negligible hw hc
  rw [add_sub_cancel] at hcyc hcls
  -- the value on one simplex
  let val : C((univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let str : (TopCat.toSSet.obj (TopCat.of (univ : Set X))) _⦋n + 1⦌ → C(Splx (n + 1), X) :=
    fun τ => (projMap S).comp (straighten (simplexLift S
      (val.comp (TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋n + 1⦌) τ))))
  have hone : ∀ τ, L (singularChainComplexB.ofSimplex ℝ (n + 1)
      (TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋n + 1⦌) τ)) =
      realChain X (n + 1) (single (str τ) 1) := fun τ => by
    have h := realExtend_realChain (straightenBase S (n + 1))
      (single (val.comp (TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋n + 1⦌) τ)) 1)
    rw [realChain_single] at h
    rw [← hL] at h
    refine h.trans (congrArg _ ?_)
    conv_lhs => rw [← projMap_comp_simplexLift S (val.comp _), straightenBase_single]
  refine ⟨L c, hcyc, hcls, ?_, fun τ hτ => ?_⟩
  · have hsum : ∀ (s : Finset ((TopCat.toSSet.obj (TopCat.of (univ : Set X))) _⦋n + 1⦌))
        (f : (TopCat.toSSet.obj (TopCat.of (univ : Set X))) _⦋n + 1⦌ →
          (singularChainComplexB ℝ (univ : Set X)).X (n + 1)),
        relativeChainNorm univ A (n + 1) (∑ τ ∈ s, f τ) ≤
          ∑ τ ∈ s, relativeChainNorm univ A (n + 1) (f τ) := fun s f =>
      Finset.le_sum_of_subadditive _ (by simp [relativeChainNorm]) relativeChainNorm_add_le s f
    rw [linearMap_singularChain_eq_sum ℝ (n + 1) L c, Finsupp.sum]
    refine (hsum _ _).trans ?_
    rw [relativeChainNorm]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [relativeChainNorm_smul, hone, relativeChainNorm_realChain_single]
    dsimp only
    by_cases h2 : ∀ t : stdSimplex ℝ (Fin (n + 1 + 1)),
        val (TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋n + 1⦌) τ t) ∈ A
    · have h1 : range (str τ) ⊆ A := by
        have h := straightenBase_mem S (hA (n + 1)) (single_mem_chainsIn
          (σ := val.comp (TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋n + 1⦌) τ))
          (range_subset_iff.2 h2) 1)
        rw [← projMap_comp_simplexLift S (val.comp _), straightenBase_single] at h
        exact h (by simp [str])
      erw [if_pos h1, if_pos h2]
      simp
    · erw [if_neg h2]
      split_ifs <;> simp
  · rw [linearMap_singularChain_eq_sum ℝ (n + 1) L c, Finsupp.sum, map_sum] at hτ
    obtain ⟨ρ, -, hρ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ)
    rw [map_smul, hone, realChain_single, singularChainLinearEquivFinsupp_ofSimplex] at hρ
    obtain rfl := Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.support_smul hρ))
    exact ⟨_, fun t => rfl⟩

end Manifold3.Straighten
