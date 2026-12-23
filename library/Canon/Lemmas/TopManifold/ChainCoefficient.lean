/-
Coefficient functions of singular chains of a space, and detection of top classes by the points.
-/
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.TopManifold.Basic
import Canon.TopManifold.SimplicialVolume

/-!
# Chains of a space as functions on its singular simplices

The chains of the subspace `univ` of a space `M` are read as finitely supported functions on the
singular simplices of `M`, as locally finite chains are given.

## Main definitions

* `TopManifold.chainCoefficient k C`: the coefficient function of the chain `C`.

## Main results

* `TopManifold.chainCoefficient_d`: the coefficients of a boundary.
* `TopManifold.ofChain_finsum_through`: at a point only the simplices through it matter.
* `TopManifold.ofChain_univ_eq_of_forall_point`: the class of a cycle of a compact manifold is
  determined by its classes at the points.
-/

universe u

namespace TopManifold

open AlgebraicTopology CategoryTheory Opposite Simplicial Set

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- A singular simplex of `M`, as a simplex of the singular set of the subspace `univ`, on which
the chains live. -/
noncomputable def simplexToUniv (k : ℕ) (σ : C(stdSimplex ℝ (Fin (k + 1)), M)) :
    (TopCat.toSSet.obj (TopCat.of ↥(univ : Set M))) _⦋k⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of ↥(univ : Set M)) (op ⦋k⦌)).symm
    (corestrict σ univ fun _ => mem_univ _)

/-- Every simplex of the subspace `univ` comes from exactly one simplex of `M`. -/
theorem bijective_simplexToUniv (k : ℕ) :
    Function.Bijective (simplexToUniv (M := M) k) := by
  refine (Equiv.bijective _).comp ⟨fun σ τ h => ?_, fun τ => ?_⟩
  · ext t
    exact congrArg (fun f : C(stdSimplex ℝ (Fin (k + 1)), ↥(univ : Set M)) => (f t).1) h
  · exact ⟨⟨fun t => (τ t).1, continuous_subtype_val.comp τ.continuous⟩, rfl⟩

/-- The coefficient function of a chain. -/
noncomputable def chainCoefficient (k : ℕ) (C : (singularChainComplexB ℝ (univ : Set M)).X k)
    (σ : C(stdSimplex ℝ (Fin (k + 1)), M)) : ℝ :=
  singularChainLinearEquivFinsupp ℝ (univ : Set M) k C (simplexToUniv k σ)

/-- A chain has only finitely many non-zero coefficients. -/
theorem finite_chainCoefficient_ne_zero (k : ℕ)
    (C : (singularChainComplexB ℝ (univ : Set M)).X k) :
    {σ | chainCoefficient k C σ ≠ 0}.Finite :=
  ((singularChainLinearEquivFinsupp ℝ (univ : Set M) k C).hasFiniteSupport).preimage
    (bijective_simplexToUniv k).1.injOn

/-- A chain is the sum of its coefficients times the simplices. -/
theorem finsum_chainCoefficient_smul (k : ℕ)
    (C : (singularChainComplexB ℝ (univ : Set M)).X k) :
    ∑ᶠ σ, chainCoefficient k C σ • singularChainComplexB.ofSimplex ℝ k
      (corestrict σ (univ : Set M) fun _ => mem_univ _) = C := by
  rw [finsum_eq_of_bijective (simplexToUniv k) (bijective_simplexToUniv k)
    (g := fun s => singularChainLinearEquivFinsupp ℝ (univ : Set M) k C s •
      singularChainComplexB.ofSimplex ℝ k
        (TopCat.toSSetObjEquiv (TopCat.of ↥(univ : Set M)) (op ⦋k⦌) s))
    (fun σ => by rw [simplexToUniv, Equiv.apply_symm_apply]; rfl),
    finsum_eq_sum_of_support_subset _
      (s := (singularChainLinearEquivFinsupp ℝ (univ : Set M) k C).support) fun s hs => ?_]
  · exact (singularChain_eq_sum_smul_ofSimplex ℝ k C).symm
  · exact Finsupp.mem_support_iff.2 fun h => hs (by simp only [h, zero_smul])

/-- The coefficients of a finite sum of simplices. -/
theorem chainCoefficient_finsum (k : ℕ) (c : C(stdSimplex ℝ (Fin (k + 1)), M) → ℝ)
    (hc : {σ | c σ ≠ 0}.Finite) :
    chainCoefficient k (∑ᶠ σ, c σ • singularChainComplexB.ofSimplex ℝ k
      (corestrict σ (univ : Set M) fun _ => mem_univ _)) = c := by
  classical
  funext τ
  rw [finsum_eq_sum_of_support_subset _ (s := hc.toFinset)
    fun σ hσ => hc.mem_toFinset.2 fun h => hσ (by simp only [h, zero_smul]),
    chainCoefficient, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, singularChainLinearEquivFinsupp_ofSimplex, Finsupp.smul_apply, smul_eq_mul]
  show ∑ σ ∈ hc.toFinset, c σ * Finsupp.single (simplexToUniv k σ) (1 : ℝ) (simplexToUniv k τ) = _
  simp only [Finsupp.single_apply, (bijective_simplexToUniv k).1.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', hc.mem_toFinset, mem_ofPred_eq]
  split_ifs with h
  · rfl
  · exact (not_not.1 h).symm

/-- The boundary of a chain has at each simplex the alternating sum of the coefficients of the
simplices with that face. -/
theorem chainCoefficient_d (C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1))
    (τ : C(stdSimplex ℝ (Fin (n + 1)), M)) :
    chainCoefficient n (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C) τ =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        ∑ᶠ σ ∈ ({σ | σ.comp (stdFace i) = τ} : Set C(stdSimplex ℝ (Fin (n + 2)), M)),
          chainCoefficient (n + 1) C σ := by
  classical
  let F := (finite_chainCoefficient_ne_zero (n + 1) C).toFinset
  have hF : ∀ σ, chainCoefficient (n + 1) C σ ≠ 0 → σ ∈ F := fun σ h =>
    (finite_chainCoefficient_ne_zero (n + 1) C).mem_toFinset.2 h
  conv_lhs => rw [← finsum_chainCoefficient_smul (n + 1) C,
    finsum_eq_sum_of_support_subset _ (s := F)
      fun σ hσ => hF σ fun h => hσ (by simp only [h, zero_smul])]
  have hR : ∀ i : Fin (n + 2),
      ∑ᶠ σ ∈ ({σ | σ.comp (stdFace i) = τ} : Set C(stdSimplex ℝ (Fin (n + 2)), M)),
          chainCoefficient (n + 1) C σ =
        ∑ σ ∈ F, if σ.comp (stdFace i) = τ then chainCoefficient (n + 1) C σ else 0 := by
    intro i
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := F) fun σ hσ =>
      hF σ (Set.indicator_apply_ne_zero.1 hσ).2]
    exact Finset.sum_congr rfl fun σ _ => by rw [indicator_apply]; rfl
  simp only [hR, Finset.mul_sum]
  rw [Finset.sum_comm, chainCoefficient, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, map_smul, singularChainComplexB.d_ofSimplex, Finsupp.smul_apply, map_sum,
    Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, singularChainLinearEquivFinsupp_ofSimplex, Finsupp.smul_apply, zsmul_eq_mul]
  show chainCoefficient (n + 1) C σ * (((-1 : ℤ) ^ (i : ℕ) : ℤ) *
    Finsupp.single (simplexToUniv n (σ.comp (stdFace i))) (1 : ℝ) (simplexToUniv n τ)) = _
  rw [Finsupp.single_apply, (bijective_simplexToUniv n).1.eq_iff]
  split_ifs <;> push_cast <;> ring

/-- At a point only the simplices through it matter. -/
theorem ofChain_finsum_through (x : M)
    (C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)) :
    relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1)
        (∑ᶠ σ ∈ ({σ | x ∈ range σ} : Set C(stdSimplex ℝ (Fin (n + 2)), M)),
          chainCoefficient (n + 1) C σ • singularChainComplexB.ofSimplex ℝ (n + 1)
            (corestrict σ univ fun _ => mem_univ _)) =
      relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C := by
  classical
  let F := (finite_chainCoefficient_ne_zero (n + 1) C).toFinset
  have hF : ∀ σ, chainCoefficient (n + 1) C σ ≠ 0 → σ ∈ F := fun σ h =>
    (finite_chainCoefficient_ne_zero (n + 1) C).mem_toFinset.2 h
  conv_rhs => rw [← finsum_chainCoefficient_smul (n + 1) C,
    finsum_eq_sum_of_support_subset _ (s := F)
      fun σ hσ => hF σ fun h => hσ (by simp only [h, zero_smul])]
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := F) fun σ hσ => hF σ fun h => hσ (by
    rw [indicator_apply]; split_ifs <;> simp [h])]
  unfold relativeHomology.ofChain
  congr 1
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [indicator_apply]
  split_ifs with h
  · rfl
  · rw [map_zero, map_smul, ← inclusionChainMap_ofSimplex ℝ univ {x}ᶜ (subset_univ _) (n + 1) σ
      (fun t ht => h ⟨t, ht⟩), toRelativeChainComplex_inclusionChainMap_apply, smul_zero]

/-- A cycle relative to the empty set has zero boundary. -/
theorem d_eq_zero_of_isCycleModulo_univ_compl {R : Type} [CommRing R]
    {C : (singularChainComplexB R (univ : Set M)).X (n + 1)}
    (hC : IsCycleModulo R univ (univ : Set M)ᶜ (subset_univ _) (n + 1) C) :
    ((singularChainComplexB R (univ : Set M)).d (n + 1) n).hom C = 0 := by
  have h1 := (isCycle_succ_iff R n _).1 hC
  have hcomm := congrArg (fun f => f.hom C)
    ((toRelativeChainComplex R (univ : Set M) univᶜ (subset_univ _)).comm (n + 1) n)
  have h2 : ((singularChainComplexB R (univ : Set M)).d (n + 1) n).hom C ∈
      LinearMap.ker ((toRelativeChainComplex R (univ : Set M) univᶜ (subset_univ _)).f n).hom :=
    LinearMap.mem_ker.2 (hcomm.symm.trans h1)
  rw [← range_inclusionChainMap_f] at h2
  obtain ⟨b, hb⟩ := h2
  have : IsEmpty ↥((univ : Set M)ᶜ) := by rw [compl_univ]; infer_instance
  have := ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularChainComplexFunctor_X_of_isEmpty (ModuleCat.of R (ULift.{u} R))
      (TopCat.of ↥((univ : Set M)ᶜ)) n)
  rw [← hb, Subsingleton.elim b 0, map_zero]

/-- The class of a cycle at a point is the restriction of its class along the whole space. -/
theorem restrict_ofChain_univ {R : Type} [CommRing R] (x : M) {k : ℕ}
    {C : (singularChainComplexB R (univ : Set M)).X k}
    (hC : IsCycleModulo R univ (univ : Set M)ᶜ (subset_univ _) k C) :
    (homologyAlong.restrict R (singleton_subset_iff.2 (mem_univ x)) k).hom
        (relativeHomology.ofChain R univ (univ : Set M)ᶜ (subset_univ _) k C) =
      relativeHomology.ofChain R univ {x}ᶜ (subset_univ _) k C := by
  unfold homologyAlong.restrict relativeHomology.ofChain
  refine (relativeHomology.map_cycleClass R (subset_univ _) k (ContinuousMap.id M)
    (subset_univ _) (mapsTo_univ _ _) _ _ hC).trans ?_
  rw [show restrictPair (ContinuousMap.id M) (mapsTo_univ _ _ :
    MapsTo (ContinuousMap.id M) univ univ) = ContinuousMap.id _ from rfl, singularChainMap_id]
  rfl

/-- A finite chain with zero boundary is a cycle modulo every subset. -/
theorem isCycleModulo_of_d_eq_zero {R : Type} [CommRing R] (B : Set M)
    {C : (singularChainComplexB R (univ : Set M)).X (n + 1)}
    (hC : ((singularChainComplexB R (univ : Set M)).d (n + 1) n).hom C = 0) :
    IsCycleModulo R univ B (subset_univ _) (n + 1) C :=
  isCycle_map R _ (n + 1) _ ((isCycle_succ_iff R n _).2 hC)

/-- The class of a cycle of a compact manifold is determined by its classes at the points. -/
theorem ofChain_univ_eq_of_forall_point [CompactSpace M] {R : Type} [CommRing R]
    (hM : IsTopologicalManifold (n + 1) M)
    {c c' : (singularChainComplexB R (univ : Set M)).X (n + 1)}
    (hc : IsCycleModulo R univ (univ : Set M)ᶜ (subset_univ _) (n + 1) c)
    (hc' : IsCycleModulo R univ (univ : Set M)ᶜ (subset_univ _) (n + 1) c')
    (h : ∀ x, relativeHomology.ofChain R univ {x}ᶜ (subset_univ _) (n + 1) c =
      relativeHomology.ofChain R univ {x}ᶜ (subset_univ _) (n + 1) c') :
    relativeHomology.ofChain R univ (univ : Set M)ᶜ (subset_univ _) (n + 1) c =
      relativeHomology.ofChain R univ (univ : Set M)ᶜ (subset_univ _) (n + 1) c' := by
  have := hM.2.1
  have hD := (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (n := n + 1)
    (fun y => by
      obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
      exact ⟨Φ.source, _, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩)
    (isCompact_univ (X := M))).2
  refine sub_eq_zero.1 (hD _ fun x _ => ?_)
  rw [map_sub, restrict_ofChain_univ x hc, restrict_ofChain_univ x hc', h x, sub_self]

/-- The class of the negative of a chain, a cycle or not, is the negative of its class. -/
theorem ofChain_neg {R : Type} [CommRing R] (A B : Set M) (h : B ⊆ A) (k : ℕ)
    (C : (singularChainComplexB R A).X k) :
    relativeHomology.ofChain R A B h k (-C) = -relativeHomology.ofChain R A B h k C := by
  unfold relativeHomology.ofChain
  rw [map_neg]
  by_cases hC : IsCycle R (relativeChainComplex R A B h) k
      (((toRelativeChainComplex R A B h).f k).hom C)
  · exact cycleClass_neg R k _ hC
  · rw [cycleClass_of_not_isCycle R k _ hC, cycleClass_of_not_isCycle R k _ fun h' => hC (by
      simpa using h'.neg R k)]
    exact neg_zero.symm

end TopManifold
