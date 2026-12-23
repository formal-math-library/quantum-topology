/-
Real chains read by their coefficients, for the simplicial volume of an open manifold.
-/
import Canon.Lemmas.TopManifold.ChainCoefficient
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Chains

/-!
# Real chains by their coefficients

The chains carried by a subset, the norm as the sum of the absolute values of the coefficients,
and the bounds that linear operators on simplices give.

## Main definitions

* `Manifold3.OpenVolume.simplexTerm`: the real chain of one simplex.
* `Manifold3.OpenVolume.chainsOn`: the chains carried by a subset.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Opposite Simplicial Set SingularSubdivision TopManifold
open Manifold3.GromovThurston

universe u

namespace Manifold3.OpenVolume

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {k n : ℕ} {A B : Set M}

/-- The real chain of one singular simplex. -/
def simplexTerm (σ : C(Splx k, M)) : (singularChainComplexB ℝ (univ : Set M)).X k :=
  singularChainComplexB.ofSimplex ℝ k (corestrict σ univ fun _ => mem_univ _)

/-- The real chains carried by a subset. -/
def chainsOn (A : Set M) (k : ℕ) : Submodule ℝ ((singularChainComplexB ℝ (univ : Set M)).X k) :=
  LinearMap.range ((inclusionChainMap ℝ univ A (subset_univ A)).f k).hom

/-- A simplex in a subset is carried by it. -/
theorem simplexTerm_mem {σ : C(Splx k, M)} (h : range σ ⊆ A) : simplexTerm σ ∈ chainsOn A k :=
  ⟨_, inclusionChainMap_ofSimplex ℝ univ A (subset_univ A) k σ fun t => h ⟨t, rfl⟩⟩

/-- A chain is the sum of its coefficients times its simplices, over any finite set that holds
its support. -/
theorem eq_sum_simplexTerm (C : (singularChainComplexB ℝ (univ : Set M)).X k)
    {F : Finset C(Splx k, M)} (hF : ∀ σ, chainCoefficient k C σ ≠ 0 → σ ∈ F) :
    C = ∑ σ ∈ F, chainCoefficient k C σ • simplexTerm σ := by
  conv_lhs => rw [← finsum_chainCoefficient_smul k C]
  exact finsum_eq_sum_of_support_subset _ fun σ hσ =>
    hF σ fun h => hσ (by simp only [h, zero_smul])

/-- The coefficients of a chain carried by a subset live on the simplices in it. -/
theorem range_subset_of_mem {C : (singularChainComplexB ℝ (univ : Set M)).X k}
    (hC : C ∈ chainsOn A k) {σ : C(Splx k, M)} (hσ : chainCoefficient k C σ ≠ 0) :
    range σ ⊆ A := by
  obtain ⟨b, rfl⟩ := hC
  rintro _ ⟨t, rfl⟩
  have h := forall_mem_of_mem_support_inclusionChainMap ℝ k univ A (subset_univ A) b
    (simplexToUniv k σ) (Finsupp.mem_support_iff.2 hσ) t
  rw [simplexToUniv, Equiv.apply_symm_apply] at h
  exact h

/-- A chain whose coefficients live on the simplices in a subset is carried by it. -/
theorem mem_chainsOn {C : (singularChainComplexB ℝ (univ : Set M)).X k}
    (h : ∀ σ, chainCoefficient k C σ ≠ 0 → range σ ⊆ A) : C ∈ chainsOn A k := by
  rw [eq_sum_simplexTerm C (F := (finite_chainCoefficient_ne_zero k C).toFinset)
    fun σ hσ => (finite_chainCoefficient_ne_zero k C).mem_toFinset.2 hσ]
  exact Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _
    (simplexTerm_mem (h σ ((finite_chainCoefficient_ne_zero k C).mem_toFinset.1 hσ)))

/-- The chains carried by a smaller subset are carried by a larger one. -/
theorem chainsOn_mono (h : A ⊆ B) : chainsOn A k ≤ chainsOn B k := fun _ hC =>
  mem_chainsOn fun _ hσ => (range_subset_of_mem hC hσ).trans h

/-- The boundary of a chain carried by a subset is carried by it. -/
theorem d_mem {C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)}
    (hC : C ∈ chainsOn A (n + 1)) :
    ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C ∈ chainsOn A n := by
  obtain ⟨b, rfl⟩ := hC
  exact ⟨((singularChainComplexB ℝ A).d (n + 1) n).hom b, congrArg (fun φ => φ.hom b)
    ((inclusionChainMap ℝ univ A (subset_univ A)).comm (n + 1) n).symm⟩

/-- A chain is a cycle modulo a subset exactly when its boundary is carried by it. -/
theorem isCycleModulo_iff {C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)} :
    IsCycleModulo ℝ univ A (subset_univ A) (n + 1) C ↔
      ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C ∈ chainsOn A n := by
  have e : ((toRelativeChainComplex ℝ univ A (subset_univ A)).f n).hom
      (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C) =
      ((relativeChainComplex ℝ univ A (subset_univ A)).d (n + 1) n).hom
        (((toRelativeChainComplex ℝ univ A (subset_univ A)).f (n + 1)).hom C) :=
    congrArg (fun φ => φ.hom C)
      ((toRelativeChainComplex ℝ univ A (subset_univ A)).comm (n + 1) n).symm
  unfold chainsOn IsCycleModulo
  rw [range_inclusionChainMap_f, LinearMap.mem_ker, e]
  exact isCycle_succ_iff ℝ n _

/-- The image of one simplex. -/
theorem pushUniv_simplexTerm (f : C(M, N)) (σ : C(Splx k, M)) :
    pushUniv ℝ f k (simplexTerm σ) = simplexTerm (f.comp σ) :=
  singularChainComplexB.map_ofSimplex ℝ _ _

/-- Images commute with boundaries. -/
theorem pushUniv_d (f : C(M, N)) (C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)) :
    pushUniv ℝ f n (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C) =
      ((singularChainComplexB ℝ (univ : Set N)).d (n + 1) n).hom (pushUniv ℝ f (n + 1) C) :=
  congrArg (fun φ => φ.hom C)
    ((singularChainMap ℝ (restrictPair f (mapsTo_univ f univ))).comm (n + 1) n).symm

/-- A map carries the chains of a subset to the chains of its image. -/
theorem pushUniv_mem {f : C(M, N)} {A' : Set N} (hf : MapsTo f A A')
    {C : (singularChainComplexB ℝ (univ : Set M)).X k} (hC : C ∈ chainsOn A k) :
    pushUniv ℝ f k C ∈ chainsOn A' k := by
  rw [eq_sum_simplexTerm C (F := (finite_chainCoefficient_ne_zero k C).toFinset)
    fun σ hσ => (finite_chainCoefficient_ne_zero k C).mem_toFinset.2 hσ, map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [map_smul, pushUniv_simplexTerm]
  exact Submodule.smul_mem _ _ (simplexTerm_mem (range_subset_iff.2 fun t => hf
    (range_subset_of_mem hC ((finite_chainCoefficient_ne_zero k C).mem_toFinset.1 hσ) ⟨t, rfl⟩)))

/-- The relative norm is the sum of the absolute values of the coefficients off the subset. -/
theorem relativeChainNorm_eq_sum (C : (singularChainComplexB ℝ (univ : Set M)).X k)
    {F : Finset C(Splx k, M)} (hF : ∀ σ, chainCoefficient k C σ ≠ 0 → σ ∈ F)
    [DecidablePred fun σ : C(Splx k, M) => range σ ⊆ A] :
    relativeChainNorm univ A k C =
      ∑ σ ∈ F, if range σ ⊆ A then 0 else |chainCoefficient k C σ| := by
  classical
  unfold relativeChainNorm
  rw [Finsupp.sum_of_support_subset _ (s := F.image (simplexToUniv k)) (fun s hs => ?_) _
    (fun s _ => by simp), Finset.sum_image (bijective_simplexToUniv k).1.injOn]
  · refine Finset.sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
    simp only [simplexToUniv, Equiv.apply_symm_apply, range_subset_iff]
    rfl
  · obtain ⟨σ, rfl⟩ := (bijective_simplexToUniv k).2 s
    exact Finset.mem_image_of_mem _ (hF σ (Finsupp.mem_support_iff.1 hs))

/-- The absolute norm is the sum of the absolute values of the coefficients. -/
theorem chainNorm_eq_sum (C : (singularChainComplexB ℝ (univ : Set M)).X k)
    {F : Finset C(Splx k, M)} (hF : ∀ σ, chainCoefficient k C σ ≠ 0 → σ ∈ F) :
    relativeChainNorm univ ∅ k C = ∑ σ ∈ F, |chainCoefficient k C σ| := by
  classical
  rw [relativeChainNorm_eq_sum C hF]
  exact Finset.sum_congr rfl fun σ _ => if_neg fun h => h (mem_range_self (stdSimplex.vertex 0))

/-- Any finitely many coefficients are bounded by the norm. -/
theorem sum_abs_le_chainNorm (C : (singularChainComplexB ℝ (univ : Set M)).X k)
    (F : Finset C(Splx k, M)) :
    ∑ σ ∈ F, |chainCoefficient k C σ| ≤ relativeChainNorm univ ∅ k C := by
  classical
  rw [chainNorm_eq_sum C (F := F ∪ (finite_chainCoefficient_ne_zero k C).toFinset) fun σ hσ =>
    Finset.mem_union_right _ ((finite_chainCoefficient_ne_zero k C).mem_toFinset.2 hσ)]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => abs_nonneg _

/-- The norm of zero. -/
theorem relativeChainNorm_zero :
    relativeChainNorm univ A k (0 : (singularChainComplexB ℝ (univ : Set M)).X k) = 0 := by
  simp [relativeChainNorm]

/-- The norm of a finite sum. -/
theorem relativeChainNorm_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → (singularChainComplexB ℝ (univ : Set M)).X k) :
    relativeChainNorm univ A k (∑ i ∈ s, f i) ≤ ∑ i ∈ s, relativeChainNorm univ A k (f i) :=
  Finset.le_sum_of_subadditive _ (le_of_eq relativeChainNorm_zero) relativeChainNorm_add_le s f

/-- The norm of a sign times a chain. -/
theorem relativeChainNorm_neg_one_pow_zsmul (i : ℕ)
    (C : (singularChainComplexB ℝ (univ : Set M)).X k) :
    relativeChainNorm univ A k ((-1 : ℤ) ^ i • C) = relativeChainNorm univ A k C := by
  rw [← Int.cast_smul_eq_zsmul ℝ, relativeChainNorm_smul]
  simp [abs_pow]

/-- The norm of the negative of a chain. -/
theorem relativeChainNorm_neg (C : (singularChainComplexB ℝ (univ : Set M)).X k) :
    relativeChainNorm univ A k (-C) = relativeChainNorm univ A k C := by
  rw [← neg_one_smul ℝ C, relativeChainNorm_smul]
  simp

/-- A simplex has norm at most one. -/
theorem chainNorm_simplexTerm_le (σ : C(Splx k, M)) :
    relativeChainNorm univ ∅ k (simplexTerm σ) ≤ 1 :=
  relativeChainNorm_ofSimplex_le σ

/-- A map does not increase the norm. -/
theorem chainNorm_pushUniv_le (f : C(M, N)) (C : (singularChainComplexB ℝ (univ : Set M)).X k) :
    relativeChainNorm univ ∅ k (pushUniv ℝ f k C) ≤ relativeChainNorm univ ∅ k C :=
  relativeChainNorm_pushUniv_le f (mapsTo_empty f ∅) C

/-- A linear operator that is bounded by `K` on the simplices of a chain is bounded by `K` times
its norm on it. -/
theorem chainNorm_map_le {m : ℕ}
    (L : (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ]
      (singularChainComplexB ℝ (univ : Set N)).X m)
    (C : (singularChainComplexB ℝ (univ : Set M)).X k) {K : ℝ}
    (hK : ∀ σ, chainCoefficient k C σ ≠ 0 → relativeChainNorm univ ∅ m (L (simplexTerm σ)) ≤ K) :
    relativeChainNorm univ ∅ m (L C) ≤ K * relativeChainNorm univ ∅ k C := by
  classical
  set F := (finite_chainCoefficient_ne_zero k C).toFinset
  have hF : ∀ σ, chainCoefficient k C σ ≠ 0 → σ ∈ F := fun σ hσ =>
    (finite_chainCoefficient_ne_zero k C).mem_toFinset.2 hσ
  conv_lhs => rw [eq_sum_simplexTerm C hF, map_sum]
  rw [chainNorm_eq_sum C hF, Finset.mul_sum]
  refine (relativeChainNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ hσ => ?_)
  rw [map_smul, relativeChainNorm_smul, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK σ ((finite_chainCoefficient_ne_zero k C).mem_toFinset.1 hσ))
    (abs_nonneg _)

/-- The boundary of one simplex. -/
theorem d_simplexTerm (σ : C(Splx (n + 1), M)) :
    ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom (simplexTerm σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexTerm (σ.comp (stdFace i)) := by
  rw [simplexTerm, singularChainComplexB.d_ofSimplex]
  rfl

/-- Two linear maps on chains agree if they agree on the simplices. -/
theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ] V}
    (h : ∀ σ : C(Splx k, M), f (simplexTerm σ) = g (simplexTerm σ)) : f = g :=
  LinearMap.ext fun C => by
    rw [eq_sum_simplexTerm C (F := (finite_chainCoefficient_ne_zero k C).toFinset)
      fun σ hσ => (finite_chainCoefficient_ne_zero k C).mem_toFinset.2 hσ]
    simp only [map_sum, map_smul, h]

/-- Every function on simplices extends to a linear map on chains. -/
theorem exists_linearMap {V : Type u} [AddCommGroup V] [Module ℝ V] (w : C(Splx k, M) → V) :
    ∃ φ : (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ] V,
      ∀ σ, φ (simplexTerm σ) = w σ := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_ofSimplex ℝ k fun s : C(Splx k, ↥(univ : Set M)) =>
    w ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(univ : Set M), M)).comp s)
  exact ⟨φ, fun σ => hφ _⟩

end Manifold3.OpenVolume
