/-
Maps of pairs and the norm of relative homology classes.
-/
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.TopManifold.SimplicialVolume

/-!
# Maps of pairs and the norm of relative classes

* `AlgebraicTopology.relativeChainNorm_map_le`: a self-map of a pair does not increase the norm
  of a chain.
* `AlgebraicTopology.relativeHomology.gromovNorm_eq_zero_of_map_eq_add_self`: a real class which
  some self-map of the pair doubles has norm zero.
-/

open CategoryTheory Opposite Simplicial Set

namespace AlgebraicTopology

open Classical in
/-- A continuous map of pairs does not increase the relative norm of a chain. -/
theorem relativeChainNorm_map_le {X : Type} [TopologicalSpace X] (f : C(X, X)) {B : Set X}
    (hB : MapsTo f B B) (k : ℕ) (c : (singularChainComplexB ℝ (univ : Set X)).X k) :
    relativeChainNorm univ B k
        (((singularChainMap ℝ (restrictPair f (mapsTo_univ f univ))).f k).hom c) ≤
      relativeChainNorm univ B k c := by
  let φ := (TopCat.toSSet.map (TopCat.ofHom (restrictPair f (mapsTo_univ f univ)))).app (op ⦋k⦌)
  have key : singularChainLinearEquivFinsupp ℝ (univ : Set X) k
      (((singularChainMap ℝ (restrictPair f (mapsTo_univ f univ))).f k).hom c) =
      Finsupp.mapDomain φ (singularChainLinearEquivFinsupp ℝ (univ : Set X) k c) := by
    have e : (singularChainLinearEquivFinsupp ℝ (univ : Set X) k).toLinearMap.comp
          ((singularChainMap ℝ (restrictPair f (mapsTo_univ f univ))).f k).hom =
        (Finsupp.lmapDomain ℝ ℝ φ).comp
          (singularChainLinearEquivFinsupp ℝ (univ : Set X) k).toLinearMap := by
      refine singularChain_linearMap_ext ℝ fun σ => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
      erw [map_singularSimplexChain]
      rw [singularChainLinearEquivFinsupp_singularSimplexChain,
        singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.mapDomain_single]
    exact congrArg (fun g => g c) e
  unfold relativeChainNorm
  rw [key]
  let g : ∀ _ : (TopCat.toSSet.obj (TopCat.of (univ : Set X))) _⦋k⦌, ℝ → ℝ := fun σ r =>
    if ∀ t, ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋k⦌) σ t : (univ : Set X)) : X)
      ∈ B then 0 else |r|
  have hmem : ∀ σ, (∀ t, ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋k⦌) σ t :
      (univ : Set X)) : X) ∈ B) →
      ∀ t, ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋k⦌) (φ σ) t :
        (univ : Set X)) : X) ∈ B := fun σ h t => hB (h t)
  calc Finsupp.sum (Finsupp.mapDomain φ (singularChainLinearEquivFinsupp ℝ (univ : Set X) k c)) g
      ≤ (singularChainLinearEquivFinsupp ℝ (univ : Set X) k c).sum fun σ r => g (φ σ) r := by
        set s := singularChainLinearEquivFinsupp ℝ (univ : Set X) k c
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finsupp.mapDomain_support
          (fun y _ _ => by dsimp only [g]; split_ifs <;> positivity)) ?_
        rw [Finsupp.sum]
        refine le_trans ?_ (Finset.sum_fiberwise_of_maps_to
          (fun σ hσ => Finset.mem_image_of_mem (⇑(ConcreteCategory.hom φ)) hσ)
          (fun σ => g (φ σ) (s σ))).le
        refine Finset.sum_le_sum (fun y _ => ?_)
        have happ : Finsupp.mapDomain (⇑(ConcreteCategory.hom φ)) s y =
            ∑ σ ∈ s.support with φ σ = y, s σ := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun σ _ => by rw [Finsupp.single_apply]
        rw [happ, Finset.sum_congr rfl fun σ hσ => congrArg (fun w => g w (s σ))
          (Finset.mem_filter.1 hσ).2]
        dsimp only [g]
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => le_rfl
        · exact Finset.abs_sum_le_sum_abs (fun σ => s σ) _
    _ ≤ _ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        dsimp only [g]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact abs_nonneg _
        · exact absurd (hmem σ h2) h1
        · exact le_rfl

/-- **Norms and f.**  If a map of pairs doubles a real class, the class has norm zero. -/
theorem relativeHomology.gromovNorm_eq_zero_of_map_eq_add_self {X : Type} [TopologicalSpace X]
    (f : C(X, X)) {B : Set X} (hB : MapsTo f B B) {k : ℕ}
    {γ : relativeHomology ℝ (univ : Set X) B (subset_univ _) k}
    (hf : (relativeHomology.map ℝ f (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hB k).hom γ =
      γ + γ) :
    relativeHomology.gromovNorm univ B (subset_univ _) k γ = 0 := by
  unfold relativeHomology.gromovNorm
  set S := {r | ∃ c : (singularChainComplexB ℝ (univ : Set X)).X k,
    IsCycleModulo ℝ univ B (subset_univ _) k c ∧
    relativeHomology.ofChain ℝ univ B (subset_univ _) k c = γ ∧
    relativeChainNorm univ B k c = r}
  have hnn : ∀ r ∈ S, 0 ≤ r := by
    rintro r ⟨c, -, -, rfl⟩
    unfold relativeChainNorm
    exact Finset.sum_nonneg fun σ _ => by dsimp only; split_ifs <;> positivity
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sInf_empty]
  have hstep : ∀ r ∈ S, sInf S ≤ r / 2 := by
    rintro r ⟨c, hc, hcγ, rfl⟩
    let c' : (singularChainComplexB ℝ (univ : Set X)).X k :=
      ((singularChainMap ℝ (restrictPair f (mapsTo_univ f univ))).f k).hom c
    have hto : ((toRelativeChainComplex ℝ univ B (subset_univ _)).f k).hom c' =
        ((relativeChainMap ℝ f (subset_univ B) (subset_univ B)
          (mapsTo_univ _ _) hB).f k).hom
          (((toRelativeChainComplex ℝ univ B (subset_univ _)).f k).hom c) :=
      (congrArg (fun φ => (φ.f k).hom c) (toRelativeChainComplex_relativeChainMap ℝ f
        (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hB)).symm
    have hc' : IsCycleModulo ℝ univ B (subset_univ _) k c' := by
      unfold IsCycleModulo
      rw [hto]
      exact isCycle_map ℝ _ k _ hc
    have hγ' : relativeHomology.ofChain ℝ univ B (subset_univ _) k c' = γ + γ := by
      unfold relativeHomology.ofChain
      rw [hto, ← homologyMap_cycleClass ℝ _ k _ hc]
      rw [← hf, ← hcγ]
      rfl
    refine csInf_le ⟨0, hnn⟩ ⟨(1 / 2 : ℝ) • c', ?_, ?_, rfl⟩ |>.trans ?_
    · unfold IsCycleModulo
      rw [map_smul]
      exact hc'.smul ℝ k _
    · unfold relativeHomology.ofChain at hγ' ⊢
      rw [map_smul]
      refine (cycleClass_smul ℝ k _ _ hc').trans ((congrArg _ hγ').trans ?_)
      refine (smul_add (1 / 2 : ℝ) γ γ).trans ((add_smul (1 / 2 : ℝ) (1 / 2) γ).symm.trans ?_)
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact one_smul ℝ γ
    · have hle := relativeChainNorm_map_le f hB k c
      have hhalf : relativeChainNorm univ B k ((1 / 2 : ℝ) • c') =
          1 / 2 * relativeChainNorm univ B k c' := by
        classical
        unfold relativeChainNorm
        rw [map_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
        refine Finsupp.sum_congr fun σ _ => ?_
        split_ifs
        · rw [mul_zero]
        · rw [smul_eq_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      rw [hhalf]
      linarith
  have h1 : sInf S ≤ sInf S / 2 := by
    have : ∀ r ∈ S, 2 * sInf S ≤ r := fun r hr => by linarith [hstep r hr]
    linarith [le_csInf hS this]
  linarith [le_csInf hS hnn]

end AlgebraicTopology
