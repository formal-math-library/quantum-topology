/-
Chains modulo a subset along continuous maps.
-/
import Canon.Lemmas.SingularHomology.Bounded.Duality
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Chains modulo a subset along continuous maps

A continuous map of pairs carries a chain that is a cycle modulo a subset to one whose class is
the image class, and does not increase the relative norm of a real chain.

## Main results

* `Manifold3.GromovThurston.ofChain_pushUniv`: the class of the image chain.
* `Manifold3.GromovThurston.relativeChainNorm_pushUniv_le`: the norm does not increase.
* `Manifold3.GromovThurston.ofChain_changeCoeff`: change of coefficients on classes of chains.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp Opposite Simplicial Set SingularSubdivision

universe u v w

namespace Manifold3.GromovThurston

variable {R : Type v} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {B : Set X} {B' : Set Y} {k : ℕ}

variable (R) in
/-- The map of chains of whole spaces induced by a continuous map. -/
def pushUniv (f : C(X, Y)) (k : ℕ) :
    (singularChainComplexB R (univ : Set X)).X k →ₗ[R]
      (singularChainComplexB R (univ : Set Y)).X k :=
  ((singularChainMap R (restrictPair f (mapsTo_univ f univ))).f k).hom

/-- The relative chain of an image chain. -/
theorem toRelativeChainComplex_pushUniv (f : C(X, Y)) (hf : MapsTo f B B')
    (c : (singularChainComplexB R (univ : Set X)).X k) :
    ((toRelativeChainComplex R univ B' (subset_univ _)).f k).hom (pushUniv R f k c) =
      ((relativeChainMap R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf).f k).hom
        (((toRelativeChainComplex R univ B (subset_univ _)).f k).hom c) :=
  (congrArg (fun φ => (φ.f k).hom c) (toRelativeChainComplex_relativeChainMap R f
    (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf)).symm

/-- A map of pairs carries cycles modulo `B` to cycles modulo `B'`. -/
theorem isCycleModulo_pushUniv (f : C(X, Y)) (hf : MapsTo f B B')
    {c : (singularChainComplexB R (univ : Set X)).X k}
    (hc : IsCycleModulo R univ B (subset_univ _) k c) :
    IsCycleModulo R univ B' (subset_univ _) k (pushUniv R f k c) := by
  unfold IsCycleModulo
  rw [toRelativeChainComplex_pushUniv f hf]
  exact isCycle_map R _ k _ hc

/-- The class of an image chain is the image of the class. -/
theorem ofChain_pushUniv (f : C(X, Y)) (hf : MapsTo f B B')
    {c : (singularChainComplexB R (univ : Set X)).X k}
    (hc : IsCycleModulo R univ B (subset_univ _) k c) :
    relativeHomology.ofChain R univ B' (subset_univ _) k (pushUniv R f k c) =
      (relativeHomology.map R f (subset_univ B) (subset_univ B') (mapsTo_univ _ _) hf k).hom
        (relativeHomology.ofChain R univ B (subset_univ _) k c) := by
  unfold relativeHomology.ofChain
  rw [toRelativeChainComplex_pushUniv f hf, ← homologyMap_cycleClass R _ k _ hc]
  rfl

/-- A larger subset: the same chain, and the image class. -/
theorem isCycleModulo_mono {B₂ : Set X} (h : B ⊆ B₂)
    {c : (singularChainComplexB R (univ : Set X)).X k}
    (hc : IsCycleModulo R univ B (subset_univ _) k c) :
    IsCycleModulo R univ B₂ (subset_univ _) k c ∧
      relativeHomology.ofChain R univ B₂ (subset_univ _) k c =
        (relativeHomology.map R (ContinuousMap.id X) (subset_univ B) (subset_univ B₂)
          (mapsTo_univ _ _) (fun _ hx => h hx) k).hom
          (relativeHomology.ofChain R univ B (subset_univ _) k c) := by
  have hid : pushUniv R (ContinuousMap.id X) k c = c := by
    rw [pushUniv, restrictPair_id, singularChainMap_id]
    rfl
  have h1 := isCycleModulo_pushUniv (B' := B₂) (ContinuousMap.id X) (fun _ hx => h hx) hc
  have h2 := ofChain_pushUniv (B' := B₂) (ContinuousMap.id X) (fun _ hx => h hx) hc
  rw [hid] at h1 h2
  exact ⟨h1, h2⟩

/-- Every class is the class of a chain of the space. -/
theorem exists_ofChain_eq (z : relativeHomology R (univ : Set X) B (subset_univ _) k) :
    ∃ c, IsCycleModulo R univ B (subset_univ _) k c ∧
      relativeHomology.ofChain R univ B (subset_univ _) k c = z :=
  relativeHomology.exists_cycleClass_toRelativeChainComplex (subset_univ _) R z

/-- Change of coefficients keeps cycles modulo a subset. -/
theorem isCycleModulo_changeCoeff {S : Type w} [CommRing S] (ρ : R →+* S)
    {c : (singularChainComplexB R (univ : Set X)).X k}
    (hc : IsCycleModulo R univ B (subset_univ _) k c) :
    IsCycleModulo S univ B (subset_univ _) k
      (singularChainComplexB.changeCoeff ρ (univ : Set X) k c) := by
  have h := IsCycle.map_addMonoidHom
    (θ := fun n => relativeChainComplex.changeCoeff ρ univ B (subset_univ B) n)
    (fun n x => relativeChainComplex.changeCoeff_d _ _ x) hc
  rw [relativeChainComplex.changeCoeff_toRelativeChainComplex] at h
  exact h

/-- The class of a chain with changed coefficients. -/
theorem ofChain_changeCoeff {S : Type w} [CommRing S] (ρ : R →+* S)
    {c : (singularChainComplexB R (univ : Set X)).X k}
    (hc : IsCycleModulo R univ B (subset_univ _) k c) :
    relativeHomology.ofChain S univ B (subset_univ _) k
        (singularChainComplexB.changeCoeff ρ (univ : Set X) k c) =
      relativeHomology.changeCoeff ρ univ B (subset_univ _) k
        (relativeHomology.ofChain R univ B (subset_univ _) k c) :=
  (relativeHomology.changeCoeff_cycleClass ρ (subset_univ _) c hc).symm

/-- The norm of one simplex is `1` unless it lies in the subset. -/
theorem relativeChainNorm_ofSimplex [∀ s : C(Splx k, (univ : Set X)), Decidable (∀ t, (s t : X) ∈ B)]
    (s : C(Splx k, (univ : Set X))) :
    relativeChainNorm univ B k (singularChainComplexB.ofSimplex ℝ k s) =
      if ∀ t, (s t : X) ∈ B then 0 else 1 := by
  classical
  unfold relativeChainNorm
  rw [singularChainLinearEquivFinsupp_ofSimplex, Finsupp.sum_single_index (by simp),
    Equiv.apply_symm_apply]
  split_ifs <;> simp

/-- A map of pairs does not increase the relative norm. -/
theorem relativeChainNorm_pushUniv_le (f : C(X, Y)) (hf : MapsTo f B B')
    (c : (singularChainComplexB ℝ (univ : Set X)).X k) :
    relativeChainNorm univ B' k (pushUniv ℝ f k c) ≤ relativeChainNorm univ B k c := by
  classical
  set e := singularChainLinearEquivFinsupp ℝ (univ : Set X) k with he
  let s := fun σ => TopCat.toSSetObjEquiv (TopCat.of (univ : Set X)) (op ⦋k⦌) σ
  have hsum : c = ∑ σ ∈ (e c).support, (e c) σ • singularChainComplexB.ofSimplex ℝ k (s σ) := by
    refine e.injective ?_
    rw [map_sum]
    simp_rw [map_smul, he, singularChainLinearEquivFinsupp_ofSimplex, s, Equiv.symm_apply_apply,
      smul_single_one]
    exact (Finsupp.sum_single _).symm
  conv_lhs => rw [hsum, map_sum]
  refine (Finset.le_sum_of_subadditive _ ?_ relativeChainNorm_add_le _ _).trans ?_
  · exact le_of_eq (by simpa using relativeChainNorm_smul (X := Y) (B := B') (k := k) 0 0)
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [map_smul, relativeChainNorm_smul, pushUniv, singularChainComplexB.map_ofSimplex,
    relativeChainNorm_ofSimplex]
  show _ ≤ if ∀ t, ((s σ t : (univ : Set X)) : X) ∈ B then 0 else |(e c) σ|
  by_cases h : ∀ t, ((s σ t : (univ : Set X)) : X) ∈ B
  · rw [if_pos h]
    split_ifs with h'
    · rw [mul_zero]
    · exact absurd (fun t => hf (h t)) h'
  · rw [if_neg h]
    split_ifs
    · rw [mul_zero]
      exact abs_nonneg _
    · rw [mul_one]

end Manifold3.GromovThurston
