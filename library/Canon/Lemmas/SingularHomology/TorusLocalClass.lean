/-
A class of the torus which generates the local homology at every point.
-/
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.SingularHomology.TorusClass
import Canon.Lemmas.TopManifold.RelativeFundamentalClass

/-!
# The fundamental class of the torus, locally

A class of a triangulation of the torus generates the local homology at an interior point of a
triangle.  The translations of the torus are homotopic to the identity, so it generates the local
homology at every point.

## Main results

* `AlgebraicTopology.exists_torus_span_local`: the class and its restrictions.
-/

open CategoryTheory Set

universe u

namespace AlgebraicTopology

/-- A class carried by a closed surface which is the whole space generates the local homology at
some point. -/
theorem IsSurfaceClass.exists_span_local {X : Type u} [TopologicalSpace X] [Nonempty X]
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass (univ : Set X) α) :
    ∃ (p : X) (β : (singularChainComplexB ℤ (univ : Set X)).homology 2), Submodule.span ℤ
      {(relativeHomology.fromAbsolute ℤ univ ({p}ᶜ : Set X) (subset_univ _) 2).hom β} = ⊤ := by
  obtain ⟨hT2, -, k, σ, ε, hemb, hS, hint, -, z, hz, hα⟩ := h
  have : T2Space X := (Homeomorph.Set.univ X).t2Space
  obtain ⟨b, hb, hloc⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{u} 1
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨i₀, -⟩ := Set.mem_iUnion.1 (hS ▸ Set.mem_univ x₀ : x₀ ∈ ⋃ i, Set.range (σ i))
  have hp : ∀ j, j ≠ i₀ → σ i₀ b ∉ Set.range (σ j) := fun j hj hmem =>
    Set.disjoint_left.1 (hint i₀ j (Ne.symm hj)) ⟨b, hb, rfl⟩ hmem
  have hnhds : Set.range (σ i₀) ∈ nhds (σ i₀ b) := by
    refine Filter.mem_of_superset (((Set.toFinite {j | j ≠ i₀}).isClosed_biUnion fun j _ =>
      (isCompact_range (σ j).continuous).isClosed).isOpen_compl.mem_nhds ?_) ?_
    · simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      exact fun j hj => hp j hj
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hS ▸ Set.mem_univ y : y ∈ ⋃ i, Set.range (σ i))
      by_cases hji : j = i₀
      · exact hji ▸ hj
      · exact absurd (Set.mem_iUnion₂.2 ⟨j, hji, hj⟩) hy
  have hface : ∀ a x, σ i₀ (stdFace a x) ≠ σ i₀ b := fun a x hx =>
    hb a ((congrArg (fun y : stdSimplex ℝ (Fin 3) => y a) ((hemb i₀).injective hx)).symm.trans
      (stdFace_apply_self a x))
  obtain ⟨hc, -⟩ := cycleClass_iCycles (singularChainComplexB ℤ X) 2 z
  rw [hz] at hc
  refine ⟨σ i₀ b, (HomologicalComplex.homologyMap (singularChainMap ℤ
    (corestrict (ContinuousMap.id X) Set.univ fun _ => Set.mem_univ _)) 2).hom
      (cycleClass ℤ (singularChainComplexB ℤ X) 2
        (∑ i, ((ε i : ℤˣ) : ℤ) • singularChainComplexB.ofSimplex ℤ 2 (σ i))), ?_⟩
  rw [relativeHomology.fromAbsolute_cycleClass_sum_ofSimplex σ (fun i => ((ε i : ℤˣ) : ℤ))
    hc i₀ (σ i₀ b) hface hp]
  have hgen := hloc (σ i₀) (hemb i₀) hnhds
  have htop : Submodule.span ℤ {relativeHomology.ofSimplex ℤ univ ({σ i₀ b}ᶜ : Set X)
      (subset_univ _) 2 (σ i₀)} = ⊤ := by
    rw [Submodule.span_singleton_eq_top_iff]
    intro v
    obtain ⟨r, hr⟩ := hgen.2 v
    exact ⟨r, (int_smul_eq_zsmul _ _ _).trans hr⟩
  rcases Int.units_eq_one_or (ε i₀) with h | h <;>
    simp only [h, Units.val_neg, Units.val_one, one_zsmul, neg_one_zsmul]
  · exact htop
  · rw [← Set.neg_singleton, Submodule.span_neg]
    exact htop

/-- **The torus has a class generating the local homology at every point.** -/
theorem exists_torus_span_local :
    ∃ β : (singularChainComplexB ℤ (univ : Set (Circle × Circle))).homology 2,
      ∀ q : Circle × Circle, Submodule.span ℤ
        {(relativeHomology.fromAbsolute ℤ univ ({q}ᶜ : Set (Circle × Circle))
          (subset_univ _) 2).hom β} = ⊤ := by
  obtain ⟨α, -, hα⟩ := exists_isSurfaceClass_torus
  obtain ⟨p, β, hβ⟩ := IsSurfaceClass.exists_span_local hα
  refine ⟨β, fun q => ?_⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (q * p⁻¹).1
  obtain ⟨b, hb⟩ := Circle.exp_surjective (q * p⁻¹).2
  let τ : C(Circle × Circle, Circle × Circle) := ⟨fun x => q * p⁻¹ * x, continuous_const_mul _⟩
  let τ' : C(Circle × Circle, Circle × Circle) := ⟨fun x => p * q⁻¹ * x, continuous_const_mul _⟩
  have hτ : MapsTo τ ({p}ᶜ : Set _) ({q}ᶜ : Set _) := fun x hx h => hx <| by
    have : q * p⁻¹ * x = q * p⁻¹ * p := by rw [inv_mul_cancel_right]; exact h
    exact mul_left_cancel this
  have hτ' : MapsTo τ' ({q}ᶜ : Set _) ({p}ᶜ : Set _) := fun x hx h => hx <| by
    have : p * q⁻¹ * x = p * q⁻¹ * q := by rw [inv_mul_cancel_right]; exact h
    exact mul_left_cancel this
  have hiso : IsIso (relativeHomology.map ℤ τ (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
      hτ 2) := by
    refine ⟨relativeHomology.map ℤ τ' (subset_univ _) (subset_univ _) (mapsTo_univ _ _) hτ' 2,
      ?_, ?_⟩
    · rw [← relativeHomology.map_comp]
      exact (relativeHomology.map_congr ℤ (g := ContinuousMap.id _)
        (ContinuousMap.ext fun x => show p * q⁻¹ * (q * p⁻¹ * x) = x by group) _ _ _ _
        (mapsTo_univ _ _) (mapsTo_id _) 2).trans (relativeHomology.map_id ℤ _ _ _ 2)
    · rw [← relativeHomology.map_comp]
      exact (relativeHomology.map_congr ℤ (g := ContinuousMap.id _)
        (ContinuousMap.ext fun x => show q * p⁻¹ * (p * q⁻¹ * x) = x by group) _ _ _ _
        (mapsTo_univ _ _) (mapsTo_id _) 2).trans (relativeHomology.map_id ℤ _ _ _ 2)
  -- the translation is homotopic to the identity
  have hhom : HomologicalComplex.homologyMap (singularChainMap ℤ
      (restrictPair τ (mapsTo_univ τ (univ : Set (Circle × Circle))))) 2 = 𝟙 _ := by
    have h := singularHomologyFunctor_map_eq_of_homotopic (C := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (f := TopCat.ofHom (restrictPair τ (mapsTo_univ τ (univ : Set (Circle × Circle)))))
      (g := 𝟙 (TopCat.of ↥(univ : Set (Circle × Circle)))) ⟨{
        toFun := fun t => ⟨(Circle.exp ((1 - (t.1 : ℝ)) * a), Circle.exp ((1 - (t.1 : ℝ)) * b)) *
          t.2.1, mem_univ _⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Subtype.ext (by simp [τ, ha, hb, restrictPair]; rfl)
        map_one_left := fun x => Subtype.ext (by simp) }⟩
    exact h.trans (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map_id _)
  have e := congrArg (fun φ => φ.hom β) (relativeHomology.fromAbsolute_naturality ℤ τ
    (subset_univ ({p}ᶜ : Set (Circle × Circle))) (subset_univ ({q}ᶜ : Set _))
    (mapsTo_univ _ _) hτ 2)
  rw [hhom] at e
  rw [← show _ = (relativeHomology.fromAbsolute ℤ univ ({q}ᶜ : Set (Circle × Circle))
    (subset_univ _) 2).hom β from e]
  exact LinearMap.span_singleton_apply_eq_top
    (relativeHomology.map ℤ τ (subset_univ ({p}ᶜ : Set _)) (subset_univ ({q}ᶜ : Set _))
      (mapsTo_univ _ _) hτ 2).hom (ConcreteCategory.bijective_of_isIso _).2 hβ

end AlgebraicTopology
