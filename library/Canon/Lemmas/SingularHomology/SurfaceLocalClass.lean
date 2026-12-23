/-
The class of a connected surface at each of its points.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.SingularHomology.TorusLocalClass
import Canon.Lemmas.SingularHomology.ZeroSetClass
import Canon.Lemmas.TopManifold.Basic

/-!
# The fundamental class of a connected closed surface, locally

A class generating the local homology at one point of a connected surface generates it at every
point, and on a compact connected surface a class is determined by its image at one point.  So a
class carried by the whole surface generates the local homology everywhere.

## Main results

* `AlgebraicTopology.span_fromAbsolute_eq_top_of_preconnected`: spreading of generation.
* `AlgebraicTopology.IsSurfaceClass.span_toRelative_eq_top`: the class of a connected closed
  surface generates the local homology at each point.
-/

open CategoryTheory Set Topology

namespace AlgebraicTopology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [T2Space M]

/-- On a preconnected manifold, a class generating the local homology at one point generates it
at every point. -/
theorem span_fromAbsolute_eq_top_of_preconnected [PreconnectedSpace M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, x ∈ e.source) {i : ℕ}
    (β : (singularChainComplexB ℤ (univ : Set M)).homology i) {p : M}
    (hp : Submodule.span ℤ
      {(relativeHomology.fromAbsolute ℤ univ ({p}ᶜ : Set M) (subset_univ _) i).hom β} = ⊤)
    (q : M) :
    Submodule.span ℤ
      {(relativeHomology.fromAbsolute ℤ univ ({q}ᶜ : Set M) (subset_univ _) i).hom β} = ⊤ := by
  refine (PreconnectedSpace.isPreconnected_univ.induction₂' (fun a b => Submodule.span ℤ
      {(relativeHomology.fromAbsolute ℤ univ ({a}ᶜ : Set M) (subset_univ _) i).hom β} = ⊤ →
    Submodule.span ℤ
      {(relativeHomology.fromAbsolute ℤ univ ({b}ᶜ : Set M) (subset_univ _) i).hom β} = ⊤)
    (fun x _ => ?_) (fun _ _ _ _ _ _ hab hbc ha => hbc (hab ha)) (mem_univ p) (mem_univ q)) hp
  obtain ⟨e, he⟩ := hchart x
  obtain ⟨A, hA, -, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict ℤ e he
    (Filter.univ_mem (f := 𝓝 x))
  have key : ∀ y (hy : y ∈ A), Submodule.span ℤ
      {(relativeHomology.fromAbsolute ℤ univ Aᶜ (subset_univ _) i).hom β} = ⊤ ↔
      Submodule.span ℤ
        {(relativeHomology.fromAbsolute ℤ univ ({y}ᶜ : Set M) (subset_univ _) i).hom β} = ⊤ := by
    intro y hy
    have := hiso y hy i
    have h := congrArg (fun f => f.hom β) (relativeHomology.fromAbsolute_comp_map_id ℤ
      (subset_univ Aᶜ) (subset_univ ({y}ᶜ : Set M)) (mapsTo_id _)
      (fun _ hx => compl_subset_compl.2 (singleton_subset_iff.2 hy) hx) i)
    let L := (asIso (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) i)).toLinearEquiv
    have hL : L ((relativeHomology.fromAbsolute ℤ univ Aᶜ (subset_univ _) i).hom β) =
        (relativeHomology.fromAbsolute ℤ univ ({y}ᶜ : Set M) (subset_univ _) i).hom β := h
    have hmap : Submodule.map (L : _ →ₗ[ℤ] _) (Submodule.span ℤ
        {(relativeHomology.fromAbsolute ℤ univ Aᶜ (subset_univ _) i).hom β}) = Submodule.span ℤ
        {(relativeHomology.fromAbsolute ℤ univ ({y}ᶜ : Set M) (subset_univ _) i).hom β} := by
      rw [Submodule.map_span, image_singleton, LinearEquiv.coe_coe, hL]
    rw [← hmap, Submodule.map_eq_top_iff]
  refine nhdsWithin_le_nhds (Filter.mem_of_superset hA fun y hy => ?_)
  exact ⟨fun h => (key y hy).1 ((key x (mem_of_mem_nhds hA)).2 h),
    fun h => (key x (mem_of_mem_nhds hA)).1 ((key y hy).2 h)⟩

/-- **The class of a connected closed surface generates the local homology at each point.** -/
theorem IsSurfaceClass.span_toRelative_eq_top {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass (univ : Set X) α) (q : X) :
    Submodule.span ℤ {(ZeroSetChart.toRelative ℤ ({q}ᶜ : Set X) 2).hom α} = ⊤ := by
  have hT2 : T2Space X := by
    have := h.1
    exact (Homeomorph.Set.univ X).t2Space
  have : CompactSpace X := isCompact_univ_iff.1 h.isCompact
  have hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ e.source :=
    exists_planeChart_of_homeomorph (Homeomorph.Set.univ X) h.2.1
  have hY : ∀ y : X, ∃ (U : Set X) (φ : U → EuclideanHalfSpace 2),
      IsOpen U ∧ y ∈ U ∧ IsOpenEmbedding φ := fun y => by
    obtain ⟨e, he⟩ := hchart y
    let Φ := e.trans (EuclideanHalfSpace.expChart 2)
    exact ⟨Φ.source, Φ.source.domRestrict Φ, Φ.open_source, by simp [Φ, he],
      Φ.isOpenEmbedding_restrict⟩
  obtain ⟨p, β, hβ⟩ := h.exists_span_local
  have hall := span_fromAbsolute_eq_top_of_preconnected hchart β hβ
  let fU := HomologicalComplex.homologyMap (singularChainMap ℤ (ZeroSetChart.toUniv X)) 2
  let fX := HomologicalComplex.homologyMap (singularChainMap ℤ
    (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))) 2
  -- the class is a multiple of the generator, hence the generator up to sign
  obtain ⟨n, hn⟩ := (Submodule.span_singleton_eq_top_iff ℤ _).1 (hall q)
    ((ZeroSetChart.toRelative ℤ ({q}ᶜ : Set X) 2).hom α)
  let α' : (singularChainComplexB ℤ X).homology 2 := α
  have hzero : fU.hom α' = n • β := by
    refine sub_eq_zero.1 (eq_zero_of_fromAbsolute_compl_singleton_eq_zero ℤ hY q _ ?_)
    rw [map_sub, map_zsmul, sub_eq_zero]
    exact (hn.symm.trans (int_smul_eq_zsmul _ _ _))
  have hfX : fX.hom (fU.hom α') = α' := by
    have h1 : fU ≫ fX = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp,
        show (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X)).comp
          (ZeroSetChart.toUniv X) = ContinuousMap.id X from rfl, singularChainMap_id,
        HomologicalComplex.homologyMap_id]
    exact congrArg (fun f => f.hom α') h1
  have hα : α' = n • fX.hom β := by
    rw [← map_zsmul, ← hzero, hfX]
  rcases h.eq_one_or_eq_neg_one_of_univ (n := n) (β := fX.hom β) hα with rfl | rfl
  · rw [← (int_smul_eq_zsmul _ _ _).symm.trans hn, one_zsmul]
    exact hall q
  · rw [← (int_smul_eq_zsmul _ _ _).symm.trans hn, neg_one_zsmul, ← Set.neg_singleton,
      Submodule.span_neg]
    exact hall q

end AlgebraicTopology
