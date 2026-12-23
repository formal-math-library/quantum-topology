/-
A class carried by a closed surface generates the local homology at every point.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.SurfaceClassPieces
import Canon.Lemmas.SingularHomology.TorusLocalClass
import Canon.Lemmas.SingularHomology.ZeroSetClass

/-!
# The class of a surface in the local homology

Let a closed surface carry a class.  Its images in the local homology at the points are
restrictions of one class on each neighbourhood, and local homology along a small disc maps
isomorphically to that at each of its points, so the points at which the image is a generator form
a clopen set.  It holds an interior point of every triangle, hence every triangle.

## Main results

* `AlgebraicTopology.IsSurfaceClass.span_toRelative`: the class of a surface that is the whole
  space.
* `AlgebraicTopology.IsSurfaceClass.exists_class`: the class of a surface inside a space comes from
  a class of the surface with this property.
-/

open CategoryTheory Set Topology

noncomputable section

namespace AlgebraicTopology

variable {T : Type} [TopologicalSpace T]

/-- The class carried by a surface which is the whole space generates the local homology at an
interior point of each triangle. -/
theorem IsSurfaceClass.exists_span_toRelative
    {α : (singularChainComplexB ℤ T).homology 2}
    (h : IsSurfaceClass (univ : Set T) α) (q : T) :
    ∃ (K : Set T) (p : T), IsPreconnected K ∧ q ∈ K ∧ p ∈ K ∧
      Submodule.span ℤ {(ZeroSetChart.toRelative ℤ ({p}ᶜ : Set T) 2).hom α} = ⊤ := by
  obtain ⟨hT2, -, k, σ, ε, hemb, hS, hint, -, z, hz, hα⟩ := h
  have : T2Space T := (Homeomorph.Set.univ T).t2Space
  obtain ⟨b, hb, hloc⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{0} 1
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hS ▸ mem_univ q : q ∈ ⋃ i, range (σ i))
  have hp : ∀ j, j ≠ i₀ → σ i₀ b ∉ range (σ j) := fun j hj hmem =>
    disjoint_left.1 (hint i₀ j (Ne.symm hj)) ⟨b, hb, rfl⟩ hmem
  have hnhds : range (σ i₀) ∈ 𝓝 (σ i₀ b) := by
    refine Filter.mem_of_superset (((Set.toFinite {j | j ≠ i₀}).isClosed_biUnion fun j _ =>
      (isCompact_range (σ j).continuous).isClosed).isOpen_compl.mem_nhds ?_) ?_
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj => hp j hj
    · intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hS ▸ mem_univ y : y ∈ ⋃ i, range (σ i))
      by_cases hji : j = i₀
      · exact hji ▸ hj
      · exact absurd (mem_iUnion₂.2 ⟨j, hji, hj⟩) hy
  have hface : ∀ a x, σ i₀ (stdFace a x) ≠ σ i₀ b := fun a x hx =>
    hb a ((congrArg (fun y : stdSimplex ℝ (Fin 3) => y a) ((hemb i₀).injective hx)).symm.trans
      (stdFace_apply_self a x))
  obtain ⟨hc, hcl⟩ := cycleClass_iCycles (singularChainComplexB ℤ T) 2 z
  rw [hz] at hc hcl
  refine ⟨range (σ i₀), σ i₀ b, isPreconnected_range (σ i₀).continuous, hi₀, mem_range_self b, ?_⟩
  have e : (ZeroSetChart.toRelative ℤ ({σ i₀ b}ᶜ : Set T) 2).hom α = ((ε i₀ : ℤˣ) : ℤ) •
      relativeHomology.ofSimplex ℤ univ ({σ i₀ b}ᶜ : Set T) (subset_univ _) 2 (σ i₀) := by
    rw [← hα, ← hcl]
    exact relativeHomology.fromAbsolute_cycleClass_sum_ofSimplex σ (fun i => ((ε i : ℤˣ) : ℤ))
      hc i₀ (σ i₀ b) hface hp
  have htop : Submodule.span ℤ {relativeHomology.ofSimplex ℤ univ ({σ i₀ b}ᶜ : Set T)
      (subset_univ _) 2 (σ i₀)} = ⊤ := by
    rw [Submodule.span_singleton_eq_top_iff]
    intro v
    obtain ⟨r, hr⟩ := (hloc (σ i₀) (hemb i₀) hnhds).2 v
    exact ⟨r, (int_smul_eq_zsmul _ _ _).trans hr⟩
  rw [e]
  rcases Int.units_eq_one_or (ε i₀) with hε | hε <;>
    simp only [hε, Units.val_neg, Units.val_one, one_zsmul, neg_one_zsmul]
  · exact htop
  · rw [← Set.neg_singleton, Submodule.span_neg]
    exact htop

/-- **The class carried by a surface which is the whole space generates the local homology at
every point.** -/
theorem IsSurfaceClass.span_toRelative
    {α : (singularChainComplexB ℤ T).homology 2}
    (h : IsSurfaceClass (univ : Set T) α) (q : T) :
    Submodule.span ℤ {(ZeroSetChart.toRelative ℤ ({q}ᶜ : Set T) 2).hom α} = ⊤ := by
  have : T2Space T :=
    have := h.1
    (Homeomorph.Set.univ T).t2Space
  have hchart := exists_planeChart_of_homeomorph (Homeomorph.Set.univ T) h.2.1
  let G : Set T := {x | Submodule.span ℤ
    {(ZeroSetChart.toRelative ℤ ({x}ᶜ : Set T) 2).hom α} = ⊤}
  have hloc : ∀ x : T, ∀ᶠ y in 𝓝 x, (y ∈ G ↔ x ∈ G) := by
    intro x
    obtain ⟨e, hx⟩ := hchart x
    obtain ⟨A, hA, -, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict ℤ e hx
      (Filter.univ_mem (f := 𝓝 x))
    have key : ∀ y (hy : y ∈ A), y ∈ G ↔
        Submodule.span ℤ {(ZeroSetChart.toRelative ℤ (Aᶜ : Set T) 2).hom α} = ⊤ := by
      intro y hy
      have := hiso y hy 2
      have e1 : ZeroSetChart.toRelative ℤ (Aᶜ : Set T) 2 ≫
          homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 2 =
            ZeroSetChart.toRelative ℤ ({y}ᶜ : Set T) 2 := by
        refine (ZeroSetChart.toRelative_naturality ℤ (ContinuousMap.id T) Aᶜ {y}ᶜ
          (fun _ hz => compl_subset_compl.2 (singleton_subset_iff.2 hy) hz) 2).trans ?_
        rw [singularChainMap_id, HomologicalComplex.homologyMap_id, Category.id_comp]
      show Submodule.span ℤ _ = ⊤ ↔ _
      rw [← e1, ModuleCat.hom_comp]
      have hb := ConcreteCategory.bijective_of_isIso
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 2)
      refine Iff.trans (Eq.to_iff (congrArg₂ Eq ?_ (Submodule.map_top (homologyAlong.restrict ℤ
        (singleton_subset_iff.2 hy) 2).hom |>.trans (LinearMap.range_eq_top.2 hb.2)).symm))
        (Submodule.map_injective_of_injective hb.1).eq_iff
      rw [Submodule.map_span, image_singleton]
      rfl
    filter_upwards [hA] with y hy
    rw [key y hy, key x (mem_of_mem_nhds hA)]
  have hopen : IsOpen G := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hloc x] with y hy
    exact hy.2 hx
  have hclosed : IsClosed G := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hloc x] with y hy
    exact fun h' => hx (hy.1 h')
  obtain ⟨K, p, hK, hq, hpK, hp⟩ := h.exists_span_toRelative q
  exact hK.subset_isClopen ⟨hclosed, hopen⟩ ⟨p, hpK, hp⟩ hq

/-- **A class carried by a surface in a space is the image of a class of the surface that
generates the local homology at each of its points.** -/
theorem IsSurfaceClass.exists_class {X : Type} [TopologicalSpace X] {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass S α) :
    ∃ γ : (singularChainComplexB ℤ S).homology 2,
      (HomologicalComplex.homologyMap (singularChainMap ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X))) 2).hom γ = α ∧
      ∀ q : S, Submodule.span ℤ {(ZeroSetChart.toRelative ℤ ({q}ᶜ : Set S) 2).hom γ} = ⊤ := by
  obtain ⟨γ, hγ, hsum⟩ := h.exists_sum_of_partition (κ := Unit) (fun _ => univ)
    (fun _ => isOpen_univ) (fun i j hij => absurd (Subsingleton.elim i j) hij) (iUnion_const _)
  let f : C((univ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf := (hγ ()).map f IsEmbedding.subtypeVal
  rw [image_univ, show range f = univ from Subtype.range_val] at hf
  refine ⟨_, ?_, fun q => hf.span_toRelative q⟩
  rw [hsum, Fintype.sum_unique]
  exact congrArg (fun φ => φ.hom (γ ())) ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map_comp (TopCat.ofHom f)
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)))).symm)

end AlgebraicTopology
