import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentShapes
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Orientable and irreducible 3-manifolds under disjoint union
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]

/-- A chart of an open piece of a space as a chart of the space. -/
def pushforwardChart {i : X → M} (hi : IsOpenEmbedding i) [Nonempty X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
  (hi.toOpenPartialHomeomorph i).symm.trans e

theorem pushforwardChart_source {i : X → M} (hi : IsOpenEmbedding i) [Nonempty X]
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) :
    (pushforwardChart hi e).source = i '' e.source := by
  ext m
  simp only [pushforwardChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    rw [hi.toOpenPartialHomeomorph_left_inv] at h
    exact ⟨x, h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, by rwa [hi.toOpenPartialHomeomorph_left_inv]⟩

theorem isOrientableManifold_sum [Nonempty X] [Nonempty Y] (hX : IsOrientableManifold 3 X)
    (hY : IsOrientableManifold 3 Y) (hXb : manifoldInterior 3 X = univ)
    (hYb : manifoldInterior 3 Y = univ) : IsOrientableManifold 3 (X ⊕ Y) := by
  have := hX.1.t2Space
  have := hY.1.t2Space
  have := hX.1.secondCountable
  have := hY.1.secondCountable
  obtain ⟨A, hA, hA'⟩ := hX.2
  obtain ⟨B, hB, hB'⟩ := hY.2
  have il : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := .inl
  have ir : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := .inr
  have hcov : ∀ z : X ⊕ Y, ∃ e ∈ pushforwardChart il '' A ∪
      pushforwardChart ir '' B, z ∈ e.source := by
    rintro (x | y)
    · obtain ⟨e, he, hx⟩ := hA x (hXb ▸ mem_univ x)
      exact ⟨_, .inl ⟨e, he, rfl⟩, pushforwardChart_source il e ▸ ⟨x, hx, rfl⟩⟩
    · obtain ⟨e, he, hy⟩ := hB y (hYb ▸ mem_univ y)
      exact ⟨_, .inr ⟨e, he, rfl⟩, pushforwardChart_source ir e ▸ ⟨y, hy, rfl⟩⟩
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (eq_univ_of_forall fun z =>
    let ⟨e, _, he⟩ := hcov z; ⟨e, he⟩), _, fun z _ => hcov z, ?_⟩
  rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) _ (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩) z hz <;>
    rw [pushforwardChart_source, pushforwardChart_source] at hz <;>
    obtain ⟨⟨x, hx, rfl⟩, x', hx', hxx⟩ := hz
  · obtain rfl := Sum.inl_injective hxx
    convert hA' e he e' he' x' ⟨hx, hx'⟩ using 2
    · ext v : 1
      simp [pushforwardChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    · simp [pushforwardChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  · cases hxx
  · cases hxx
  · obtain rfl := Sum.inr_injective hxx
    convert hB' e he e' he' x' ⟨hx, hx'⟩ using 2
    · ext v : 1
      simp [pushforwardChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    · simp [pushforwardChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- A sphere with a collar inside an irreducible open piece of a space bounds a ball in the
space. -/
theorem boundsBall_of_collar_subset_range {i : X → M} (hi : IsOpenEmbedding i)
    (hX : IsIrreducible X) {S : Set M} (g : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c)
    (hc₀ : ∀ x : S, c (x, ⟨0, by simp⟩) = x) (hr : range c ⊆ range i) : BoundsBall S := by
  let S' : Set X := i ⁻¹' S
  have hS' : i '' S' = S :=
    image_preimage_eq_of_subset fun x hx => hr ⟨(⟨x, hx⟩, ⟨0, by simp⟩), hc₀ _⟩
  let j : S' ≃ₜ S := (hi.isEmbedding.homeomorphImage S').trans (Homeomorph.setCongr hS')
  have hj : ∀ x : S', (j x : M) = i x := fun _ => rfl
  choose c' hc' using fun q : S' × Ioo (-1 : ℝ) 1 => hr (mem_range_self (j q.1, q.2))
  have hcomp : i ∘ c' = c ∘ (j.prodCongr (Homeomorph.refl _)) := funext hc'
  have h2 : IsTwoSided S' := by
    refine ⟨c', IsOpenEmbedding.of_comp c' hi ?_, fun x => hi.injective ?_⟩
    · rw [hcomp]
      exact hc.comp (Homeomorph.isOpenEmbedding _)
    · rw [hc']
      exact (hc₀ (j x)).trans (hj x)
  obtain ⟨f, hf, hfS⟩ := hX.2 S' ⟨j.trans g⟩ h2
  exact ⟨i ∘ f, hi.isEmbedding.comp hf, by rw [image_comp, hfS, hS']⟩

theorem boundsBall_of_subset_range {i : X → M} (hi : IsOpenEmbedding i) (hc : IsClosed (range i))
    (hX : IsIrreducible X) {S : Set M} (hS : S ⊆ range i)
    (g : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (h : IsTwoSided S) :
    BoundsBall S := by
  obtain ⟨g⟩ := g
  obtain ⟨c, hc', hc₀⟩ := h
  refine boundsBall_of_collar_subset_range hi hX g hc' hc₀ ?_
  rintro _ ⟨⟨s, t⟩, rfl⟩
  have hcn : Continuous fun u : Ioo (-1 : ℝ) 1 => c (s, u) :=
    hc'.continuous.comp (Continuous.prodMk_right s)
  have hp : IsPreconnected (range fun u : Ioo (-1 : ℝ) 1 => c (s, u)) := by
    have : PreconnectedSpace (Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
    exact isPreconnected_range hcn
  exact hp.subset_isClopen ⟨hc, hi.isOpen_range⟩
    ⟨_, ⟨⟨0, by simp⟩, rfl⟩, (hc₀ s).symm ▸ hS s.2⟩ ⟨t, rfl⟩

/-- The 3-sphere is irreducible. -/
theorem isIrreducible_threeSphere :
    IsIrreducible (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    manifoldInterior_eq_univ_of_chartedSpace, fun S hg hS => ?_⟩
  obtain ⟨g⟩ := hg
  obtain ⟨c, hc, hc₀⟩ := hS
  -- the collar misses a point, since it is not compact
  obtain ⟨p, hp⟩ : ∃ p, p ∉ range c := by
    by_contra! h
    let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hcomp : CompactSpace (S × Ioo (-1 : ℝ) 1) :=
      (hc.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr (eq_univ_of_forall h)).trans
        (Homeomorph.Set.univ _))).symm.compactSpace
    have : Nonempty S := ⟨g.symm u⟩
    have hIoo : IsCompact (Ioo (-1 : ℝ) 1) := by
      have hrange := isCompact_range (continuous_subtype_val.comp (continuous_snd :
          Continuous fun q : S × Ioo (-1 : ℝ) 1 => q.2))
      rwa [range_comp, Prod.range_snd, image_univ, Subtype.range_coe] at hrange
    have := hIoo.isClosed.closure_subset_iff.2 subset_rfl
    rw [closure_Ioo (by norm_num)] at this
    exact absurd (this (right_mem_Icc.2 (by norm_num))).2 (lt_irrefl _)
  let e := stereographic' 3 p
  have ht : e.target = univ := stereographic'_target p
  have hi : IsOpenEmbedding e.symm :=
    e.symm.to_isOpenEmbedding (by rw [e.symm_source, ht])
  refine boundsBall_of_collar_subset_range hi isIrreducible_euclideanSpace g hc hc₀ ?_
  rintro x hx
  have hxs : x ∈ e.source := by
    rw [stereographic'_source]
    rintro rfl
    exact hp hx
  exact ⟨e x, e.left_inv hxs⟩

theorem isIrreducible_sum (hX : IsIrreducible X) (hY : IsIrreducible Y)
    (h : IsTopologicalManifoldWithBoundary 3 (X ⊕ Y)) : IsIrreducible (X ⊕ Y) := by
  refine ⟨h, fun S g hS => ?_⟩
  have hp : IsPreconnected S := by
    have : PreconnectedSpace S := by
      have := preconnectedSpace_sphere_three
      exact g.some.symm.surjective.denseRange.preconnectedSpace g.some.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact (g.some.symm (Classical.arbitrary _)).2.elim
  · rcases z with x | y
    · exact boundsBall_of_subset_range IsOpenEmbedding.inl isClosed_range_inl hX
        (hp.subset_isClopen ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨_, hz, x, rfl⟩) g hS
    · exact boundsBall_of_subset_range IsOpenEmbedding.inr isClosed_range_inr hY
        (hp.subset_isClopen ⟨isClosed_range_inr, isOpen_range_inr⟩ ⟨_, hz, y, rfl⟩) g hS

end Canon
