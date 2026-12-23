/-
An excision from three three-tori to two, one of which misses the tori.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusExample
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.InstantonFloer.CollarSurface
import Canon.Lemmas.InstantonFloer.SurfaceOrientation
import Canon.Lemmas.InstantonFloer.TransverseSurface
import Canon.Lemmas.Manifold.Orientation.Sum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A component away from the tori

The excision from two three-tori to one, with one further three-torus carried by the identity.
The further torus misses the tori and is crossed once by its circle, so it satisfies the
non-integral condition by a surface that meets `ω` once.
-/

noncomputable section

namespace FarTopology.Excision.TorusModel

open scoped Manifold ContDiff Topology
open Set Filter Topology
open InstantonWeb

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-- Three three-tori, two of them paired. -/
abbrev Triple : Type := Pair ⊕ Torus

/-- Three three-tori form a once differentiable manifold. -/
theorem isManifold_triple_one : IsManifold (𝓡 3) 1 Triple :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) 1 Pair _ _ Torus _ _ inferInstance inferInstance

/-- Three three-tori form a smooth manifold. -/
theorem isManifold_triple : IsManifold (𝓡 3) ∞ Triple :=
  @IsManifold.disjointUnion ℝ _ _ _ _ _ _ (𝓡 3) ∞ Pair _ _ Torus _ _ inferInstance inferInstance

attribute [local instance] isManifold_triple_one isManifold_triple

/-- A curve without ends in each of two manifolds gives one in their disjoint union. -/
theorem isLinkLocus_sum {A B : Type} [TopologicalSpace A] [ChartedSpace (Coord 3) A]
    [IsManifold (𝓡 3) ∞ A] [TopologicalSpace B] [ChartedSpace (Coord 3) B]
    [IsManifold (𝓡 3) ∞ B] {C : Set A} {C' : Set B}
    (hA : InstantonFloer.IsLinkLocus ∅ C) (hB : InstantonFloer.IsLinkLocus ∅ C') :
    InstantonFloer.IsLinkLocus (∅ : Set (A ⊕ B)) (Sum.inl '' C ∪ Sum.inr '' C') := by
  have hiff : ∀ z : A ⊕ B, z ∈ Sum.inl '' C ∪ Sum.inr '' C' ↔ Sum.elim (· ∈ C) (· ∈ C') z := by
    rintro (z | z) <;> simp
  refine ⟨(isClosedMap_inl _ hA.1).union (isClosedMap_inr _ hB.1), ?_,
    fun _ hy => absurd hy.2 (notMem_empty _)⟩
  have : Nonempty (Coord 3) := ⟨0⟩
  have key : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (Coord 3) S]
      [IsManifold (𝓡 3) ∞ S] (ι : S → A ⊕ B) (hι : IsOpenEmbedding ι),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι → ∀ (D : Set S),
      (∀ q, ι q ∈ Sum.inl '' C ∪ Sum.inr '' C' ↔ q ∈ D) →
      ∀ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S,
      (∀ y ∈ φ.source, y ∈ D ↔ φ y 1 = 0 ∧ φ y 2 = 0) → ∀ p ∈ φ.source,
      ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (A ⊕ B), ι p ∈ ψ.source ∧
        ∀ y ∈ ψ.source, y ∈ Sum.inl '' C ∪ Sum.inr '' C' ↔ ψ y 1 = 0 ∧ ψ y 2 = 0 := by
    intro S _ _ _ ι hι hld D hD φ hφ h p hp
    have : Nonempty S := ⟨p⟩
    have hsrc : ∀ q, ι q ∈ (φ.lift_openEmbedding hι).source ↔ q ∈ φ.source := fun q => by
      rw [OpenPartialHomeomorph.lift_openEmbedding_source]
      exact hι.injective.mem_set_image
    refine ⟨φ.lift_openEmbedding hι, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
      (hsrc p).2 hp, ?_⟩
    · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
      rintro _ ⟨q, hq, rfl⟩
      refine (ContMDiffAt.contMDiffWithinAt ?_)
      refine (hld q).contMDiffAt_comp_iff.1 ?_
      have he : ⇑(φ.lift_openEmbedding hι) ∘ ι = φ :=
        funext fun q => OpenPartialHomeomorph.lift_openEmbedding_apply φ hι
      rw [he]
      exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hq)
    · rw [OpenPartialHomeomorph.lift_openEmbedding_target]
      exact (hld.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ)).congr
        fun y _ => congrFun (OpenPartialHomeomorph.lift_openEmbedding_symm φ hι) y
    · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
      rintro _ ⟨q, hq, rfl⟩
      rw [hD, OpenPartialHomeomorph.lift_openEmbedding_apply]
      exact h q hq
  rintro y ⟨hy, -⟩
  rcases y with p | p
  · obtain ⟨φ, hφ, hp, h⟩ := hA.2.1 p ⟨(hiff _).1 hy, notMem_empty _⟩
    exact key A _ IsOpenEmbedding.inl (fun x => (isLocalDiffeomorphAt_comp_inl_iff (f := id)).2
      ((Diffeomorph.refl (𝓡 3) (A ⊕ B) ∞).isLocalDiffeomorph _)) C (fun q => hiff _) φ hφ h p hp
  · obtain ⟨φ, hφ, hp, h⟩ := hB.2.1 p ⟨(hiff _).1 hy, notMem_empty _⟩
    exact key B _ IsOpenEmbedding.inr (fun x => (isLocalDiffeomorphAt_comp_inr_iff (f := id)).2
      ((Diffeomorph.refl (𝓡 3) (A ⊕ B) ∞).isLocalDiffeomorph _)) C' (fun q => hiff _) φ hφ h p hp

/-- The two three-tori that are cut, and a third one, each with its circle. -/
abbrev tripleLink : TwistedLink where
  Y := Triple
  orientation := pairOrientation.sum orientation
  link := ∅
  curve := Sum.inl '' pairAxis ∪ Sum.inr '' axis
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_sum isLinkLocus_pairAxis isLinkLocus_axis

/-- The three-torus that results from the two, and the third one, each with its circle. -/
abbrev doubleLink : TwistedLink where
  Y := Pair
  orientation := orientation.sum orientation
  link := ∅
  curve := Sum.inl '' axis ∪ Sum.inr '' axis
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := isLinkLocus_sum isLinkLocus_axis isLinkLocus_axis

/-- Collars in one part of a disjoint union are collars of the union. -/
theorem isCollarPair_inl {X X' : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (h : IsCollarPair X F c) (e : X.Y → X'.Y)
    (he : IsOpenEmbedding e) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (ho : ∀ y, X.orientation.PreservesAt X'.orientation e y)
    (hK : ∀ y, e y ∈ X'.link ↔ y ∈ X.link) (hw : ∀ y, e y ∈ X'.curve ↔ y ∈ X.curve) :
    IsCollarPair X' F fun k p => e (c k p) := by
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.1 i
    refine ⟨he.comp h1, hs.comp h2, ?_, ?_, ?_⟩
    · intro q
      have hq : ContMDiff (𝓡 3) (𝓡 3) ∞ (c i ∘ torusCoord) :=
        h2.comp isLocalDiffeomorph_torusCoord.contMDiff
      obtain ⟨A, hA, hoA⟩ := ho (c i (torusCoord q))
      have hp := h3 q
      simp only [Manifold.frameSign] at hp
      split_ifs at hp with hb
      · obtain ⟨b, hb, hbo⟩ := hb
        refine frameSign_of_map hbo A A.finrank_eq hoA fun k => ?_
        show mfderiv (𝓡 3) (𝓡 3) (e ∘ (c i ∘ torusCoord)) q _ = _
        rw [mfderiv_comp q ((hs _).mdifferentiableAt (by simp))
          ((hq q).mdifferentiableAt (by simp))]
        exact ((hA _).trans (congrArg (mfderiv (𝓡 3) (𝓡 3) e (c i (torusCoord q)))
          (congrFun hb k))).symm
      · norm_num at hp
    · rw [disjoint_left]
      rintro _ ⟨q, rfl⟩ hq
      exact disjoint_left.1 h4 ⟨q, rfl⟩ ((hK _).1 hq)
    · rw [← h5]
      ext q
      exact hw _
  · rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
    exact disjoint_left.1 h.2 ⟨q, rfl⟩ ⟨q', he.injective hq⟩

/-- A point is off the tori of collars in the first part exactly when it is in the second part or
off the tori there. -/
theorem notMem_coreTori_inl_iff {A : Type} {c : Fin 2 → TorusLine → A} (y : A ⊕ Torus) :
    y ∉ coreTori (fun k p => (Sum.inl (c k p) : A ⊕ Torus)) ↔
      Sum.elim (fun a => a ∉ coreTori c) (fun _ => True) y := by
  rcases y with a | b <;> simp [coreTori]

/-- The excision from three three-tori to two, the identity on the third. -/
def awayExample : TorusExcision tripleLink doubleLink where
  feet := {(1, 1)}
  collar k p := Sum.inl (collar k p)
  collar' k p := Sum.inl (collar' k p)
  cut := Sum.map cut id
  uncut := Sum.map uncut id
  odd_feet := by simp
  isCollarPair := isCollarPair_inl (X' := tripleLink) isCollarPair_collar Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (notMem_empty _) (notMem_empty _)) fun y => by simp
  isCollarPair' := isCollarPair_inl (X' := doubleLink) isCollarPair_collar' Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (notMem_empty _) (notMem_empty _)) fun y => by simp
  contMDiffOn_cut := by
    rintro (y | y) hy
    · have hy' : y ∈ (coreTori collar)ᶜ := (notMem_coreTori_inl_iff (Sum.inl y)).1 hy
      obtain ⟨k, p, rfl⟩ := exists_copy y
      rw [mem_compl_iff, mem_coreTori_collar_iff] at hy'
      have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x => (Sum.inl (cut x) : Pair)) (copy k p) :=
        ContMDiffAt.comp _ (ContMDiff.inl (M' := Torus) _) (contMDiffAt_cut k hy')
      exact (Manifold.contMDiffAt_sum_inl_iff.2 h).contMDiffWithinAt
    · exact (Manifold.contMDiffAt_sum_inr_iff.2 (ContMDiff.inr _)).contMDiffWithinAt
  contMDiffOn_uncut := by
    rintro (y | y) hy
    · have hy' : y ∉ coreTori collar' := (notMem_coreTori_inl_iff (Sum.inl y)).1 hy
      have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun x => (Sum.inl (uncut x) : Triple)) y :=
        ContMDiffAt.comp _ (ContMDiff.inl (M' := Torus) _)
          (contMDiffAt_uncut (im_ne_zero_of_notMem hy'))
      exact (Manifold.contMDiffAt_sum_inl_iff.2 h).contMDiffWithinAt
    · exact (Manifold.contMDiffAt_sum_inr_iff.2 (ContMDiff.inr _)).contMDiffWithinAt
  mapsTo_cut := by
    rintro (y | y) hy
    · exact (notMem_coreTori_inl_iff _).2
        (torusExample.mapsTo_cut ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy))
    · exact (notMem_coreTori_inl_iff _).2 trivial
  mapsTo_uncut := by
    rintro (y | y) hy
    · exact (notMem_coreTori_inl_iff _).2
        (torusExample.mapsTo_uncut ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy))
    · exact (notMem_coreTori_inl_iff _).2 trivial
  uncut_cut := by
    rintro (y | y) hy
    · exact congrArg Sum.inl (torusExample.uncut_cut y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy))
    · rfl
  cut_uncut := by
    rintro (y | y) hy
    · exact congrArg Sum.inl (torusExample.cut_uncut y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy))
    · rfl
  preserves_cut := by
    rintro (y | y) hy
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ y).2
        (torusExample.preserves_cut y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ y).2
        (Manifold.Orientation.preservesAt_id _ y)
  preserves_uncut := by
    rintro (y | y) hy
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ y).2
        (torusExample.preserves_uncut y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ y).2
        (Manifold.Orientation.preservesAt_id _ y)
  cut_neg i p s hs := congrArg Sum.inl (torusExample.cut_neg i p s hs)
  cut_pos i p s hs := congrArg Sum.inl (torusExample.cut_pos i p s hs)
  image_link := image_empty _
  cut_mem_curve_iff := by
    rintro (y | y) hy
    · have h : cut y ∈ axis ↔ y ∈ pairAxis :=
        torusExample.cut_mem_curve_iff y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy)
      simpa using h
    · simp

/-- The third three-torus misses the tori. -/
theorem disjoint_connectedComponent_inr (p : Torus) :
    Disjoint (connectedComponent (Sum.inr p : Triple)) awayExample.tori := by
  have hsub : connectedComponent (Sum.inr p : Triple) ⊆ range Sum.inr :=
    IsClopen.connectedComponent_subset ⟨isClosed_range_inr, isOpen_range_inr⟩ ⟨p, rfl⟩
  rw [disjoint_left]
  intro y hy hT
  obtain ⟨q, rfl⟩ := hsub hy
  exact (notMem_coreTori_inl_iff (Sum.inr q)).2 trivial hT

/-- The three-torus is connected. -/
theorem preconnectedSpace_torus : PreconnectedSpace Torus := by
  refine ⟨?_⟩
  have h : range anglesHomeomorph = univ := anglesHomeomorph.surjective.range_eq
  rw [← h]
  exact isPreconnected_range anglesHomeomorph.continuous

/-- The components of the two three-tori that are cut meet the tori. -/
theorem not_disjoint_connectedComponent_inl (y : Pair) :
    ¬ Disjoint (connectedComponent (Sum.inl y : Triple)) awayExample.tori := fun hy => by
  obtain ⟨k, q, rfl⟩ := exists_copy y
  have hc : IsPreconnected (range fun t : Torus => (Sum.inl (copy k t) : Triple)) :=
    haveI := preconnectedSpace_torus
    isPreconnected_range (continuous_inl.comp (contMDiff_copy k).continuous)
  exact disjoint_left.1 hy (hc.subset_connectedComponent ⟨q, rfl⟩ ⟨mk 1 1 1, rfl⟩)
    (mem_iUnion.2 ⟨k, (1, 1), congrArg Sum.inl (by simp [collar, point, heightAngle])⟩)

/-- The third three-torus has a torus that meets an odd number of times, namely once, whatever
agrees there with the circle. -/
theorem exists_torus_inr (p : Torus) : ∃ S ⊆ connectedComponent (Sum.inr p : Triple),
    ∀ C : Set Triple, (∀ q, Sum.inr q ∈ C ↔ q ∈ axis) →
      ∃ G, InstantonFloer.IsTransverseSurface C S G ∧ Odd G.card := by
  have hc : IsPreconnected (range (Sum.inr : Torus → Triple)) :=
    haveI := preconnectedSpace_torus
    isPreconnected_range continuous_inr
  have hsub : range (Sum.inr : Torus → Triple) ⊆ connectedComponent (Sum.inr p : Triple) :=
    hc.subset_connectedComponent ⟨p, rfl⟩
  have hemb : IsOpenEmbedding fun q : TorusLine => (Sum.inr (collar' 0 q) : Triple) :=
    IsOpenEmbedding.inr.comp (isCollarPair_collar'.1 0).1
  obtain ⟨S, hS⟩ := InstantonFloer.exists_isTransverseSurface_of_collar hemb
    (fun τ => ⟨Prod.map (fun h => Circle.exp (heightAngle 2 (Complex.arg (τ.1 : ℂ)) h))
        (fun h => Circle.exp (heightAngle 2 (Complex.arg (τ.2 : ℂ)) h)) ∘
          Homeomorph.finTwoArrow ∘ EuclideanSpace.equiv (Fin 2) ℝ,
      ((isOpenEmbedding_heightAngle two_pos le_rfl _).prodMap
        (isOpenEmbedding_heightAngle two_pos le_rfl _)).comp
          (Homeomorph.finTwoArrow.isOpenEmbedding.comp
            (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isOpenEmbedding),
      0, Prod.ext (by simp [heightAngle, Circle.exp_arg])
        (by simp [heightAngle, Circle.exp_arg])⟩)
    (InstantonFloer.nonempty_rOrientation_of_homeomorph
      ((((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).prodCongr
        (AddCircle.homeomorphCircle one_ne_zero)).symm).trans Homeomorph.finTwoArrow.symm)
      InstantonFloer.nonempty_rOrientation_torus)
  have hout : Disjoint S (range (Sum.inr : Torus → Triple))ᶜ := by
    obtain ⟨G, hG, hcard⟩ := hS (range Sum.inr)ᶜ ∅ (by ext q; simp)
    refine disjoint_left.2 fun x hx hx' => ?_
    have hm := (hG.mem_iff ⟨x, hx⟩).2 hx'
    simp [Finset.card_eq_zero.1 hcard] at hm
  refine ⟨S, fun x hx => hsub (by_contra fun hx' => disjoint_left.1 hout hx hx'), fun C hC => ?_⟩
  obtain ⟨G, hG, hcard⟩ := hS C {(1, 1)} (by
    rw [← (isCollarPair_collar'.1 0).2.2.2.2]
    ext q
    exact hC _)
  exact ⟨G, hG, hcard ▸ odd_one⟩

/-- The non-integral condition holds, on the third three-torus by a torus crossed once. -/
theorem isNonIntegralAway_awayExample : awayExample.IsNonIntegralAway := by
  rintro (y | p) hy
  · exact absurd hy (not_disjoint_connectedComponent_inl y)
  · obtain ⟨S, hS, h⟩ := exists_torus_inr p
    exact ⟨S, hS, Or.inr ⟨disjoint_empty _, h _ fun q => by simp⟩⟩

end FarTopology.Excision.TorusModel

end
