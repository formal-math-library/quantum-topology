/-
Tests for punctured surface bundles over the circle.
-/
import Canon.Manifold3.PuncturedSurfaceBundle
import Canon.Lemmas.CircleFibration.MappingTorus
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.TopManifold.Closed
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for punctured surface bundles over the circle

* A space is such a bundle exactly when it is homeomorphic to the mapping torus of a homeomorphism
  of a closed connected surface without finitely many, at least one, points.
* Examples: `S¹ × ℝ²`, the circle times the once punctured sphere, and the circle times a
  punctured torus.
* Non-examples: no compact space, in particular not the three-torus, not the empty space, no
  space with a nonempty compact open part, and not the circle times a punctured circle.
-/

namespace Manifold3.PuncturedSurfaceBundleSanity

open Bundle Topology TopManifold

universe u

variable {N : Type u} [TopologicalSpace N]

/-- The mapping torus of a homeomorphism of a punctured surface is such a bundle. -/
theorem isPuncturedSurfaceBundle_mappingTorus {F X : Type u} [TopologicalSpace F]
    [TopologicalSpace X] (P : Finset F) (hF : IsClosedManifold 2 F) (hc : ConnectedSpace F)
    (hP : P.Nonempty) (q : X ≃ₜ ↥(↑P : Set F)ᶜ) (φ : X ≃ₜ X) :
    IsPuncturedSurfaceBundle (MappingTorusB φ) := by
  refine ⟨MappingTorusB.proj φ, F, inferInstance, P, hF, hc, hP, fun b => ?_⟩
  obtain ⟨e, he⟩ := (MappingTorusB.isPresentation_mk φ).exists_trivialization
    (fun a => MappingTorusB.proj_mk φ a.1 a.2) b
  exact ⟨e.transFiberHomeomorph q, he⟩

/-- Being such a bundle is invariant under homeomorphisms. -/
theorem IsPuncturedSurfaceBundle.of_homeomorph {N' : Type u} [TopologicalSpace N'] (e : N ≃ₜ N')
    (h : IsPuncturedSurfaceBundle N) : IsPuncturedSurfaceBundle N' := by
  obtain ⟨f, F, _, P, hF, hc, hP, hf⟩ := h
  refine ⟨f.comp ⟨e.symm, e.symm.continuous⟩, F, inferInstance, P, hF, hc, hP, fun b => ?_⟩
  obtain ⟨t, ht⟩ := hf b
  exact ⟨{ toOpenPartialHomeomorph := e.symm.toOpenPartialHomeomorph.trans t.toOpenPartialHomeomorph
           baseSet := t.baseSet
           open_baseSet := t.open_baseSet
           source_eq := by ext x; simp [t.source_eq]
           target_eq := by ext x; simp [t.target_eq]
           proj_toFun := fun x hx => by
             have hx' : e.symm x ∈ t.source := by simpa using hx
             exact t.coe_fst hx' }, ht⟩

/-- A closed surface is infinite. -/
theorem infinite_of_isClosedManifold {F : Type u} [TopologicalSpace F] [Nonempty F]
    (hF : IsClosedManifold 2 F) : Infinite F := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := hF.t2Space
  exact absurd (IsClosedManifold.dim_unique hF
    (isClosedManifold_zero_iff.2 ⟨h, inferInstance⟩)) (by norm_num)

/-- A punctured surface has a point. -/
theorem nonempty_punctured {F : Type u} [TopologicalSpace F] [Nonempty F] (P : Finset F)
    (hF : IsClosedManifold 2 F) : Nonempty ↥(↑P : Set F)ᶜ := by
  have := infinite_of_isClosedManifold hF
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset P
  exact ⟨⟨x, by simpa using hx⟩⟩

/-- A space is such a bundle exactly when it is homeomorphic to the mapping torus of a
homeomorphism of a punctured surface. -/
theorem isPuncturedSurfaceBundle_iff_mappingTorus :
    IsPuncturedSurfaceBundle N ↔ ∃ (F X : Type u) (_ : TopologicalSpace F)
      (_ : TopologicalSpace X) (P : Finset F) (φ : X ≃ₜ X),
      IsClosedManifold 2 F ∧ ConnectedSpace F ∧ P.Nonempty ∧ Nonempty (X ≃ₜ ↥(↑P : Set F)ᶜ) ∧
        Nonempty (MappingTorusB φ ≃ₜ N) := by
  constructor
  · rintro ⟨f, F, _, P, hF, hc, hP, hf⟩
    have hf' : ∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet := fun b => by
      obtain ⟨e, he⟩ := hf b
      obtain ⟨e', he'⟩ := e.exists_preimage_singleton he
      exact ⟨e', he' ▸ he⟩
    obtain ⟨e, he⟩ := hf 1
    have : Nonempty F := hc.toNonempty
    obtain ⟨x⟩ := nonempty_punctured P hF
    let x₀ : N := ((e.preimageSingletonHomeomorph he).symm x : N)
    obtain ⟨t, ht⟩ := hf (f x₀)
    obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f hf' x₀
    obtain ⟨g, -⟩ := MappingTorusB.exists_homeomorph_comp_mk hΦ.isPresentation
    exact ⟨F, f ⁻¹' {f x₀}, inferInstance, inferInstance, P, h, hF, hc, hP,
      ⟨t.preimageSingletonHomeomorph ht⟩, ⟨g⟩⟩
  · rintro ⟨F, X, _, _, P, φ, hF, hc, hP, ⟨q⟩, ⟨g⟩⟩
    exact IsPuncturedSurfaceBundle.of_homeomorph g
      (isPuncturedSurfaceBundle_mappingTorus P hF hc hP q φ)

/-- The circle times a punctured surface is such a bundle. -/
theorem isPuncturedSurfaceBundle_circle_prod {F : Type} [TopologicalSpace F] (P : Finset F)
    (hF : IsClosedManifold 2 F) (hc : ConnectedSpace F) (hP : P.Nonempty) :
    IsPuncturedSurfaceBundle (Circle × ↥(↑P : Set F)ᶜ) := by
  refine ⟨ContinuousMap.fst, F, inferInstance, P, hF, hc, hP, fun b => ?_⟩
  obtain ⟨e, he⟩ := Trivialization.exists_of_homeomorph
    (proj := (Prod.fst : Circle × ↥(↑P : Set F)ᶜ → Circle)) (Homeomorph.refl _) fun _ => rfl
  exact ⟨e, he ▸ Set.mem_univ b⟩

/-- The circle times the once punctured torus is such a bundle. -/
theorem isPuncturedSurfaceBundle_circle_prod_torus :
    IsPuncturedSurfaceBundle
      (Circle × ↥(↑({((1 : Circle), (1 : Circle))} : Finset (Circle × Circle)) :
        Set (Circle × Circle))ᶜ) :=
  isPuncturedSurfaceBundle_circle_prod _ isClosedManifold_torus inferInstance
    (Finset.singleton_nonempty _)

/-- `S¹ × ℝ²` is such a bundle, the fibre being the once punctured sphere. -/
theorem isPuncturedSurfaceBundle_circle_prod_plane :
    IsPuncturedSurfaceBundle (Circle × EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hc : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  let e : ↥(↑({v} : Finset _) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))ᶜ ≃ₜ
      EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.setCongr (by simp [stereographic'_source])).trans
      (stereographic' 2 v).toHomeomorphSourceTarget).trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _))
  exact IsPuncturedSurfaceBundle.of_homeomorph ((Homeomorph.refl Circle).prodCongr e)
    (isPuncturedSurfaceBundle_circle_prod _ (isClosedManifold_sphere 2) hc
      (Finset.singleton_nonempty v))

/-- No compact space is such a bundle: its fibres are not closed surfaces. -/
theorem not_isPuncturedSurfaceBundle_of_compactSpace [CompactSpace N] :
    ¬ IsPuncturedSurfaceBundle N := by
  rintro ⟨f, F, _, P, hF, hc, hP, hf⟩
  have := hF.t2Space
  have : Nonempty F := hc.toNonempty
  obtain ⟨e, he⟩ := hf 1
  have : CompactSpace (f ⁻¹' {(1 : Circle)}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage f.continuous).isCompact
  have : CompactSpace ↥(↑P : Set F)ᶜ := (e.preimageSingletonHomeomorph he).compactSpace
  have hclosed : IsClosed (↑P : Set F)ᶜ := (isCompact_iff_compactSpace.2 this).isClosed
  have hclopen : IsClopen (↑P : Set F) := ⟨P.finite_toSet.isClosed, isClosed_compl_iff.1 hclosed⟩
  have huniv : (↑P : Set F) = Set.univ :=
    hclopen.eq_univ (Finset.coe_nonempty.2 hP)
  obtain ⟨x⟩ := nonempty_punctured P hF
  exact x.2 (huniv.superset (Set.mem_univ x.1))

/-- The three-torus is no such bundle. -/
theorem not_isPuncturedSurfaceBundle_threeTorus :
    ¬ IsPuncturedSurfaceBundle (Circle × Circle × Circle) :=
  not_isPuncturedSurfaceBundle_of_compactSpace

/-- The empty space is no such bundle: a punctured surface has points. -/
theorem not_isPuncturedSurfaceBundle_empty : ¬ IsPuncturedSurfaceBundle Empty := by
  rintro ⟨f, F, _, P, hF, hc, hP, hf⟩
  have : Nonempty F := hc.toNonempty
  obtain ⟨e, he⟩ := hf 1
  obtain ⟨x⟩ := nonempty_punctured P hF
  exact (((e.preimageSingletonHomeomorph he).symm x : Empty)).elim

/-- The only compact open subset of such a bundle is empty: it meets a fibre, a connected surface
with punctures, in a compact open set. -/
theorem eq_empty_of_isPuncturedSurfaceBundle (h : IsPuncturedSurfaceBundle N) {K : Set N}
    (hK : IsCompact K) (hKo : IsOpen K) : K = ∅ := by
  obtain ⟨f, F, _, P, hF, hc, hP, hf⟩ := h
  have := hF.t2Space
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, he⟩ := hf (f x)
  let g := e.preimageSingletonHomeomorph he
  have hL : IsCompact ((Subtype.val : f ⁻¹' {f x} → N) ⁻¹' K) :=
    (isClosed_singleton.preimage f.continuous).isClosedEmbedding_subtypeVal.isCompact_preimage hK
  let S : Set F := Subtype.val '' (g '' ((Subtype.val : f ⁻¹' {f x} → N) ⁻¹' K))
  have hS : IsClopen S := ⟨((hL.image g.continuous).image continuous_subtype_val).isClosed,
    P.finite_toSet.isClosed.isOpen_compl.isOpenMap_subtype_val _
      (g.isOpenMap _ (hKo.preimage continuous_subtype_val))⟩
  have hu : S = Set.univ :=
    hS.eq_univ ⟨_, Set.mem_image_of_mem _ (Set.mem_image_of_mem g (x := ⟨x, rfl⟩) hx)⟩
  obtain ⟨p, hp⟩ := hP
  obtain ⟨z, -, hz⟩ := hu.superset (Set.mem_univ p)
  exact z.2 (hz ▸ hp)

/-- Non-example: the circle times two tori, one of them punctured: the surface is connected. -/
theorem not_isPuncturedSurfaceBundle_twoTori :
    ¬ IsPuncturedSurfaceBundle (Circle ×
      ↥(↑({Sum.inl ((1 : Circle), (1 : Circle))} : Finset ((Circle × Circle) ⊕ (Circle × Circle))) :
        Set ((Circle × Circle) ⊕ (Circle × Circle)))ᶜ) := fun h => by
  let X := ↥(↑({Sum.inl ((1 : Circle), (1 : Circle))} :
      Finset ((Circle × Circle) ⊕ (Circle × Circle))) : Set ((Circle × Circle) ⊕ (Circle × Circle)))ᶜ
  let ι : Circle × Circle × Circle → Circle × X := fun p => (p.1, ⟨Sum.inr p.2, by simp⟩)
  have hι : Continuous ι :=
    continuous_fst.prodMk ((continuous_inr.comp continuous_snd).subtype_mk _)
  have hr : Set.range ι = Prod.snd ⁻¹' (Subtype.val ⁻¹' Set.range Sum.inr) := by
    ext ⟨a, z, hz⟩
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p.2, congrArg (fun q : Circle × X => q.2.1) hp⟩
    · rintro ⟨q, hq⟩
      exact ⟨(a, q), Prod.ext rfl (Subtype.ext hq)⟩
  have := eq_empty_of_isPuncturedSurfaceBundle h (isCompact_range hι)
    (hr ▸ (isOpen_range_inr.preimage continuous_subtype_val).preimage continuous_snd)
  exact (Set.range_nonempty ι).ne_empty this

/-- Non-example: the circle times a punctured circle: the fibre is a surface. -/
theorem not_isPuncturedSurfaceBundle_circle_prod_puncturedCircle :
    ¬ IsPuncturedSurfaceBundle
      (Circle × ↥(↑({(1 : Circle)} : Finset Circle) : Set Circle)ᶜ) := by
  rintro ⟨f, F, _, P, hF, hc, hP, hf⟩
  obtain ⟨q, hq⟩ : ∃ q : Circle, q ≠ 1 :=
    ⟨Circle.exp Real.pi, fun h => by
      have h1 := congrArg Subtype.val h
      rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h1
      exact absurd h1 (by norm_num)⟩
  let x₀ : Circle × ↥(↑({(1 : Circle)} : Finset Circle) : Set Circle)ᶜ := (1, ⟨q, by simpa⟩)
  obtain ⟨e, he⟩ := hf (f x₀)
  have : Nonempty ↥(↑({(1 : Circle)} : Finset Circle) : Set Circle)ᶜ := ⟨x₀.2⟩
  have : Nonempty ↥(↑P : Set F)ᶜ := ⟨(e x₀).2⟩
  let i₁ := ((OpenPartialHomeomorph.refl Circle).prod
    ((isOpen_compl_iff.2 (Finset.finite_toSet _).isClosed).isOpenEmbedding_subtypeVal
      |>.toOpenPartialHomeomorph (Subtype.val :
        ↥(↑({(1 : Circle)} : Finset Circle) : Set Circle)ᶜ → Circle)))
  have := hF.t2Space
  let i₂ := ((OpenPartialHomeomorph.refl Circle).prod
    (P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : ↥(↑P : Set F)ᶜ → F)))
  obtain ⟨Φ, hΦ⟩ := (isClosedManifold_circle.prod hF).exists_chart (i₂ (e x₀))
  have h23 := (isClosedManifold_circle.prod isClosedManifold_circle).eq_of_mem_source
    (((i₁.symm.trans e.toOpenPartialHomeomorph).trans i₂).trans Φ) (x := i₁ x₀) (by
      have hs : x₀ ∈ e.source := e.mem_source.2 he
      have h1 : i₁.symm (i₁ x₀) = x₀ := i₁.left_inv (by simp [i₁])
      simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
        OpenPartialHomeomorph.coe_trans, Function.comp_apply, h1,
        OpenPartialHomeomorph.symm_source]
      exact ⟨⟨⟨i₁.map_source (by simp [i₁]), hs⟩, by simp [i₂]⟩, hΦ⟩)
  omega

end Manifold3.PuncturedSurfaceBundleSanity
