/-
Two boundary edges of a surface can be glued.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Published5.StatedSkeinMap.EdgeOrder
import Canon.Lemmas.Surface.EdgeChart
import Canon.Lemmas.Surface.PuncturedBorderedComponents
import Canon.Manifold.Orientation.ModelChange
import Canon.Surface.EdgeGluing

/-!
# Two boundary edges of a surface can be glued

Along each of the two edges of the surface there is a half-plane.  The two half-planes are glued
along their boundary lines to a plane, and this plane is glued, off the line, to what is left of the
surface without its two edges.

## Main result

* `Surface.exists_isEdgeGluing`
-/

open Set Function Topology Module TopologicalSpace
open scoped Manifold ContDiff

universe u

namespace Surface

/-- Off the glued line the gluing map of two half-planes is a local diffeomorphism. -/
theorem HalfPlanes.isLocalDiffeomorphAt_glue {p : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2}
    (hp : p ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2)) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞ HalfPlanes.glue p := by
  obtain ⟨A, hA, -⟩ := HalfPlanes.preserves_glue (Basis.orientation
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)))) p
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 hp)
    (.of_forall HalfPlanes.contMDiff_glue) ?_
  rw [← show ⇑A = _ from funext hA]
  exact A.bijective

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}

/-- Along two different boundary edges of a punctured bordered surface there are disjoint
half-planes that preserve orientation, with closed strips along the edges. -/
theorem IsPuncturedBordered.exists_halfPlanes (hS₀ : IsPuncturedBordered o₀)
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    {x y : S₀} (hx : x ∈ (𝓡∂ 2).boundary S₀) (hy : y ∈ (𝓡∂ 2).boundary S₀)
    (hxy : connectedComponentIn ((𝓡∂ 2).boundary S₀) x ≠
      connectedComponentIn ((𝓡∂ 2).boundary S₀) y) :
    ∃ φ φ' : EuclideanHalfSpace 2 → S₀, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ ∧
      IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ' ∧
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o₀ φ ∧
      (Manifold.Orientation.ofModel (𝓡∂ 2) w).Preserves o₀ φ' ∧ Injective (Sum.elim φ φ') ∧
      φ '' {p | p.1 0 = 0} = connectedComponentIn ((𝓡∂ 2).boundary S₀) x ∧
      φ' '' {p | p.1 0 = 0} = connectedComponentIn ((𝓡∂ 2).boundary S₀) y ∧
      ∀ r : ℝ, IsClosed (φ '' {p | p.1 0 ≤ r}) ∧ IsClosed (φ' '' {p | p.1 0 ≤ r}) := by
  have := hS₀.t2Space
  have : SigmaCompactSpace S₀ := by
    obtain ⟨K, _, _, _, oK, P, U, e, _, _, -⟩ := hS₀
    have : SecondCountableTopology (EuclideanHalfSpace 2) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have : SecondCountableTopology K :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) K
    have := e.toHomeomorph.isEmbedding.secondCountableTopology
    have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2) (M := S₀)
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨ψ, hψ, hψo, hψi, hψl, hψc⟩ := exists_edgeChart o₀ w (x := fun i : Bool => cond i x y)
    (by rintro (_ | _) <;> assumption)
    (fun i => Published5.not_isCompact_boundaryEdge hS₀ (by cases i <;> assumption))
    (by rintro (_ | _) (_ | _) h <;> first | exact absurd rfl h | exact hxy | exact hxy.symm)
  refine ⟨ψ true, ψ false, hψ true, hψ false, hψo true, hψo false, ?_, hψl true, hψl false,
    fun r => ⟨hψc true r, hψc false r⟩⟩
  rintro (p | p) (q | q) h
  · exact congrArg Sum.inl (hψi _ _ _ _ h).2
  · exact Bool.noConfusion (hψi true false p q h).1
  · exact Bool.noConfusion (hψi false true p q h).1
  · exact congrArg Sum.inr (hψi _ _ _ _ h).2

/-- **Two boundary edges can be glued.**  For two different boundary edges of a punctured bordered
surface there is an oriented surface obtained by gluing them to each other. -/
theorem exists_isEdgeGluing (hS₀ : IsPuncturedBordered o₀) {x y : S₀}
    (hx : x ∈ (𝓡∂ 2).boundary S₀) (hy : y ∈ (𝓡∂ 2).boundary S₀)
    (hxy : connectedComponentIn ((𝓡∂ 2).boundary S₀) x ≠
      connectedComponentIn ((𝓡∂ 2).boundary S₀) y) :
    ∃ (S : Type u) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (o : Manifold.Orientation (𝓡∂ 2) S) (pr : S₀ → S),
      IsEdgeGluing o₀ o (connectedComponentIn ((𝓡∂ 2).boundary S₀) x)
        (connectedComponentIn ((𝓡∂ 2).boundary S₀) y) pr := by
  let w := Basis.orientation (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2)))
  -- the two half-planes in the surface
  obtain ⟨φ, φ', hφ, hφ', hφo, hφ'o, hΨi, hφl, hφ'l, -⟩ := hS₀.exists_halfPlanes w hx hy hxy
  have := hS₀.t2Space
  let Ψ : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → S₀ := Sum.elim φ φ'
  have hΨ : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ Ψ := isLocalDiffeomorph_sum_iff.2 ⟨hφ, hφ'⟩
  have hΨo : ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum
      (Manifold.Orientation.ofModel (𝓡∂ 2) w)).Preserves o₀ Ψ :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨hφo, hφ'o⟩
  have hbd : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) = {p | p.1 0 = 0} :=
    Set.ext HalfPlanes.mem_boundary_iff
  have ha : Ψ '' (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S₀) x := by
    rw [← image_comp, hbd]
    exact hφl
  have hb : Ψ '' (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S₀) y := by
    rw [← image_comp, hbd]
    exact hφ'l
  set a := connectedComponentIn ((𝓡∂ 2).boundary S₀) x
  set b := connectedComponentIn ((𝓡∂ 2).boundary S₀) y
  have hab : Ψ '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) = a ∪ b := by
    rw [ModelWithCorners.boundary_disjointUnion, image_union, ha, hb]
  have hmem : ∀ p, Ψ p ∈ a ∪ b ↔
      p ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) := fun p => by
    rw [← hab, hΨi.mem_set_image]
  -- the surface without the two edges
  have hcl := (𝓡∂ 2).isClosed_boundary (M := S₀) (n := ∞) (by simp)
  let M : Opens S₀ := ⟨(a ∪ b)ᶜ, ((HalfPlanes.isClosed_connectedComponentIn hcl x).union
    (HalfPlanes.isClosed_connectedComponentIn hcl y)).isOpen_compl⟩
  -- the plane, over the half-plane
  let B := Manifold.OverHalfSpace 2 (EuclideanSpace ℝ (Fin 2))
  let β : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ B := Manifold.OverHalfSpace.diffeomorph 2 _ ∞
  let σ : S₀ → B := fun s => β (HalfPlanes.glue (invFun Ψ s))
  have hσ : σ ∘ Ψ = β ∘ HalfPlanes.glue := funext fun p =>
    congrArg (fun q => β (HalfPlanes.glue q)) (leftInverse_invFun hΨi p)
  have hσl : ∀ p, p ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2) →
      IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ σ (Ψ p) := fun p hp =>
    (hΨ p).of_comp_right (hσ ▸ (HalfPlanes.isLocalDiffeomorphAt_glue hp).comp
      (hg := β.isLocalDiffeomorph _))
  have hM : ∀ s, s ∉ M → ∃ p, Ψ p = s := fun s hs => by
    obtain ⟨p, -, hp⟩ := hab.symm ▸ not_not.1 hs
    exact ⟨p, hp⟩
  have : Nonempty M := by
    refine ⟨Ψ (Sum.inl ⟨!₂[1, 0], by simp⟩), fun h => ?_⟩
    have h1 := (hmem _).1 h
    rw [ModelWithCorners.boundary_disjointUnion, hbd] at h1
    simp at h1
  obtain ⟨D, hU, -, hDσ, hD⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt (I := 𝓡∂ 2)
    (n := ∞) (M := M) (N := B) ⟨Subtype.val ⁻¹' range Ψ,
      hΨ.isOpen_range.preimage continuous_subtype_val⟩ (fun m => σ m.1) (by
        rintro ⟨_, h1⟩ ⟨p, rfl⟩ ⟨_, h2⟩ ⟨q, rfl⟩ h
        rcases HalfPlanes.eq_or_mem_of_glue_eq (β.injective ((congrFun hσ p).symm.trans
          (h.trans (congrFun hσ q)))) with rfl | ⟨h3, -⟩ | ⟨h3, -⟩
        · rfl
        · exact absurd (Or.inl (ha ▸ mem_image_of_mem Ψ h3)) h1
        · exact absurd (Or.inr (hb ▸ mem_image_of_mem Ψ h3)) h1) (by
        rintro ⟨_, h1⟩ ⟨p, rfl⟩
        exact (Manifold.isLocalDiffeomorph_subtype_val M ⟨_, h1⟩).comp
          (hg := hσl p fun h => h1 ((hmem p).2 h)))
  have : IsManifold (𝓡∂ 2) ∞ D.Space := Manifold.OpenGluing.isManifold hD
  -- the orientation
  let oB := Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.ofModel (𝓡 2) w)
  have hκo : ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum
      (Manifold.Orientation.ofModel (𝓡∂ 2) w)).Preserves oB (β ∘ HalfPlanes.glue) :=
    (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      (HalfPlanes.contMDiff_glue.mdifferentiable (by simp))).2 (HalfPlanes.preserves_glue w)
  obtain ⟨o, hol, hor⟩ := Manifold.OpenGluing.exists_orientation (D := D) (I := 𝓡∂ 2)
    ⟨fun m hm => (hD.1 m hm).of_le (by simp), fun z hz => (hD.2 z hz).of_le (by simp)⟩
    (o₀.restrictOpens M) oB (by
      rintro ⟨_, h1⟩ h
      rw [hU] at h
      obtain ⟨p, rfl⟩ := h
      have h2 := hσl p fun h => h1 ((hmem p).2 h)
      rw [hDσ]
      exact Manifold.Orientation.PreservesAt.comp (g := σ)
        ((hΨo p).of_comp_right (hσ ▸ hκo p) (h2.contMDiffAt.mdifferentiableAt (by simp))
          (hΨ.contMDiff.mdifferentiable (by simp) p)) (o₀.restrictOpens_preserves M _)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _))
  classical
  let pr : S₀ → D.Space := fun s => if h : s ∈ M then D.inl ⟨s, h⟩ else D.inr (σ s)
  have hprM : pr ∘ Subtype.val = D.inl := funext fun m : M => dif_pos m.2
  have hprΨ : pr ∘ Ψ = D.inr ∘ β ∘ HalfPlanes.glue := funext fun p => by
    by_cases h : Ψ p ∈ M
    · refine (dif_pos h).trans (D.inl_eq_inr_iff.2 ⟨?_, ?_⟩)
      · rw [hU]
        exact ⟨p, rfl⟩
      · rw [hDσ]
        exact congrFun hσ p
    · exact (dif_neg h).trans (congrArg D.inr (congrFun hσ p))
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ pr := fun s => by
    by_cases hs : s ∈ M
    · exact (Manifold.isLocalDiffeomorph_subtype_val M ⟨s, hs⟩).contMDiffAt_of_comp
        (hprM ▸ Manifold.OpenGluing.contMDiff_inl hD ⟨s, hs⟩)
    · obtain ⟨p, rfl⟩ := hM s hs
      refine (hΨ p).contMDiffAt_of_comp (hprΨ ▸ ?_)
      exact ((Manifold.OpenGluing.contMDiff_inr hD).comp
        (β.contMDiff.comp HalfPlanes.contMDiff_glue)) p
  have hfib : ∀ p q, pr (Ψ p) = pr (Ψ q) → HalfPlanes.glue p = HalfPlanes.glue q := fun p q h =>
    β.injective (D.inr_injective ((congrFun hprΨ p).symm.trans (h.trans (congrFun hprΨ q))))
  have hrange : ∀ s t, pr s = pr t → s ∉ M → ∃ p, Ψ p = t := fun s t h hs => by
    by_cases ht : t ∈ M
    · obtain ⟨p, rfl⟩ := hM s hs
      have h1 : D.inl ⟨t, ht⟩ = D.inr (β (HalfPlanes.glue p)) :=
        (congrFun hprM ⟨t, ht⟩).symm.trans (h.symm.trans (congrFun hprΨ p))
      have h2 := (D.inl_eq_inr_iff.1 h1).1
      rw [hU] at h2
      exact h2
    · exact hM t ht
  refine ⟨D.Space, inferInstance, inferInstance, this, o, pr, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hxy, hsm,
    fun s => ?_, (isQuotientMap_iff pr).2 ⟨isCoinducing_iff.2 fun s => ⟨fun h =>
      D.isOpen_iff.2 ⟨?_, ?_⟩, fun h => h.preimage hsm.continuous⟩, fun z => ?_⟩, ?_, ?_, ?_,
    fun s t h => ?_, S₀, _, _, inferInstance, o₀, Diffeomorph.refl (𝓡∂ 2) S₀ ∞, hS₀,
    Manifold.Orientation.Preserves.id o₀⟩
  · have h1 := hsm.mdifferentiable (by simp) s
    by_cases hs : s ∈ M
    · exact (o₀.restrictOpens_preserves M ⟨s, hs⟩).of_comp_right (hprM ▸ hol ⟨s, hs⟩) h1
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
    · obtain ⟨p, rfl⟩ := hM s hs
      refine (hΨo p).of_comp_right (hprΨ ▸ ?_) h1 (hΨ.contMDiff.mdifferentiable (by simp) p)
      exact (hor _).comp (hκo p)
        ((Manifold.OpenGluing.contMDiff_inr hD).mdifferentiable (by simp) _)
        ((β.contMDiff.comp HalfPlanes.contMDiff_glue).mdifferentiable (by simp) p)
  · rw [← hprM]
    exact h.preimage continuous_subtype_val
  · rw [← β.toHomeomorph.isOpen_preimage, ← HalfPlanes.isQuotientMap_glue.isOpen_preimage]
    change IsOpen ((D.inr ∘ β ∘ HalfPlanes.glue) ⁻¹' s)
    rw [← hprΨ]
    exact h.preimage hΨ.contMDiff.continuous
  · obtain ⟨m | z, rfl⟩ := D.surjective_proj z
    · exact ⟨m, congrFun hprM m⟩
    · obtain ⟨p, hp⟩ := HalfPlanes.surjective_glue (β.symm z)
      refine ⟨Ψ p, (congrFun hprΨ p).trans (congrArg D.inr ?_)⟩
      exact (congrArg β hp).trans (β.apply_symm_apply z)
  · have h1 : ∀ A, pr '' (Ψ '' A) = (D.inr ∘ β) '' (HalfPlanes.glue '' A) := fun A => by
      rw [← image_comp, hprΨ, ← comp_assoc, image_comp]
    rw [← ha, ← hb, h1, h1, HalfPlanes.image_glue_inl_boundary, HalfPlanes.image_glue_inr_boundary]
  · rw [← ha]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [HalfPlanes.injOn_glue_inl hp hq (hfib p q h)]
  · rw [← hb]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [HalfPlanes.injOn_glue_inr hp hq (hfib p q h)]
  · have key : ∀ p q, pr (Ψ p) = pr (Ψ q) →
        Ψ p = Ψ q ∨ (Ψ p ∈ a ∧ Ψ q ∈ b) ∨ (Ψ p ∈ b ∧ Ψ q ∈ a) := fun p q h => by
      rw [← ha, ← hb, hΨi.mem_set_image, hΨi.mem_set_image, hΨi.mem_set_image, hΨi.mem_set_image,
        hΨi.eq_iff]
      exact HalfPlanes.eq_or_mem_of_glue_eq (hfib p q h)
    by_cases hs : s ∈ M
    · by_cases ht : t ∈ M
      · have h1 : D.inl ⟨s, hs⟩ = D.inl ⟨t, ht⟩ :=
          (congrFun hprM ⟨s, hs⟩).symm.trans (h.trans (congrFun hprM ⟨t, ht⟩))
        exact Or.inl (congrArg Subtype.val (D.inl_injective h1))
      · obtain ⟨p, rfl⟩ := hrange t s h.symm ht
        obtain ⟨q, rfl⟩ := hM t ht
        exact key p q h
    · obtain ⟨p, rfl⟩ := hM s hs
      obtain ⟨q, rfl⟩ := hrange _ t h hs
      exact key p q h

end Surface
