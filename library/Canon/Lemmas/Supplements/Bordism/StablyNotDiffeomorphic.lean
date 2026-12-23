/-
Stably diffeomorphic bordisms which are not diffeomorphic.
-/
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.TopManifold.ConnectedSum.Pieces

/-!
# Stably diffeomorphic bordisms which are not diffeomorphic

Write `V₁` and `V₂` for the sums of the 4-sphere with one and with two copies of `S² × S²`.  The
closed manifolds `V₁ ⊔ V₁` and `S⁴ ⊔ V₂` become diffeomorphic after one sum with `S² × S²`, formed
in a component that suits, and are not diffeomorphic: their components have different Euler
characteristics.

## Main results

* `BordismB.IsInteriorSum.sum_right`: a sum formed in one summand of a disjoint union.
* `BordismB.IsInteriorSum.connectedSpace`: an interior sum of connected manifolds is connected.
* `BordismB.exists_isStablyDiffeomorphic_not_equiv`: stably diffeomorphic closed manifolds which
  are not diffeomorphic.
-/

open Set Function Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {A B A' B' : ClosedOrientedManifold 3}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' : BordismB A B}

/-- A sum formed in one summand of a disjoint union is a sum of the disjoint union. -/
theorem IsInteriorSum.sum_right (h : IsInteriorSum S W W') (V : BordismB A' B') :
    IsInteriorSum S (W.sum V) (W'.sum V) := by
  obtain ⟨o, i₁, i₂, j₁, j₂, h⟩ := h.exists_sumData
  have hl {x : W.carrier} (hx : (Sum.inl x : W.carrier ⊕ V.carrier) ≠ Sum.inl (i₁ 0)) :
      x ≠ i₁ 0 := fun e => hx (congrArg Sum.inl e)
  refine IsSumData.isInteriorSum (o := o) (i₁ := Sum.inl ∘ i₁) (i₂ := i₂) (j₁ := Sum.map j₁ id)
    (j₂ := Sum.inl ∘ j₂) ⟨fun v => isLocalDiffeomorphAt_inl_comp_iff.2 (h.left v),
      Sum.inl_injective.comp h.left_inj, h.right, h.right_inj,
      (Manifold.Orientation.preserves_inl_comp_iff _ _ _ _).2 h.preserves, h.reverses, ?_, ?_,
      fun y => isLocalDiffeomorphAt_inl_comp_iff.2 (h.smooth₂ y),
      Sum.inl_injective.comp_injOn h.injOn₂, ?_,
      fun y hy => (Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ _ _).2 (h.preserves₂ y hy),
      ?_, ?_, fun v hv => congrArg Sum.inl (h.glue v hv), ?_, ?_⟩
  · rintro ⟨x | x, hx⟩
    · exact isLocalDiffeomorphAt_sumMap_inl_iff.2 (h.smooth₁ ⟨x, hl hx⟩)
    · exact isLocalDiffeomorphAt_sumMap_inr_iff.2
        ((Diffeomorph.refl (𝓡∂ 4) V.carrier ∞).isLocalDiffeomorph x)
  · rintro (x | x) hx (y | y) hy e
    · exact congrArg Sum.inl (h.injOn₁ (hl hx) (hl hy) (Sum.inl_injective e))
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · exact congrArg Sum.inr (Sum.inr_injective e)
  · rintro (x | x) hx
    · exact (Manifold.Orientation.preservesAt_sumMap_inl_iff _ _ _ _ _ _ _).2
        (h.preserves₁ x (hl hx))
    · exact (Manifold.Orientation.preservesAt_sumMap_inr_iff _ _ _ _ _ _ _).2
        (Manifold.Orientation.preservesAt_id _ x)
  · refine eq_univ_of_forall ?_
    rintro (x | x)
    · obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := h.cover.superset (mem_univ x)
      · exact .inl ⟨Sum.inl y, fun e => hy (Sum.inl_injective e), rfl⟩
      · exact .inr ⟨y, hy, rfl⟩
    · exact .inl ⟨Sum.inr x, Sum.inr_ne_inl, rfl⟩
  · ext z
    constructor
    · rintro ⟨⟨x | x, hx, rfl⟩, y, hy, e⟩
      · obtain ⟨_, ⟨v, hv, rfl⟩, e'⟩ := h.inter.subset ⟨⟨x, hl hx, rfl⟩, y, hy, Sum.inl_injective e⟩
        exact ⟨_, ⟨v, hv, rfl⟩, congrArg Sum.inl e'⟩
      · exact absurd e Sum.inl_ne_inr
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨-, y, hy, e⟩ := h.inter.superset ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨⟨_, fun e => hv (h.left_inj (Sum.inl_injective e)), rfl⟩, y, hy, congrArg Sum.inl e⟩
  · rintro (a | a)
    · exact congrArg Sum.inl (h.map_inEnd a)
    · rfl
  · rintro (b | b)
    · exact congrArg Sum.inl (h.map_outEnd b)
    · rfl

/-- A sum with `S² × S²` formed in one summand of a disjoint union. -/
theorem IsSphereProductSum.sum_right (h : W.IsSphereProductSum W') (V : BordismB A' B') :
    (W.sum V).IsSphereProductSum (W'.sum V) :=
  let ⟨S, ψ, hψ, hs⟩ := h
  ⟨S, ψ, hψ, hs.sum_right V⟩

/-- An interior sum of connected manifolds is connected. -/
theorem IsInteriorSum.connectedSpace [ConnectedSpace W.carrier] [ConnectedSpace S.carrier]
    (h : IsInteriorSum S W W') : ConnectedSpace W'.carrier := by
  obtain ⟨o, i₁, i₂, j₁, j₂, h⟩ := h.exists_sumData
  have h₁ := (TopManifold.isPreconnected_compl_centre (by simp)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap h.left.contMDiff.continuous h.left_inj
      h.left.isOpenMap)).image j₁ fun x hx =>
        (h.smooth₁ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have h₂ := (TopManifold.isPreconnected_compl_centre (by simp)
    (IsOpenEmbedding.of_continuous_injective_isOpenMap h.right.contMDiff.continuous h.right_inj
      h.right.isOpenMap)).image j₂ fun x hx =>
        (h.smooth₂ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hm := h.inter.superset ⟨_, ⟨EuclideanSpace.single 0 1, by simp, rfl⟩, rfl⟩
  exact { toPreconnectedSpace := ⟨h.cover ▸ h₁.union _ hm.1 hm.2 h₂⟩, toNonempty := ⟨j₁ (i₁ 0)⟩ }

/-- A sum of a connected bordism with `S² × S²` is connected. -/
theorem IsSphereProductSum.connectedSpace [ConnectedSpace W.carrier]
    (h : W.IsSphereProductSum W') : ConnectedSpace W'.carrier := by
  obtain ⟨S, ψ, -, hs⟩ := h
  have := Manifold.connectedSpace_sphere 2
  have : ConnectedSpace S.carrier := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  exact hs.connectedSpace

/-- A homeomorphism from two copies of a connected space to a disjoint union of nonempty spaces
identifies the connected space with the first of them. -/
theorem nonempty_homeomorph_of_sum {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace X] [Nonempty Y] [Nonempty Z] (e : X ⊕ X ≃ₜ Y ⊕ Z) :
    Nonempty (X ≃ₜ Y) := by
  have hU : IsClopen (e ⁻¹' range Sum.inl) := isClopen_range_inl.preimage e.continuous
  have key {f : X → X ⊕ X} (hf : IsEmbedding f) (hr : f '' univ = e ⁻¹' range Sum.inl) :
      Nonempty (X ≃ₜ Y) :=
    ⟨((e.isEmbedding.comp hf).toHomeomorph.trans (Homeomorph.setCongr (by
      rw [range_comp, ← image_univ, hr, image_preimage_eq _ e.surjective]))).trans
      IsEmbedding.inl.toHomeomorph.symm⟩
  have h := image_preimage_inl_union_image_preimage_inr (e ⁻¹' range (Sum.inl : Y → Y ⊕ Z))
  rcases isClopen_iff.1 (hU.preimage continuous_inl) with hl | hl <;>
    rcases isClopen_iff.1 (hU.preimage continuous_inr) with hr | hr <;> rw [hl, hr] at h
  · obtain ⟨y⟩ := ‹Nonempty Y›
    simpa using h.superset (show e.symm (Sum.inl y) ∈ e ⁻¹' range Sum.inl by simp)
  · exact key .inr (by simpa using h)
  · exact key .inl (by simpa using h)
  · obtain ⟨z⟩ := ‹Nonempty Z›
    simpa using h.subset (show e.symm (Sum.inr z) ∈ Sum.inl '' univ ∪ Sum.inr '' univ by
      simp [range_inl_union_range_inr])

/-- **Stably diffeomorphic closed manifolds which are not diffeomorphic.** -/
theorem exists_isStablyDiffeomorphic_not_equiv :
    ∃ (A B : ClosedOrientedManifold 3) (W W' : BordismB A B),
      W.IsStablyDiffeomorphic W' ∧ ¬ W.Equiv W' := by
  have : ConnectedSpace (sphere 3).carrier := Manifold.connectedSpace_sphere 4
  obtain ⟨V₁, h₁⟩ := exists_isSphereProductSum_sphere
  have := h₁.connectedSpace
  obtain ⟨V₂, h₂⟩ := exists_isSphereProductSum V₁ (x := Classical.arbitrary _)
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.2
      (notMem_boundary_of_closed V₁ _))
  have := h₂.connectedSpace
  refine ⟨_, _, V₁.sum V₁, (sphere 3).sum V₂,
    ⟨1, V₂.sum V₁, V₁.sum V₂, ⟨_, Equiv.refl _, h₂.sum_right V₁⟩,
      ⟨_, Equiv.refl _, h₁.sum_right V₂⟩, Diffeomorph.sumComm _ _ _ _,
      Manifold.Orientation.preserves_sumSwap _ _,
      ⟨1, one_pos, fun p => ?_⟩, ⟨1, one_pos, fun p => ?_⟩⟩, ?_⟩
  · rcases p.2 with a | a <;> exact isEmptyElim a
  · rcases p.2 with a | a <;> exact isEmptyElim a
  · rintro ⟨ψ, -⟩
    obtain ⟨e⟩ := nonempty_homeomorph_of_sum ψ.toHomeomorph
    linarith [h₁.eulerCharacteristic_eq, eulerCharacteristic_eq_of_homeomorph e]

end BordismB
