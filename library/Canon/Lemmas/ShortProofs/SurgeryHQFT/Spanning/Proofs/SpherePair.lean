/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Surface.OfType
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.HandleCount
import Canon.DefectTQFT.Proofs.RT.Handlebody.Span.Recursion
import Canon.DefectTQFT.Proofs.RT.Handlebody.MarkedSphere
import Canon.Homfly.GraphBasis.Proofs.Setting
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.BallPair
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Spanning.Proofs.SphereNumber
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# The space of a pair of spheres

In a theory of Reshetikhin–Turaev type the space of two spheres without marks is at most a line,
and a connected filling of the two spheres, the 3-sphere less two balls, spans it.

## Main results

* `ShortProofs.SurgeryHQFT.finrank_obj_sphereSurface_le_one`.
* `ShortProofs.SurgeryHQFT.exists_pairFilling_spanning`: a connected filling spans.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Set Function Metric
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace ShortProofs.SurgeryHQFT

/-- The 2-sphere with the zero subspace as an extended surface. -/
abbrev sphereExtended : BordismB.ExtendedSurface :=
  ⟨ClosedOrientedManifold.sphere 2, ⊥,
    ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥⟩

/-- The sphere without marks. -/
abbrev sphereSurface (C : Type u) : DecoratedSurface C :=
  DecoratedSurface.ofExtended sphereExtended

/-- Two spheres without marks. -/
abbrev pairSurface (C : Type u) : DecoratedSurface C :=
  (sphereSurface C).sum (sphereSurface C)

/-- The pair of spheres has no marks. -/
theorem marks_pairSurface (C : Type u) : (pairSurface C).marks = ∅ := by
  show MarkedPoint.inl '' ∅ ∪ MarkedPoint.inr '' ∅ = ∅
  simp

/-- The pair of spheres has no first cohomology. -/
theorem subsingleton_cohomology_pairSurface (C : Type u) :
    Subsingleton (AlgebraicTopology.singularCohomologyB ℝ (pairSurface C).surface.carrier ℝ 1) := by
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
      (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact ⟨fun a b => sub_eq_zero.1
    (AlgebraicTopology.singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1 _
      (this.elim _ _) (this.elim _ _))⟩

/-- Reversing twice gives the bordism back. -/
theorem reverse_reverse {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    W.reverse.reverse = W := by
  cases W
  simp only [BordismB.reverse]
  congr 1
  exact Manifold.Orientation.neg_neg _

section Abstract

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **A connected filling spans the space of two spheres**, when that space is at most a line and
the 3-sphere has a number other than zero. -/
theorem exists_pairFilling_spanning (hfun : IsGraphFunctor obj map μ u)
    [Module.Finite k (obj (pairSurface C))]
    (hle : Module.finrank k (obj (pairSurface C)) ≤ 1)
    (hsphere : ∀ n : ℤ, u.inv.hom ((u.hom ≫ map (DecoratedCobordism.plain (C := C)
      (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
      (BordismB.sphere 2) n)).hom (1 : k)) ≠ 0) :
    ∃ B₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface (pairSurface C).surface,
      ConnectedSpace B₀.carrier ∧ ∀ x : obj (pairSurface C), ∃ c : k,
        x = c • SkeinStructure.GraphBasis.fillingVector map u
          (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := pairSurface C) rfl
            (marks_pairSurface C) B₀ 0) := by
  let X₀ := (BordismB.sphere 2).reverse
  -- two points and two balls about them
  have hint : ∀ x : X₀.carrier, (𝓡∂ (2 + 1)).IsInteriorPoint x := fun x => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    have h' : x ∈ (𝓡∂ (2 + 1)).boundary X₀.carrier := h
    rw [X₀.boundary_eq] at h'
    rcases h' with ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p.2
  obtain ⟨p, q, hpq⟩ : ∃ p q : X₀.carrier, p ≠ q := by
    refine ⟨(⟨EuclideanSpace.single 0 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1),
      (⟨EuclideanSpace.single 1 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1), fun h => ?_⟩
    have := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1 =>
      (z : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 0) h
    simp at this
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  obtain ⟨i₁, h₁, -, hiU⟩ := exists_isBall_subset (hint p) (hU.mem_nhds hpU)
  obtain ⟨i₂, h₂, -, hiV⟩ := exists_isBall_subset (hint q) (hV.mem_nhds hqV)
  have hd : Disjoint (range i₁) (range i₂) := hUV.mono hiU hiV
  obtain ⟨B, P, j₁, j, hG, -, hr⟩ := exists_isGluing_ballPair X₀ h₁ h₂ hd
  have hconn : ConnectedSpace P.carrier := by
    have : ConnectedSpace X₀.carrier :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num))
        (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) zero_le_one)
    have h1 := isPreconnected_diff_ball h₁.isOpenEmbedding isPreconnected_univ isClosed_univ
      (subset_univ _)
    have hc : IsClosed (univ \ i₁ '' ball (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
      isClosed_univ.sdiff (h₁.isOpenEmbedding.isOpenMap _ isOpen_ball)
    have h2 := isPreconnected_diff_ball h₂.isOpenEmbedding h1 hc (fun x hx =>
      ⟨mem_univ _, fun h => disjoint_left.1 hd (image_subset_range _ _ h)
        (image_subset_range _ _ hx)⟩)
    have : Nonempty P.carrier :=
      ⟨P.inEnd (Sum.inl (Classical.arbitrary (ClosedOrientedManifold.sphere 2).carrier))⟩
    refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := inferInstance }
    rw [← (hG.continuous_right.isClosedEmbedding hG.injective_right).isInducing
      |>.isPreconnected_image, image_univ, hr]
    convert h2 using 1
    ext x
    simp
  refine ⟨P.reverse, hconn, ?_⟩
  -- the closing gives the number of the 3-sphere
  let M : DecoratedCobordism DecoratedSurface.empty (pairSurface C) :=
    DecoratedCobordism.plain rfl (marks_pairSurface C) P.reverse 0
  let N : DecoratedCobordism (pairSurface C) DecoratedSurface.empty :=
    DecoratedCobordism.plain (marks_pairSurface C) rfl B.reverse 0
  obtain ⟨β, hβ, -⟩ := (pairSurface C).isLagrangian
  have := subsingleton_cohomology_pairSurface C
  let X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty :=
    DecoratedCobordism.plain rfl rfl X₀.reverse 0
  have hX : M.IsGluing N X := by
    have hsM : M.graph.support = ∅ :=
      CobordismGraph.support_withoutRibbons rfl (marks_pairSurface C) _
    have hsN : N.graph.support = ∅ :=
      CobordismGraph.support_withoutRibbons (marks_pairSurface C) rfl _
    have hsX : X.graph.support = ∅ := CobordismGraph.support_withoutRibbons rfl rfl _
    have hfM : M.graph.figure = (∅, ∅) :=
      CobordismGraph.figure_withoutRibbons rfl (marks_pairSurface C) _
    have hfN : N.graph.figure = (∅, ∅) :=
      CobordismGraph.figure_withoutRibbons (marks_pairSurface C) rfl _
    have hfX : X.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons rfl rfl _
    refine ⟨j, j₁, isGluing_reverse hG, ?_, ?_, ?_, β, hβ, ?_⟩
    · rw [hsM, hsN, hsX]
      exact ((congrArg₂ (· ∪ ·) (image_empty j) (image_empty j₁)).trans (union_empty _)).symm
    · simp [hfM, hfN, hfX, BordismFigure.map]
    · simp [hfM, hfN, hfX, BordismFigure.map]
    · rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
      rfl
  have hne : SkeinStructure.GraphBasis.fillingVector map u M ≠ 0 := fun h0 => by
    have hs : X₀.reverse = BordismB.sphere 2 := reverse_reverse _
    refine hsphere 0 ?_
    have : X = DecoratedCobordism.plain (C := C) (S := DecoratedSurface.empty)
        (S' := DecoratedSurface.empty) rfl rfl (BordismB.sphere 2) 0 := by
      simp only [X, hs]
    rw [← this, hfun.map_comp M N X hX, ← Category.assoc]
    show u.inv.hom ((map N).hom ((u.hom ≫ map M).hom (1 : k))) = 0
    rw [show (u.hom ≫ map M).hom (1 : k) = 0 from h0, map_zero, map_zero]
  intro x
  have h1 : Module.finrank k (obj (pairSurface C)) = 1 :=
    le_antisymm hle (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 hne x
  exact ⟨c, hc.symm⟩

end Abstract

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The space of the sphere is at most a line.** -/
theorem finrank_obj_sphereSurface_le_one (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : DefectTQFT.RTTheory k θ D) :
    Module.finrank k (Z.obj (sphereSurface C)) ≤ 1 := by
  have : TensorCat.IsFusion k C := hθ.1.1
  have : Finite (TensorCat.SimpleClass C) := hθ.2.1
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  obtain ⟨d⟩ := DefectTQFT.RT.nonempty_surgeryData (k := k) hθ
  obtain ⟨Z₀, hZ₀, obj, map, μ, u, hRT, -, hrank⟩ :=
    DefectTQFT.RT.exists_isGraphTQFT_rank hθ d hD
  obtain ⟨Φ, -⟩ := DefectTQFT.RT.exists_monoidalIso hθ hD ⟨obj, map, μ, u, hRT⟩ Z
  obtain ⟨n, g, hg, hn⟩ := DefectTQFT.RT.exists_spansBeside_unit_count d hD hZ₀ (sphereSurface C)
    rfl (h := 0) (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere).symm)
  obtain ⟨e⟩ := DefectTQFT.RT.nonempty_rowObj_pair_iso_unit (Iso.refl (𝟙_ C))
  refine ((Φ _).toLinearEquiv.finrank_eq.symm.trans_le (hrank _ n g hg)).trans
    (hn.trans (le_of_eq ?_))
  show Module.finrank k (𝟙_ C ⟶ DGGPR.Spanning.rowObj [(𝟙_ C, true), (𝟙_ C, false)]) = 1
  rw [(CategoryTheory.Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq]
  exact (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
    TensorCat.IsFusion.unit_end).finrank_eq.symm.trans (Module.finrank_self k)

/-- **A connected filling spans the space of two spheres** in every theory of a modular
category. -/
theorem exists_rtPairFilling_spanning (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : DefectTQFT.RTTheory k θ D) :
    ∃ B₀ : BordismB (DecoratedSurface.empty : DecoratedSurface C).surface (pairSurface C).surface,
      ConnectedSpace B₀.carrier ∧ ∀ x : Z.obj (pairSurface C), ∃ c : k,
        x = c • SkeinStructure.GraphBasis.fillingVector Z.map Z.unit
          (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := pairSurface C) rfl
            (marks_pairSurface C) B₀ 0) := by
  have := DefectTQFT.RT.finite_obj hθ hD Z (sphereSurface C)
  have := DefectTQFT.RT.finite_obj hθ hD Z (pairSurface C)
  refine exists_pairFilling_spanning Z.isGraphTQFT.1 ?_ fun n =>
    closedValue_sphere_ne_zero hθ hD Z n
  rw [DefectTQFT.RT.finrank_obj_sum Z]
  have h := finrank_obj_sphereSurface_le_one hθ hD Z
  exact (Nat.mul_le_mul h h).trans_eq (one_mul 1)

end ShortProofs.SurgeryHQFT

end
