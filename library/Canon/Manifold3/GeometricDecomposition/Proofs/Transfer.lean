/-
From the compact pieces of a cut manifold to the components of the complement of the tori.
-/
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Manifold3.GeometricDecomposition.PieceComponent
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Manifold3.SeifertBoundary
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces

/-!
# From compact pieces to components of the complement

A collar of a finite family of tori in the interior of a 3-manifold leaves compact pieces.  The
component of the complement of the tori is a piece less its ends, so it is Seifert fibred with the
piece, as the ends are unions of fibres; and the component less the boundary of the manifold is
the interior of the piece, so it has each complete hyperbolic structure of the latter, with the
same volume.  The tori are two-sided and incompressible.

## Main results

* `Manifold3.GeometricDecompositionTransfer.component_of_pieces`
* `Manifold3.GeometricDecompositionTransfer.torusFamily_of_pieces`
-/

noncomputable section

open Set Topology NormalSurfaces
open scoped Manifold ContDiff ENNReal

namespace Manifold3.GeometricDecompositionTransfer

section Band

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M} {c : ↥S × ℝ → M} (hS : IsCompact S)
  (hc : IsOpenEmbedding c) (hsurf : Canon.manifoldInterior 2 S = univ)

include hS hc hsurf in
/-- The boundary points of a piece are its points on the ends and on the boundary. -/
theorem boundary_piece {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) :
    TopManifold.boundary 3 ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y) =
      Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ TopManifold.boundary 3 M) := by
  rw [TopManifold.boundary_eq_modelBoundary (X := M),
    ← TorusUniqueness.manifoldBoundary_piece hS hc hy]
  ext z
  exact ((TorusUniqueness.isTopologicalManifoldWithBoundary_piece hS hc hy
    hsurf).mem_manifoldBoundary_iff).symm

variable (hd : Disjoint (range c) (TopManifold.boundary 3 M))

include hS hc hsurf hd in
/-- A piece less its ends is Seifert fibred with the piece. -/
theorem nonempty_seifertFibration_diff {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (F : SeifertFibration ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) :
    Nonempty (SeifertFibration ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y \
      c '' {p | p.2 = 1 ∨ p.2 = -1})) := by
  have hbd := boundary_piece hS hc hsurf hy
  set K := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y
  set E := c '' {p : ↥S × ℝ | p.2 = 1 ∨ p.2 = -1}
  have hE : IsClosed (Subtype.val ⁻¹' E : Set K) :=
    (TorusUniqueness.isClosed_ends hS hc).preimage continuous_subtype_val
  have hB : IsClosed (Subtype.val ⁻¹' TopManifold.boundary 3 M : Set K) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← Canon.manifoldBoundary_eq_boundary]
    exact Canon.isClosed_manifoldBoundary.preimage continuous_subtype_val
  have hsat : ∀ a ∈ (Subtype.val ⁻¹' E : Set K), ∀ b, F.fibres.r a b →
      b ∈ (Subtype.val ⁻¹' E : Set K) := by
    intro a ha b hab
    have hfib : {z | F.fibres.r z a} ⊆ Subtype.val ⁻¹' E ∪
        Subtype.val ⁻¹' TopManifold.boundary 3 M := by
      intro z hz
      exact hbd.subset (F.mem_boundary_of_rel (hbd.symm.subset (Or.inl ha)) hz)
    have hempty : {z | F.fibres.r z a} ∩ (Subtype.val ⁻¹' E ∩
        Subtype.val ⁻¹' TopManifold.boundary 3 M) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨p, -, hp⟩ := hz.2.1
      exact disjoint_left.1 hd ⟨p, hp⟩ hz.2.2
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (F.isConnected_fibre a).isPreconnected
      _ _ hE hB hfib hempty with h | h
    · exact h (F.fibres.symm hab)
    · obtain ⟨p, -, hp⟩ := id ha
      exact absurd (h (F.fibres.refl a)) (disjoint_left.1 hd ⟨p, hp⟩)
  let e : ↥((Subtype.val ⁻¹' E : Set K)ᶜ) ≃ₜ ↥(K \ E) :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(F.restrictCompl _ hE hsat).map e⟩

include hS hc hsurf hd in
/-- The part off the boundary of the manifold of a component that is a piece less its ends is the
interior of the piece. -/
theorem nonempty_homeomorph_interior {x y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (h : ↥(connectedComponentIn Sᶜ x) ≃ₜ
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y \
        c '' {p | p.2 = 1 ∨ p.2 = -1}))
    (hmove : ∀ z, (h z : M) = z ∨ ((z : M) ∈ range c ∧ (h z : M) ∈ range c)) :
    Nonempty (↥(connectedComponentIn Sᶜ x \ TopManifold.boundary 3 M) ≃ₜ
      ↥(TopManifold.boundary 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ) := by
  have hbd := boundary_piece hS hc hsurf hy
  revert h
  set K := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y
  set Q := connectedComponentIn Sᶜ x
  intro h hmove
  have hiff : ∀ z, (h z : M) ∈ TopManifold.boundary 3 M ↔ (z : M) ∈ TopManifold.boundary 3 M := by
    intro z
    rcases hmove z with hz | ⟨hz, hz'⟩
    · rw [hz]
    · exact iff_of_false (disjoint_left.1 hd hz') (disjoint_left.1 hd hz)
  have hto : ∀ z : ↥(Q \ TopManifold.boundary 3 M),
      (⟨(h ⟨z, z.2.1⟩ : M), (h ⟨z, z.2.1⟩).2.1⟩ : K) ∉ TopManifold.boundary 3 K := fun z hz =>
    (hbd.subset hz).elim (h ⟨z, z.2.1⟩).2.2 fun hb => z.2.2 ((hiff _).1 hb)
  have hin : ∀ w : ↥(TopManifold.boundary 3 K)ᶜ, (w : K).1 ∉ c '' {p | p.2 = 1 ∨ p.2 = -1} :=
    fun w hw => w.2 (hbd.symm.subset (Or.inl hw))
  have hinv : ∀ w : ↥(TopManifold.boundary 3 K)ᶜ,
      (h.symm ⟨w.1.1, w.1.2, hin w⟩ : M) ∉ TopManifold.boundary 3 M := fun w hw => by
    have := (hiff (h.symm ⟨w.1.1, w.1.2, hin w⟩)).2 hw
    rw [h.apply_symm_apply] at this
    exact w.2 (hbd.symm.subset (Or.inr this))
  let e : ↥(Q \ TopManifold.boundary 3 M) ≃ₜ ↥(TopManifold.boundary 3 K)ᶜ :=
    { toFun := fun z => ⟨⟨h ⟨z, z.2.1⟩, (h ⟨z, z.2.1⟩).2.1⟩, hto z⟩
      invFun := fun w => ⟨h.symm ⟨w.1.1, w.1.2, hin w⟩,
        (h.symm ⟨w.1.1, w.1.2, hin w⟩).2, hinv w⟩
      left_inv := fun z => Subtype.ext
        (congrArg Subtype.val (h.symm_apply_apply ⟨z.1, z.2.1⟩) :)
      right_inv := fun w => Subtype.ext (Subtype.ext
        (congrArg Subtype.val (h.apply_symm_apply ⟨w.1.1, w.1.2, hin w⟩) :))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e⟩

include hS hc hsurf hd in
/-- **From pieces to components.**  When every piece is Seifert fibred or has a complete structure
on its interior with a property of the volume, so is every component of the complement of the
middle, the interior being the part off the boundary of the manifold. -/
theorem component_of_pieces (h0 : ∀ x : S, c (x, 0) = x) (Φ : ℝ≥0∞ → Prop)
    (hpiece : ∀ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      Nonempty (SeifertFibration ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ, Φ H.volume)
    {x : M} (hx : x ∉ S) :
    Nonempty (SeifertFibration ↥(connectedComponentIn Sᶜ x)) ∨
      ∃ H : Hyperbolic.CompleteStructure
        ↥(connectedComponentIn Sᶜ x \ TopManifold.boundary 3 M), Φ H.volume := by
  obtain ⟨y, hy, hex⟩ := exists_homeomorph_component hS hc h0 hx
  have hbd := boundary_piece hS hc hsurf hy
  have hdiff := nonempty_seifertFibration_diff hS hc hsurf hd hy
  have hp := hpiece y hy
  set K := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y
  set Q := connectedComponentIn Sᶜ x
  obtain ⟨h, hmove⟩ := hex
  rcases hp with ⟨⟨F⟩⟩ | ⟨H, hH⟩
  · exact Or.inl ⟨(hdiff F).some.map h.symm⟩
  obtain ⟨e⟩ := nonempty_homeomorph_interior hS hc hsurf hd hy h hmove
  exact Or.inr ⟨{ H with homeomorph := e.trans H.homeomorph }, hH⟩

end Band

section Tori

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {𝒯 : Set (Set M)} {T : Set M}
  {c : ↥(⋃₀ 𝒯) × ℝ → M}

omit [SecondCountableTopology M] in
/-- A collar of the family in the interior makes each torus two-sided. -/
theorem isTwoSided_of_mem (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) F) (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M) (hT : T ∈ 𝒯) :
    IsTwoSided T := by
  let i : T → ↥(⋃₀ 𝒯) := Set.inclusion (subset_sUnion_of_mem hT)
  have hi : IsOpenEmbedding i := TorusFamily.isOpenEmbedding_inclusion hfin hdis hinc hT
  have h := isTwoSided_of_isOpenEmbedding_real_of_disjoint (c := c ∘ Prod.map i id)
    (hc.comp (hi.prodMap IsOpenEmbedding.id)) ?_
  · rwa [show (fun x : T => (c ∘ Prod.map i id) (x, (0 : ℝ))) = Subtype.val from
      funext fun x => h0 (i x), Subtype.range_coe] at h
  · rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
    exact disjoint_compl_right.mono_left ((range_comp_subset_range _ _).trans hint)

omit [T2Space M] [SecondCountableTopology M] in
/-- An incompressible torus is an incompressible surface. -/
theorem isIncompressible_of_isIncompressibleTorus [T2Space M] [SecondCountableTopology M]
    (hT : IsIncompressibleTorus (𝓡∂ 3) T) : IsIncompressible T := by
  obtain ⟨e⟩ := TorusFamily.nonempty_homeomorph hT
  have hS : TopManifold.IsTopologicalManifold 2 T :=
    TopManifold.isTopologicalManifold_torus.of_homeomorph e
  exact (isLoopIncompressible_of_isPi1Injective hS
    (TorusFamily.isPi1Injective hT)).isIncompressible_of_torus
      TopManifold.IsTopologicalManifold.of_chartedSpace ⟨e.symm⟩

/-- **The family of tori.**  A finite family of disjoint incompressible tori with a collar in the
interior whose compact pieces are Seifert fibred or hyperbolic with a property of the volume
consists of two-sided incompressible tori, and the components of its complement are Seifert fibred
or hyperbolic with that property. -/
theorem torusFamily_of_pieces (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒯, IsIncompressibleTorus (𝓡∂ 3) F) (hc : IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M) (Φ : ℝ≥0∞ → Prop)
    (hpiece : ∀ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      Nonempty (SeifertFibration ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y))ᶜ, Φ H.volume) :
    (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
      ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
        ∃ H : Hyperbolic.CompleteStructure
          ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M), Φ H.volume := by
  refine ⟨fun T hT => ⟨⟨(TorusFamily.nonempty_homeomorph (hinc T hT)).some.symm⟩,
    isTwoSided_of_mem hfin hdis hinc hc h0 hint hT,
    isIncompressible_of_isIncompressibleTorus (hinc T hT)⟩, fun x hx => ?_⟩
  refine component_of_pieces (hfin.isCompact_sUnion fun F hF => TorusFamily.isCompact (hinc F hF))
    hc (TorusUniqueness.manifoldInterior_sUnion_tori hfin hdis hinc) ?_ h0 Φ hpiece hx
  rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
  exact disjoint_compl_right.mono_left hint

end Tori

end Manifold3.GeometricDecompositionTransfer

end
