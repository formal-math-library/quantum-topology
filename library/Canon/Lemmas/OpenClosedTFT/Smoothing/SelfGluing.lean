/-
Gluing two ends of a surface with corners that contain all corners.
-/
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.SelfGluing
import Canon.Lemmas.OpenClosedBordism.Corner
import Canon.Lemmas.OpenClosedTFT.Smoothing.Surface

/-!
# Surfaces with boundary from surfaces with corners

If two ends of a compact surface with corners contain all its corners, the surface with these ends
glued has no corners, so it is a surface with boundary.

## Main result

* `OpenClosedTFT.exists_selfGluing`.
-/

open Set Function Topology Manifold Manifold.SelfGluing
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTFT

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 1) N]
  {W : Type} [TopologicalSpace W] [ChartedSpace QuarterSpace W]
  {c : Bool → EuclideanHalfSpace 1 × N → W}

/-- A surface without corners is a surface with boundary. -/
theorem exists_halfPlane_of_not_isCornerPoint [T2Space W] [IsManifold quarterPlane ∞ W]
    (h : ∀ w : W, ¬ IsCornerPoint w) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M) (e : W ≃ₜ M), IsLocalDiffeomorph quarterPlane (𝓡∂ 2) ∞ e := by
  let C : CornerOpenings W Empty :=
    { collar := Empty.elim
      isLocalDiffeomorph_collar := fun i => i.elim
      injective_collar := fun i => i.elim
      disjoint_range := fun i => i.elim
      exists_corner := fun x hx => absurd hx (h x) }
  exact ⟨C.Opened, inferInstance, inferInstance, inferInstance, Homeomorph.refl W, fun w =>
    C.isLocalDiffeomorphAt_toOpened fun hw => (mem_iUnion.1 hw).choose.elim⟩

/-- A point of the half line times a curve is not a corner if its height is positive. -/
theorem not_isCornerPoint_of_pos [IsManifold (𝓡∂ 1) ∞ N] {p : EuclideanHalfSpace 1 × N}
    (hp : 0 < halfLineCoord p.1) : ¬ IsCornerPoint p := by
  have h := not_isCornerPoint_of_isLocalDiffeomorphAt (W := EuclideanHalfSpace 1 × N)
    (f := fun q : ℝ × N => (halfLineMk (halfLineCoord p.1 + q.1), q.2)) (y := p.2)
    (isLocalDiffeomorphAt_prod_halfLineMk_add (by simpa using hp))
  simpa using h

/-- **Gluing two ends of a surface with corners.**  If two disjoint collared ends contain all
corners, the surface with these ends glued is a compact surface with boundary: it consists of the
band about the seam and of the surface without its ends, which overlap by the gluing map. -/
theorem exists_selfGluing [T2Space W] [CompactSpace W] [IsManifold quarterPlane ∞ W]
    [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 1) ∞ N]
    (hc : ∀ b, IsLocalDiffeomorph quarterPlane quarterPlane ∞ (c b)) (hi : ∀ b, Injective (c b))
    (hdis : Disjoint (range (c false)) (range (c true)))
    (hcorner : ∀ w : W, IsCornerPoint w → ∃ b y, c b (halfLineMk 0, y) = w) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 2) M)
      (_ : IsManifold (𝓡∂ 2) ∞ M), T2Space M ∧ CompactSpace M ∧
      ∃ (j : band N → M) (k : offEnds (fun b => (hc b).contMDiff.continuous) → M),
        IsLocalDiffeomorph quarterPlane (𝓡∂ 2) ∞ j ∧ IsLocalDiffeomorph quarterPlane (𝓡∂ 2) ∞ k ∧
        Injective j ∧ Injective k ∧ (∀ m, m ∈ range j ∨ m ∈ range k) ∧
        ∀ p w, j p = k w ↔ halfLineCoord p.1.1 ≠ 1 ∧ side c p = w := by
  have hoff : ∀ w : offEnds (fun b => (hc b).contMDiff.continuous), ¬ IsCornerPoint w := by
    intro w hw
    obtain ⟨b, y, h⟩ := hcorner w ((isLocalDiffeomorph_subtype_val _ w).isCornerPoint_iff.2 hw)
    refine w.2 (mem_iUnion.2 ⟨b, _, ?_, h⟩)
    show halfLineCoord (halfLineMk 0) ≤ 0
    rw [halfLineCoord_mk_of_nonneg le_rfl]
  rcases isEmpty_or_nonempty N with hN | hN
  · have hall : ∀ w : W, w ∈ offEnds (fun b => (hc b).contMDiff.continuous) := fun w h => by
      obtain ⟨b, q, -⟩ := mem_iUnion.1 h
      exact hN.false q.2
    obtain ⟨M, i₁, i₂, i₃, e, he⟩ := exists_halfPlane_of_not_isCornerPoint (W := W) fun w hw =>
      hN.false (hcorner w hw).choose_spec.choose
    have hB : IsEmpty (band N) := ⟨fun p => hN.false p.1.2⟩
    exact ⟨M, i₁, i₂, i₃, e.t2Space, e.compactSpace, isEmptyElim, fun w => e w, isEmptyElim,
      fun w => (isLocalDiffeomorph_subtype_val _ w).comp _ _ (he w), isEmptyElim,
      e.injective.comp Subtype.val_injective,
      fun m => .inr ⟨⟨e.symm m, hall _⟩, e.apply_symm_apply m⟩, isEmptyElim⟩
  · obtain ⟨D, hU, hσ, hD, hT2, hcpt⟩ := exists_gluing hc hi hdis
    have := OpenGluing.isManifold hD
    have hcor : ∀ x : D.Space, ¬ IsCornerPoint x := by
      intro x hx
      obtain ⟨p | w, rfl⟩ := D.surjective_proj x
      · have h1 := (OpenGluing.isLocalDiffeomorphAt_inl hD p).isCornerPoint_iff.1 hx
        exact not_isCornerPoint_of_pos p.2.1
          ((isLocalDiffeomorph_subtype_val _ p).isCornerPoint_iff.2 h1)
      · exact hoff w ((OpenGluing.isLocalDiffeomorphAt_inr hD w).isCornerPoint_iff.1 hx)
    obtain ⟨M, i₁, i₂, i₃, e, he⟩ := exists_halfPlane_of_not_isCornerPoint hcor
    refine ⟨M, i₁, i₂, i₃, e.t2Space, e.compactSpace, e ∘ D.inl, e ∘ D.inr,
      fun p => (OpenGluing.isLocalDiffeomorphAt_inl hD p).comp _ _ (he _),
      fun w => (OpenGluing.isLocalDiffeomorphAt_inr hD w).comp _ _ (he _),
      e.injective.comp D.inl_injective, e.injective.comp D.inr_injective, fun m => ?_,
      fun p w => ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective m
      obtain ⟨p | w, rfl⟩ := D.surjective_proj x
      · exact .inl ⟨p, rfl⟩
      · exact .inr ⟨w, rfl⟩
    · refine e.injective.eq_iff.trans (D.inl_eq_inr_iff.trans ?_)
      rw [hU]
      exact and_congr_right fun h => by rw [← hσ p h, Subtype.ext_iff]

end OpenClosedTFT
