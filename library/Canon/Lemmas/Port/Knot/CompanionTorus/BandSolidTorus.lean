import Canon.Lemmas.Port.Knot.CompanionTorus.BandBoundary
import Canon.Lemmas.Port.Manifold.SolidTorusFilling

/-!
# The region cut open along a band is a solid torus

The region cut open is a manifold in `S¹ × ℂ` with torus boundary and null-homotopic meridian,
hence a solid torus extending the parametrisation of the boundary, so it is a square times the
circle.
Handles are assumed to straighten.

## Main results

* `Port.CompanionTorus.IsTorusBand.exists_homeomorph_cutRegion`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped unitInterval Real

namespace Port

namespace CompanionTorus

variable {X : Set (Circle × ℂ)} {b : C((Circle × I) × ℝ, X)} {o i : C(Torus, X)}

namespace IsTorusBand

/-- An open part of the region cut open off its boundary is open in `S¹ × ℂ`. -/
theorem isOpen_image_of_subset_compl (h : IsTorusBand b o i) {W : Set (cutRegion b)}
    (hW : IsOpen W) (hWb : W ⊆ (cutBoundary b o i)ᶜ) :
    IsOpen ((fun y : cutRegion b => ((y : X) : Circle × ℂ)) '' W) := by
  obtain ⟨Ω, hΩ, rfl⟩ :=
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.isOpen_iff).1 hW
  convert h.isOpen_image_cutRegion_diff.inter hΩ using 1
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hWb hw, rfl⟩, hw⟩
  · rintro ⟨⟨w, -, rfl⟩, hw⟩
    exact ⟨w, hw, rfl⟩

/-- The region cut open is connected, as it has connected boundary and no bounded component is
open in `S¹ × ℂ`. -/
theorem preconnectedSpace_cutRegion (h : IsTorusBand b o i)
    (hc : IsPreconnected (cutBoundary b o i)) : PreconnectedSpace (cutRegion b) := by
  have := h.compactSpace_cutRegion
  obtain ⟨hY, -⟩ := h.isTopologicalManifoldWithBoundary_cutRegion
  have := hY.locallyPathConnectedSpace
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  let ι : cutRegion b → Circle × ℂ := fun y => ((y : X) : Circle × ℂ)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  -- each component reaches the boundary
  have hmeet : ∀ y : cutRegion b, (connectedComponent y ∩ cutBoundary b o i).Nonempty := fun y => by
    by_contra he
    have hsub : connectedComponent y ⊆ (cutBoundary b o i)ᶜ := fun w hw hw' => he ⟨w, hw, hw'⟩
    have ho : IsOpen (ι '' connectedComponent y) :=
      h.isOpen_image_of_subset_compl isOpen_connectedComponent hsub
    have hk : IsCompact (ι '' connectedComponent y) :=
      isClosed_connectedComponent.isCompact.image hι.continuous
    rcases isClopen_iff.1 (⟨hk.isClosed, ho⟩ : IsClopen (ι '' connectedComponent y)) with hE | hE
    · exact (image_nonempty.2 ⟨y, mem_connectedComponent⟩).ne_empty hE
    · exact noncompact_univ (Circle × ℂ) (hE ▸ hk)
  refine ⟨isPreconnected_of_forall_pair fun x _ y _ => ?_⟩
  obtain ⟨x', hx, hx'⟩ := hmeet x
  obtain ⟨y', hy, hy'⟩ := hmeet y
  refine ⟨connectedComponent x, subset_univ _, mem_connectedComponent, ?_,
    isPreconnected_connectedComponent⟩
  rw [connectedComponent_eq hx, connectedComponent_eq (hc.subset_connectedComponent hx' hy'),
    ← connectedComponent_eq hy]
  exact mem_connectedComponent

/-- The solid torus filling the region cut open, extending a parametrisation of its boundary whose
meridian is null-homotopic. -/
theorem exists_homeomorph_solidTorus (H : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    (h : IsTorusBand b o i) (B : C(Torus, cutRegion b)) (hBi : Injective B)
    (hBr : range B = cutBoundary b o i)
    (hnull : (⟨fun z => B (1, z), by fun_prop⟩ : C(Circle, cutRegion b)).Nullhomotopic) :
    ∃ F : SolidTorus ≃ₜ cutRegion b, ∀ t, F (SolidTorus.boundaryMap t) = B t := by
  have := h.compactSpace_cutRegion
  obtain ⟨hY, hYb⟩ := h.isTopologicalManifoldWithBoundary_cutRegion
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have := h.preconnectedSpace_cutRegion (hBr ▸ isPreconnected_range B.continuous)
  exact exists_homeomorph_solidTorus_of_torusBoundary H
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) hY
    (fun _ hW hWb => h.isOpen_image_of_subset_compl hW (hYb ▸ hWb)) B hBi (hBr.trans hYb.symm)
    hnull

/-- **The region cut open is a square times the circle**, compatibly with the two tori and the
faces of the cut. -/
theorem exists_homeomorph_cutRegion (H : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    (h : IsTorusBand b o i) :
    ∃ G : (I × I) × Circle ≃ₜ cutRegion b,
      (∀ a ζ, (G ((a, 0), ζ) : X) = o (Circle.exp (π / 2 + π * a), ζ)) ∧
      (∀ a ζ, (G ((a, 1), ζ) : X) ∈ range i) ∧
      (∀ r ζ, (G ((0, r), ζ) : X) = b ((ζ, r), 1 / 4)) ∧
      ∀ r ζ, (G ((1, r), ζ) : X) = b ((ζ, r), -(1 / 4)) := by
  obtain ⟨D, B, hD, hBi, hBr, h0, h1, hl, hr, hnull⟩ := h.exists_boundaryParam
  obtain ⟨F, hF⟩ := exists_homeomorph_solidTorus H h B hBi hBr hnull
  let G : (I × I) × Circle ≃ₜ cutRegion b :=
    ((Homeomorph.prodComm _ _).trans ((Homeomorph.refl Circle).prodCongr D.symm)).trans F
  have key : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1) → ∀ ζ,
      ∃ z, D (SolidTorus.boundaryMap (ζ, z)).2 = p ∧ G (p, ζ) = B (ζ, z) := fun p hp ζ => by
    have hn : ‖(D.symm p : ℂ)‖ = 1 := by rw [hD, D.apply_symm_apply]; exact hp
    refine ⟨⟨(D.symm p : ℂ), mem_sphere_zero_iff_norm.2 hn⟩, ?_, ?_⟩
    · exact D.apply_symm_apply p
    · show F (ζ, D.symm p) = _
      rw [← hF]
      rfl
  refine ⟨G, fun a ζ => ?_, fun a ζ => ?_, fun r ζ => ?_, fun r ζ => ?_⟩
  · obtain ⟨z, hz, hG⟩ := key (a, 0) (.inr (.inl rfl)) ζ
    rw [hG, h0 ζ z (by rw [hz]), hz]
  · obtain ⟨z, hz, hG⟩ := key (a, 1) (.inr (.inr rfl)) ζ
    rw [hG]
    exact h1 ζ z (by rw [hz])
  · obtain ⟨z, hz, hG⟩ := key (0, r) (.inl (.inl rfl)) ζ
    rw [hG, hl ζ z (by rw [hz]), hz]
  · obtain ⟨z, hz, hG⟩ := key (1, r) (.inl (.inr rfl)) ζ
    rw [hG, hr ζ z (by rw [hz]), hz]

end IsTorusBand

end CompanionTorus

end Port

end
