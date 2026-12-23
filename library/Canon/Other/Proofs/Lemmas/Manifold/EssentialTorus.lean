import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Distinct
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialSurface
import Canon.Other.Proofs.Manifold.ThreeManifold.EssentialTorus

/-!
# Essential tori are essential surfaces

A non-empty surface of a compact space is parallel to no cusp, so the essential tori of a compact
manifold are exactly the two-sided essential surfaces homeomorphic to the torus.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

theorem manifoldBoundary_eq_empty_of_homeomorph_torus (φ : S ≃ₜ Torus) :
    manifoldBoundary 2 S = ∅ := by
  have h := image_manifoldBoundary (n := 2) φ
  rw [manifoldBoundary_eq_empty_iff.2 manifoldInterior_torus] at h
  exact image_eq_empty.1 h

/-- A non-empty subset of a compact space bounds no cusp. -/
theorem not_isCuspParallel_of_compactSpace [CompactSpace M] (hS : S.Nonempty) :
    ¬ IsCuspParallel S := fun ⟨h, hh, _⟩ => by
  have : CompactSpace (S × Ici (0 : ℝ)) := hh.compactSpace
  have hI : IsCompact (Ici (0 : ℝ)) := by
    have hne : Nonempty S := hS.to_subtype
    have := (isCompact_univ (X := S × Ici (0 : ℝ))).image
      (continuous_subtype_val.comp continuous_snd)
    rwa [image_univ, range_comp, Prod.snd_surjective.range_eq, image_univ, Subtype.range_coe]
      at this
  exact (not_bddAbove_Ici _) hI.bddAbove

/-- The essential tori of a compact Hausdorff space are the two-sided essential surfaces
homeomorphic to the torus. -/
theorem isEssentialTorus_iff_isEssentialSurface [T2Space M] [CompactSpace M] :
    IsEssentialTorus S ↔ IsEssentialSurface S ∧ IsTwoSided S ∧ Nonempty (S ≃ₜ Torus) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have key : ∀ φ : S ≃ₜ Torus, IsCompact S ∧ ∀ x ∈ S, connectedComponentIn S x = S := fun φ => by
    have := φ.symm.compactSpace
    refine ⟨isCompact_iff_compactSpace.2 this, fun x hx => ?_⟩
    refine (isConnected_iff_connectedSpace.2 ?_).isPreconnected.connectedComponentIn hx
    exact φ.symm.surjective.connectedSpace φ.symm.continuous
  constructor
  · rintro ⟨⟨⟨φ⟩, hint, hts, hinj⟩, hbp, -⟩
    obtain ⟨hcpt, hcc⟩ := key φ
    have hb := manifoldBoundary_eq_empty_of_homeomorph_torus φ
    have hd : S ∩ manifoldBoundary 3 M = ∅ :=
      disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun x hx h => h (hint hx))
    have hp : IsProperlyEmbeddedSurface S :=
      ⟨hcpt.isClosed, isTopologicalManifoldWithBoundary_torus.of_homeomorph φ.symm,
        by rw [hb, image_empty, hd], hts.isLocallyBicollared⟩
    refine ⟨⟨hp, ⟨φ.symm (1, 1), (φ.symm (1, 1)).2⟩, hinj,
      ⟨hp, fun a _ ha => absurd ha (by rw [hb]; exact id)⟩, ?_, ?_, ?_, ?_⟩, hts, ⟨φ⟩⟩
    · intro x hx
      rw [hcc x hx]
      exact ⟨fun ψ => isEmpty_projectivePlane_homeomorph_torus.false (φ.symm.trans ψ)⟩
    · rintro x hx ⟨ψ⟩
      rw [hcc x hx] at ψ
      exact (isEmpty_sphere_homeomorph_torus.false (φ.symm.trans ψ)).elim
    · rintro x hx ⟨ψ⟩
      rw [hcc x hx] at ψ
      exact (isEmpty_disc_homeomorph_torus.false (φ.symm.trans ψ)).elim
    · intro x hx _ _
      rwa [hcc x hx]
  · rintro ⟨h, hts, ⟨φ⟩⟩
    obtain ⟨-, hcc⟩ := key φ
    have hd := h.properlyEmbedded.boundary_eq
    rw [manifoldBoundary_eq_empty_of_homeomorph_torus φ, image_empty] at hd
    refine ⟨⟨⟨φ⟩, fun x hx => by_contra fun hn => ?_, hts, h.isPi1Injective⟩, ?_,
      not_isCuspParallel_of_compactSpace h.nonempty⟩
    · exact (hd.symm ▸ (⟨hx, hn⟩ : x ∈ S ∩ manifoldBoundary 3 M) : x ∈ (∅ : Set M))
    · obtain ⟨x, hx⟩ := h.nonempty
      have hbp := h.not_boundaryParallel x hx
      rw [hcc x hx] at hbp
      exact hbp ⟨fun ψ => isEmpty_sphere_homeomorph_torus.false (φ.symm.trans ψ)⟩
        ⟨fun ψ => isEmpty_disc_homeomorph_torus.false (φ.symm.trans ψ)⟩

end Canon
