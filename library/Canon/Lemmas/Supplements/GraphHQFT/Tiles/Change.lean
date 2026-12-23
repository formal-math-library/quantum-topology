/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Basic
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.EndIsotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SurfaceTiles
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension

/-!
# Other tiles of a coloured surface

A diffeomorphism of a coloured surface carries given tiles around the marked points to others.  The
ends of coloured cobordisms that it changes are isomorphic to the former ones.

## Main results

* `FurtherTheory.GraphHQFT.Tiles.exists_diffeomorph`: the diffeomorphism.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat Clasper HQFT
open FurtherTheorems.GraphHQFT (unitTile)
open FurtherTheorems.GraphHQFT.Thickening
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.Tiles

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Two families of tiles are matched by an isotopy that keeps the marks. -/
theorem exists_isotopy {M : MarkedSurface X x} (T T' : Tiles M) :
    ∃ ψ : SupportedIsotopy (𝓡 2) M.M, M.KeepsMarks ψ ∧
      ∀ a, ∀ᶠ q in 𝓝ˢ unitTile, ψ.toFun 1 (T.tile a q) = T'.tile a q := by
  have := M.finite_marks.to_subtype
  obtain ⟨ψ, hψ, hr, hb⟩ := exists_isotopy_isTile T.isTile T'.isTile
    (fun a => (T.tile_mark a).trans (T'.tile_mark a).symm)
    (fun a => (M.direction a).someVector_ne_zero) T.tile_direction T'.tile_direction
    T.tile_disjoint T'.tile_disjoint (HQFTExterior.finite_basepoints _).isClosed T.tile_basepoints
    T'.tile_basepoints
  exact ⟨ψ, ⟨hb, fun t a => T.tile_mark a ▸ hr a t⟩, hψ⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The tiles of a coloured surface are changed** by a diffeomorphism `h`.  If it is put before
the identification of an end of a coloured graph, then an automorphism of the graph, which carries
every track to itself, carries the former identification to the new one. -/
theorem exists_diffeomorph {M : ColouredSurface S φ} (T T' : Tiles M.toMarkedSurface) :
    ∃ h : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M.M, (∀ a, ∀ᶠ q in 𝓝ˢ unitTile, h (T.tile a q) = T'.tile a q) ∧
      ∀ {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o), ∃ (f : P.Iso P) (t : M.EndIso P o),
        t.toDiffeomorph = h.trans r.toDiffeomorph ∧ f.arc = .refl _ ∧ f.coupon = .refl _ ∧
        (∀ {p e} (γ : P.Track p e), f.MapsTrack γ γ) ∧
        (∀ {p b} (γ : P.Track p (.inl b)) hb H, f.colourIso hb γ γ H = Iso.refl _) ∧
        (r.Carries t (.refl M rfl) f.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) ∧
        ∀ {N : ColouredSurface S φ} (s : N.EndIso P (!o)), s.Carries s (.refl N rfl) f.toDiffeomorph
          fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h := by
  obtain ⟨ψ, hψ, hT⟩ := T.exists_isotopy T'
  refine ⟨ψ.diffeo 1, hT, fun {P o} r => ?_⟩
  obtain ⟨F, ha, hc, ht, hi, hr, ho⟩ := r.exists_iso_moved hψ
  refine ⟨F, r.moved hψ, rfl, ha, hc, ht, fun γ hb H => by
    obtain ⟨e, he⟩ := hi γ γ hb H
    exact he, ColouredSurface.EndIso.carries_iff.2
    ⟨fun m => (hr m).symm, fun {p a} γ hr h => ?_⟩, fun {N} s =>
      ColouredSurface.EndIso.carries_iff.2 ⟨fun m => (ho _).symm, fun {p a} γ hr h => ?_⟩⟩
  · have key : ∀ {q : P.Point} (τ : P.Track q (.inl (r.tip a).1)) (h₁ : F.MapsTrack (r.track γ) τ)
        (h₂ : MarkedSurface.MapsTrack (r.moved hψ).toFun γ τ), (r.moved hψ).colourIso γ τ h₂ =
          r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫ F.colourIso hr (r.track γ) τ h₁ := by
      intro q τ h₁ h₂
      have h₃ : MarkedSurface.MapsTrack r.toFun γ τ := hψ.mapsTrack h₂
      obtain rfl := r.eq_point h₃
      obtain rfl := r.mapsTrack_iff.1 h₃
      obtain ⟨e, he⟩ := hi _ _ hr h₁
      rw [he]
      exact (Iso.trans_refl _).symm
    exact key _ h _
  · obtain ⟨e, he⟩ := hi _ _ hr h
    rw [he]
    exact (Iso.trans_refl _).symm

end FurtherTheory.GraphHQFT.Tiles

end
