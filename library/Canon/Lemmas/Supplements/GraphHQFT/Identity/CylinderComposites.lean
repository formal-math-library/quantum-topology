/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.ExistsCylinder
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Composites
import Canon.Lemmas.Supplements.GraphHQFT.Identity.SmallTiles
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Exists
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Fit

/-!
# Composites with cylinders

Composites of a coloured cobordism with cylinders over its ends represent the same morphism.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_cylinder_composite`
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_composite_cylinder`
-/

open Filter Topology CategoryTheory TensorCat DefectTQFT HQFT
open FurtherTheorems.GraphHQFT (unitTile)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- There are small squares around the marked points that are tiles. -/
theorem ColouredSurface.exists_small_tiles (M : ColouredSurface S φ) :
    ∃ (r : M.marks → ℝ) (T : Tiles M.toMarkedSurface), M.AreSizes (fun a => 3 * r a) ∧
      M.AreSizes r ∧ ∀ a, ∀ q ∈ unitTile, T.tile a q = M.tile a (r a) q := by
  obtain ⟨r, h, hr, hb⟩ := M.exists_small_sizes
  obtain ⟨T, hT⟩ := M.exists_tiles_eq hr hb
  exact ⟨r, T, h, hr, hT⟩

namespace ColouredCobordism

variable {M N : ColouredSurface S φ} (P : ColouredCobordism M N)

/-- A composite with a cylinder over the incoming surface represents the same morphism. -/
theorem exists_cylinder_composite :
    ∃ (P' : ColouredCobordism M N) (W : ColouredCobordism M M) (Q : ColouredCobordism M N),
      P.SameMorphism P' ∧ Nonempty W.Cylinder ∧ Nonempty (W.Composite P' Q) ∧
        P'.SameMorphism Q := by
  obtain ⟨r, T, h, hr, hT⟩ := M.exists_small_tiles
  obtain ⟨T'⟩ := nonempty_tiles N.toMarkedSurface
  obtain ⟨P', ⟨f, hf⟩, hP, -⟩ := P.exists_fitsTiles T T'
  have := M.finite_marks.to_subtype
  obtain ⟨Q, hQ, hc⟩ := P'.exists_composite₀ h hr (Finite.equivFin M.marks) fun a q hq =>
    (congrArg P'.source.toFun (hT a q hq)).symm.trans ((hP a).self_of_nhdsSet q hq)
  exact ⟨P', _, Q, .isomorphism f hf, ⟨M.cylinderData hr _⟩, hc, hQ⟩

/-- A composite with a cylinder over the outgoing surface represents the same morphism. -/
theorem exists_composite_cylinder :
    ∃ (P' : ColouredCobordism M N) (W : ColouredCobordism N N) (Q : ColouredCobordism M N),
      P.SameMorphism P' ∧ Nonempty W.Cylinder ∧ Nonempty (P'.Composite W Q) ∧
        P'.SameMorphism Q := by
  obtain ⟨r, T', h, hr, hT⟩ := N.exists_small_tiles
  obtain ⟨T⟩ := nonempty_tiles M.toMarkedSurface
  obtain ⟨P', ⟨f, hf⟩, -, hP⟩ := P.exists_fitsTiles T T'
  have := N.finite_marks.to_subtype
  obtain ⟨Q, hQ, hc⟩ := P'.exists_composite₁ h hr (Finite.equivFin N.marks) fun a q hq =>
    (congrArg P'.target.toFun (hT a q hq)).symm.trans ((hP a).self_of_nhdsSet q hq)
  exact ⟨P', _, Q, .isomorphism f hf, ⟨N.cylinderData hr _⟩, hc, hQ⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
