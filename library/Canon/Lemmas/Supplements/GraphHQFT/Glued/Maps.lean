/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Maps
import Canon.Lemmas.Supplements.GraphHQFT.GluedSupport
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# Maps off a glued graph

The homotopy classes of maps of two coloured cobordisms that have an end in common contain maps that
match on it.  Together they are a map off the glued graph.

## Main results

* `Supplements.GraphHQFT.exists_matchingReps`: maps of both cobordisms that match.
* `Supplements.GraphHQFT.GluedStrata.exists_map`: the map off the glued graph.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ}

/-- Maps of two coloured cobordisms can be chosen to match on the surface between them. -/
theorem exists_matchingReps (P : ColouredCobordism L M) (R : ColouredCobordism M N) :
    ∃ (g₀ : P.mapClass.Rep) (g₁ : R.mapClass.Rep),
      ∀ m, g₀.1.1 (P.target.offMarks m) = g₁.1.1 (R.source.offMarks m) := by
  obtain ⟨g₀, h₀⟩ := Quotient.exists_rep P.mapClass
  obtain ⟨g, h⟩ := Quotient.exists_rep R.mapClass
  let f : M.mapClass.Rep := ⟨g₀.comap P.target.offMarks fun _ hm =>
    .inl (P.target.toFun_mem_boundaryPoints hm), Eq.trans (congrArg
      (BasedMap.HomotopyClass.comap P.target.offMarks _) h₀) P.target.comap_mapClass⟩
  obtain ⟨H⟩ := R.source.homotopicRel ⟨g, h⟩ f
  obtain ⟨g₁, K, hK, -⟩ := R.exists_homotopyRel ⟨g, h⟩ H (.refl _ _)
  exact ⟨⟨g₀, h₀⟩, g₁, fun m => ((K.apply_one _).symm.trans ((hK 1 m).trans (H.apply_one m))).symm⟩

variable {P : ColouredCobordism L M} {R : ColouredCobordism M N} {g₀ : P.mapClass.Rep}
  {g₁ : R.mapClass.Rep} (hg : ∀ m, g₀.1.1 (P.target.offMarks m) = g₁.1.1 (R.source.offMarks m))
  (D : GluedStrata P R)

include hg

/-- Maps that match on the surface are the same where both parts meet. -/
theorem GluedStrata.map_eq (w : ↥P.graph.supportᶜ) (w' : ↥R.graph.supportᶜ)
    (e : D.gluing.j₀ w.1 = D.gluing.j₁ w'.1) : g₀.1.1 w = g₁.1.1 w' := by
  obtain ⟨m, hw, hw'⟩ := exists_target_eq D.gluing e
  have hm : m ∉ M.marks := fun hm => w.2 (hw ▸ (P.target.mem_marks m).2 hm)
  exact (congrArg g₀.1.1 (Subtype.ext hw.symm)).trans ((hg ⟨m, hm⟩).trans
    (congrArg g₁.1.1 (Subtype.ext hw')))

/-- **The map off a glued graph** that is put together from maps of both parts. -/
theorem GluedStrata.exists_map : ∃ h : C(↥D.graph.supportᶜ, X),
    (∀ (w : ↥P.graph.supportᶜ) (w' : ↥D.graph.supportᶜ), w'.1 = D.gluing.j₀ w.1 →
      h w' = g₀.1.1 w) ∧
    ∀ (w : ↥R.graph.supportᶜ) (w' : ↥D.graph.supportᶜ), w'.1 = D.gluing.j₁ w.1 →
      h w' = g₁.1.1 w := by
  have h₀ : D.gluing.j₀ ⁻¹' D.graph.supportᶜ ⊆ P.graph.supportᶜ := fun v hv h =>
    hv (D.image_support_subset₀ ⟨v, h, rfl⟩)
  have h₁ : D.gluing.j₁ ⁻¹' D.graph.supportᶜ ⊆ R.graph.supportᶜ := fun v hv h =>
    hv (D.image_support_subset₁ ⟨v, h, rfl⟩)
  obtain ⟨h, H₀, H₁⟩ := FieldTheoryResults.HQFTUnique.exists_continuousMap_on_of_cover
    D.gluing.isClosedEmbedding₀ D.gluing.isClosedEmbedding₁ D.gluing.range_union D.graph.supportᶜ
    (g₀.1.1.comp (.inclusion h₀)) (g₁.1.1.comp (.inclusion h₁))
    fun p q => D.map_eq hg ⟨p.1, h₀ p.2⟩ ⟨q.1, h₁ q.2⟩
  exact ⟨h, fun w w' e => (congrArg h (Subtype.ext e)).trans (H₀ ⟨w.1, mem_preimage.2 (e ▸ w'.2)⟩),
    fun w w' e => (congrArg h (Subtype.ext e)).trans (H₁ ⟨w.1, mem_preimage.2 (e ▸ w'.2)⟩)⟩

end Supplements.GraphHQFT

end
