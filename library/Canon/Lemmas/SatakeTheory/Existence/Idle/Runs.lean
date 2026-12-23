import Canon.Lemmas.LanglandsTheory.UnitLocus.NodeExtension
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.PushAgreeing

/-!
# Idle runs of steps

A run of steps of a chain is idle when the bundles just before and just after it agree: their
identification off the points that the run reaches extends over these points.  Finitely many
functions decide this for the runs under a given one in all morphisms of chains, so morphisms keep
idle runs, and those with injective maps of algebras reflect them.

## Main definitions

* `SatakeTheory.IsIdleRun A D`: the run `D` of the chain `A` is idle.

## Main results

* `SatakeTheory.exists_finset_isIdleRun`: the functions that decide it.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsStatement.FactorisationOperation

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- A run of steps is idle when the identification off its points of the bundles just before and
just after it extends over the points. -/
def IsIdleRun [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H))
    (D : RootSet A.operation) : Prop :=
  UnitLocus.NodesAgree A (n₀ := D.before) (n₁ := D.after) (m := D.after.offPoints D.labels)
    D.agreesOff_before_after.around_le (D.after.around_le_offPoints D.labels)
    (𝟙 (D.before.disc A.points))

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]

/-- **Finitely many functions decide whether runs are idle**: they vanish after a morphism of
chains exactly when the run of the part under the given one is idle. -/
theorem exists_finset_isIdleRun (A : ChainPoint.{u, w} X (hopfGroup k H))
    (D : RootSet A.operation) :
    ∃ T : Finset A.algebra, ∀ (B : ChainPoint.{u, w} X (hopfGroup k H)) (f : ChainPoint.Hom A B)
      (D' : RootSet B.operation), RootSet.IsComap f.operation D D' →
        (IsIdleRun B D' ↔ ∀ r ∈ T, f.map.hom r = 0) := by
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_nodesAgree A (n₀ := D.before) (n₁ := D.after)
    D.agreesOff_before_after.around_le (D.after.around_le_offPoints D.labels) rfl rfl rfl
  refine ⟨T, fun B f D' h => ?_⟩
  have hL := LanglandsSpectral.labels_eq_image h
  exact hT B f D'.agreesOff_before_after.around_le (D'.after.around_le_offPoints D'.labels)
    (𝟙 (D'.before.disc B.points)) rfl h.before_le_lift h.after_le_lift
    (LanglandsSpectral.offPoints_le_lift f hL h.after_le_lift) rfl rfl rfl hL.subset

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
  {D : RootSet A.operation} {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D')

include h

/-- **Morphisms keep idle runs.** -/
theorem IsIdleRun.map (hD : IsIdleRun A D) : IsIdleRun B D' := by
  obtain ⟨T, hT⟩ := exists_finset_isIdleRun A D
  have hA := (hT A (𝟙 A) D (RootSet.isComap_id_iff.2 rfl)).1 hD
  exact (hT B f D' h).2 fun r hr => by rw [show r = 0 from hA r hr, map_zero]

/-- **Morphisms with injective maps of algebras reflect idle runs.** -/
theorem isIdleRun_iff_of_injective (hf : Function.Injective f.map.hom) :
    IsIdleRun A D ↔ IsIdleRun B D' := by
  obtain ⟨T, hT⟩ := exists_finset_isIdleRun A D
  exact ⟨fun hD => hD.map f h, fun hD => (hT A (𝟙 A) D (RootSet.isComap_id_iff.2 rfl)).2
    fun r hr => (map_eq_zero_iff _ hf).1 ((hT B f D' h).1 hD r hr)⟩

end SatakeTheory

end
