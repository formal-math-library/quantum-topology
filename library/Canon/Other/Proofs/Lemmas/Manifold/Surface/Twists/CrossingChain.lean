import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Mathlib.Logic.Relation

/-!
# Chains of curves crossing once

Two curves are chained inside a set if a succession of curves leads from the one to the other,
each carried to the next by an isotopy inside the set or crossing it once, both then lying in the
set. Chained curves are twist equivalent inside the set, and so separate it or not alike.

## Main definitions

* `IsCrossingChainIn U γ δ`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {U : Set F} {γ δ ε : SimpleClosedCurve (𝓡 2) F}

variable (U) in
/-- A link of a chain: an isotopy inside the set, or two curves of the set crossing once. -/
def IsChainLink (γ δ : SimpleClosedCurve (𝓡 2) F) : Prop :=
  (∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' γ.range = δ.range) ∨
    γ.range ⊆ U ∧ δ.range ⊆ U ∧ γ.IsTransverse δ ∧ (γ.range ∩ δ.range).ncard = 1

variable (U) in
/-- A succession of links leads from the one curve to the other. -/
def IsCrossingChainIn : SimpleClosedCurve (𝓡 2) F → SimpleClosedCurve (𝓡 2) F → Prop :=
  Relation.EqvGen (IsChainLink U)

namespace IsCrossingChainIn

/-- Curves with the same points are chained. -/
theorem of_range_eq (h : γ.range = δ.range) : IsCrossingChainIn U γ δ :=
  .rel _ _ (.inl ⟨id, .id, by rw [image_id, h]⟩)

/-- Being chained is symmetric. -/
theorem symm (h : IsCrossingChainIn U γ δ) : IsCrossingChainIn U δ γ :=
  Relation.EqvGen.symm _ _ h

/-- Being chained is transitive. -/
theorem trans (h : IsCrossingChainIn U γ δ) (h' : IsCrossingChainIn U δ ε) :
    IsCrossingChainIn U γ ε :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Curves of the set crossing once are chained. -/
theorem of_ncard_eq_one (hγ : γ.range ⊆ U) (hδ : δ.range ⊆ U) (ht : γ.IsTransverse δ)
    (h1 : (γ.range ∩ δ.range).ncard = 1) : IsCrossingChainIn U γ δ :=
  .rel _ _ (.inr ⟨hγ, hδ, ht, h1⟩)

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- Parallels in a band inside an open set are chained. -/
theorem parallel (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (heU : range e ⊆ U) (r s : ℝ) :
    IsCrossingChainIn U (he.parallel r) (he.parallel s) := by
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hU he heU r s
  refine .rel _ _ (.inl ⟨h, hh, ?_⟩)
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  exact congrArg range (funext hmove)

/-- Chained curves are twist equivalent inside the set. -/
theorem isTwistEquivalentIn (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (h : IsCrossingChainIn U γ δ) : IsTwistEquivalentIn U γ δ := by
  induction h with
  | rel a b h =>
    rcases h with ⟨g, hg, him⟩ | ⟨ha, hb, ht, h1⟩
    · exact .of_isIsotopicToIdIn hg him
    · exact isTwistEquivalentIn_of_ncard_eq_one o hU ha hb ht h1
  | refl a => exact .of_range_eq rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A curve chained to one which does not separate the set does not separate it. -/
theorem isPreconnected_diff (o : ManifoldOrientation (𝓡 2) F) (hU : IsOpen U)
    (h : IsCrossingChainIn U γ δ) (hγ : IsPreconnected (U \ γ.range)) :
    IsPreconnected (U \ δ.range) :=
  (h.isTwistEquivalentIn o hU).isPreconnected_diff hγ

end IsCrossingChainIn

end Canon
