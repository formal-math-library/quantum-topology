import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalCriterion
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CoherentPoints
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Counit
import Canon.Bridge.Proofs.InfinityCat.SliceTrivialFibration
import Canon.InfinityFoundations.MappingSpace.Proofs.FatFibres
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.OverSliceColimit

/-!
# Colimit invariance gives cofinality

Let a functor between quasicategories be cofinal for colimits.  Then so is the right fibration `q`
of a factorisation, and in a small quasicategory of spaces with the copowers by the slices and by
the fibre of `q` over `d` the equivalence of that fibre with a space of maps is homotopic to a
constant map.  So the fibre, and with it the comma simplicial set under `d`, is weakly
contractible.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CategoryTheory.CartesianMonoidalCategory (fst snd lift)

universe u

namespace SatakeTheory.RankOne.InfinityCat.KanExtensions

/-- A simplicial set whose map to the point is a weak equivalence is contractible. -/
theorem isContractible_of_isWeakEquivalence_toPt {X : SSet.{u}}
    (h : Canon.IsWeakEquivalence (toPt_o X)) : X.IsContractible := by
  intro L hL
  have hb := (HigherCat.Bridge.isWeakEquivalence_iff _).1 h L
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from X) (toPt_o X)]
  refine ⟨fun g ↦ ?_, fun k k' e ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hb.2 (HigherCat.HomotopyClass.mk g)
    obtain ⟨k, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
    rw [HigherCat.HomotopyClass.precomp_mk] at hc
    exact ⟨k, HigherCat.HomotopyClass.mk_eq_mk_iff.1 hc⟩
  · refine HigherCat.HomotopyClass.mk_eq_mk_iff.1 (hb.1 ?_)
    rw [HigherCat.HomotopyClass.precomp_mk, HigherCat.HomotopyClass.precomp_mk]
    exact HigherCat.HomotopyClass.mk_eq_mk_iff.2 e

end SatakeTheory.RankOne.InfinityCat.KanExtensions
