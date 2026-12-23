import Canon.Lemmas.InfinityCat.Generation.CoherentRestriction
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Straightening.Systems

/-!
# The transports of a point of the span of straightening

A functor `q` from `S` to coCartesian systems over a point and a coCartesian system `r` over `S`
of dimension `0` with the same families give equivalences from the values of the functor to the
∞-category of ∞-categories to the fibres of the fibration of `r`, and over each edge of `S` the
transport of `q` along the edge is a coCartesian transformation between them.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityFoundations SimplicialCategory MonoidalClosed
open CoherentNerve (Chains)

namespace SatakeTheory.RankOne.InfinityCat.Straightening

open _root_.InfinityCat
open LeftStraighten

variable {S : SSet.{u}} {r : SystemSimplex S ⦋0⦌}

variable {n : SimplexCategory} {e : LeftStraighten.Family ((Δ[0] : SSet.{u}) ⊗ Δ[n.len])}
  (g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ S ⊗ Δ[0]) (h : e = r.family.pull g)

/-- The transports of systems over a point, as functors. -/
noncomputable def systemsToCatInfty : coCartesianSystems (Δ[0] : SSet.{u}) ⟶ CatInfty.{u} :=
  coCartesianSystemsToNerve _ ≫ pointCoCartesianFibrationsToCatInfty

/-- A map to a subcomplex that takes each of its simplices once is an isomorphism. -/
theorem isIso_lift_of_existsUnique {A Y : SSet.{u}} {Z : Y.Subcomplex} (f : A ⟶ Y)
    (hf : Subcomplex.range f ≤ Z) (h : ∀ d, ∀ y ∈ Z.obj d, ∃! x, f.app d x = y) :
    IsIso (Subcomplex.lift f hf) := by
  have : ∀ d, IsIso ((Subcomplex.lift f hf).app d) := fun d ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' hx ↦ (h d _ (hf _ ⟨x', rfl⟩)).unique (congrArg Subtype.val hx) rfl, fun y ↦ ?_⟩
    obtain ⟨x, hx, -⟩ := h d y.1 y.2
    exact ⟨x, Subtype.ext hx⟩
  exact NatIso.isIso_of_isIso_app _

end SatakeTheory.RankOne.InfinityCat.Straightening
