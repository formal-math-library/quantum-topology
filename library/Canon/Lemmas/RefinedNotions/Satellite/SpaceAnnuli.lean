/-
The satellite functor of a framed link and the cabling of surfaces in space.
-/
import Canon.Lemmas.RefinedNotions.Satellite.CableValues
import Canon.Lemmas.RefinedNotions.Satellite.DotFree
import Canon.Lemmas.RefinedNotions.Satellite.ValueRanks

/-!
# The satellites of a framed link, in diagrams and in space

In space a framed link has its cabling functor: the functorial `gl₂` homology of its cables along a
tube, on which annuli act by the maps of surfaces.  In diagrams it has the homology of its
satellites, whose annuli have their maps by movies.  As functors on the surfaces without dots the
two are isomorphic.

## Main results

* `RefinedNotions.nonempty_iso_dotFree_khovanovCabling`: **the satellites of a framed link**.
-/

open CategoryTheory FoamCat FoamCat.KirbyColour Module
open scoped Manifold

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {T : FramedTangle r [] []}
  {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}

/-- **The satellites of a framed link, in diagrams and in space**: for a diagram `T` of the mirror
image of a framed link the homology of its satellite functor, in the degrees of framed links, is
isomorphic to the functor of the cables along the tube, and the isomorphism is natural for all
surfaces without dots.  In space an annulus acts by the map of this surface, in diagrams by its
movie.  The assumption on `A` alone is no further condition, as functorial `gl₂` foam homology
has these properties. -/
theorem nonempty_iso_dotFree_khovanovCabling {A : Lasagna.Theory.{0} k 2} (hA : A.IsKhRTwo)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} {Θ : Knot.Tube K}
    {F : MultilinearFunctor k r} (hF : IsKhovanovCablingFunctor A Θ F) (hT : DrawsMirror T Θ)
    (hΦ : IsSatelliteFunctor T Φ (some fun w => (0, w))) (t : Fin r → ℤ) :
    Nonempty (dotFree k t ⋙ Φ ⋙ tautologicalHomology k ≅ dotFree k t ⋙ F.toFunctor) := by
  obtain ⟨η, -⟩ := hF.exists_cableIso
  have key : ∀ m p,
      FiniteDimensional k ((Φ ⋙ tautologicalHomology k).obj (powerTuple k t m) p) ∧
      FiniteDimensional k (F.toFunctor.obj (powerTuple k t m) p) ∧
      finrank k ((Φ ⋙ tautologicalHomology k).obj (powerTuple k t m) p) =
        finrank k (F.toFunctor.obj (powerTuple k t m) p) := fun m p => by
    obtain ⟨o, ho, hP, hw⟩ := hT m
    obtain ⟨h₁, e₁⟩ := finrank_satellite hΦ t m p o ho
    obtain ⟨h₂, e₂⟩ := finrank_space_framedCable hA Θ m hP (shiftedDegree t p)
    refine ⟨h₁, Module.Finite.equiv (η t m p).symm, e₁.trans ?_⟩
    rw [(η t m p).finrank_eq, e₂, hw]
    rfl
  exact nonempty_dotFree_homology_iso t hΦ.1 F (fun m p => (key m p).1) (fun m p => (key m p).2.1)
    fun m p => (key m p).2.2

end RefinedNotions

end
