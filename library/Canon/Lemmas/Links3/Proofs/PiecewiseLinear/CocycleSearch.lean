import Canon.Lemmas.Links3.Proofs.PiecewiseLinear.EdgeCocycle
import Canon.Lemmas.NormalSurfaces.Decide.CocycleSearch

/-!
# The search for a cocycle that is not exact

The search through lists of numbers that the proofs use decides whether all cocycles of degree one
modulo `p` on the glued tetrahedra are coboundaries, in the official sense of both words.
-/

namespace Published3.Links.EdgeCocycle

open NormalSurfaces

/-- **The search decides whether every official cocycle modulo `p` is an official coboundary.** -/
theorem hasExactCocyclesList_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) (p : ℕ) [NeZero p] :
    hasExactCocyclesList g.numberList p = true ↔
      ∀ c : Fin n → Fin 4 → Fin 4 → ZMod p,
        Published3.IsEdgeCocycle g c → Published3.IsExactCocycle g c :=
  (NormalSurfaces.hasExactCocyclesList_iff p).trans
    (forall_congr' fun _ => imp_congr isEdgeCocycle_iff isExactCocycle_iff)

end Published3.Links.EdgeCocycle
