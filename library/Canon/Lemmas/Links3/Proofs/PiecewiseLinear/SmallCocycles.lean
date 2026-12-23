import Canon.Lemmas.Links3.Proofs.PiecewiseLinear.EdgeCocycle
import Canon.Lemmas.NormalSurfaces.Crushing.Basic

/-!
# The cocycles modulo two and three on glued tetrahedra

Before a gluing is crushed along a normal sphere, the proofs check that its cocycles of degree one
modulo `2` and modulo `3` are coboundaries. Both words have their official sense.
-/

namespace Published3.Links.EdgeCocycle

/-- **The check is that all official cocycles modulo two and three are official coboundaries.** -/
theorem hasExactSmallCocycles_iff {n : ℕ} (g : TetrahedralGluing (Fin n)) :
    NormalSurfaces.HasExactSmallCocycles g ↔
      (∀ c : Fin n → Fin 4 → Fin 4 → ZMod 2,
        Published3.IsEdgeCocycle g c → Published3.IsExactCocycle g c) ∧
      ∀ c : Fin n → Fin 4 → Fin 4 → ZMod 3,
        Published3.IsEdgeCocycle g c → Published3.IsExactCocycle g c :=
  and_congr (forall_congr' fun _ => imp_congr isEdgeCocycle_iff isExactCocycle_iff)
    (forall_congr' fun _ => imp_congr isEdgeCocycle_iff isExactCocycle_iff)

end Published3.Links.EdgeCocycle
