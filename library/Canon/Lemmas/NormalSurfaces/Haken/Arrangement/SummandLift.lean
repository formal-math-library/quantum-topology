/-
A summand of a developing surface develops.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LiftNaming
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandDevelops
import Canon.Lemmas.NormalSurfaces.Haken.LiftDescent

/-!
# Summands of developing coordinates

The lift of a naming of a summand is a naming of the lifted summand.  When the lift has no closed
trace and no twins in one component, the lifted summand is exact, so the summand develops.

## Main results

* `NormalSurfaces.Haken.Naming.IsSummand.lift`: the lifted summand.
* `NormalSurfaces.Haken.Naming.develops_summand`: summands develop.
-/

open NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x y : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  (hκ : ∀ f, κ f * κ (g.partner f) = 1) {N : Naming g hx}

/-- The lifted naming names the lifted summand. -/
theorem IsSummand.lift (hy : N.IsSummand y) : (N.lift hκ).IsSummand (liftCoordinates G y) :=
  fun t a b e hab hae hbe => by
    refine Eq.trans ?_ (hy t.1 a b e hab hae hbe)
    refine count_congr fun i hi => ?_
    have hi' : i < arcSum x (t.1, a) b := hi
    exact (cornerStack_eq _ hab hae hbe hi).trans (cornerStack_eq N.piece hab hae hbe hi').symm

/-- **A summand of developing coordinates develops**, when in the lift no trace closes up and
twins lie in different components. -/
theorem develops_summand (hy : N.IsSummand y)
    (hgy : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    (hexact : ∀ c : τ × G → Fin 4 → Fin 4 → ZMod 2,
      IsEdgeCocycle (liftGluing g κ hκ) c → IsExactCocycle (liftGluing g κ hκ) c)
    (hD : FlagMove.Develops (endPerm x) (sidePerm x) (g.sheetPerm hx)
      fun φ => κ (φ.tetrahedron, φ.face))
    (hne : ∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ).IsTrace p.1 p.2 →
      ¬flagSetoid (endPerm (liftCoordinates G x)) (sidePerm (liftCoordinates G x))
        ((liftGluing g κ hκ).sheetPerm (lift_matching hκ hx)) ((N.lift hκ).twin p).1 p.1)
    (hinf : ∀ p : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ).IsTrace p.1 p.2 →
      {q | (N.lift hκ).traceSetoid p q}.Infinite) :
    FlagMove.Develops (endPerm y) (sidePerm y) (g.sheetPerm hgy)
      fun φ => κ (φ.tetrahedron, φ.face) :=
  develops_of_isExactSurface_lift hκ hgy
    (isExactSurface_summand (IsSummand.lift hκ hy) (lift_matching hκ hgy) hexact
      (isExactSurface_lift hκ hx hD) hne hinf)

end NormalSurfaces.Haken.Naming
