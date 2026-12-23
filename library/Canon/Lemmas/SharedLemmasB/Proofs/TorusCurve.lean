import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Skein.Torus.Basic

/-!
# The linear curves on the torus: the two definitions agree

The linear curve `z ↦ (z ^ p, z ^ q)` on the torus `Circle × Circle` is `torusCurve p q`, and
`Canon.torusCurve q p` in the convention that names the coefficient of the meridian, the second
circle, first.  The Dehn filling with the slopes `p / q` in that convention is therefore the gluing
of solid tori whose meridians become the curves `torusCurve q p`.

## Main results

* `SharedLemmasB.TorusCurve.eq_torusCurve`: the two curves are equal, with the integers exchanged.
* `SharedLemmasB.TorusCurve.isDehnFillingVia`: the Dehn filling with given slopes, by the curves.
-/

open Set Topology

namespace SharedLemmasB.TorusCurve

/-- **The two linear curves are equal**, with the two integers exchanged. -/
theorem eq_torusCurve (p q : ℤ) : Canon.torusCurve p q = torusCurve q p := rfl

/-- The Dehn filling of tori `e i` with the slopes `p i / q i` glues the meridians of solid tori to
the curves `torusCurve (q i) (p i)`. -/
theorem isDehnFillingVia {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
    {e : ι → Circle × Circle → M} {j : M → N} {h : ι → Canon.SolidTorus → N} {p q : ι → ℤ}
    {hpq : ∀ i, IsCoprime (p i) (q i)}
    (hf : Canon.IsDehnFillingBy e (fun i => Canon.Slope.ofCoprime (p i) (q i) (hpq i)) j h) :
    Manifold3.IsDehnFillingVia j (fun i => range (e i)) fun i u => e i (torusCurve (q i) (p i) u) :=
  hf.exists_isDehnFillingGluing

end SharedLemmasB.TorusCurve
