/-
Realisable tuples of a lattice sum of Seifert type and the moment map of a surface.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Basic

/-!
# Realisable tuples and the moment map of a surface

`Canon.SeifertSumData.IsRealisable` says that unitary matrices in the conjugacy classes of the
points of a tuple, and `h` commutators, have product one. These are the points of the space of the
surface of genus `h` with these classes that the component with number zero of the official
`LieGroup.surfaceMomentMap` sends to one, the holonomies along the paths between the circles being
one.

## Main results

* `Published3.Links.RealisableTuple.isRealisable_iff`
-/

namespace Published3.Links.RealisableTuple

open Canon

/-- **A tuple is realisable** exactly if the component with number zero of the moment map of the
surface of genus `h` takes the value one on the space with the conjugacy classes of the points of
the tuple. -/
theorem isRealisable_iff {n : ℕ} (d : SeifertSumData n) (t : ∀ i, Fin (d.terms i)) :
    d.IsRealisable t ↔
      ∃ p : (Fin d.h → Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin n) ℂ) ×
          ((i : Fin d.s) → MulAction.orbit (ConjAct (Matrix.unitaryGroup (Fin n) ℂ))
            (UnitaryGroup.torus (expTorus (d.point i (t i))))),
        LieGroup.surfaceMomentMap (p.1, fun i => (1, (p.2 i).1)) 0 = 1 := by
  constructor
  · rintro ⟨g, a, b, h⟩
    refine ⟨⟨fun i => (a i, b i), fun i => ⟨_, ConjAct.toConjAct (g i), rfl⟩⟩, ?_⟩
    simp only [LieGroup.surfaceMomentMap, Fin.cons_zero, one_mul, inv_one, mul_one]
    exact h
  · rintro ⟨⟨p, c⟩, h⟩
    choose g hg using fun i => (c i).2
    refine ⟨fun i => ConjAct.ofConjAct (g i), fun i => (p i).1, fun i => (p i).2, ?_⟩
    simp only [LieGroup.surfaceMomentMap, Fin.cons_zero, one_mul, inv_one, mul_one] at h
    simp only [← hg] at h
    exact h

end Published3.Links.RealisableTuple
