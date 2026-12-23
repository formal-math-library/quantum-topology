/-
Counting the components of a normal surface: statement.
-/
import Canon.NormalSurfaces.Counting
import Canon.NormalSurfaces.Triangulation
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Complexity.Basic
import Canon.TopManifold.Orientation

/-!
# Counting the components of a normal surface

The components of a normal surface given by its coordinates in binary are counted in polynomial
time, sorted by Euler characteristic and orientability.
-/

namespace NormalSurfaces

/-- Agol–Hass–Thurston: there is a deterministic algorithm that reads gluing data of tetrahedra
triangulating a compact 3-manifold, with or without boundary, and a coordinate vector satisfying
the matching equations with at most one square type in each tetrahedron, and works in time
polynomial in the number `t` of tetrahedra and the bit bound `B` of the entries.  Such a vector is
that of a normal surface, and whichever surface `S` has these coordinates, the algorithm returns
the number of its components and a list of component types, each an Euler characteristic and
whether orientable, with the number of components of that type.

Convention: manifolds are topological; numbers are binary and time is measured in the length `L` of the code: entries at most `2 ^ B` make `L` at most a polynomial in `t` and `B`, and `t` and the least such `B` are at most `L + 1`; each pair (Euler characteristic, orientability) is listed once; the Euler characteristic is that of singular homology and an orientation of a surface with boundary is one of its interior.

Catalogue: qt-thm-w-step-counting-normal-surface-components -/
theorem exists_polynomialTime_countComponents :
    ∃ f : {I : Σ n, PartialGluing n × (Fin n × Fin 7 → ℕ) //
          IsCompactManifoldTriangulation I.2.1 ∧
            SatisfiesMatching I.2.1 I.2.2 ∧ HasOneSquareType I.2.2} →
        ℕ × List ((ℤ × Bool) × ℕ),
      Complexity.InFP (fun I => inputCode I.1.2.1 I.1.2.2) componentListCode f ∧
        ∀ I, (∃ S : Set I.1.2.1.space, HasNormalCoordinates I.1.2.1 S I.1.2.2) ∧
          ∀ S : Set I.1.2.1.space, HasNormalCoordinates I.1.2.1 S I.1.2.2 →
            Finite (ConnectedComponents S) ∧ (f I).1 = Nat.card (ConnectedComponents S) ∧
              ((f I).2.map Prod.fst).Nodup ∧ (∀ e ∈ (f I).2, 0 < e.2) ∧
                ∀ (χ : ℤ) (o : Bool),
                  (((f I).2.filter fun e => e.1 = (χ, o)).map Prod.snd).sum =
                    Nat.card {c : ConnectedComponents S //
                      AlgebraicTopology.eulerCharacteristic
                          {p : S // ConnectedComponents.mk p = c} = χ ∧
                        (o = true ↔ Nonempty (TopManifold.Orientation 2
                          {p : S // ConnectedComponents.mk p = c}))} :=
  sorry

end NormalSurfaces
