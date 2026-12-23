/-
Two tetrahedra with a common face.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two tetrahedra with a common face

An example for notions on gluings of tetrahedra.

## Main definitions

* `Published3.TwoTetrahedra.twoTetrahedra`: the gluing.
* `Published3.TwoTetrahedra.triangles a`: the triangles that cut off the corner `a` of the two
  tetrahedra, as a subset of the glued space.
-/

namespace Published3.TwoTetrahedra

/-- Two tetrahedra glued along their faces opposite to the corner `3`, with equal labels. -/
def twoTetrahedra : PartialGluing 2 where
  pairing f := if f.2 = 3 then some ((1 - f.1, 3), 1) else none
  pairing_symm f g σ h := by
    obtain ⟨t, a⟩ := f
    split_ifs at h with ha
    obtain rfl : a = 3 := ha
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  pairing_ne f g σ h := by
    split_ifs at h with ha
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨t, a⟩ := f
    fin_cases t <;> simp
  pairing_opposite f g σ h := by
    split_ifs at h with ha
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ha

/-- The coordinate at the corner `a` on the two tetrahedra. -/
def coordinate (a : Fin 4) : twoTetrahedra.space → ℝ :=
  Quot.lift (fun u => (u.2 : Fin 4 → ℝ) a) fun u v h => by
    obtain ⟨b, g, σ, hp, -, -, hc⟩ := h
    simp only [twoTetrahedra] at hp
    split_ifs at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    exact (hp.2 ▸ hc a).symm

/-- The triangles that cut off the corner `a` in the two tetrahedra. -/
def triangles (a : Fin 4) : Set twoTetrahedra.space :=
  coordinate a ⁻¹' {1 / 2}

/-- The point of a tetrahedron with the coordinate `1 / 2` at the corner `a` and `1 / 2` at `b`. -/
noncomputable def midpoint (a b : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨(1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1,
    convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
      (by norm_num) (by norm_num) (by norm_num)⟩

theorem midpoint_apply (a b i : Fin 4) : (midpoint a b : Fin 4 → ℝ) i =
    1 / 2 * (Pi.single a 1 : Fin 4 → ℝ) i + 1 / 2 * (Pi.single b 1 : Fin 4 → ℝ) i := rfl

end Published3.TwoTetrahedra
