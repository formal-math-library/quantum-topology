/-
The clauses of cusp tori and of represented curves.
-/
import Canon.Lemmas.KnotResurgence.StraightenedCurve

/-!
# Cusp tori and represented curves

A cusp torus consists of the points with the weight two thirds at a vertex of that cusp; a cusp
loop that represents a curve is realised by a path which is, as a loop, freely homotopic to it on
the tori, since its simple curve slides to that path.

## Main results

* `SpineCalculus.mem_cuspTorus_iff`: the points of a cusp torus.
* `SpineCalculus.exists_realization_of_represents`: the realisation of a representing loop.
* `SpineCalculus.represents_of_isSimpleRealization`: a loop represents its simple curves.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The points of a cusp torus are those of the truncation triangles at its cusp. -/
theorem mem_cuspTorus_iff {h : T.Cusp} {x : M} :
    x ∈ T.cuspTorus h ↔ ∃ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (a : Fin 4),
      T.ideal t a ∧ T.cuspAt t a = h ∧ (p : Fin 4 → ℝ) a = 2 / 3 ∧
        T.homeo (Quot.mk _ ⟨t, p⟩) = x :=
  Iff.rfl

/-- A representing cusp loop has a realisation that is freely homotopic to the curve on the cusp
tori. -/
theorem exists_realization_of_represents {L : T.CuspLoop} {μ : C(Circle, M)}
    (hL : L.Represents μ) :
    ∃ (x : M) (γ : Path x x) (c : C(Circle, M)), L.IsRealization γ ∧
      (∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s) ∧
        c.HomotopicWith μ fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h := by
  obtain ⟨_, _, _, hγ, hc, h⟩ := hL
  obtain ⟨x, δ, d, hδ, hd, h'⟩ := Peripheral.exists_isRealization_homotopicWith hγ hc
  exact ⟨x, δ, d, hδ, hd, h'.trans h⟩

/-- A represented curve lies on the cusp tori. -/
theorem exists_mem_cuspTorus_of_represents {L : T.CuspLoop} {μ : C(Circle, M)}
    (hL : L.Represents μ) (θ : Circle) : ∃ h, μ θ ∈ T.cuspTorus h := by
  obtain ⟨_, _, _, -, -, ⟨H⟩⟩ := hL
  simpa using H.prop 1 θ

/-- A loop represents each of its simple curves. -/
theorem represents_of_isSimpleRealization {L : T.CuspLoop} {x : M} {γ : Path x x}
    (h : L.IsSimpleRealization γ) {c : C(Circle, M)}
    (hc : ∀ s : I, c (Circle.exp (2 * Real.pi * s)) = γ s) : L.Represents c := by
  obtain ⟨_, _, _, -, -, ⟨H⟩⟩ := Peripheral.exists_isRealization_homotopicWith h hc
  exact ⟨x, γ, c, h, hc, .refl _ fun θ => by simpa using H.prop 1 θ⟩

/-- A loop with a simple curve represents a closed curve. -/
theorem exists_represents {L : T.CuspLoop} {x : M} {γ : Path x x} (h : L.IsSimpleRealization γ) :
    ∃ μ : C(Circle, M), L.Represents μ := by
  obtain ⟨c, hc⟩ := Published3.exists_circlePath_eq (γ := γ.toContinuousMap)
    (γ.source.trans γ.target.symm)
  exact ⟨c, represents_of_isSimpleRealization h fun s => congrArg (fun f : C(I, M) => f s) hc⟩

end SpineCalculus

end
