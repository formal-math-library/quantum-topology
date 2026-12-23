/-
Open complements of finite sets in surfaces of finite type.
-/
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.Puncture

/-!
# Open complements of finite sets in surfaces of finite type

The open complement of a finite set of points in a surface of type `(g, 0, p)` is again a surface
of finite type, with one more puncture for each point.

## Main results

* `Surface.IsOfType.infinite`: a surface of type `(g, 0, p)` has infinitely many points.
* `Surface.IsOfType.compl_finset_opens`: the open complement of a finite set `V` in a surface of
  type `(g, 0, p)`, as an open subset, has type `(g, 0, p + |V|)`.
-/

open scoped Manifold
open Set Function TopologicalSpace

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g p : ℕ}

/-- A surface of type `(g, 0, p)` has infinitely many points: it is not empty, and each of its
points has a neighbourhood homeomorphic to an open subset of the plane. -/
theorem IsOfType.infinite (h : IsOfType S g 0 p) : Infinite S := by
  have := h.connectedSpace
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨e, hx⟩ := h.isPlanarAt x
  have hinf : e.target.Infinite :=
    infinite_of_mem_nhds (e x) (e.open_target.mem_nhds (e.map_source hx))
  have : Infinite e.target := hinf.to_subtype
  exact Infinite.of_injective (fun y : e.target => e.symm y)
    fun y y' hyy' => Subtype.ext (e.symm.injOn y.2 y'.2 hyy')

/-- The complement of a finite set `V` of points in a surface of type `(g, 0, p)`, taken as an
open subset of the surface, has type `(g, 0, p + |V|)`. -/
theorem IsOfType.compl_finset_opens [T1Space S] (h : IsOfType S g 0 p) (V : Finset S) :
    IsOfType ↥(⟨(V : Set S)ᶜ, V.finite_toSet.isClosed.isOpen_compl⟩ : Opens S) g 0
      (p + V.card) :=
  (h.compl_finset V).of_homeomorph
    (Homeomorph.setCongr (s := {x : S | x ∉ V}) (t := ((V : Set S)ᶜ : Set S)) (by
      ext x
      simp))

end Surface
