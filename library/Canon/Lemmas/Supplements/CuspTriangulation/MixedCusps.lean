/-
Oriented ideal gluings with a cusp that is not a torus.
-/
import Canon.Lemmas.Supplements.CuspTriangulation.MixedGluings
import Canon.Lemmas.ThreeDIndex.ConedFigureEight
import Canon.Lemmas.ThreeDIndex.Examples

/-!
# Cusps that are not tori

Three gluings that miss being ideal triangulations with torus cusps by one condition each.

* `Supplements.genusTwoCusp`: one cusp, of genus two.
* `Supplements.torusAndSphere`: a torus and a sphere.
* `TuraevViro.GluedTetrahedra.IndexExamples.conedFigureEight`: the link of the vertex is a torus
  and the gluings respect the orientations, but the vertex is not ideal.

## Main results

* `Supplements.not_isTorusCusped_genusTwoCusp`
* `Supplements.not_isTorusCusped_torusAndSphere`
* `Supplements.not_isTorusCusped_conedFigureEight`
-/

noncomputable section

open Finset
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealExamples
  TuraevViro.GluedTetrahedra.IndexExamples

namespace Supplements

/-- The cusps of `genusTwoCusp`. -/
def genusTwoCuspEquiv : genusTwoCusp.Cusp ≃ Fin 1 :=
  quotEquiv (fun _ => 0) (fun _ _ _ => rfl) (fun _ => ((0 : Fin 2), (0 : Fin 4)))
    (fun x => (![![0, 3, 2, 1], ![1, 1, 2, 2]] : Fin 2 → Fin 4 → ℕ) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- The number of the vertex at a corner of `genusTwoCusp`. -/
@[reducible] def genusTwoVertexNumber (x : Fin 2 × Fin 4 × Fin 4) : Fin 2 :=
  (![![![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 1, 0]],
    ![![0, 1, 1, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 0, 0]]] :
      Fin 2 → Fin 4 → Fin 4 → Fin 2) x.1 x.2.1 x.2.2

/-- The two vertices of the cusp triangulation of `genusTwoCusp`, the ends of its edge. -/
def genusTwoVertexEquiv : genusTwoCusp.CuspVertex ≃ Fin 2 :=
  quotEquiv (fun x => genusTwoVertexNumber x.1)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![((0 : Fin 2), (0 : Fin 4), (1 : Fin 4)), (0, 0, 2)] v, by revert v; decide⟩)
    (fun x => (![![![0, 0, 0, 5], ![3, 0, 6, 4], ![3, 3, 0, 5], ![4, 1, 4, 0]],
      ![![0, 5, 1, 1], ![2, 0, 6, 1], ![2, 3, 0, 2], ![4, 2, 5, 0]]] :
        Fin 2 → Fin 4 → Fin 4 → ℕ) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

/-- The number of the cusp at a vertex of a tetrahedron of `torusAndSphere`: the torus is number
`0`. -/
@[reducible] def torusAndSphereCuspNumber (x : Fin 2 × Fin 4) : Fin 2 :=
  if x.2 = 0 then 0 else 1

/-- The cusps of `torusAndSphere`. -/
def torusAndSphereCuspEquiv : torusAndSphere.Cusp ≃ Fin 2 :=
  quotEquiv torusAndSphereCuspNumber (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![((0 : Fin 2), (0 : Fin 4)), (0, 1)]
    (fun x => (![![0, 0, 2, 2], ![1, 1, 1, 1]] : Fin 2 → Fin 4 → ℕ) x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The number of the vertex at a corner of `torusAndSphere`. -/
@[reducible] def torusAndSphereVertexNumber (x : Fin 2 × Fin 4 × Fin 4) : Fin 6 :=
  (![![![0, 0, 0, 0], ![1, 0, 2, 3], ![1, 3, 0, 4], ![1, 2, 5, 0]],
    ![![0, 0, 0, 0], ![1, 0, 3, 2], ![1, 2, 0, 5], ![1, 3, 4, 0]]] :
      Fin 2 → Fin 4 → Fin 4 → Fin 6) x.1 x.2.1 x.2.2

/-- The vertices of the cusp triangulations of `torusAndSphere`. -/
def torusAndSphereVertexEquiv : torusAndSphere.CuspVertex ≃ Fin 6 :=
  quotEquiv (fun x => torusAndSphereVertexNumber x.1)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![((0 : Fin 2), (0 : Fin 4), (1 : Fin 4)), (0, 1, 0), (0, 1, 2), (0, 1, 3),
      (0, 2, 3), (0, 3, 2)] v, by revert v; decide⟩)
    (fun x => (![![![0, 0, 2, 2], ![0, 0, 0, 0], ![2, 2, 0, 0], ![2, 2, 0, 0]],
      ![![0, 3, 1, 1], ![3, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]] :
        Fin 2 → Fin 4 → Fin 4 → ℕ) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

open scoped Classical in
/-- A cusp of genus two is not a torus: the gluing is oriented and ideal, and its cusp has fewer
vertices than half its triangles. -/
theorem not_isTorusCusped_genusTwoCusp :
    genusTwoCusp.IsOrientedIdeal ∧
      (∀ h : genusTwoCusp.Cusp, 2 * #{v : genusTwoCusp.CuspVertex |
          CuspVertex.cusp genusTwoCusp v = h} <
        #{x : genusTwoCusp.Tet × Fin 4 | genusTwoCusp.cuspAt x.1 x.2 = h}) ∧
      ¬genusTwoCusp.IsTorusCusped := by
  have lt : ∀ h : genusTwoCusp.Cusp, 2 * #{v : genusTwoCusp.CuspVertex |
      CuspVertex.cusp genusTwoCusp v = h} <
        #{x : genusTwoCusp.Tet × Fin 4 | genusTwoCusp.cuspAt x.1 x.2 = h} := fun h => by
    have all : ∀ h' : genusTwoCusp.Cusp, h' = h := fun h' =>
      genusTwoCuspEquiv.injective (Subsingleton.elim _ _)
    rw [Finset.filter_true_of_mem fun v _ => all _, Finset.filter_true_of_mem fun x _ => all _,
      Finset.card_univ, Finset.card_univ, Fintype.card_congr genusTwoVertexEquiv]
    decide
  exact ⟨⟨fun _ _ => trivial, by decide⟩, lt,
    fun h => (lt (genusTwoCusp.cuspAt 0 0)).ne (h.2 _)⟩

open scoped Classical in
/-- One torus among the cusps is not enough: of the two cusps of this oriented ideal gluing one has
Euler characteristic zero, the other is a sphere. -/
theorem not_isTorusCusped_torusAndSphere :
    torusAndSphere.IsOrientedIdeal ∧
      (∃ h : torusAndSphere.Cusp, 2 * #{v : torusAndSphere.CuspVertex |
          CuspVertex.cusp torusAndSphere v = h} =
        #{x : torusAndSphere.Tet × Fin 4 | torusAndSphere.cuspAt x.1 x.2 = h}) ∧
      ¬torusAndSphere.IsTorusCusped := by
  have hg : ∀ x : torusAndSphere.Corner,
      torusAndSphereCuspEquiv (torusAndSphere.cuspAt x.1.1 x.1.2.1) =
        (![0, 1, 1, 1, 1, 1] : Fin 6 → Fin 2)
          (torusAndSphereVertexEquiv (torusAndSphere.vertexAt x)) := by decide +kernel
  have hv : ∀ v, torusAndSphereCuspEquiv (CuspVertex.cusp torusAndSphere v) =
      (![0, 1, 1, 1, 1, 1] : Fin 6 → Fin 2) (torusAndSphereVertexEquiv v) := Quot.ind hg
  refine ⟨⟨fun _ _ => trivial, by decide⟩, ⟨torusAndSphereCuspEquiv.symm 0, ?_⟩, fun h => ?_⟩
  · rw [Finset.card_equiv (t := {k : Fin 6 | (![0, 1, 1, 1, 1, 1] : Fin 6 → Fin 2) k = 0})
        torusAndSphereVertexEquiv fun v => by simp [Equiv.eq_symm_apply, hv],
      Finset.filter_congr (q := fun x : Fin 2 × Fin 4 => torusAndSphereCuspNumber x = 0)
        fun x _ => Equiv.eq_symm_apply _]
    decide +kernel
  · have := (forall_two_mul_card_iff torusAndSphereVertexEquiv torusAndSphereCuspEquiv _ hg).1 h.2 1
    revert this
    decide +kernel

open scoped Classical in
/-- A torus link at a vertex that is kept is no cusp: in the gluing of the figure-eight knot
complement with the vertex coned off the gluings respect the orientations and the link of the vertex
has Euler characteristic zero, but no vertex is ideal. -/
theorem not_isTorusCusped_conedFigureEight :
    (∀ f, Equiv.Perm.sign (conedFigureEight.perm f) = -1) ∧
      (∀ h : conedFigureEight.Cusp, 2 * #{v : conedFigureEight.CuspVertex |
          CuspVertex.cusp conedFigureEight v = h} =
        #{x : conedFigureEight.Tet × Fin 4 | conedFigureEight.cuspAt x.1 x.2 = h}) ∧
      ¬conedFigureEight.IsTorusCusped :=
  ⟨by decide, (forall_two_mul_card_iff (T := conedFigureEight) figureEightVertexEquiv
    figureEightCuspEquiv (fun _ => 0) (by decide +kernel)).2 (by decide +kernel),
    fun h => h.1.1 false 0⟩

end Supplements

end
