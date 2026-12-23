/-
Maps of a surface triangulated by closed triangles, defined face by face.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation
import Mathlib.Topology.CompactOpen

/-!
# Maps defined face by face

Let `T` be a triangulation of a surface `S` by closed triangles glued along their sides
(`Surface.PuncturedIdealTriangulation`).  A family of maps on the closed triangles which agree
on glued points of their sides defines a map on `S`; it is continuous when the maps on the
triangles are, also jointly with a parameter in a locally compact space.

## Main results

* `Surface.PuncturedIdealTriangulation.exists_faceMap_eq`: every point of the surface is a
  point of a closed triangle.
* `Surface.PuncturedIdealTriangulation.exists_continuous_prod_of_faces`: a continuous family
  of maps given face by face.
-/

open Set Topology

noncomputable section

namespace Surface

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S V F E)

/-- Every point of the surface is a point of a closed triangle. -/
theorem exists_faceMap_eq (z : S) : ∃ f x, T.faceMap f x = z := by
  obtain ⟨f, x, h⟩ := ClosedRealization.exists_rep (T.toHomeomorph.symm z)
  exact ⟨f, x, by rw [faceMap, h, Homeomorph.apply_symm_apply]⟩

/-- **Maps defined face by face.**  Let `φ y f` be maps on the closed triangles, depending on
a parameter `y` in a locally compact space, jointly continuous on every triangle, which take
the same value at any two glued points of two sides.  Then they are the restrictions to the
triangles of one continuous map on the product of the parameter space and the surface. -/
theorem exists_continuous_prod_of_faces {Y Z : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace Z] (φ : Y → F → stdSimplex ℝ (Fin 3) → Z)
    (hc : ∀ f, Continuous fun q : Y × stdSimplex ℝ (Fin 3) => φ q.1 f q.2)
    (hφ : ∀ y (p q : (_ : F) × stdSimplex ℝ (Fin 3)), ClosedSideGlued T.side p q →
      φ y p.1 p.2 = φ y q.1 q.2) :
    ∃ Φ : Y × S → Z, Continuous Φ ∧ ∀ y f x, Φ (y, T.faceMap f x) = φ y f x := by
  let g : Y × ClosedRealization T.side → Z := fun q =>
    Quot.lift (fun p : (_ : F) × stdSimplex ℝ (Fin 3) => φ q.1 p.1 p.2) (hφ q.1) q.2
  have h1 : Continuous fun r : (_ : F) × (stdSimplex ℝ (Fin 3) × Y) => φ r.2.2 r.1 r.2.1 :=
    continuous_sigma fun f => (hc f).comp continuous_swap
  have h2 : Continuous fun p : Y × ((_ : F) × stdSimplex ℝ (Fin 3)) => φ p.1 p.2.1 p.2.2 :=
    (h1.comp (Homeomorph.sigmaProdDistrib (X := fun _ : F => stdSimplex ℝ (Fin 3))
      (Y := Y)).continuous).comp continuous_swap
  have hg : Continuous g := ClosedRealization.isQuotientMap_mk.continuous_lift_prod_right h2
  refine ⟨fun q => g (q.1, T.toHomeomorph.symm q.2),
    hg.comp (continuous_fst.prodMk (T.toHomeomorph.symm.continuous.comp continuous_snd)),
    fun y f x => ?_⟩
  change g (y, T.toHomeomorph.symm (T.toHomeomorph (ClosedRealization.mk T.side f x))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

end PuncturedIdealTriangulation

end Surface
