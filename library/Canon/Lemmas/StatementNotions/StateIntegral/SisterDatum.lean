/-
A Neumann–Zagier datum of the sister of the figure-eight knot complement.
-/
import Canon.Lemmas.KnotResurgence.VolumeData

/-!
# A Neumann–Zagier datum of the figure-eight sister

The sister of the figure-eight knot complement is glued of two tetrahedra too, with six of their
edges around each of its two edges.  For a loop of six steps on its cusp `B⁻¹ A` and `B⁻¹ ν` are
those of the figure-eight knot with its meridian, and `det B` is `-2`.

## Main results

* `NeumannZagierDatum.sisterPair`
-/

noncomputable section

open Equiv

namespace TuraevViro.GluedTetrahedra.FigureEightSister

open FigureEightCusp (ofValues)
open IndexExamples (quotEquiv)

/-- The gluing maps of the four faces. -/
@[reducible] def perm : Fin 4 → Perm (Fin 4) :=
  ![swap 2 3, swap 0 2, swap 1 3, swap 0 1]

/-- The face opposite to a vertex of the first tetrahedron is glued to the one opposite to the
vertex with the same number of the second. -/
abbrev gluing :
    GluedTetrahedra (GluedSpace (Equiv.prodComm (Fin 4) Bool) perm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := Equiv.prodComm (Fin 4) Bool
  perm := perm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The two edges: `0` at `{0, 1}` and `1` at `{0, 2}`. -/
def edgeEquiv : gluing.Edge ≃ Fin 2 :=
  quotEquiv (fun x => if x.2.1 = {0, 1} ∨ x.2.1 = {2, 3} ∨ x.2.1 = {0, 3} then 0 else 1)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(false, ⟨{0, 1}, rfl⟩), (false, ⟨{0, 2}, rfl⟩)]
    (fun x => if x.1 then (if x.2.1 = {2, 3} ∨ x.2.1 = {1, 3} then 3 else 1)
      else if x.2.1 = {0, 1} ∨ x.2.1 = {0, 2} then 0 else 2)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- All vertices are glued to one. -/
def cuspEquiv : gluing.Cusp ≃ Fin 1 :=
  quotEquiv (fun _ => 0) (fun _ _ _ => rfl) ![(false, 0)]
    (fun x => if x.1 then ![1, 1, 1, 3] x.2 else ![0, 2, 2, 2] x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

/-- The sister has one cusp. -/
theorem isOneCusped : gluing.IsOneCusped := by
  have h : gluing.IsOrientedIdeal := ⟨fun _ _ => trivial, by
    show ∀ f : Fin 4, Perm.sign (perm f) = -1
    decide⟩
  exact ⟨h, ⟨(false, 0), fun y => Quot.eqvGen_exact (cuspEquiv.injective (Subsingleton.elim _ _))⟩,
    (Fintype.card_congr edgeEquiv).trans rfl, h.not_hasReversedEdge⟩

/-- A loop of six steps on the cusp. -/
@[reducible] def sixLoop : gluing.CuspLoop where
  n := 5
  step := ![(false, swap 2 3), (true, 1), (false, ofValues ![1, 0, 3, 2] ![1, 0, 3, 2]
    (by decide) (by decide)), (true, ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)),
    (false, ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)), (true, swap 0 1)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A period of the boundaries on the cusp vanishes. -/
theorem period_eq_zero {φ : Bool → Fin 4 → Fin 4 → ℤ} (h : φ ∈ gluing.peripheralBoundaries) :
    φ false 0 1 + φ false 1 2 = 0 := by
  obtain ⟨u, rfl⟩ := h
  have h1 := gluing.sideFlux_eq (gluing.vertexWeight u) false 1 (by simp)
  have h2 := gluing.sideFlux_eq (gluing.vertexWeight u) false
    (ofValues ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)) (by decide)
  have key : ∀ x y : gluing.Corner, gluing.CornerStep x y →
      gluing.vertexWeight u x.1.1 x.1.2.1 x.1.2.2 = gluing.vertexWeight u y.1.1 y.1.2.1 y.1.2.2 :=
    fun x y hxy => by
      simp only [vertexWeight, dif_pos x.2, dif_pos y.2]
      exact congrArg u (Quot.sound hxy)
  have e1 := key ⟨(false, 0, 2), by decide⟩ ⟨(true, 1, 2), by decide⟩ ⟨3, by decide +kernel⟩
  have e2 := key ⟨(false, 1, 3), by decide⟩ ⟨(true, 1, 2), by decide⟩ ⟨0, by decide +kernel⟩
  have e3 := key ⟨(false, 0, 3), by decide⟩ ⟨(true, 0, 1), by decide⟩ ⟨2, by decide +kernel⟩
  have e4 := key ⟨(false, 1, 0), by decide⟩ ⟨(true, 0, 1), by decide⟩ ⟨3, by decide +kernel⟩
  exact (congrArg₂ (· + ·) h1 h2).trans (by simp; linarith)

/-- The loop is a peripheral simple closed curve. -/
theorem isPeripheralCurve_sixLoop : sixLoop.IsPeripheralCurve := by
  obtain ⟨x, γ, hγ⟩ := sixLoop.exists_isRealization
  refine ⟨⟨x, γ, CuspLoop.isSimpleRealization_of_injective (by decide +kernel) hγ⟩, fun h => ?_⟩
  have h0 := period_eq_zero h
  revert h0
  simp +decide [CuspLoop.flux, Fin.sum_univ_succ]

/-- The incidence numbers of the edge at `{0, 1}`. -/
theorem edgeCount_zero (t : Bool) (j : Fin 3) :
    gluing.edgeCount (edgeEquiv.symm 0) t j = ![2, 0, 1] j := by
  simp only [edgeCount, Equiv.eq_symm_apply]
  revert t j
  decide +kernel

/-- The rows of one edge and the loop. -/
theorem attached : IsAttachedToTriangulation (!![2, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, 1; 1, -1] ![2, 0] := by
  refine ⟨_, inferInstance, gluing, finTwoEquiv, sixLoop, isOneCusped, isPeripheralCurve_sixLoop,
    edgeEquiv.symm, 1, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain rfl : i = 0 := by fin_cases i <;> simp at hi ⊢
    simp [edgeCount_zero, Fin.forall_fin_two]
  · subst hi
    simp +decide [CuspLoop.cornerCount, Fin.forall_fin_two, Fin.sum_univ_succ]

end TuraevViro.GluedTetrahedra.FigureEightSister

namespace NeumannZagierDatum

/-- The datum of the two regular tetrahedra of the figure-eight sister: one edge and a loop of six
steps. -/
def sisterPair : NeumannZagierDatum (Fin 2) where
  A := !![2, 2; 0, 0]
  B := !![1, 1; 1, -1]
  ν := ![2, 0]
  z _ := regularShape
  f := ![0, 0]
  f'' := ![1, 1]
  attached := TuraevViro.GluedTetrahedra.FigureEightSister.attached
  z_ne _ := ⟨Complex.exp_ne_zero _, regularShape_ne_one⟩
  equation i := by
    have h3 := regularShape_pow_three
    have hne : regularShape ≠ 0 := Complex.exp_ne_zero _
    fin_cases i <;> simp only [Fin.prod_univ_two, one_sub_one_div_regularShape] <;>
      simp [zpow_ofNat, hne]
    linear_combination (regularShape ^ 3 - 1) * h3
  flattening := by decide

end NeumannZagierDatum

end
