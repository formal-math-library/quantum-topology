/-
The third classical move at a triangle of the signed Gauss code with all crossings.
-/
import Canon.Lemmas.Virtual.Arrow.MoveSum
import Canon.Lemmas.Reidemeister.GaussOfPDPlanar
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.TriangleWrithe

/-!
# A strand moved across a triangle of a virtual link diagram

Three classical crossings that form a triangle of the signed Gauss code in which the virtual
crossings are kept bound a face of the diagram.  So a strand can be moved across it.

## Main definitions and results

* `Virtual.OrientedDiagram.flipTriangle`: the diagram with the strand moved.
* `Virtual.exists_flipsClassicalTriangle`: the move and its effect on the code of the classical
  crossings.
-/

open Diagram Reidemeister

namespace Virtual

namespace OrientedDiagram

variable (X : OrientedDiagram) {a b c : X.code.Dart}

/-- The diagram with a strand moved across a triangular face. -/
def flipTriangle (h : X.IsTriangle a b c) : OrientedDiagram where
  code := X.code.flipTriangle a b c
  isVirtual := X.isVirtual
  oddOver_of_isVirtual := X.oddOver_of_isVirtual
  orientation := X.orientation.conjEdge _
    (X.orientation.out_trianglePerm h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

/-- The arcs after a strand has moved across a triangular face. -/
theorem flipTriangle_edge (h : X.IsTriangle a b c) (d : X.code.Dart) :
    (X.flipTriangle h).code.edge d = X.code.flipEdge a b c d :=
  PD.flipTriangle_edge h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 d

/-- A strand can be moved across every triangular face. -/
theorem flipsAt_flipTriangle (h : X.IsTriangle a b c) : X.FlipsAt a b c (X.flipTriangle h) := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun x i => ?_, fun _ => rfl, fun x i _ => ?_,
    fun x i => ?_⟩
  · have h' := X.flipTriangle_edge h (x, i)
    generalize X.code.flipEdge a b c (x, i) = y at h' ⊢
    simp only [add_zero]
    exact h'
  · rw [add_zero]
    rfl
  · rw [add_zero]
    rfl

end OrientedDiagram

/-- Three classical crossings whose short arcs pass no virtual crossing and form a triangle of the
Gauss code with all crossings bound a face, across which a strand can be moved. -/
theorem exists_flipsClassicalTriangle (X : OrientedDiagram) {x y z : X.ClassicalCrossing}
    {dT dM dB : Bool}
    (h : (gaussOfPD X.code X.orientation).IsTriangle x.1 y.1 z.1 dT dM dB) :
    ∃ (Y : OrientedDiagram) (e : X.ClassicalCrossing ≃ Y.ClassicalCrossing),
      X.FlipsClassicalTriangle Y ∧
        Arrow.diagramCode Y = ((Arrow.diagramCode X).triangleFlip x y z).map e := by
  have hpl := planar_gaussOfPD X.code X.orientation
  obtain ⟨hxy, hxz, hyz, -⟩ := id h
  set P := X.code with hP
  set o := X.orientation with ho
  have hshift : ∀ d' : P.Dart, ∃ d : P.Dart, shiftDart P o d = d' := fun d' =>
    ⟨(d'.1, d'.2 - slotShift P o d'.1), Prod.ext rfl (sub_add_cancel _ _)⟩
  have hrot : ∀ d : P.Dart, (gaussOfPD P o).toPD.rot (shiftDart P o d) = shiftDart P o (P.rot d) :=
    fun d => Prod.ext rfl (add_right_comm _ _ _)
  obtain ⟨a', b', c', hab, hbc, hac, h₁, h₂, h₃, ha, hc, hx, hy, hz, -⟩ := h.exists_face
  obtain ⟨a, rfl⟩ := hshift a'
  obtain ⟨b, rfl⟩ := hshift b'
  obtain ⟨c, rfl⟩ := hshift c'
  rw [hrot, edge_shiftDart] at h₁ h₂ h₃
  replace h₁ := shiftDart_injective P o h₁
  replace h₂ := shiftDart_injective P o h₂
  replace h₃ := shiftDart_injective P o h₃
  change a.1 ≠ b.1 at hab
  change b.1 ≠ c.1 at hbc
  change a.1 ≠ c.1 at hac
  change (if _ then a.1 else c.1) = _ at hx
  change (if _ then c.1 else a.1) = _ at hy
  change b.1 = _ at hz
  have hover : ∀ d : P.Dart, P.isOver d = GaussCode.slotUpper (shiftDart P o d).2 := fun d =>
    (congrArg Prod.snd (dartPassage_shiftDart P o d)).symm
  rw [← hover] at ha hc hx hy
  have hpass : ∀ d : P.Dart, pdPassage P (P.rot d) = (d.1, !P.isOver d) := fun d =>
    Prod.ext rfl (P.isOver_rot d.1 d.2)
  have hswap : sideSwap P a b c = GaussCode.triangleSwap x.1 y.1 z.1 := by
    rw [sideSwap, hpass, hpass, hpass, pdPassage, pdPassage, pdPassage, ha, hc, hz]
    cases hb : P.isOver b <;> rw [hb] at hx hy
    · rw [show c.1 = x.1 from hx, show a.1 = y.1 from hy]
      exact (GaussCode.triangleSwap_eq_bottom_middle_top hxy hxz hyz).symm
    · rw [show a.1 = x.1 from hx, show c.1 = y.1 from hy]
      exact (GaussCode.triangleSwap_eq_middle_bottom_top hxy hxz hyz).symm
  have hV : X.isVirtual a.1 = false ∧ X.isVirtual b.1 = false ∧ X.isVirtual c.1 = false := by
    refine ⟨?_, hz ▸ z.2, ?_⟩
    · cases hb : P.isOver b <;> rw [hb] at hx hy
      · exact (show a.1 = y.1 from hy) ▸ y.2
      · exact (show a.1 = x.1 from hx) ▸ x.2
    · cases hb : P.isOver b <;> rw [hb] at hx hy
      · exact (show c.1 = x.1 from hx) ▸ x.2
      · exact (show c.1 = y.1 from hy) ▸ y.2
  have hT : X.IsTriangle a b c := ⟨hab, hbc, hac, h₁, h₂, h₃⟩
  have hF := X.flipsAt_flipTriangle hT
  obtain ⟨hl, e, r, hedge, hmark, hlevel, hdir⟩ := id hF
  obtain ⟨e', he'⟩ := classicalCode_eq_map_of_flip (V := X.isVirtual)
    (q := (X.flipTriangle hT).orientation) (W := (X.flipTriangle hT).isVirtual) hab hbc hac h₁ h₂ h₃
    e hl hedge hmark hlevel hdir
  refine ⟨X.flipTriangle hT, e', ⟨a, b, c, hT, hV.1, hV.2.1, hV.2.2, fun h => ?_, hF⟩,
    he'.trans ?_⟩
  · exact Bool.false_ne_true (hc.symm.trans ((h.1.trans h.2).symm.trans ha))
  · rw [hswap, GaussCode.classicalCode_triangleFlip]
    congr 1
    refine GaussCode.ext ?_ rfl rfl
    show _ * _ * _ = _ * _ * _
    rw [GaussCode.triangleSwap_inv (fun h => hxy (congrArg Subtype.val h))
      (fun h => hxz (congrArg Subtype.val h)) fun h => hyz (congrArg Subtype.val h)]
    rfl

end Virtual
