/-
The planar diagram without internal discs and strings.
-/
import Canon.Lemmas.Planar.RoundNetwork

/-!
# The planar diagram without internal discs and strings

## Main definition

* `PlanarAlgebra.voidDiagram`: the unit disc without internal discs, marked points and strings.

## Main result

* `PlanarAlgebra.voidDiagram_complement`: it has a single region.
-/

open Set Metric PlanarCurve

namespace PlanarAlgebra

/-- The planar diagram without internal discs, marked points and strings. -/
noncomputable def voidDiagram : PlanarDiagram where
  n := 0
  chart _ := Homeomorph.refl ℂ
  chart_diffeo _ := ⟨contDiff_refl, contDiff_refl_symm, fun z =>
    zero_lt_one.trans_eq (det_fderiv_refl z).symm⟩
  chart_zero := rfl
  inside i := i.elim0
  disjoint i := i.elim0
  colour _ := 0
  marks _ := ∅
  card_marks _ := rfl
  marks_sub _ := by simp
  curves := voidSystem
  interior := by simp [voidSystem.support_eq_empty rfl rfl]
  transversal x := x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun p ⟨i, hi⟩ => by simp at hi⟩

/-- The open unit disc is the only region of the diagram without internal discs and strings. -/
theorem voidDiagram_complement : voidDiagram.complement = ball 0 1 := by
  have h : ⋃ i : Fin voidDiagram.n, voidDiagram.disc i.succ = ∅ :=
    iUnion_of_empty (ι := Fin 0) _
  have h' : voidDiagram.curves.support = ∅ := voidSystem.support_eq_empty rfl rfl
  rw [PlanarDiagram.complement, h, h', union_empty, sdiff_empty]

end PlanarAlgebra
