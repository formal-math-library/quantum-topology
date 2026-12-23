/-
The round circle drawn by a diamond that is moved along a vector.
-/
import Canon.Lemmas.FloerLinks.SmallMove.IsotopyMap
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.FoamCategories.Lasagna.PlaneBends

/-!
# The round circle drawn by a shifted diamond

The diamond that draws the round circle is moved along a vector and its placement moves it back, so
it draws the same circle.

## Main definitions

* `FurtherNotions.ShiftedCircle.circle v`: the round circle drawn by the diamond moved by `v`.

## Main results

* `FurtherNotions.ShiftedCircle.exists_isotopyMap`: for some `v ≠ 0` an isotopy that moves the diamond
  by `v` has a map.
-/

open FoamCat FoamCat.DrawnCurves GlFoam Set

noncomputable section

namespace FurtherNotions.ShiftedCircle

/-- The diamond moved by `v`. -/
def diagram (v : ℝ × ℝ) : DrawnDiagram where
  numEdges := 4
  tail e := v + corner e
  head e := v + corner (e + 1)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e h := (diamond true 1 one_pos).tail_ne_head e (add_left_cancel h)
  existsUnique_next e := by
    simpa only [add_right_inj] using! (diamond true 1 one_pos).existsUnique_next e
  existsUnique_prev e := by
    simpa only [add_right_inj] using! (diamond true 1 one_pos).existsUnique_prev e
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective x := x.elim (fun c => c.elim0) fun c => c.elim0
  crosses c := c.elim0
  meet e e' h _ := by
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, rfl⟩ : ∃ y, v + y = x := ⟨x - v, add_sub_cancel v x⟩
    have key := (diamond true 1 one_pos).meet e e' h (fun c => c.elim0)
      ⟨(mem_segment_translate ℝ v).1 hx, (mem_segment_translate ℝ v).1 hx'⟩
    simpa using! key
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- The isotopy that moves the plane along `v`. -/
def shift (v : ℝ × ℝ) : PlaneIsotopy :=
  ⟨fun t => Homeomorph.addLeft (t • v),
    (continuous_fst.smul continuous_const).add continuous_snd, fun x => by simp⟩

/-- Segments move with their ends. -/
theorem lineMap_add (v a b : ℝ × ℝ) (s : ℝ) :
    AffineMap.lineMap (v + a) (v + b) s = v + AffineMap.lineMap a b s := by
  simp only [AffineMap.lineMap_apply_module]
  module

/-- The round circle drawn by the diamond moved by `v`. -/
def circle (v : ℝ × ℝ) : DrawnLink where
  diagram := diagram v
  uncoloured _ := rfl
  apart _ _ _ := .inl fun c => c.elim0
  numComponents := 1
  link := Knot.unknot
  chart := (Homeomorph.addLeft (-v)).trans circleChart
  draws := by
    obtain ⟨⟨ψ, hψ⟩, hP, comp, u, hu, hnext, hall, -⟩ := DrawnExamples.draws_circle 1 one_pos
    refine ⟨⟨PlaneBends.transIsotopy (shift (-v)) ψ, fun x => ?_⟩, hP, comp, u,
      fun e => ⟨(hu e).1, (hu e).2.1, fun s hs => ((hu e).2.2 s hs).trans ?_⟩,
        fun e e' h => hnext e e' (add_left_cancel h), hall, fun c => c.elim0⟩
    · exact (hψ _).trans (congrArg (fun w => circleChart (w + x)) (one_smul ℝ (-v)))
    · exact congrArg circleChart
        ((neg_add_cancel_left v _).symm.trans (congrArg (-v + ·) (lineMap_add v _ _ s).symm))

/-- For some `v ≠ 0` an isotopy that moves the diamond by `v` has a map. -/
theorem exists_isotopyMap (N : ℕ) : ∃ v : ℝ × ℝ, v ≠ 0 ∧ ∃ (ψ : PlaneIsotopy)
    (F : GradedChainMap N DrawnExamples.circle.diagram (circle v).diagram 0),
    IsTracingMap ψ (Equiv.refl (Fin 0)) F ∧
      ∀ x ∈ diagramSupport DrawnExamples.circle.diagram, ψ.toFun 1 x = v + x := by
  obtain ⟨η, hη, h⟩ := FloerLinks.SmallMove.exists_isTracingMap_smallMove_plain
    (D := diamond true 1 one_pos) (fun _ => rfl) N
  have hv : ‖((η / 2, 0) : ℝ × ℝ)‖ < η := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hη
  have hn : ∀ a : ℝ × ℝ, ‖(η / 2, 0) + a - a‖ < η := fun a => by rwa [add_sub_cancel_right]
  have hn' : ∀ a : ℝ × ℝ, ‖a - a‖ < η := fun a => by rwa [sub_self, norm_zero]
  obtain ⟨ψ, F, hF, -, hplain⟩ := h (diamond true 1 one_pos) (diagram (η / 2, 0))
    (fun _ => rfl) (fun _ => rfl) (Equiv.refl _) (Equiv.refl _) (Equiv.refl (Fin 4))
    (Equiv.refl (Fin 0)) (fun c => c.elim0) (fun c => c.elim0) (fun e => ⟨hn' _, hn' _⟩)
    (fun c => c.elim0) (fun c => c.elim0) fun e => ⟨hn _, hn _⟩
  refine ⟨(η / 2, 0), fun h => hη.ne' (by simpa using congrArg Prod.fst h), ψ, F, hF,
    fun x hx => ?_⟩
  obtain ⟨e, he⟩ := mem_iUnion.1 hx
  rw [segment_eq_image_lineMap] at he
  obtain ⟨s, hs, rfl⟩ := he
  exact (hplain e (fun c => c.elim0) s hs).trans (lineMap_add _ _ _ s)

end FurtherNotions.ShiftedCircle
