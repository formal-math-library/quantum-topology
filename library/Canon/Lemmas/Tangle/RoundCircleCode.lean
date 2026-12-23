import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.SmallCodes
import Canon.Tangle.Presents

/-!
# The code of a round circle

The tangle of one round circle is in general position, its diagram has no crossings, and its code is
that of one closed component without crossings.
-/

open Set

namespace TangleB

variable {w h x z r : ℝ} (hr : 0 < r) (hx : r < x) (hxw : x + r < w) (hz : r < z) (hzh : z + r < h)

theorem roundCircle_flat : ∀ p ∈ (roundCircle w h x z r hr hx hxw hz hzh).carrier, p.2.1 = 0 := by
  rintro p (hp | hp)
  · exact (mem_iUnion.1 hp).choose.elim0
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
    rfl

/-- The diagram of a round circle has no crossings. -/
theorem crossings_roundCircle : (roundCircle w h x z r hr hx hxw hz hzh).crossings = ∅ :=
  crossings_eq_empty_of_planar (roundCircle_flat hr hx hxw hz hzh)

/-- A round circle is in general position. -/
theorem hasGenericProjection_roundCircle :
    (roundCircle w h x z r hr hx hxw hz hzh).HasGenericProjection := by
  refine hasGenericProjection_of_planar (roundCircle_flat hr hx hxw hz hzh) ?_
  rintro j (⟨i, -⟩ | ⟨i, s, rfl⟩)
  · exact i.elim0
  · exact ⟨congrArg (fun v => v.2.1) (Curve.deriv_circle x z r s),
      Curve.deriv_circle_ne_zero x z hr.ne' s⟩

/-- A closed component without crossings is the code of a round circle. -/
theorem isMarking_roundCircle (o : (PD.Example.circles 1).Orientation)
    (comp : (PD.Example.circles 1).Dart → Fin 0 ⊕ Fin 1) (par : (PD.Example.circles 1).Dart → ℝ) :
    (PD.Example.circles 1).IsMarking o (roundCircle w h x z r hr hx hxw hz hzh) comp par := by
  have hd : ∀ d : (PD.Example.circles 1).Dart, False := by
    rintro (x | p)
    · exact x.1.elim0
    · exact isEmptyElim p
  have hc := crossings_roundCircle hr hx hxw hz hzh
  refine ⟨fun x => x.1.elim0, fun d => (hd d).elim, fun c => c.elim0, fun c => c.elim0,
    fun c => c.elim0, ?_, fun i => i.elim0, Subsingleton.strictMono _, fun e => e.1.elim0,
    fun i => i.elim0, Subsingleton.strictMono _, fun e => e.1.elim0, fun d => (hd d).elim, ?_⟩
  · rw [hc]
    exact ⟨fun c => c.elim0, fun c => c.elim0, fun p hp => hp.elim⟩
  · simp [hc]

end TangleB
