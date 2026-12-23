/-
Long necks of still cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Lines.MovingJoints
import Canon.Lemmas.MonopoleFloer.Lines.StillCylinders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.MovedNecks

/-!
# Necks of still cylinders

A still cylinder has long necks, whose halves are the same cylinder.  The first half stays in its
place, and the second one moves away.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isNeckOf_still`: the necks.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- Translations preserve a still cylinder. -/
theorem isIdentification_still (c : ℝ) :
    (P.still s).plus.IsIdentification (P.still s).plus
        ((Homeomorph.addRight c).prodCongr (Homeomorph.refl Y)).toOpenPartialHomeomorph ∧
      (P.still s).minus.IsIdentification (P.still s).minus
        ((Homeomorph.addRight c).prodCongr (Homeomorph.refl Y)).toOpenPartialHomeomorph := by
  have h := isIdentification_translate (P := (P.restPath s).comp (TimeLine.rest le_rfl).contDiff)
    (Q := (P.restPath s).comp (TimeLine.rest le_rfl).contDiff) (c := c) isOpen_univ fun _ _ => rfl
  rw [show (translate Y c).restrOpen univ isOpen_univ = translate Y c from
    OpenPartialHomeomorph.ext _ _ (fun _ => rfl) (fun _ => rfl) (inter_univ _)] at h
  exact isIdentification_lineSpinors_of_isIdentification rfl h fun _ _ => rfl

/-- **A still cylinder has long necks**, whose first half stays in its place. -/
theorem exists_isNeckOf_still {T T' : ℝ} (hT : 1 ≤ T) (hT' : 1 ≤ T') :
    ∃ (c : ℕ → ℝ) (N : ∀ n : ℕ, LongNeck ((P.restPath s).lineFrame (.rest le_rfl))
        ((P.restPath s).toLine (.rest hT)).timeAfter ((P.restPath s).lineFrame (.rest le_rfl))
        ((P.restPath s).toLine (.rest hT')).timeBefore ((P.restPath s).lineFrame (.rest le_rfl))
        (n + 1)), Tendsto c atTop atTop ∧
      (∀ n, (∀ z, (N n).left z = z) ∧ ∀ z, (N n).right z = (z.1 + c n, z.2)) ∧
      ∀ X X' X'' : (P.datum s).LabelledDatum lab a, (stillEnds X' X'' hT').ExtendsGauge ∧
        ∀ n, ∃ W : (P.still s).Continuation X.counted X''.counted,
          HasTimes W (T + 20) (c n + (T' + 20)) ∧
          IsNeckOf (N n) (P.still s) (SpincBundle.Ends.swap (stillEnds X X' hT))
            (stillEnds X' X'' hT') ∧
          HasOuterEnds (N n) (SpincBundle.Ends.swap (stillEnds X X' hT)) (stillEnds X' X'' hT')
            W := by
  have h0 (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  let J (n : ℕ) := (P.restPath s).joint (.rest hT) (.rest hT') (h0 n)
  let N (n : ℕ) : LongNeck ((P.restPath s).lineFrame (.rest le_rfl))
      ((P.restPath s).toLine (.rest hT)).timeAfter ((P.restPath s).lineFrame (.rest le_rfl))
      ((P.restPath s).toLine (.rest hT')).timeBefore ((P.restPath s).lineFrame (.rest le_rfl))
      (n + 1) := (J n).neck
  have hN (n : ℕ) := isIdentification_still (P := P) (s := s) (T' + 20 + (n + 1) + 3)
  refine ⟨fun n => T + T' + 2 * (n + 1) + 46, fun n => (N n).moved (hN n).1.toIsIdentification,
    ?_, fun n => ⟨fun z => ?_, fun z => ?_⟩, fun X X' X'' => ⟨?_, fun n => ?_⟩⟩
  · exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos))
  · refine Prod.ext ?_ rfl
    show z.1 + -(T' + 20 + (n + 1) + 3) + (T' + 20 + (n + 1) + 3) = z.1
    ring
  · refine Prod.ext ?_ rfl
    show z.1 + (T + 20 + (n + 1) + 3) + (T' + 20 + (n + 1) + 3) = z.1 + (T + T' + 2 * (n + 1) + 46)
    ring
  · refine fun h hh => ⟨fun p => h () p.2, 0, (hh ()).1.comp contMDiff_snd, fun p => (hh ()).2 p.2,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · let K := (J n).change (P.onPath _ 0 X.toChange) (P.onPath _ 0 X'.toChange)
      (P.onPath _ 0 X''.toChange)
    let W : (P.still s).Continuation X.counted X''.counted := K.line.ends
    have h1 : IsNeckOf (N n) (P.still s) (SpincBundle.Ends.swap (stillEnds X X' hT))
      (stillEnds X' X'' hT') := K.isNeckOf
    have h2 : HasOuterEnds (N n) (SpincBundle.Ends.swap (stillEnds X X' hT)) (stillEnds X' X'' hT')
      W := K.hasOuterEnds
    refine ⟨W.moved (hN n).1 (hN n).2, ⟨fun {p} _ => Prod.ext ?_ rfl, fun {p} _ => Prod.ext ?_ rfl⟩,
      h1.moved (hN n).1 (hN n).2, h2.moved (hN n).1 (hN n).2⟩
    · show p.1 + -1 * 20 + -1 * (T + T' + (n + 1) + 23) + (T' + 20 + (n + 1) + 3) = p.1 - (T + 20)
      ring
    · show p.1 + 1 * 20 + 1 * (T + T' + (n + 1) + 23) + (T' + 20 + (n + 1) + 3) =
        p.1 + (T + T' + 2 * (n + 1) + 46 + (T' + 20))
      ring

end FurtherProofs.MonopoleKnot.DataPath
