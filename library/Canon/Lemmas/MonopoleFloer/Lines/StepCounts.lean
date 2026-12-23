/-
Maps which count the monopoles of one equation of a short step.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Blends
import Canon.Lemmas.MonopoleFloer.Lines.StepPerturbation
import Canon.Lemmas.MonopoleFloer.Signs.ComplexSign

/-!
# Maps of short steps that count monopoles

The continuation maps of a short step along a path of data count the monopoles of regular equations.
We give a name to the maps which count those of one equation, with the one-forms of the path and
a small one-form.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsStepCount`: the maps.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsStepCount.mono`: larger one-forms.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open SpincBundle.Continuation (IsComplexSign map)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}

/-- The map `F` counts the monopoles of one regular equation of the short step from `s` to `s'`,
with complex signs.  The one-forms of the path act, and one more, which is small up to `ε` in
the frame at the time `t`. -/
def IsStepCount (P : DataPath Y V) (t : V) (ε : ℝ) {s s' : V} {c : (P.datum s).Change}
    {c' : (P.datum s').Change} (hr : c.datum.IsRegular) (d : c.datum.OrientationData)
    (hr' : c'.datum.IsRegular) (d' : c'.datum.OrientationData)
    (F : (c.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (c'.datum.CriticalClass →₀ ℤ)) : Prop :=
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  let L : TimeLine s s' := .step s s'
  let W : (P.line L).Continuation (hr.counted d) (hr'.counted d') :=
    ((P.toLine L).change c c').ends
  ∃ (η : ℤˣ) (b : ℝ → Y → Fin 3 → ℝ) (Q : (P.line L).Family Unit)
    (hQ : Q.IsRegularOver W (fun _ _ => ()) univ 2), IsComplexSign W η ∧
      IsSmallForm (P.frame t) ε ![-1, 0] b ∧ Q.metric () = 1 ∧
      (∀ v, Q.term () v = ((P.comp L.contDiff).datum 0).pathEquiv (0, fun r =>
        P.stepPerturbation s s' c.perturbation c'.perturbation b r
          ((P.comp L.contDiff).slice v r))) ∧ F = η • map W hQ.hasRegularEnds.toIsCylindrical

theorem IsStepCount.mono {t s s' : V} {ε ε' : ℝ} {c : (P.datum s).Change} {c' : (P.datum s').Change}
    {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} {F}
    (h : P.IsStepCount t ε hr d hr' d' F) (hε : 0 < ε) (hε' : ε ≤ ε') :
    P.IsStepCount t ε' hr d hr' d' F := by
  borelize Y
  obtain ⟨η, b, Q, hQ, h1, hb, h2⟩ := h
  exact ⟨η, b, Q, hQ, h1, ⟨hb.contMDiff, fun j k r hjk => (hb.fieldNorm_timeDeriv_le j k r
    (hjk.trans (inv_anti₀ hε hε'))).trans hε', hb.eq_zero⟩, h2⟩

end FurtherProofs.MonopoleKnot.DataPath
