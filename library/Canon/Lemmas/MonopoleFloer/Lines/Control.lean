/-
Relations between critical classes of changed data at near times of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Control
import Canon.Lemmas.MonopoleFloer.Lines.Moving

/-!
# Control of continuation maps between changed data

At near times of a path of data other perturbations and other allowed pairs may be chosen.  Then the
entries of continuation maps and homotopies belong to solutions of near equations, too.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsWideControl P t R`: relations which hold for the limits
  of all these solutions.
-/

open MonopoleFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot SpincBundle.Continuation

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The relation `R j η` between critical classes holds for the limits of the solutions of all
equations on moving cylinders that are near those at the time `t`, whatever perturbations and
allowed pairs the data at the ends have.  As for `IsControl`, the solution has the dimension `-j`,
and `η` bounds the rise of the values.  The relation also holds for classes of two data which are
represented by the same pair, with the same degree and nearly the same value. -/
structure IsWideControl (P : DataPath Y V) (t : V) (R : ∀ D D' : SliceDatum, ℤ → ℝ →
    D.CriticalClass → D'.CriticalClass → Prop) : Prop where
  mono {D D' : SliceDatum} {j : ℤ} {η η' : ℝ} (hη : η ≤ η') {a b} : R D D' j η a b → R D D' j η' a b
  trans {s s' s'' : V} {c : (P.datum s).Change} {c' : (P.datum s').Change}
    {c'' : (P.datum s'').Change} {j j' : ℤ} {η η' : ℝ} {x y z} : R c.datum c'.datum j η x y →
      R c'.datum c''.datum j' η' y z → R c.datum c''.datum (j + j') (η + η') x z
  of_isNext {s : V} {c c' : (P.datum s).Change} {η : ℝ} {a b} : R c.datum c'.datum 0 η a b →
    c.datum.IsNext c'.datum 0 0 a b → R c.datum c'.datum 0 0 a b
  of_isRepresentedBy {s : V} {c c' : (P.datum s).Change} {a : c.datum.CriticalClass}
    {b : c'.datum.CriticalClass} {x : MonopoleFloer.Field Y} {k : ℤ} {η : ℝ} :
    a.IsRepresentedBy x → b.IsRepresentedBy x → c.datum.HasDegree x k → c'.datum.HasDegree x k →
      |c'.datum.value x 0 - c.datum.value x 0| ≤ η → R c.datum c'.datum 0 η a b
  of_solution (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'} (L : TimeLine s s'),
    (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
      ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change} (hr : c.datum.IsRegular) d
        (hr' : c'.datum.IsRegular) d' {Q : (P.line L).Family Unit},
        let W : (P.line L).Continuation (hr.counted d) (hr'.counted d') :=
          ((P.toLine L).change c c').ends
        Q.metric () = 1 → Q.IsCylindrical W →
        P.IsNearTerm L c.perturbation c'.perturbation ρ n (Q.term ()) → ∀ {a b v} {j : ℤ}, |j| ≤ 2 →
          v ∈ withLimits (SpincBundle.Ends.toEnd W) (limits a b) →
          (Q.problem fun _ _ => ()).IsSolution ((), v) →
          (Q.problem fun _ _ => ()).HasDimension ((), v) (-j) → R c.datum c'.datum j η a b

end FurtherProofs.MonopoleKnot.DataPath
