/-
Relations between critical classes at near times of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineSteps
import Canon.Lemmas.MonopoleFloer.Levels.NearEquations

/-!
# Control of continuation maps

The entries of continuation maps between near times of a path of data, and those of homotopies
between them, belong to solutions of near equations.  So a relation that holds for the limits of all
these solutions, and that can be composed, holds for all entries that are not zero.  The most
important one compares degrees and values.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.IsControl P t R`: such relations near the time `t`.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.isControl_isNext`: degrees and values.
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
equations on moving cylinders that are near those at the time `t`.  Here `-j` is the dimension of
the solution, and the error `η` may be as small as one likes.  Relations can be composed; the
numbers `j` and the errors are added.  The error concerns the values only: there is none between
classes of one datum whose values do not rise. -/
structure IsControl (P : DataPath Y V) (t : V) (R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass →
    D'.CriticalClass → Prop) : Prop where
  refl {s : V} {q} (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q) {η : ℝ} (hη : 0 ≤ η)
    (a) : R ((P.datum s).perturb hq) ((P.datum s).perturb hq) 0 η a a
  mono {D D' : SliceDatum} {j : ℤ} {η η' : ℝ} (hη : η ≤ η') {a b} : R D D' j η a b → R D D' j η' a b
  trans {s s' s'' : V} {q q' q''} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'}
    {hq'' : IsTame (P.datum s'').isLocalFrameOn (P.datum s'').field q''} {j j' : ℤ} {η η' : ℝ}
    {a b c} : R ((P.datum s).perturb hq) ((P.datum s').perturb hq') j η a b →
      R ((P.datum s').perturb hq') ((P.datum s'').perturb hq'') j' η' b c →
        R ((P.datum s).perturb hq) ((P.datum s'').perturb hq'') (j + j') (η + η') a c
  of_isNext {s : V} {q} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q} {η : ℝ} {a b} :
    R ((P.datum s).perturb hq) ((P.datum s).perturb hq) 0 η a b →
      ((P.datum s).perturb hq).IsNext ((P.datum s).perturb hq) 0 0 a b →
        R ((P.datum s).perturb hq) ((P.datum s).perturb hq) 0 0 a b
  of_solution (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ {s s'} (L : TimeLine s s'),
    (∀ τ, ‖L.toFun τ - t‖ ≤ ρ ∧ ‖deriv L.toFun τ‖ ≤ ρ) →
      ∀ {q q'} {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
        {hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q'} hr d hr' d'
        {Q : (P.line L).Family Unit}, Q.metric () = 1 →
        Q.IsCylindrical (P.ends (hq := hq) (hq' := hq') L hr d hr' d') →
        P.IsNearTerm L q q' ρ n (Q.term ()) → ∀ {a b v} {j : ℤ}, |j| ≤ 2 →
          v ∈ withLimits (SpincBundle.Ends.toEnd (P.ends L hr d hr' d')) (limits a b) →
          (Q.problem fun _ _ => ()).IsSolution ((), v) →
          (Q.problem fun _ _ => ()).HasDimension ((), v) (-j) →
            R ((P.datum s).perturb hq) ((P.datum s').perturb hq') j η a b

/-- **Degrees and values** are controlled. -/
theorem isControl_isNext (P : DataPath Y V) (t : V) : P.IsControl t SliceDatum.IsNext where
  refl _ _ hη a := by
    obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
    obtain ⟨k, hk⟩ := SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps
      hx.isMonopole.smooth)
    let y : SliceDatum.Monopole _ := ⟨x, hx.isGenerator⟩
    have h : y.toClass = a := y.isRepresentedBy.eq hx
    exact ⟨y, y, k, h, h, hk, (add_zero k).symm ▸ hk, le_add_of_nonneg_right hη⟩
  mono hη := fun ⟨x, y, k, hx, hy, hk, hl, h⟩ => ⟨x, y, k, hx, hy, hk, hl, by linarith⟩
  trans {s s' s'' q q' q'' hq hq' hq'' _ _ _ _ _ _ _} h h' := isNext_trans
    (e := ⟨q, hq, _, (P.datum s).gaugeField_mem⟩) (e' := ⟨q', hq', _, (P.datum s').gaugeField_mem⟩)
    (e'' := ⟨q'', hq'', _, (P.datum s'').gaugeField_mem⟩) h h'
  of_isNext _ h := h
  of_solution n _ hη := by
    obtain ⟨ρ, hρ, h⟩ := P.exists_forall_isNext t n hη
    exact ⟨ρ, hρ, fun L hL _ _ _ _ hr d hr' d' _ hQ1 hQ hT _ _ _ _ _ hv hz hd =>
      h L hL hr d hr' d' hQ1 hQ hT hv hz hd⟩

end FurtherProofs.MonopoleKnot.DataPath
