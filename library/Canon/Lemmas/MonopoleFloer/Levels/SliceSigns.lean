/-
Signs for strips beside pairs over the slices, for two families of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GreenData
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.StaticGreen

/-!
# Signs for two families of data

Two copies of functions on a strip stand beside pairs over the slices of two families of data, for
which the time runs backwards.  If the parameters are the points of a simply connected space, then
there are signs of the operators over the line which agree with the complex signs and do not jump.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_areCopiesSigns`: **signs for families of data**.
-/

open Manifold
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P P' : DataPath Y V) {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **Signs for families of data** over a simply connected space. -/
theorem exists_areCopiesSigns {σ : ℝ} {hσ : σ * σ = 1} {W : Type*} [TopologicalSpace W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W] {s : W → V} (hs : Continuous s) (t : V)
    {a : ℝ} (ha : a ≠ 0) {R : PathOperator H} {R' : PathOperator H'} (hR : IsStatic a R)
    (hR' : IsStatic a R') {β : ∀ w, (P.datum (s w)).ZeroTerm} {β' : ∀ w, (P'.datum (s w)).ZeroTerm}
    (hβ : Continuous fun w => (P.sliceChange (s w) t).arrowCongr (P.sliceChange (s w) t) (β w))
    (hβ' : Continuous fun w => (P'.sliceChange (s w) t).arrowCongr (P'.sliceChange (s w) t) (β' w))
    (hβs : ∀ w, (β w).toLinearMap.IsSymmetric) (hβs' : ∀ w, (β' w).toLinearMap.IsSymmetric)
    (hi : ∀ w, ((P.datum (s w)).line (.const ℝ (β w))).IsInvertible)
    (hi' : ∀ w, ((P'.datum (s w)).line (.const ℝ (β' w))).IsInvertible) {J C}
    (hJ : AreCopiesStructures (fun w => P.sliceChange (s w) t) (fun w => P'.sliceChange (s w) t) R
      (fun w => -(P.datum (s w)).green (β w)) R' (fun w => -(P'.datum (s w)).green (β' w)) J C) :
    ∃ f, AreCopiesSigns (fun w => P.sliceChange (s w) t) (fun w => P'.sliceChange (s w) t) hσ R
      (fun w => -(P.datum (s w)).green (β w)) R' (fun w => -(P'.datum (s w)).green (β' w)) J C
        f := by
  have h1 := P.continuous_green t hs hβ hi
  have h2 := P'.continuous_green t hs hβ' hi'
  exact hJ.exists_areCopiesSigns hσ ha (neg_ne_zero.2 one_ne_zero) hR
    (fun w => ((P.datum (s w)).isStatic_green (hβs w) (hi w)).neg) hR'
    (fun w => ((P'.datum (s w)).isStatic_green (hβs' w) (hi' w)).neg)
    (h1.neg.congr fun _ => (map_neg _ _).symm) (h2.neg.congr fun _ => (map_neg _ _).symm)

end FurtherProofs.MonopoleKnot.DataPath
