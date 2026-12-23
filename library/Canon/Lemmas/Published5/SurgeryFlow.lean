/-
Putting Ricci flows with surgery together.
-/
import Canon.Lemmas.Published5.Closing
import Canon.Published5.RicciSurgery.SurgeryFlow

/-!
# Putting Ricci flows with surgery together

* `Published5.RicciSurgery.SurgeryFlow.ofFlow`: a Ricci flow as a Ricci flow with surgery.
* `Published5.RicciSurgery.SurgeryFlow.cons`: a Ricci flow, followed by a Ricci flow with surgery.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Riemannian

universe u

namespace Published5.RicciSurgery.SurgeryFlow

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℝ → RiemannianMetric 3 M}
  {a b : ℝ}

/-- A Ricci flow is a Ricci flow with surgery in which there is no surgery. -/
def ofFlow (hg : IsRicciFlowOn g (Icc a b)) : SurgeryFlow.{u} where
  card := 0
  carrier _ := M
  start _ := a
  finish _ := b
  start_succ i := i.elim0
  metric _ := g
  isRicciFlowOn _ := hg
  kept i := i.elim0
  next i := i.elim0
  isClosing_next i := i.elim0
  inner_next i := i.elim0

/-- A Ricci flow on `M`, followed by a surgery, in which the part `K` of `M` is kept, and the Ricci
flow with surgery `F`. -/
def cons (hg : IsRicciFlowOn g (Icc a b)) (F : SurgeryFlow.{u}) (hb : F.start 0 = b) {K : Opens M}
    {φ : K → F.carrier 0} (hφ : IsClosing φ)
    (h : ∀ (p : K) (v w : TangentSpace (𝓡 3) p),
      (F.metric 0 (F.start 0)).inner (φ p) (mfderiv (𝓡 3) (𝓡 3) φ p v) (mfderiv (𝓡 3) (𝓡 3) φ p w) =
        (g b).inner p (mfderiv (𝓡 3) (𝓡 3) Subtype.val p v)
          (mfderiv (𝓡 3) (𝓡 3) Subtype.val p w)) : SurgeryFlow.{u} where
  card := F.card + 1
  carrier := Fin.cases M F.carrier
  topologicalSpace := Fin.cases (inferInstanceAs (TopologicalSpace M)) F.topologicalSpace
  t2Space := Fin.cases (inferInstanceAs (T2Space M)) F.t2Space
  compactSpace := Fin.cases (inferInstanceAs (CompactSpace M)) F.compactSpace
  chartedSpace := Fin.cases (inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) M))
    F.chartedSpace
  isManifold := Fin.cases (inferInstanceAs (IsManifold (𝓡 3) ∞ M)) F.isManifold
  start := Fin.cases a F.start
  finish := Fin.cases b F.finish
  start_succ := Fin.cases hb F.start_succ
  metric := Fin.cases g F.metric
  isRicciFlowOn := Fin.cases hg F.isRicciFlowOn
  kept := Fin.cases K F.kept
  next := Fin.cases φ F.next
  isClosing_next := Fin.cases hφ F.isClosing_next
  inner_next := Fin.cases h F.inner_next

variable (F : SurgeryFlow.{u}) (i : Fin F.card)

/-- The part that is kept is mapped to the next manifold by a local diffeomorphism. -/
theorem isLocalDiffeomorph_next : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (F.next i) :=
  (F.isClosing_next i).isLocalDiffeomorph

/-- The part that is kept is embedded into the next manifold. -/
theorem injective_next : Function.Injective (F.next i) := (F.isClosing_next i).injective

end Published5.RicciSurgery.SurgeryFlow
