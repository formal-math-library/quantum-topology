/-
Non-trivial simple closed curves of the proofs and essential curves of surfaces.
-/
import Canon.Lemmas.Checks.Surface.Proofs.TrivialLoop
import Canon.Lemmas.Skein.AdjoinPeripheral
import Canon.Lemmas.Skein.Centre.Genus0Adjoin
import Canon.Lemmas.Surface.Annulus
import Canon.Other.Proofs.Manifold.Slope
import Canon.Surface.CurveGraph

/-!
# Non-trivial simple closed curves

`Canon.IsNontrivialSimpleClosedCurve` asks of a simple closed curve that it be not null-homotopic.
`Surface.IsEssentialCurve` asks that it bound neither a disc nor a once-punctured disc.  On a
compact surface, such as the torus on which slopes are read, the two agree; on a surface with
punctures the official notion excludes in addition the curves around a puncture.

## Main results

* `isNontrivialSimpleClosedCurve_iff`: in every space, the simple closed curves
  that are not contractible.
* `isEssentialCurve_iff`: on every surface without boundary.
* `isEssentialCurve_iff_of_compactSpace`: on every closed surface.
* `exists_isNontrivialSimpleClosedCurve_not_isEssentialCurve`: the core of the
  open annulus separates the two notions.
-/

namespace Published3.Links.NontrivialCurve

/-- In every space the non-trivial simple closed curves of the proofs are the simple closed curves
that are not contractible. -/
theorem isNontrivialSimpleClosedCurve_iff {X : Type*} [TopologicalSpace X] (C : Set X) :
    Canon.IsNontrivialSimpleClosedCurve C ↔
      Surface.IsSimpleClosedCurve C ∧ ¬ Surface.IsContractibleCurve C := by
  constructor
  · rintro ⟨γ, hγ, hC, hn⟩
    exact ⟨⟨γ, hγ, hC⟩, fun h =>
      hn (((Surface.isContractibleCurve_iff_forall_parametrisation C).1 h).2 γ hγ hC)⟩
  · rintro ⟨⟨γ, hγ, hC⟩, hn⟩
    exact ⟨⟨γ, hγ.continuous⟩, hγ, hC, fun h => hn ⟨⟨γ, hγ.continuous⟩, hγ, hC, h⟩⟩

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- On a surface without boundary the essential curves are the non-trivial simple closed curves of
the proofs that do not go around a puncture. -/
theorem isEssentialCurve_iff (C : Set S) :
    Surface.IsEssentialCurve C ↔
      Canon.IsNontrivialSimpleClosedCurve C ∧ ¬ Surface.IsPeripheralLoop C := by
  rw [Surface.IsEssentialCurve, isNontrivialSimpleClosedCurve_iff,
    Checks.TrivialLoop.isContractibleCurve_iff, and_assoc]

/-- **On a closed surface the essential curves are the non-trivial simple closed curves of the
proofs.** -/
theorem isEssentialCurve_iff_of_compactSpace [CompactSpace S] (C : Set S) :
    Surface.IsEssentialCurve C ↔ Canon.IsNontrivialSimpleClosedCurve C :=
  (isEssentialCurve_iff C).trans (and_iff_left (Surface.not_isPeripheralLoop_of_compactSpace C))

/-- On a surface with punctures the two notions differ: the core of the open annulus is not
null-homotopic, but it goes around a puncture. -/
theorem exists_isNontrivialSimpleClosedCurve_not_isEssentialCurve :
    ∃ C : Set (Circle × ℝ), Canon.IsNontrivialSimpleClosedCurve C ∧
      ¬ Surface.IsEssentialCurve C := by
  refine ⟨Set.range fun a : Circle => (a, (0 : ℝ)), ?_,
    fun h => h.2.2 Surface.isPeripheralLoop_circle_prod_real_core⟩
  have h : (Set.range fun a : Circle => (a, (0 : ℝ))) = {q : Circle × ℝ | q.2 = 0} := by
    ext q
    exact ⟨fun ⟨a, ha⟩ => ha ▸ rfl, fun hq => ⟨q.1, Prod.ext rfl hq.symm⟩⟩
  rw [isNontrivialSimpleClosedCurve_iff, h]
  exact ⟨⟨fun a => (a, 0), isEmbedding_prodMkLeft 0, h⟩,
    Surface.Annulus.not_isContractibleCurve_level 0⟩

end Published3.Links.NontrivialCurve
