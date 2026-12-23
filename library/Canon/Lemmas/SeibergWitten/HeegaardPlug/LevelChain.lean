/-
Sequences of solutions that follow holomorphic discs.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Level
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence

/-!
# Chains of discs

A sequence of solutions between two generators of the Floer complex of a Heegaard diagram follows
finitely many holomorphic discs, one after the other.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsLevelChain P F ε s q N u`: the discs `u j` and the times `s n j`.
* `SeibergWitten.HeegaardPlug.PlugField.curvature F u h x`: the integral of the curvature of the
  pair `x` over the pages.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- About the times `s n j` the paths of the sequence `P` follow the curve `N j`, which consists of
the holomorphic disc `u j` and of whole pages and joins the generators `q j` and `q (j + 1)`. The
curves are not constant, the times move away from each other, and at all other times the paths are
near the generators. Pages at other heights cost points of the short orbit, too. -/
structure IsLevelChain (P : PathSequence o) (F : PlugField o ι a b c thin T L) (ε : ℝ) {m : ℕ}
    (s : ℕ → Fin m → ℝ) (q : Fin (m + 1) → SymmetricProductSpace S g × ℕ) (N : Fin m → ℂ → S → ℕ∞)
    (u : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) : Prop where
  exists_hasLimit (j : Fin m) : ∃ B E, HasLimit (P.shift fun n => s n j) F (N j) B E ∧
    ((∃ ζ w, 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2) ∧ B ζ w ≠ 0) ∨
      (∃ ζ ∉ verticalStrip 0 1, ∃ p, (p, 2 - ζ.re) ∈ pageDomain a b {c.symm 0} (3 / 4) (9 / 4) ∧
        N j ζ p ≠ 0) → ∃ k < (q j.succ).2,
          IsLevel (c.symm 0) a b (N j) (u j) (q j.castSucc).1 (q j.succ).1 (q j.castSucc).2 k)
  isLevel (j : Fin m) : IsLevel (c.symm 0) a b (N j) (u j) (q j.castSucc).1 (q j.succ).1
    (q j.castSucc).2 (q j.succ).2
  exists_ne_zero (j : Fin m) (h : (q j.castSucc).2 = (q j.succ).2) :
    ∃ ζ ∈ verticalStrip 0 1, ∃ p ≠ c.symm 0, p ∉ points (q j.succ).1 ∧ N j ζ p ≠ 0
  tendsto_sub (i j : Fin m) (h : i < j) : Tendsto (fun n => s n j - s n i) atTop atTop
  exists_isNearLabel : ∃ R : ℝ, ∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ),
    (∀ i : Fin m, i.castSucc < j → s n i + R < t) → (∀ i : Fin m, j ≤ i.castSucc → t + R < s n i) →
      IsNearLabel P F ε (q j).1 (q j).2 n t

/-- The integral of the curvature of the pair `x` over the pages, with the weight `h`. -/
def PlugField.curvature (F : PlugField o ι a b c thin T L) (u : (x : M) → TangentSpace (𝓡 3) x)
    (h : S × ℝ → ℝ) (x : MonopoleFloer.Field M) : ℝ :=
  ∫ y, F.page.target.indicator (h ∘ F.page.symm) y *
    (F.field y ⬝ᵥ starCurvature F.isFrame u x.1 y) ∂frameVolume F.frame

end SeibergWitten.HeegaardPlug
