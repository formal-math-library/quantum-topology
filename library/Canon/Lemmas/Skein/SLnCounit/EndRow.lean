/-
Rows of end points of the colour of all strands.
-/
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.Skein.SLnCounit.Resolved
import Canon.Lemmas.Skein.SLnCounit.ValuesEntry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Rows of end points

A row has its points on the centre line at increasing places, with the colour of all strands and
given directions.  Its evaluation depends on the directions alone, so moving the points along the
line does not change the entries of a morphism.

## Main definitions

* `Skein.SLnCounit.endRow`: the row.

## Main results

* `Skein.SLnCounit.evalObj_endRow`: rows with the same directions have the same evaluation.
* `Skein.SLnCounit.exists_locally_const`: a smooth function with given values near intervals.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- Near each of finitely many intervals that stay apart a smooth function has a given value. -/
theorem exists_locally_const {ι : Type*} [Finite ι] (x w c : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i k, i ≠ k → w i + w k < |x i - x k|) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ i t, |t - x i| ≤ w i → ∀ᶠ s in 𝓝 t, f s = c i := by
  cases nonempty_fintype ι
  classical
  obtain ⟨g, hg, hgap⟩ : ∃ g > (0 : ℝ), ∀ i k, i ≠ k → w i + w k + g ≤ |x i - x k| := by
    have hev : ∀ i k, ∀ᶠ g in 𝓝[>] (0 : ℝ), i ≠ k → w i + w k + g ≤ |x i - x k| := by
      intro i k
      by_cases hik : i = k
      · simp [hik]
      · refine ((eventually_lt_nhds (sub_pos.2 (h i k hik))).filter_mono nhdsWithin_le_nhds).mono
          fun g hg _ => by linarith
    have hpos : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := eventually_mem_nhdsWithin
    exact (hpos.and (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hev i))).exists
  let b : ∀ i, ContDiffBump (x i) := fun i =>
    ⟨w i + g / 3, w i + g / 2, by linarith [hw i], by linarith⟩
  refine ⟨fun t => ∑ i, c i * b i t,
    ContDiff.sum fun i _ => contDiff_const.mul (b i).contDiff, fun i t ht => ?_⟩
  have hball : t ∈ Metric.ball (x i) (w i + g / 3) := by
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  filter_upwards [Metric.isOpen_ball.mem_nhds hball] with s hs
  rw [Finset.sum_eq_single i _ (fun hi => absurd (Finset.mem_univ i) hi),
    (b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hs), mul_one]
  intro k _ hk
  rw [(b k).zero_of_le_dist, mul_zero]
  show w k + g / 2 ≤ dist s (x k)
  rw [Metric.mem_ball, Real.dist_eq] at hs
  rw [Real.dist_eq]
  have h1 := hgap i k hk.symm
  have h2 := abs_sub_le (x i) s (x k)
  rw [abs_sub_comm (x i) s] at h2
  linarith

variable {R : Type u} [CommRing R] {n m : ℕ} (v : Rˣ)

/-- **The row of end points** at the increasing places `q`, with the directions `k`. -/
def endRow (k : Fin m → Bool) (q : Fin m → ℝ) (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1)
    (hmono : StrictMono q) : Boundary (VectorCat R n v) where
  pts := range fun i => ((1 / 2, q i), (1, 0), colour v, k i)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, hq i⟩
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hmono.injective (congrArg Prod.snd h)]

variable {v} {k : Fin m → Bool} {q : Fin m → ℝ} {hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1}
  {hmono : StrictMono q}

/-- A row is centred. -/
theorem isCentred_endRow : (endRow (R := R) (n := n) v k q hq hmono).IsCentred := by
  rintro _ ⟨i, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The points of a row are read along the row. -/
theorem pointList_endRow :
    (endRow (R := R) (n := n) v k q hq hmono).pointList =
      List.ofFn fun i => ((1 / 2, q i), (1, 0), colour v, k i) := by
  refine (Boundary.eq_pointList _ (List.pairwise_ofFn.2 fun i j hij => Or.inl (hmono hij))
    fun a => ?_).symm
  rw [List.mem_ofFn']
  rfl

/-- **Rows with the same directions have the same evaluation.** -/
theorem evalObj_endRow {q' : Fin m → ℝ} {hq' : ∀ i, q' i ∈ Ioo (0 : ℝ) 1}
    {hmono' : StrictMono q'} :
    (endRow (R := R) (n := n) v k q hq hmono).pointList.map Boundary.ptObj =
      (endRow (R := R) (n := n) v k q' hq' hmono').pointList.map Boundary.ptObj := by
  rw [pointList_endRow, pointList_endRow, List.map_ofFn, List.map_ofFn]
  rfl

end Skein.SLnCounit

end
