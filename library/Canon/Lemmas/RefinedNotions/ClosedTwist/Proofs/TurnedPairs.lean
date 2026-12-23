/-
Models of the surgery triangle with the ends of a two-handle turned around.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeFilling
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.TriangleEmbeddings
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.QuadrupleTriple
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ReversedDuals

/-!
# The surgery triangle of reversed manifolds

Let `Z` be the surgery on a framed knot in `Y` and `R` that on the dual knot.  In the model of the
surgery triangle for `-Y`, `-R` and `-Z` the last two pairs are the ends of the two-handle from `Y`
to `Z` turned around.

## Main results

* `RefinedNotions.ClosedTwist.exists_turnedPairs`: the model.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle FloerAnalysis.Surgery
open Manifold3
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {Y Z R : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1} {S : Knot.Tube C}

/-- **The surgery triangle of a two-handle turned around.**  There is a frame with admissible coarse
picture such that for small widths and admissible quadruples the pairs with the lower circles are
embedded in `-R`, `-Z` and `-Y` by one map of the surface off the tube, the last two as the ends of
the two-handle from `Y` to `Z` turned around.  The meridian of the frame is homotopic to the knot in
`Y`. -/
theorem exists_turnedPairs (hS : S.PreservesOrientation Y.orientation)
    (hb : Y.basepoint ∉ S.closedTube) (E : DualTube Y Z S) (D : DualTube Z R E.tube) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : ChartedSpace ℂ A) (_ : RiemannSurface A)
      (_ : Nonempty A) (_ : CompactSpace A) (_ : ConnectedSpace A) (n : ℕ)
      (F : TriangleFrame A n) (hA : _root_.Surface.IsOfType A (n + 1) 0 0),
      (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
        (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
        ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) ∧
      ∃ ε₂ > 0, ∀ (Q K : Set A) (circ : A → Fin (n + 1)) (lo hi : A → ℝ)
        (ch : A → OpenPartialHomeomorph (univ : Set A) ℂ) (q : A → ZMod 4 → A) (ε : ℝ)
        (hε : 0 < ε) (hε' : ε ≤ 1) (hs : F.IsSmall Q K circ lo hi ch q hε hε'), ε < ε₂ →
        ∃ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
          ∀ (Δ : MultiAnalyticData (F.quadruple hs hA hc)), (F.quadruple hs hA hc).IsAdmissible →
            ∃ (E₀ : PairEmbedding (reversed R) Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 1 by decide))
              (E₁ : PairEmbedding (reversed Z) Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 2 by decide))
              (E₂ : PairEmbedding (reversed Y) Δ ⟨0, Nat.one_pos⟩ (show (0 : Fin 4) < 3 by decide)),
              IsTurnedPair E E₁ E₂ ∧
                (∀ x, E.toBase (D.toBase (E₀.inclusion x)) = E₂.inclusion x) ∧
                (∀ x, E₂.inclusion x ∉ S.closedTube) ∧
                ∃ (a : ℝ) (h : ℝ × ℝ → Y.carrier), Continuous h ∧ (∀ r s, h (r, s + 1) = h (r, s)) ∧
                  ∀ s, h (0, s) = C 0 (a - 2 * Real.pi * s) ∧
                    h (1, s) = E₂.inclusion (F.torus (0, s)) := by
  obtain ⟨C', T, D₀, D₁, hT, hC, hTS, hD₀, hD₁⟩ := exists_reversedDuals hS E D
  have hK {y : Y.carrier} (hy : y ∉ S.closedTube) : y ∈ C'.complement :=
    mem_complement_iff_notMem_range.2 fun ⟨a, ha⟩ =>
      hy (hTS ▸ T.mem_closedTube_iff_one.2 ⟨(a, 0), by simp, (T.core 0 a).trans ha⟩)
  obtain ⟨A, _, _, _, _, _, _, n, F, hA, hcoarse, ι, B, hι, hB, ⟨a, h, hh, hper, hends⟩,
      ε₂, hε₂, hemb⟩ :=
    exists_triangle_pairEmbeddings hT D₀.filling (DualTube.fillingTwice D₀ D₁)
      (Filling.meridian hT) (X₀ := reversed R) (X₁ := reversed Z) (X₂ := reversed Y)
      ⟨Y.basepoint, hK hb⟩ (hTS ▸ hb) (D₀.filling_extend_basepoint (hK hb))
      (DualTube.fillingTwice_extend_basepoint D₀ D₁ (hK hb)) (Filling.extend_meridian hT (hK hb))
  rw [hTS] at hB
  replace hι (x : A) : ι x ∉ S.closedTube := hTS ▸ hι x
  have hBK {y : Y.carrier} (hy : y ∈ B) : y ∈ C'.complement := hK (disjoint_right.1 hB hy)
  -- the second filling in the tubes given
  have hE {y : Y.carrier} (hy : y ∈ C'.complement) :
      E.toBase ((DualTube.fillingTwice D₀ D₁).extend y) = y := by
    have h := hD₁ (D₁.toBase.symm (D₀.toBase.symm y))
    rw [D₁.toBase.apply_symm_apply] at h
    rw [DualTube.fillingTwice_extend D₀ D₁ hy, ← h, ← hD₀, D₀.toBase.apply_symm_apply]
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, n, F, hA, hcoarse, min ε₂ (1 / 4), lt_min hε₂ (by norm_num), ?_⟩
  intro Q K circ lo hi ch q ε hε hε' hs hlt
  obtain ⟨hcore, hc, hE'⟩ := hemb Q K circ lo hi ch q ε hε hε' hs (hlt.trans_le (min_le_left _ _))
  refine ⟨hc, fun Δ hadm => ?_⟩
  obtain ⟨E₀, E₁, E₂, i₀, i₁, i₂, -, b₁, b₂⟩ := hE' Δ hadm
  have hi₂ (x : A) : E₂.inclusion x = ι x :=
    (congrFun i₂ x).trans (Filling.extend_meridian hT (hK (hι x)))
  have hb₂ : E₂.lowerBody = B := by
    rw [b₂]
    exact (image_congr fun y hy => Filling.extend_meridian hT (hBK hy)).trans (image_id _)
  refine ⟨E₀, E₁, E₂, ⟨hadm, ?_, fun x => ?_, ?_, hb₂ ▸ hB, ?_⟩, fun x => ?_, fun x =>
    (congrArg (· ∉ S.closedTube) (hi₂ x)).mpr (hι x), a, h, hh, hper, fun s =>
    ⟨(hends s).1.trans (hC _), (hends s).2.trans (hi₂ _).symm⟩⟩
  · exact (Published2.Links.SurgeryTriangle.isSurgeryQuadruple_quadruple hs hA hc
      (hlt.trans_le (min_le_right _ _))).2.1.2
  · exact (congrArg E.toBase (congrFun i₁ x)).trans ((hE (hK (hι x))).trans (hi₂ x).symm)
  · rw [b₁, hb₂, image_image]
    exact (image_congr fun y hy => hE (hBK hy)).trans (image_id _)
  · rw [← Grid.closure_compl_snd E₂.isDiagram.isPointed.isHeegaardSplitting.symm, hb₂,
      ← funext hC, show E₂.inclusion = ι from funext hi₂]
    exact hcore
  · refine ((hD₀ _).symm.trans ((congrArg D₀.toBase (congrFun i₀ x)).trans ?_)).trans (hi₂ x).symm
    exact (congrArg D₀.toBase (D₀.filling_extend (hK (hι x)))).trans (D₀.toBase.apply_symm_apply _)

end RefinedNotions.ClosedTwist

end
