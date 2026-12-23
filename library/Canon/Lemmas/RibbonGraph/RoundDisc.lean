/-
The vertical disc across the round annulus, as an embedded disc of the 3-sphere.
-/
import Canon.Lemmas.RibbonGraph.FlatDisc
import Canon.Lemmas.RibbonGraph.RoundGraph

/-!
# The vertical disc across the round annulus in the 3-sphere

The vertical disc of radius `1/8` centred at the point `(1/4, 1/2, 1/2)` of the round circle of
the cube, seen in the 3-sphere through the chart `RibbonGraphB.roundChart`.

* `RibbonGraphB.exists_embedding_roundGraph`: the disc as an embedded disc of the 3-sphere
  crossed once by the round annulus, with either orientation: the annulus crosses it upwards
  for one orientation and downwards for the other.
* `RibbonGraphB.exists_circleMap_roundGraph`: the boundary of the disc, run in either sense, is
  a closed curve in the complement of the round annulus, and it winds once around the great
  circle, in the positive or in the negative sense.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The vertical disc across the round annulus, embedded in the 3-sphere.**  For a sign `ε`,
there is an orientation-preserving embedding `β` in the 3-sphere of an open set of space that
contains the flat unit disc, which carries the flat unit disc to the image of the vertical disc
with radii `(1/8, 0, 0)` and `(0, 0, ± ε/8)`, the sign being that of the direction `d` of the
annulus.  The image of the disc meets the round annulus only at `β 0`, and the direction of
the annulus there is the image of the vector `(0, 0, ε)`: the annulus crosses the disc upwards
when `ε = 1` and downwards when `ε = -1`. -/
theorem exists_embedding_roundGraph (X : C) (d : Bool) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsOpen N ∧ (∀ w ∈ Metric.closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ β N ∧ InjOn β N ∧
      (∀ p ∈ N, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.sphereOrientation 3) β p) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ (roundGraph X d).support →
        w = 0) ∧
      (∃ ν : TangentSpace (𝓡 3) (β 0),
        (⟨β 0, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β 0 (0, 0, ε), ν, X⟩ :
          Σ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
            TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ (roundGraph X d).strands) ∧
      ∀ x y : ℝ, β (x, y, 0) =
        roundChart ((1 / 4, 1 / 2, 1 / 2) + x • (1 / 8, 0, 0) +
          y • (0, 0, ε * outward d * (1 / 8))) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have ho : outward d ≠ 0 := by cases d <;> simp [outward]
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      (roundDrawing X d).diagram.strand (0 : Fin 1) (1 / 2) + x • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
        y • ((0, 0, ε * outward d * (1 / 8)) : ℝ × ℝ × ℝ) ∈ (roundDrawing X d).diagram.support →
      x = 0 ∧ y = 0 := by
    intro x y hxy hmem
    have hmem' : roundStrand (1 / 2) + x • ((1 / 8, 0, 0) : ℝ × ℝ × ℝ) +
        y • ((0, 0, ε * outward d * (1 / 8)) : ℝ × ℝ × ℝ) ∈
        (Diagram.roundAnnulus X d).support := hmem
    rw [Diagram.roundAnnulus_support, roundStrand_half] at hmem'
    exact roundDisc_inter (mul_ne_zero (mul_ne_zero hε0 ho) (by norm_num)) hxy hmem'
  have hdet : 0 < det3 (1 / 8, 0, 0) (0, 0, ε * outward d * (1 / 8))
      (ε • (outward d • deriv roundStrand (1 / 2))) := by
    have h := det3_roundDisc_outward_pos d
    have e : det3 (1 / 8, 0, 0) (0, 0, ε * outward d * (1 / 8))
        (ε • (outward d • deriv roundStrand (1 / 2))) =
        (ε * ε) * det3 (1 / 8, 0, 0) (0, 0, outward d * (1 / 8))
          (outward d • deriv roundStrand (1 / 2)) := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, hε2, one_mul]
    exact h
  obtain ⟨N, β, hN, hsub, hsm, hinj, hpres, hmeet, hβ, hstr⟩ :=
    (roundDrawing X d).exists_embedding_of_flatDisc (0 : Fin 1) hs hdisc (fun _ _ _ => mem_univ _) hdet
  obtain ⟨ν, hν⟩ := hstr ε (by rw [smul_smul, hε2, one_smul]; rfl)
  refine ⟨N, β, hN, hsub, hsm, hinj, hpres, hmeet, ⟨ν, hν⟩, fun x y => ?_⟩
  rw [hβ x y, ← roundStrand_half]
  rfl

/-- **The boundary of the vertical disc across the round annulus.**  For a sign `e`, the image
in the 3-sphere of the boundary of the vertical disc with radii `(1/8, 0, 0)` and
`(0, 0, e/8)` is a closed curve in the complement of the round annulus, and it winds `e` times
around the great circle: in the fundamental group of the complement of the great circle,
identified with the integers, its class is `e`. -/
theorem exists_circleMap_roundGraph (X : C) (d : Bool) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ μ : C(Circle, ↥((roundGraph X d).support)ᶜ),
      (∀ z : Circle, ((μ z : ↥((roundGraph X d).support)ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          roundChart ((1 / 4, 1 / 2, 1 / 2) + (z : ℂ).re • (1 / 8, 0, 0) +
            (z : ℂ).im • (0, 0, (e : ℝ) * (1 / 8)))) ∧
      Sphere3.groupEquivOfEq (roundGraph_support X d) (μ 1)
          (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop μ))) =
        Multiplicative.ofAdd e := by
  have he2 : (e : ℝ) * (e : ℝ) = 1 := by rcases he with rfl | rfl <;> norm_num
  have he0 : (e : ℝ) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      ((1 / 4, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) + y • (0, 0, (e : ℝ) * (1 / 8)) ∈
        range roundStrand → x = 0 ∧ y = 0 :=
    fun x y hxy h => roundDisc_inter (mul_ne_zero he0 (by norm_num)) hxy h
  have hdisc' : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 →
      ((1 / 4, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) + y • (0, 0, (e : ℝ) * (1 / 8)) ∈
        (roundDrawing X d).diagram.support → x = 0 ∧ y = 0 := by
    intro x y hxy hmem
    have hmem' : ((1 / 4, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + x • (1 / 8, 0, 0) +
        y • (0, 0, (e : ℝ) * (1 / 8)) ∈ (Diagram.roundAnnulus X d).support := hmem
    rw [Diagram.roundAnnulus_support] at hmem'
    exact hdisc x y hxy hmem'
  obtain ⟨μ, hμ⟩ := (roundDrawing X d).exists_circleMap_of_disc hdisc' fun _ _ _ => mem_univ _
  refine ⟨μ, hμ, groupEquivOfEq_circleLoop_of_disc X d μ roundStrand_half.symm hdisc he ?_ hμ⟩
  have h := det3_roundDisc_pos
  have e1 : (e : ℝ) * det3 (1 / 8, 0, 0) (0, 0, (e : ℝ) * (1 / 8)) (deriv roundStrand (1 / 2)) =
      ((e : ℝ) * (e : ℝ)) * det3 (1 / 8, 0, 0) (0, 0, 1 / 8) (deriv roundStrand (1 / 2)) := by
    simp only [det3]
    ring
  rw [e1, he2, one_mul]
  exact h

end RibbonGraphB
