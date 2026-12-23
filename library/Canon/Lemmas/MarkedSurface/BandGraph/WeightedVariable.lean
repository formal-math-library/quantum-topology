/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.StripVariable
import Canon.Lemmas.MarkedSurface.BandGraph.LoopValue
import Canon.Lemmas.MarkedSurface.BandGraph.TurnTrace

/-!
# The variables of paths with all labels weighted

With trivial coefficients, and with every label of a triangulation weighted, the variable of the
ends of the strip of a path is the value of its snake graph and the variable of the band of a
closed path is the value of its band graph.

## Main results

* `MarkedSurface.CrossingPath.clusterVar_eq_snakeValue`
* `MarkedSurface.CrossingPath.loopVar_eq_bandValue`
-/

open Cluster.Farey
open scoped Manifold Classical

noncomputable section

namespace MarkedSurface.CrossingPath

/-- The perfect matchings with all labels weighted add up to the sum of the strip. -/
theorem sum_prod_perfectMatchings {F ι E R : Type*} {side : F → Fin 3 → ι ⊕ E} [CommSemiring R]
    {d : ℕ} (c : CrossingPath side d) (hd : 0 < d) {glue : F × Fin 3 → F × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) (w : ι ⊕ E → R) :
    ∑ Q ∈ c.perfectMatchings, ∏ e ∈ Q, w (c.edgeLabel e) =
      stripSum (fun a => (a.1, a.2 + 1)) glue (fun a => w (side a.1 a.2)) (fun _ => 1)
        (glue (c.exitDart ⟨0, hd⟩)) c.turnBits
        (stripStart (fun a => (a.1, a.2 + 1)) glue (fun a => w (side a.1 a.2)) (fun _ => 1)
          (c.exitDart ⟨0, hd⟩)) := by
  obtain ⟨Pmin, hmin, -⟩ := c.allArcs.existsUnique_isMinimalMatching hd
  choose! J hJ using fun Q hQ =>
    (c.allArcs.existsUnique_isHeightSet (P := Q) hmin hQ).exists
  have h := c.allArcs.sum_perfectMatchings_eq_stripSum w (fun _ => 1) hd hglue hmin J hJ
  have hlabel : ∀ e : c.SnakeEdge, Sum.elim w (fun _ => 1) (c.allArcs.edgeLabel e) =
      w (c.edgeLabel e) := fun e => by
    obtain ⟨⟨j, k⟩, he⟩ := e
    fin_cases k <;> rfl
  simp only [Finset.prod_const_one, one_mul, matchingWeight, Sum.elim_inl] at h
  refine (Finset.sum_congr rfl fun Q _ => Finset.prod_congr rfl fun e _ => (hlabel e).symm).trans ?_
  exact h.trans rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ} (c : CrossingPath R.triangulation.side d)
  {K P F : Type*} [Field K] [ClusterAlgebra.CoefficientSemifield P] [Field F]
  {H : Chart (Fin R.faceCount × Fin 3) K} (Ev : H.Evaluation P F) {w : ι ⊕ Fin R.segmentCount → F}

/-- **The variable of the ends of a strip is the value of the snake graph.** -/
theorem clusterVar_eq_snakeValue (hd : 0 < d) (hrot : H.rot = fun a => (a.1, a.2 + 1))
    (hglue : ∀ j, H.glue (c.exitDart j) = c.entryDart j) (hP : ∀ q : P, q = 1)
    (hx : ∀ e, Ev.toF (H.x e) = w (R.triangulation.side e.1 e.2)) :
    Ev.clusterVar (c.exitDart ⟨0, hd⟩) ⟨[.rot], false⟩
        ⟨[.glue] ++ turns c.turnBits ++ [.rot], false⟩ = c.snakeValue w := by
  have hq : ∀ q : P, Ev.coeff q = 1 := fun q => by rw [hP q, map_one]
  rw [Ev.clusterVar_strip, snakeValue, c.sum_prod_perfectMatchings hd hglue w, hq, mul_one,
    stripCross, hrot, c.stripDarts_turnBits hglue hd, List.map_ofFn, List.prod_ofFn]
  simp only [hx, hq]
  refine congrArg₂ (· / ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
  exact congrArg w (c.side_entry j)

/-- **The variable of the band of a closed path is the value of the band graph.** -/
theorem loopVar_eq_bandValue (hc : c.IsClosed) (hd : 0 < d)
    (hrot : H.rot = fun a => (a.1, a.2 + 1))
    (hglue : ∀ j, H.glue (c.exitDart j) = c.entryDart j) (hP : ∀ q : P, q = 1)
    (hx : ∀ e, Ev.toF (H.x e) = w (R.triangulation.side e.1 e.2)) (hw : ∀ l, w l ≠ 0) :
    c.loopVar Ev hd = c.bandValue w := by
  have hq : ∀ q : P, Ev.coeff q = 1 := fun q => by rw [hP q, map_one]
  let _ := Cluster.RankTwo.semiringWithZero P
  obtain ⟨s, -, hsum⟩ := Ev.exists_normalized_band (c.entryDart ⟨0, hd⟩) (c.loopTurns hd)
  rw [hrot] at hsum
  rw [c.prod_stripDarts_take (fun e => H.x e) hglue hd,
    c.prod_stripDarts_take (fun e => Ev.toF (H.x e)) hglue hd, hq, one_mul] at hsum
  simp only [hx, hq] at hsum
  have hprod : ∏ j, w (R.triangulation.side (c.entryDart j).1 (c.entryDart j).2) =
      ∏ j, w (Sum.inl (c.label j)) :=
    Finset.prod_congr rfl fun j _ => congrArg w (c.side_entry j)
  rw [hprod] at hsum
  rw [bandValue, dif_pos hd, c.sum_prod_goodMatchings hc hd hglue w, hglue, mul_div_mul_left _ _ (hw _),
    loopVar, hrot]
  exact eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun j _ => hw _) (by rw [mul_comm]; exact hsum)

end MarkedSurface.CrossingPath

end
