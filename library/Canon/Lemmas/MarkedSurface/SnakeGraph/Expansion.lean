/-
The variable of a strip as a sum over the perfect matchings of a snake graph.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.RankTwoTable
import Canon.Lemmas.Cluster.SnakeGraph.StripVariable
import Canon.Lemmas.MarkedSurface.SnakeGraph.MatchingsSum
import Canon.MarkedSurface.SnakeGraph.Crossing
import Mathlib.Algebra.Group.WithOne.Basic

/-!
# The expansion of the variable of a strip

When the darts of a chart are the sides of the triangles and have the values of weights and tile
coefficients of the labels, one on the boundary, the variable of the ends of the strip of a path
of triangles is the sum over the perfect matchings of its snake graph divided by the crossed
weights and by the sum of the coefficients of the matchings.

## Main results

* `MarkedSurface.CrossingPath.sum_eq_coe_stripSum`: the sum of the coefficients.
* `MarkedSurface.CrossingPath.exists_sum_eq_mul_clusterVar`: the expansion.
-/

open scoped Manifold

noncomputable section

namespace MarkedSurface.CrossingPath

open ClusterAlgebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ} (c : CrossingPath R.triangulation.side d)
  {P F K : Type*} [CoefficientSemifield P] [Field F] [Field K]
  {H : Cluster.Farey.Chart (Fin R.faceCount × Fin 3) K} (Ev : H.Evaluation P F)

omit [Field F] [Field K] in
/-- The auxiliary sum of the coefficients of the matchings is the sum of the strip at one for all
variables. -/
theorem sum_eq_coe_stripSum (hd : 0 < d) {glue : Fin R.faceCount × Fin 3 → Fin R.faceCount × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) {v : ι → P}
    {y : Fin R.faceCount × Fin 3 → P}
    (hy : ∀ e, y e = Sum.elim v (fun _ => 1) (R.triangulation.side e.1 e.2))
    {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) :
    ∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, v (c.label j) : P) : WithZero P) =
      (Cluster.Farey.stripSum (fun a => (a.1, a.2 + 1)) glue (fun _ => (1 : P)) y
        (glue (c.exitDart ⟨0, hd⟩)) c.turnBits
        (Cluster.Farey.stripStart (fun a => (a.1, a.2 + 1)) glue (fun _ => (1 : P)) y
          (c.exitDart ⟨0, hd⟩)) : P) := by
  classical
  let _ := Cluster.RankTwo.semiringWithZero P
  have hmap := (Cluster.Farey.map_stripSum (f := fun q : P => (q : WithZero P)) (fun _ => True)
    (fun _ _ => ⟨trivial, WithZero.coe_add _ _⟩) (fun _ _ => ⟨trivial, WithZero.coe_mul _ _⟩)
    (fun a : Fin R.faceCount × Fin 3 => (a.1, a.2 + 1)) glue (x := fun _ => (1 : P)) (y := y)
    (fun _ => trivial) (fun _ => trivial) (glue (c.exitDart ⟨0, hd⟩)) c.turnBits
    (s := Cluster.Farey.stripStart (fun a => (a.1, a.2 + 1)) glue (fun _ => (1 : P)) y
      (c.exitDart ⟨0, hd⟩)) trivial trivial).2
  have key := c.sum_perfectMatchings_eq_stripSum (A := WithZero P) (w := fun _ => 1)
    (v := fun i => ((v i : P) : WithZero P)) hd hglue hmin J hJ
  have h1 : ∀ Q, c.matchingWeight (fun _ => (1 : WithZero P)) Q = 1 := fun Q =>
    Finset.prod_eq_one fun e _ => by cases c.edgeLabel e <;> rfl
  simp only [h1, mul_one] at key
  have e1 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim (fun _ => (1 : WithZero P))
      (fun _ => 1) (R.triangulation.side e.1 e.2)) = fun _ => ((1 : P) : WithZero P) := by
    funext e
    rcases R.triangulation.side e.1 e.2 with i | i <;> simp
  have e2 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim
      (fun i => ((v i : P) : WithZero P)) (fun _ => 1)
      (R.triangulation.side e.1 e.2)) = fun e => ((y e : P) : WithZero P) := by
    funext e
    rw [hy e]
    rcases R.triangulation.side e.1 e.2 with i | i <;> simp
  rw [e1, e2] at key
  rw [hmap, show (∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, v (c.label j) : P) : WithZero P)) =
    ∑ Q ∈ c.perfectMatchings, ∏ j ∈ J Q, ((v (c.label j) : P) : WithZero P) from
    Finset.sum_congr rfl fun Q _ => map_prod WithZero.coeMonoidHom _ _]
  refine key.trans ?_
  simp [Cluster.Farey.stripStart]
  rfl

/-- **The expansion of the variable of a strip.** -/
theorem exists_sum_eq_mul_clusterVar (hd : 0 < d) (hrot : H.rot = fun a => (a.1, a.2 + 1))
    (hglue : ∀ j, H.glue (c.exitDart j) = c.entryDart j) {w : ι → F} {v : ι → P}
    (hx : ∀ e, Ev.toF (H.x e) = Sum.elim w (fun _ => 1) (R.triangulation.side e.1 e.2))
    (hy : ∀ e, Ev.toP (H.y e) = Sum.elim v (fun _ => 1) (R.triangulation.side e.1 e.2))
    {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) :
    ∃ s : P,
      (s : WithZero P) =
        ∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, v (c.label j) : P) : WithZero P) ∧
      Ev.coeff s * (∏ j, w (c.label j)) *
          Ev.clusterVar (c.exitDart ⟨0, hd⟩) ⟨[.rot], false⟩
            ⟨[.glue] ++ Cluster.Farey.turns c.turnBits ++ [.rot], false⟩ =
        ∑ Q ∈ c.perfectMatchings,
          Ev.coeff (∏ j ∈ J Q, v (c.label j)) * c.matchingWeight w Q := by
  classical
  let _ := Cluster.RankTwo.semiringWithZero P
  set s : P := Cluster.Farey.stripSum H.rot H.glue (fun _ => (1 : P)) (fun e => Ev.toP (H.y e))
    (H.glue (c.exitDart ⟨0, hd⟩)) c.turnBits
    (Cluster.Farey.stripStart H.rot H.glue (fun _ => (1 : P)) (fun e => Ev.toP (H.y e))
      (c.exitDart ⟨0, hd⟩)) with hs
  refine ⟨s, ?_, ?_⟩
  · rw [hs, hrot]
    exact (c.sum_eq_coe_stripSum hd hglue hy hmin J hJ).symm
  · have key := c.sum_perfectMatchings_eq_stripSum (A := F) (w := w)
      (v := fun i => Ev.coeff (v i)) hd hglue hmin J hJ
    have e1 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim w (fun _ => 1)
        (R.triangulation.side e.1 e.2)) = fun e => Ev.toF (H.x e) := funext fun e => (hx e).symm
    have e2 : (fun e : Fin R.faceCount × Fin 3 => Sum.elim
        (fun i => Ev.coeff (v i)) (fun _ => 1)
        (R.triangulation.side e.1 e.2)) = fun e => Ev.coeff (Ev.toP (H.y e)) := by
      funext e
      rw [hy e]
      rcases R.triangulation.side e.1 e.2 with i | i <;> simp
    rw [e1, e2, ← hrot] at key
    have hcross : Cluster.Farey.stripCross H.rot H.glue (fun e => Ev.toF (H.x e))
        (H.glue (c.exitDart ⟨0, hd⟩)) c.turnBits = ∏ j, w (c.label j) := by
      rw [Cluster.Farey.stripCross, hrot, c.stripDarts_turnBits hglue hd, List.map_ofFn,
        List.prod_ofFn]
      refine Finset.prod_congr rfl fun j _ => (hx _).trans ?_
      show Sum.elim _ _ (R.triangulation.side (c.face j.succ) (c.entry j)) = _
      rw [c.side_entry j]
      rfl
    obtain ⟨hKm, hKF, -⟩ := Ev.toF_stripCross (H.glue (c.exitDart ⟨0, hd⟩)) c.turnBits
    have hne : ∏ j, w (c.label j) ≠ 0 := by
      rw [← hcross, ← hKF]
      exact Ev.toF_ne_zero hKm
    rw [Ev.clusterVar_strip, hcross]
    simp only [map_prod]
    rw [key]
    have hcs := Ev.coeff_ne_zero s
    rw [← hs, mul_div_assoc', div_eq_iff (mul_ne_zero hne hcs)]
    ring

end MarkedSurface.CrossingPath
