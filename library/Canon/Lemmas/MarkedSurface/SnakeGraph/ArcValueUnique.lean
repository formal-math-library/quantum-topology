/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingVariable
import Canon.Lemmas.MarkedSurface.SnakeGraph.Expansion
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart
import Canon.Lemmas.MarkedSurface.TaggedArc.CuspPuncture
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.Cluster.SemifieldSeed

/-!
# The snake graphs of one arc give one value

Without punctures the weighted sum over the perfect matchings of a crossing sequence of an arc,
divided by the auxiliary sum and by the crossing monomial, is the variable of the pair of cusps
above the ends of the arc, so it does not depend on the crossing sequence.

## Main results

* `MarkedSurface.exists_forall_sum_perfectMatchings_eq`: the value of the arc.
-/

open Set Function Cluster ClusterAlgebra
open scoped Manifold ContDiff Classical

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- **The value of an arc.**  Without punctures one element satisfies the equation of the perfect
matchings of every crossing sequence of an arc outside the triangulation. -/
theorem exists_forall_sum_perfectMatchings_eq (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    {γ : Arc (𝓡∂ 2) M} (hγ : γ ∉ range T) :
    ∃ z : F, ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ →
      ∀ (Pmin : Finset c.SnakeEdge) (J : Finset c.SnakeEdge → Finset (Fin d)),
        c.IsMinimalMatching Pmin → (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
        ∃ s : P,
          (s : WithZero P) =
            ∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) ≠ 0 ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z =
            ∑ Q ∈ c.perfectMatchings,
              SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.matchingWeight S₀.x Q := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hlift, hπ, hL, hV, hedge⟩ :=
    R.exists_lift_arcsAt
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hB := (hlift.isSignedAdjacencyMatrix_iff hT hTri S₀.B).1 ⟨R, hB₀.symm⟩
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  obtain ⟨Mod, Ev, hco, -, -, -, hx, hy⟩ := Farey.exists_start_at hι
    ((arcOrbit_injective L).comp hT) hY hB hV (edge := Sum.elim some fun _ => none)
    (fun i => rfl) hedge
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) hπ
  -- no arc encloses another one
  have hloop : ∀ (l a : FareySet.ArcOrbit C G) (q : FareySet.CuspOrbit C G),
      ¬ FareySet.IsLoopAround l a q := fun l a q ⟨b, u, g, hbq, hg, _, _, _⟩ => by
    have hq := (isPuncture_markedPoint_iff L q).2 ⟨b, hbq, hg.isPunctureCusp⟩
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hq.2 (hbd _ hq.1)
  have hxv : ∀ e, Ev.toF ((Farey.sideChart (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      (Sum.elim some fun _ => none)).x e) =
      Sum.elim S₀.x (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have h := hx e
    simp only [Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] at h
    refine h.trans ?_
    rcases R.triangulation.side e.1 e.2 with i | i
    · show S₀.x i * _ = _
      rw [Finset.prod_eq_one fun b hb => ?_, mul_one]
      · rfl
      · obtain ⟨q, hq⟩ := (Finset.mem_filter.1 hb).2
        exact absurd hq (hloop _ _ q)
    · rfl
  have hyv : ∀ e, Ev.toP ((Farey.sideChart (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      (Sum.elim some fun _ => none)).y e) =
      Sum.elim S₀.y (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    refine (hy e).trans ?_
    rcases R.triangulation.side e.1 e.2 with i | i
    · show S₀.y i / _ = _
      rw [Finset.prod_eq_one fun b hb => ?_, div_one]
      · rfl
      · obtain ⟨q, hq⟩ := (Finset.mem_filter.1 hb).2
        exact absurd hq (hloop _ _ q)
    · rfl
  refine ⟨Mod.arcVar Ev ∅ (arcOrbit L γ), fun d c hc Pmin J hmin hJ => ?_⟩
  have hd : 0 < d := hc.one_le hγ
  obtain ⟨a, b, -, hab, hvar⟩ := hc.exists_clusterVar_eq_strip Mod Ev hγ hd hπ hL
  have hz : Mod.arcVar Ev ∅ (arcOrbit L γ) = Mod.clusterVar Ev (a, false) (b, false) := by
    refine (Mod.arcVar_eq Ev _ hab.symm).trans ?_
    rw [Farey.CuspModel.pairVar_mk]
    have h0 : ∀ e : C, Farey.mark (∅ : Set (FareySet.CuspOrbit C G)) e = (e, false) := fun e => by
      simp [Farey.mark]
    rw [h0, h0]
  obtain ⟨s, hs, hsum⟩ := c.exists_sum_eq_mul_clusterVar Ev hd rfl
    (fun j => Farey.partner_eq_of_glued (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩) hxv hyv hmin J hJ
  rw [hz, hvar]
  rw [hco] at hsum
  exact ⟨s, hs, mul_ne_zero ((Group.isUnit s).map _).ne_zero
    (Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _), hsum⟩

end MarkedSurface
