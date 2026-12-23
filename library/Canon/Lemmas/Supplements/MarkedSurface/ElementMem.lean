/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.PathCrossings
import Canon.Lemmas.FurtherTheorems.LoopPositivity.LoopElement
import Canon.Lemmas.FurtherTheorems.UpperClusterAlgebra.Surface

/-!
# The elements of curves lie in the cluster algebra

On a surface without punctures the elements of all generalized arcs and closed loops are Laurent
polynomials in the cluster of every seed. With two marked points the cluster algebra is its upper
cluster algebra, so it contains them.

## Main results

* `Supplements.mem_positiveLaurent_of_isMatchingQuotient`: the sum over the perfect matchings of
  any snake graph is positive in every cluster.
* `Supplements.mem_clusterAlgebra_of_isCurveElement`: the element of a curve lies in the cluster
  algebra.
-/

open Set Function FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra Cluster
open scoped Manifold ContDiff Classical

namespace Supplements

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ S₁ : SemifieldSeed P F (Fin n)}

/-- **The matching quotient of any path of triangles is positive in every cluster.** Without
punctures it is a positive Laurent polynomial in the cluster of each reachable seed. -/
theorem mem_positiveLaurent_of_isMatchingQuotient (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    (h₁ : S₀.Reachable S₁) {d : ℕ} (hd : 0 < d) {c : CrossingPath R.triangulation.side d}
    {Pmin : Finset c.SnakeEdge} {J : Finset c.SnakeEdge → Finset (Fin d)} {s : P} {z : F}
    (hz : IsMatchingQuotient S₀ c Pmin J s z) : z ∈ S₁.positiveLaurent := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hlift, hπ, hL, hV, hedge⟩ :=
    R.exists_lift_arcsAt
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hB := (hlift.isSignedAdjacencyMatrix_iff hT hTri S₀.B).1 ⟨R, hB₀.symm⟩
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  obtain ⟨Mod, Ev, hco, hR, hseed, -, hx, hy⟩ := Farey.exists_start_at hι
    ((arcOrbit_injective L).comp hT) hY hB hV (edge := Sum.elim some fun _ => none)
    (fun i => rfl) hedge
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) hπ
  have hp : ∀ c : C, ¬ IsPunctureCusp G c := fun c hc => by
    have hq := (isPuncture_markedPoint_iff L (CuspOrbit.mk c)).2 ⟨c, rfl, hc⟩
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hq.2 (hbd _ hq.1)
  have hloop : ∀ (l a : ArcOrbit C G) (q : CuspOrbit C G), ¬ IsLoopAround l a q :=
    fun l a q ⟨b, u, g, hbq, hg, _, _, _⟩ => hp b hg.isPunctureCusp
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (Fin n ⊕ Fin R.segmentCount) := R.triangulation
  have hs : Surface.SideLeTwo T₀.side := T₀.side_le_two
  have hxv : ∀ e, Ev.toF ((Farey.sideChart hs (Sum.elim some fun _ => none)).x e) =
      Sum.elim S₀.x (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have h := hx e
    simp only [hloop, exists_false, Finset.filter_false, Finset.prod_empty, mul_one,
      Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] at h
    refine h.trans ?_
    show (Sum.elim some (fun _ => none) (T₀.side e.1 e.2)).elim 1 S₀.x =
      Sum.elim S₀.x (fun _ => 1) (T₀.side e.1 e.2)
    rcases T₀.side e.1 e.2 with i | i <;> rfl
  have hyv : ∀ e, Ev.toP ((Farey.sideChart hs (Sum.elim some fun _ => none)).y e) =
      Sum.elim S₀.y (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have h := hy e
    simp only [hloop, exists_false, Finset.filter_false, Finset.prod_empty, div_one] at h
    refine h.trans ?_
    show (Sum.elim some (fun _ => none) (T₀.side e.1 e.2)).elim 1 S₀.y =
      Sum.elim S₀.y (fun _ => 1) (T₀.side e.1 e.2)
    rcases T₀.side e.1 e.2 with i | i <;> rfl
  obtain ⟨hmin, hJ, hs', hz⟩ := hz
  obtain ⟨t, ht, hsum⟩ := c.exists_sum_eq_mul_clusterVar Ev hd rfl
    (fun j => Farey.partner_eq_of_glued hs
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩) hxv hyv hmin J hJ
  obtain rfl : s = t := WithZero.coe_inj.1 (hs'.trans ht.symm)
  rw [hco] at hsum
  -- the path runs between two cusps, whose variable this is
  obtain ⟨cl, hcl, hlink⟩ := c.exists_liftedChain hπ
  have hq : FurtherTheory.IsLiftedPath L π c cl :=
    ⟨hcl, fun i hi => (hlink i hi).1, fun i hi => (hlink i hi).2⟩
  obtain ⟨fc, ex, en, hch, hexen⟩ := hq.exists_isLiftedChain
  have hne := (hch.label_eq_none hd.ne').1
  rw [← (hexen 0 hd).1, ← (hexen (d - 1) (by omega)).2] at hne
  rw [mul_left_cancel₀ (mul_ne_zero ((Group.isUnit s).map _).ne_zero
    (Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _))
    (hz.trans hsum.symm), ← hq.clusterVar_eq_strip hd Mod Ev]
  exact FurtherTheorems.LoopPositivity.clusterVar_mem_positiveLaurent hp hR hco hseed h₁ hne

/-- **The elements of curves lie in the cluster algebra** of a surface without punctures and with at
least two marked points: those of arcs, of essential loops, and of all generalized arcs and closed
loops, which may cross themselves. -/
theorem mem_clusterAlgebra_of_isCurveElement (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix) {c}
    {z : F} (hz : IsCurveElement R S₀ c z) : z ∈ S₀.clusterAlgebra := by
  -- being a positive Laurent polynomial in every cluster is enough
  have key : ∀ {x : F}, (∀ S₁, S₀.Reachable S₁ → x ∈ S₁.positiveLaurent) →
      x ∈ S₀.clusterAlgebra := fun {x} hx => by
    rw [FurtherTheorems.UpperClusterAlgebra.clusterAlgebra_eq_upperClusterAlgebra hbd hM R hB₀,
      StatementNotions.UpperClusterAlgebra.mem_upperClusterAlgebra_iff]
    refine fun S₁ h₁ => (show S₁.positiveLaurent ≤ S₁.laurentRing.toSubsemiring from ?_) (hx S₁ h₁)
    refine Subsemiring.closure_le.2 ?_
    rintro y ((⟨q, rfl⟩ | hy) | hy)
    · exact S₁.laurentRing.algebraMap_mem (MonoidAlgebra.of ℤ P q)
    · exact Algebra.subset_adjoin (Or.inl hy)
    · exact Algebra.subset_adjoin (Or.inr hy)
  have hx : ∀ i, S₀.x i ∈ S₀.clusterAlgebra := fun i =>
    Algebra.subset_adjoin (mem_iUnion₂.2 ⟨S₀, .refl S₀, i, rfl⟩)
  have hloop : ∀ (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) (k : ℕ) (x : F),
      IsLoopElement R S₀ ζ k x → x ∈ S₀.clusterAlgebra := fun ζ k => by
    induction k with
    | succ k ih => exact fun x h => neg_mem_iff.1 (ih _ ((isLoopElement_succ_iff k x).1 h))
    | zero =>
      intro x h
      by_cases hζ : ζ.Nullhomotopic
      · rw [(isLoopElement_iff_of_nullhomotopic hbd hζ 0 x).1 h]
        simp
      · exact key fun S₁ h₁ => (FurtherTheorems.LoopPositivity.mem_positiveLaurent_of_reachable hS hbd
          hT hTri R hB₀ h₁).2 ζ x hζ h
  obtain ⟨-, hz⟩ := hz
  rcases c with (γ | ⟨⟨a, b, γ⟩ | ζ, k⟩) | ℓ
  · rcases hz with ⟨i, -, rfl⟩ | ⟨hγ, d, q, Pmin, J, s, hq, hz⟩
    · exact hx i
    · exact key fun S₁ h₁ => mem_positiveLaurent_of_isMatchingQuotient hS hbd hT hTri R hB₀ h₁
        (hq.one_le hγ) hz
  · obtain ⟨x, rfl, hz⟩ := hz
    refine mul_mem (pow_mem (neg_mem (one_mem _)) k) ?_
    rcases hz with ⟨-, -, -, rfl⟩ | ⟨-, i | j, -, -, rfl⟩ | ⟨d, q, Pmin, J, s, hd, -, -, hz⟩
    · exact zero_mem _
    · exact hx i
    · exact one_mem _
    · exact key fun S₁ h₁ => mem_positiveLaurent_of_isMatchingQuotient hS hbd hT hTri R hB₀ h₁ hd hz
  · exact hloop ζ k z hz
  · obtain ⟨ζ, -, hz⟩ := hz
    exact hloop ζ 0 z hz

end Supplements
