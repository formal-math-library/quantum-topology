/-
New parameters of topological graphs that change nothing in a set.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.PLPath

/-!
# New parameters relative to a set

A topological graph that is piecewise linear in an open set, with its parameters, gets
piecewise-linear parameters everywhere. In a closed part of the open set they stay as they are.

## Main results

* `Links5.StringNet.IsPLIn.isPLNear`: piecewise linear in an open set and at its points.
* `Links5.StringNet.exists_isClosed_between`: a closed set between a closed and an open one.
* `Links5.StringNet.eventually_exists_isIsotopicRel`: the new parameters, with many fixed times.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph)
open BordismPresentation.StringNets (isPLMap_comp_affine)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Between a closed set and an open one there is a closed set that is a neighbourhood of the points
of the first in a compact set. -/
theorem exists_isClosed_between [T2Space S] {F O Z : Set S} (hF : IsClosed F) (hO : IsOpen O)
    (hFO : F ⊆ O) (hZ : IsCompact Z) : ∃ K, IsClosed K ∧ F ⊆ K ∧ K ⊆ O ∧ F ∩ Z ⊆ interior K := by
  have := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨K, hK, h1, h2⟩ := exists_compact_between (hZ.inter_left hF) hO
    (inter_subset_left.trans hFO)
  exact ⟨K ∪ F, hK.isClosed.union hF, subset_union_right, union_subset h2 hFO,
    h1.trans (interior_mono subset_union_left)⟩

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {D : GraphData C S}

/-- A graph that is piecewise linear in an open set is piecewise linear at every time there. -/
theorem IsPLIn.isPLNear {O : Set S} (hDO : IsPLIn σ U O D) (hO : IsOpen O) {e : Fin D.numEdges}
    (hc : ContinuousOn (D.edge e) (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : D.edge e t ∈ O) : IsPLNear (D.edge e) t := by
  obtain ⟨a, b, hab, hn, hs⟩ := exists_Icc_mem_nhdsWithin ht (hc t ht (hO.mem_nhds h))
  have hI : Icc a b ⊆ Icc 0 1 := fun r hr => (hs hr).1
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap a b
  have hA : ∀ r, A r = a + r * (b - a) := fun r => by simp [A, AffineMap.lineMap_apply_ring']; ring
  refine ⟨a, b, hab, hn, hI, A, by simp [A], by simp [A], fun r _ r' _ hr => ?_,
    A.continuous_of_finiteDimensional.continuousOn,
    isPLMap_comp_affine (hDO.edge e a b hI fun r hr => (hs hr).2) A fun r hr => ?_⟩
  · rw [hA, hA]
    nlinarith
  · rw [hA]
    constructor <;> nlinarith [hr.1, hr.2]

/-- **New parameters relative to a set**: a topological graph that is piecewise linear up to its
parameters is isotopic to a piecewise-linear graph by changes of the parameters that fix the times
of any fine division. If its parameters are piecewise linear in a neighbourhood `K` of its part in a
closed set `F`, nothing changes in `F`. -/
theorem eventually_exists_isIsotopicRel
    (G : Canon.StringNet.ColouredGraph (topOrientation σ) U (∅ : Canon.StringNet.BoundaryValue S C))
    (hD : G.toGraphData = topData D) (hpl : ∀ e, IsPLBetween (D.edge e) 0 1)
    (hstar : ∀ v, HasPLStar σ U D v) {F K : Set S} (hF : IsClosed F)
    (hFK : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D.edge e t ∈ F → D.edge e t ∈ interior K)
    (hK : ∀ e a b, Icc a b ⊆ Icc (0 : ℝ) 1 → MapsTo (D.edge e) (Icc a b) K →
      PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc a b).domRestrict (D.edge e))) :
    ∀ᶠ N : ℕ in atTop, ∃ (Γ : ColouredGraph C σ U) (φ : Fin D.numEdges → ℝ → ℝ),
      Γ.toGraphData = { D with edge := fun e => D.edge e ∘ φ e } ∧
      (∀ e, IsTimeChange (φ e) ∧ ∀ i ≤ N, φ e ((i : ℝ) / N) = (i : ℝ) / N) ∧
      IsIsotopicRel F G (topGraph Γ) := by
  have hc := G.continuousOn_edge
  rw [hD] at hc
  have hwin : ∀ᶠ N : ℕ in atTop, ∀ e, ∀ i < N, ∃ j : Bool,
      MapsTo (D.edge e) (Icc ((i : ℝ) / N) ((i + 1) / N)) (cond j (interior K) Fᶜ) :=
    eventually_all.2 fun e => eventually_mapsTo_window (hc e) (W := fun j => cond j (interior K) Fᶜ)
      (by rintro (_ | _); exacts [hF.isOpen_compl, isOpen_interior]) fun t ht => by
        by_cases h : D.edge e t ∈ F
        exacts [⟨true, hFK e t ht h⟩, ⟨false, h⟩]
  filter_upwards [hwin, eventually_gt_atTop 0] with N hwin hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hI : ∀ i < N, (i : ℝ) / N < (i + 1) / N ∧ Icc ((i : ℝ) / N) ((i + 1) / N) ⊆ Icc 0 1 :=
    fun i hi => ⟨div_lt_div_of_pos_right (by linarith) hN',
      Icc_subset_Icc (by positivity) ((div_le_one hN').2 (by exact_mod_cast hi))⟩
  obtain ⟨Γ, φ, h1, h2, h3⟩ := exists_isIsotopicRel_topGraph G hD hN (fun e i hi =>
    (hpl e).mono ((hI i hi).2 (left_mem_Icc.2 (hI i hi).1.le)).1 (hI i hi).1
      ((hI i hi).2 (right_mem_Icc.2 (hI i hi).1.le)).2) hstar (F := F) fun e i hi ⟨t, ht, h⟩ => by
    obtain ⟨_ | _, hj⟩ := hwin e i hi
    · exact absurd h (hj ht)
    · exact hK e _ _ (hI i hi).2 (hj.mono_right interior_subset)
  refine ⟨Γ, φ, h1, fun e => ⟨⟨(h2 e).1, (h2 e).2.1, ?_, ?_⟩, (h2 e).2.2⟩, h3⟩
  · simpa using (h2 e).2.2 0 N.zero_le
  · simpa [div_self hN'.ne'] using (h2 e).2.2 N le_rfl

end Links5.StringNet
