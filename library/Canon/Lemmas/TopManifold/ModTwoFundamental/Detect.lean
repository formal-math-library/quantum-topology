/-
Relative top classes of a compact manifold and their restrictions to the interior points.
-/
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.Lemmas.TopManifold.InteriorDetection
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists

/-!
# Relative top classes at the interior points

A class of `H_n(M, ∂M; R)` of a compact `n`-manifold is determined by its restrictions to the
interior points, and these vanish exactly off an open and closed subset of `M`.

## Main results

* `TopManifold.eq_zero_of_forall_pairRestriction_eq_zero`
* `TopManifold.exists_isClopen_pairRestriction_eq_zero_iff`
-/

open AlgebraicTopology CategoryTheory Set Topology
open scoped unitInterval

namespace TopManifold

variable (R : Type) [CommRing R] {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]

/-- **Detection at the interior points.**  A class of `H_n(M, ∂M; R)` of a compact manifold whose
restrictions to all interior points vanish is zero. -/
theorem eq_zero_of_forall_pairRestriction_eq_zero (hM : IsTopologicalManifold (n + 1) M)
    (δ : relativeHomology R (univ : Set M) (boundary (n + 1) M) (subset_univ _) (n + 1))
    (h : ∀ x hx, (pairRestriction R (boundary (n + 1) M) x hx).hom δ = 0) : δ = 0 := by
  have := hM.t2Space
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_boundaryCollar hM
  let V : Set M := k '' {p | (p.2 : ℝ) < 1}
  have hBV : ∀ w ∈ boundary (n + 1) M, w ∈ V := fun w hw =>
    ⟨(⟨w, hw⟩, 0), zero_lt_one (α := ℝ), hk0 _⟩
  have hm : MapsTo (ContinuousMap.id M) (boundary (n + 1) M) Vᶜᶜ := fun w hw h => h (hBV w hw)
  have hiso : IsIso (relativeHomology.map R (ContinuousMap.id M)
      (subset_univ (boundary (n + 1) M)) (subset_univ Vᶜᶜ) (mapsTo_univ _ _) hm (n + 1)) :=
    relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _
      (quasiIso_singularChainMap_restrictPair_id_self R _)
      (quasiIso_inclusion_collar_lt hk.toIsEmbedding hk0 one_pos (compl_compl V) _) _
  refine (ConcreteCategory.bijective_of_isIso (relativeHomology.map R (ContinuousMap.id M)
    (subset_univ (boundary (n + 1) M)) (subset_univ Vᶜᶜ) (mapsTo_univ _ _) hm (n + 1))).1
      (Eq.trans ?_ (map_zero _).symm)
  refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun x => by
    obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart x
    exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩)
      hop.isClosed_compl.isCompact).2 _ fun x hx => ?_
  have hxB : x ∉ boundary (n + 1) M := fun h => hx (hBV x h)
  exact (congrArg (fun φ => φ.hom δ) (relativeHomology.map_id_comp_map_id R (subset_univ _)
    (subset_univ Vᶜᶜ) (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _) hm (mapsTo_univ _ _)
    (fun _ hw => compl_subset_compl.2 (singleton_subset_iff.2 hx) hw) (mapsTo_univ _ _)
    (mapsTo_id_compl_singleton_val ⟨x, hxB⟩) (n + 1))).trans (h x hxB)

/-- The interior points at which the restriction of a class of `H_n(M, ∂M; R)` vanishes are those
off an open and closed subset of the compact manifold `M`. -/
theorem exists_isClopen_pairRestriction_eq_zero_iff (hM : IsTopologicalManifold (n + 1) M)
    (δ : relativeHomology R (univ : Set M) (boundary (n + 1) M) (subset_univ _) (n + 1)) :
    ∃ U : Set M, IsClopen U ∧ ∀ x hx,
      (pairRestriction R (boundary (n + 1) M) x hx).hom δ = 0 ↔ x ∉ U := by
  have := hM.t2Space
  have hB : IsClosed (boundary (n + 1) M) :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  let Z : Set M := {y | ∃ hy, (pairRestriction R (boundary (n + 1) M) y hy).hom δ = 0}
  let N : Set M := {y | ∃ hy, (pairRestriction R (boundary (n + 1) M) y hy).hom δ ≠ 0}
  have hZ : IsOpen Z := isOpen_iff_mem_nhds.2 fun y ⟨hy, h⟩ => by
    obtain ⟨V, hV, hiff⟩ := exists_nhds_pairRestriction_eq_zero_iff R hM hy hB
    exact Filter.mem_of_superset hV fun w hw => ⟨(hiff w hw).1, ((hiff w hw).2 δ).2 h⟩
  have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun y ⟨hy, h⟩ => by
    obtain ⟨V, hV, hiff⟩ := exists_nhds_pairRestriction_eq_zero_iff R hM hy hB
    exact Filter.mem_of_superset hV fun w hw =>
      ⟨(hiff w hw).1, fun h' => h (((hiff w hw).2 δ).1 h')⟩
  obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary hM
  have hc : ∀ s, Continuous fun x => G (x, s) := fun s => by fun_prop
  have hcover : ∀ y ∉ boundary (n + 1) M, y ∈ Z ∪ N := fun y hy =>
    (em _).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩
  have hdisj : Disjoint Z N := disjoint_left.2 fun y ⟨_, h⟩ ⟨_, h'⟩ => h' h
  refine ⟨{x | G (x, 1) ∈ N}, ⟨⟨?_⟩, hN.preimage (hc 1)⟩, fun x hx => ?_⟩
  · rw [show {x | G (x, 1) ∈ N}ᶜ = {x | G (x, 1) ∈ Z} from ext fun x =>
      ⟨(hcover _ (hG1 x)).resolve_right, fun h => disjoint_left.1 hdisj h⟩]
    exact hZ.preimage (hc 1)
  · -- the restriction does not change along the push
    have hS : IsPreconnected (range fun s => G (x, s)) := isPreconnected_range (by fun_prop)
    have hSB : range (fun s => G (x, s)) ⊆ Z ∪ N := range_subset_iff.2 fun s => hcover _ (hG x hx s)
    have h0 : x ∈ range fun s => G (x, s) := ⟨0, hG0 x⟩
    constructor
    · intro h
      exact disjoint_left.1 hdisj (hS.subset_left_of_subset_union hZ hN hdisj hSB
        ⟨x, h0, hx, h⟩ ⟨1, rfl⟩)
    · intro h
      by_contra h'
      exact h (hS.subset_right_of_subset_union hZ hN hdisj hSB ⟨x, h0, hx, h'⟩ ⟨1, rfl⟩)

end TopManifold
