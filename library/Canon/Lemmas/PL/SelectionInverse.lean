/-
The inverse of an injective selection among affine maps.
-/
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.PL.Groupoid

/-!
# The inverse of an injective selection among affine maps

Let `P` be a finite union of convex sets.  If a continuous map `f` on `P` is injective near a point
and a selection among finitely many affine maps there, then the points near it are in turn selected
by finitely many affine maps of their values under `f`.

## Main results

* `PL.IsAffineSelectionAt.inverse`
-/

open Set Topology

namespace PL

variable {V W κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Finite κ]

/-- **The inverse of an injective selection among affine maps** is a selection among affine maps. -/
theorem IsAffineSelectionAt.inverse {P : Set V} {C : κ → Set V} (hC : ∀ k, Convex ℝ (C k))
    (hP : P = ⋃ k, C k) {f : P → W} {q : P} (hf : IsAffineSelectionAt Subtype.val f q) {u : Set P}
    (hu : u ∈ 𝓝 q) (hc : ContinuousOn f u) (hi : InjOn f u) :
    IsAffineSelectionAt f Subtype.val q := by
  classical
  obtain ⟨v, hv, A, hA⟩ := hf
  obtain ⟨U, hU, hUv⟩ := (mem_nhds_subtype _ _ _).1 (Filter.inter_mem hu hv)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  let L : W ≃ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := (Module.finBasis ℝ W).equivFun
  let g : V → Fin (Module.finrank ℝ W) → ℝ := fun y => if h : y ∈ P then L (f ⟨y, h⟩) else 0
  have hg (y : P) : g y = L (f y) := dif_pos y.2
  have hmem {y : V} (hy : y ∈ P ∩ Metric.ball (q : V) ε) : (⟨y, hy.1⟩ : P) ∈ u ∩ v :=
    hUv (hεU hy.2)
  have hgc : ContinuousOn g (P ∩ Metric.ball (q : V) ε) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h : Continuous fun y : ↥(P ∩ Metric.ball (q : V) ε) => L (f ⟨y, y.2.1⟩) :=
      L.toContinuousLinearEquiv.continuous.comp (hc.comp_continuous
        (continuous_subtype_val.subtype_mk _) fun y => (hmem y.2).1)
    exact h.congr fun y => (hg ⟨y, y.2.1⟩).symm
  have hgi : InjOn g (P ∩ Metric.ball (q : V) ε) := fun y hy z hz h =>
    congrArg Subtype.val (hi (hmem hy).1 (hmem hz).1
      (L.injective ((hg ⟨y, hy.1⟩).symm.trans (h.trans (hg ⟨z, hz.1⟩)))))
  obtain ⟨B, hB⟩ := PiecewiseLinear.exists_inverse_selection
    (fun k => (hC k).inter (convex_ball (q : V) ε)) (by rw [← iUnion_inter, ← hP]) hgc hgi
    ⟨A.image fun a => L.toLinearMap.toAffineMap.comp a, fun y hy => by
      obtain ⟨a, ha, hay⟩ := hA ⟨y, hy.1⟩ (hmem hy).2
      exact ⟨_, Finset.mem_image_of_mem _ ha, by rw [hg ⟨y, hy.1⟩, hay]; rfl⟩⟩
  refine ⟨Subtype.val ⁻¹' Metric.ball (q : V) ε, continuous_subtype_val.continuousAt
    (Metric.ball_mem_nhds _ hε), B.image fun b => b.comp L.toLinearMap.toAffineMap, fun y hy => ?_⟩
  obtain ⟨b, hb, hby⟩ := hB y ⟨y.2, hy⟩
  exact ⟨_, Finset.mem_image_of_mem _ hb, by rw [← hby, hg]; rfl⟩

end PL
