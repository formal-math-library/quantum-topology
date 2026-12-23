/-
The interior of a transverse curve meets the chain of a brane in finitely many points.
-/
import Canon.Geometry.SkeinCount.Brane.Linking
import Canon.Lemmas.SkeinCount.BraneFamily
import Canon.Lemmas.SkeinCount.Stability.Hits

/-!
# The points of a transverse curve on the chain

Let a curve be transverse to a brane and holomorphic along its boundary for a compatible tame `J`.
Then it meets the chain in finitely many interior points.

## Main results

* `SkeinsOnBranes.BraneFamily.IsTransverse.finite_hits`: there are finitely many such points.
-/

open Module Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {s : ℝ} {u : NodalMap E X}

/-- **A transverse curve meets the chain in finitely many interior points**, if it is holomorphic
along its boundary for a compatible tame almost complex structure. -/
theorem IsTransverse.finite_hits [T2Space X] (hu : B.IsTransverse s u)
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hJt : (σ s).IsTamed J)
    (hJc : B.IsCompatible s J) (hhol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) :
    {x : u.carrier × B.Chain | x.1 ∈ (𝓡∂ 2).interior u.carrier ∧
      u.toFun x.1 = B.chainMap s x.2}.Finite := by
  have hC : Continuous (B.chainMap s) :=
    B.contMDiff_chainMap.continuous.comp (continuous_const.prodMk continuous_id)
  have huc := u.contMDiff_toFun.continuous
  have hH : IsCompact {x : u.carrier × B.Chain | u.toFun x.1 = B.chainMap s x.2} :=
    (isCompact_univ.prod ((isProperMap_slice B.isProperMap_chainMap s).isCompact_preimage
      (isCompact_range huc))).of_isClosed_subset
      (isClosed_eq (huc.comp continuous_fst) (hC.comp continuous_snd))
      fun x hx => ⟨trivial, x.1, hx⟩
  have hconst := tendsto_const_nhds (x := s) (f := 𝓝 (0 : ℝ))
  have key : ∀ x : u.carrier × B.Chain, u.toFun x.1 = B.chainMap s x.2 → ∀ᶠ y in 𝓝 x,
      y.1 ∈ (𝓡∂ 2).interior u.carrier → u.toFun y.1 = B.chainMap s y.2 → y = x := by
    intro x hx
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x.1 with hi | hb
    · obtain ⟨hL, hs⟩ := hu.2.2 x.1 hi
      have hw : (𝓡∂ 4).IsInteriorPoint x.2 :=
        ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x.2).2 fun hc => by
          obtain ⟨m, hm⟩ : x.2 ∈ range B.boundaryParam := B.isBoundary.2.2.1 ▸ hc
          exact hL ⟨Sum.elim id id m, by rw [hx, ← hm, B.chainMap_boundaryParam]⟩
      have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) =
          finrank ℝ E := by
        rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
        have := (B.isLagrangian s).2.1
        have := B.finrank_eq_three
        omega
      obtain ⟨W, hWo, hxW, -, hW⟩ := (u.tendstoC1At_const x.1).exists_nhds_eventually_existsUnique
        (B.tendstoC1At_chainMap hconst x.2) hi hw hx
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 (hs x.2 hx), hs x.2 hx⟩
        u.orientation B.chainOrientation B.ambientOrientation univ_mem
      obtain ⟨z, -, -, hz, -⟩ := hW.self_of_nhds
      filter_upwards [hWo.mem_nhds hxW] with y hy _ hy'
      exact (hz y hy hy').trans (hz x hxW hx).symm
    · obtain ⟨m, hm⟩ := hu.1 hb
      have hbd := (hu.2.1 x.1 hb).2
      have hw : x.2 ∈ range B.boundaryParam := by_contra fun hw => by
        refine (hbd m hm).2 x.2 ⟨hw, subset_closure ⟨hw, hx.symm.trans hm.symm, fun h0 => ?_⟩⟩
        refine (hbd m hm).1.ne_zero 1 ?_
        exact (congrArg (mfderiv IM 𝓘(ℝ, E) (B.map s) m) h0).trans (map_zero _)
      have hev := u.eventually_chain_hit_mem_boundary B hconst (u.tendstoC1At_const x.1) univ_mem
        (Eventually.of_forall fun _ => hu.1.mono_left inter_subset_left) hb hu.1 hJt hJc (hhol _ hb)
        (fun m hm => (hbd m hm).1) hw hx
      rw [← nhds_prod_eq] at hev
      filter_upwards [hev.curry.self_of_nhds] with y hy hyi hy'
      exact absurd (hy hy') (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y.1).1 hyi)
  choose! W hW hWx using fun x hx => eventually_iff_exists_mem.1 (key x hx)
  obtain ⟨t, htH, htc⟩ := hH.elim_nhds_subcover W hW
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (htc hy.2)
  rw [hWx x (htH x hx) y hyx hy.1 hy.2]
  exact hx

end SkeinsOnBranes.BraneFamily
