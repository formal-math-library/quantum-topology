import Canon.Lemmas.Topology.Conical.Components
import Canon.Lemmas.Topology.Conical.Folds.ConeCharts
import Canon.Lemmas.Topology.Conical.Subspace.UnionsOfStrata

/-!
# The target of a map in its open mapping cylinder

Let a conically smooth structure on the open mapping cylinder of a map to the manifold with walls
`X₀` have, at every point of `X₀`, a chart that is smooth on its cone-locus and has a radial
derivative.  Then the inclusion of `X₀` is a conically smooth embedding.

## Main results

* `Topology.IsSmoothBasic.injective_of_hasRadialDeriv`: radial derivatives of smooth charts.
* `Topology.Fold.isConicallySmoothMap_of_comp`: conically smooth maps to `X₀`.
* `Topology.Fold.isConicallySmoothEmbedding_closed`: the inclusion of `X₀` is an embedding.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology

open Conical

/-- The radial derivative of a smooth parametrisation is injective. -/
theorem IsSmoothBasic.injective_of_hasRadialDeriv {M : Type} [NormedAddCommGroup M]
    [NormedSpace ℝ M] {n : ℕ} {s : Set ℤˣ} {ψ : EuclideanSpace ℝ (Fin n) × OpenCone s → M}
    (h : IsSmoothBasic ψ) {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × OpenCone s → M}
    (hD : HasRadialDeriv univ ψ D) (p : EuclideanSpace ℝ (Fin n)) : Function.Injective (D p) := by
  obtain ⟨-, v, hv, hvψ⟩ := h
  have hp := (hv.differentiableOn (by simp) (ψ (p, OpenCone.apex))
    (mem_range_self _)).hasFDerivWithinAt
  have hl (w : EuclideanSpace ℝ (Fin n) × OpenCone s) :
      fderivWithin ℝ v (range ψ) (ψ (p, OpenCone.apex)) (D p w) = (w.1, w.2.height) := by
    let y (t : ℝ≥0) := ψ (coneRay (t, ((p, w.1), w.2)))
    have h₁ := hD ((p, w.1), w.2) trivial
    rw [nhdsWithin_quotientDomain isOpen_univ trivial] at h₁
    have h₂ : Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (y t - ψ (p, OpenCone.apex))) (𝓝[>] 0)
      (𝓝 (D p w)) := h₁.comp (tendsto_id.prodMk tendsto_const_nhds)
    have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    have h₀ : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, (t : ℝ) ≠ 0 :=
      eventually_nhdsWithin_of_forall fun t ht => (NNReal.coe_pos.2 ht).ne'
    have h₃ : Tendsto (fun t : ℝ≥0 => y t - ψ (p, OpenCone.apex)) (𝓝[>] 0) (𝓝 0) := by
      refine (zero_smul ℝ (D p w) ▸ ht.smul h₂).congr' ?_
      exact h₀.mono fun t ht => smul_inv_smul₀ ht _
    refine tendsto_nhds_unique (hp.lim h₃ (.of_forall fun t => ?_) h₂)
      (tendsto_const_nhds.congr' (h₀.mono fun t ht => ?_))
    · rw [add_sub_cancel]
      exact mem_range_self _
    · have h' : v (ψ (coneRay (t, ((p, w.1), w.2)))) = (p + (t : ℝ) • w.1, (t : ℝ) • w.2.height) :=
        (hvψ _).trans (Prod.ext rfl (OpenCone.isLinear_height.map_scale _ _))
      have h'' : v (ψ (p, OpenCone.apex)) = (p, 0) := hvψ _
      show _ = (t : ℝ)⁻¹ • (v (_ + (y t - _)) - _)
      rw [add_sub_cancel, h', h'', Prod.mk_sub_mk, add_sub_cancel_left, sub_zero, Prod.smul_mk,
        inv_smul_smul₀ ht, inv_smul_smul₀ ht]
  intro w w' hw
  have h' := (hl w).symm.trans ((congrArg _ hw).trans (hl w'))
  exact Prod.ext (congrArg Prod.fst h' :)
    (OpenCone.isLinear_height.isClosedEmbedding.injective (congrArg Prod.snd h' :))

namespace Fold

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [CompleteSpace V'] {X₀ : Set V'} {X₁ : Set V}
  {S : ConicallySmoothStratifiedSpace} {i₀ : X₀ → S.carrier}
  {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S.carrier} {W : Set X₀} {hW : IsClosed W}
  {t : ConicallySmoothStructure (StratifiedSpace.withWalls hW)}

/-- A map to `X₀` is conically smooth if it is so as a map to the open mapping cylinder. -/
theorem isConicallySmoothMap_of_comp (hi : Function.Injective i₀) (ht : wallCharts hW ⊆ t.charts)
    (hX₀ : ∀ x, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hW, x ∈ range φ.map ∧ range φ.map ⊆ O)
    (h₀ : ∀ x, ∃ φ ∈ S.charts, (∃ u, φ.map (u, OpenCone.apex) = i₀ x) ∧
      IsConeChart i₀ i₁ univ φ.map) {K : ConicallySmoothStratifiedSpace} {g : K.carrier → X₀}
    (G : StratifiedHom K.toStratifiedSpace.strat (StratifiedSpace.withWalls hW).strat)
    (hG : ⇑G.toContinuousMap = g) (h : IsConicallySmoothMap (i₀ ∘ g)) :
    @IsConicallySmoothMap K ⟨_, t⟩ g := by
  refine isConicallySmoothMap_of_locus_cover (Y := ⟨_, t⟩) G hG fun x => ?_
  obtain ⟨κ, hκ, p, rfl⟩ := K.str.exists_locus_chart x
  obtain ⟨n, s, ψ, q, hψ, hψe, hs, hq, hqA⟩ :=
    exists_mem_wallCharts_apex hX₀ (g (κ.map (p, OpenCone.apex)))
  obtain ⟨φ, hφ, ⟨u, hu⟩, ⟨c, v, hc, -, hcv⟩, Φ, D, hΦ₀, -, hD, -⟩ :=
    h₀ (g (κ.map (p, OpenCone.apex)))
  have hκe := K.str.isOpenEmbedding_map hκ
  have hφe := S.str.isOpenEmbedding_map hφ
  have := K.str.compactSpace_link hκ
  have : LocallyConnectedSpace κ.link.carrier :=
    ConicallySmoothStratifiedSpace.locallyConnectedSpace ⟨κ.link, κ.str⟩
  have hgc : Continuous (g ∘ κ.map) := (hG ▸ G.toContinuousMap.continuous).comp hκe.continuous
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(u, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin n) × OpenCone s) := ⟨(q, OpenCone.apex)⟩
  -- the map in the chart of the cylinder
  let l := Function.invFun φ.map ∘ i₀ ∘ g ∘ κ.map
  have hl (z) (hz : z ∈ (i₀ ∘ g ∘ κ.map) ⁻¹' range φ.map) : φ.map (l z) = i₀ (g (κ.map z)) :=
    Function.invFun_eq hz
  have hls := h.smoothOn hκ hφ (g := l) hl
  have hlp : l (p, OpenCone.apex) = (u, OpenCone.apex) :=
    hφe.injective ((hl _ ⟨_, hu⟩).trans hu.symm)
  rw [ConicalLevel.SmoothOn.eq_1] at hls
  obtain ⟨W₁, hW₁, hpW₁, hA₁⟩ := hls.2.1 p ⟨_, hu⟩ (by rw [hlp])
  let U := (i₀ ∘ g ∘ κ.map) ⁻¹' range φ.map ∩ W₁ ∩ (g ∘ κ.map) ⁻¹' range ψ
  have hU : IsOpen U := by
    obtain ⟨H, hH⟩ := h.1
    exact ((hφe.isOpen_range.preimage ((hH ▸ H.toContinuousMap.continuous).comp
      hκe.continuous)).inter hW₁).inter (hψe.isOpen_range.preimage hgc)
  have hA (k) := (hA₁ k).mono (inter_subset_left (t := (g ∘ κ.map) ⁻¹' range ψ))
  -- the map in the chart of `X₀`
  let m := Function.invFun ψ ∘ g ∘ κ.map
  have hm (z) (hz : z ∈ U) : ψ (m z) = g (κ.map z) := Function.invFun_eq hz.2
  have hmp (q') (hq' : (q', OpenCone.apex) ∈ U) :
      m (q', OpenCone.apex) = ((m (q', OpenCone.apex)).1, OpenCone.apex) := by
    obtain ⟨-, F, hF, -⟩ := K.str.isStratifiedOpenEmbedding_map hκ
    have hst (q') : (StratifiedSpace.withWalls hW).strat (g (κ.map (q', OpenCone.apex))) =
        G.base (F.base (WithUpper.toUpper ⊥)) :=
      hG ▸ (G.comm _).trans (congrArg G.base (hF ▸ F.comm _))
    refine Prod.ext rfl ((t.isStratifiedOpenEmbedding_map (ht hψ)).snd_eq_apex (p := q) ?_)
    show (StratifiedSpace.withWalls hW).strat (ψ _) = (StratifiedSpace.withWalls hW).strat (ψ _)
    rw [hm _ hq', hq, hst, hst]
  obtain ⟨-, v₀, hv₀, hv₀ψ⟩ := id hs
  have hcl (q') (hq' : (q', OpenCone.apex) ∈ U) :
      c (l (q', OpenCone.apex)).1 = (ψ (m (q', OpenCone.apex))).1 := by
    obtain ⟨-, h₃, h₄⟩ := hcv (l (q', OpenCone.apex)).1 trivial
    have h₅ : l (q', OpenCone.apex) = ((l (q', OpenCone.apex)).1, OpenCone.apex) :=
      Prod.ext rfl ((hA 1).2.1 q' hq')
    exact congrArg Subtype.val (hi (h₄.symm.trans ((congrArg φ.map h₅.symm).trans
      ((hl _ hq'.1.1).trans (congrArg i₀ (hm _ hq').symm)))))
  obtain ⟨-, D₁, hD₁⟩ := hs.exists_hasRadialDeriv
  obtain ⟨D₂, hD₂, -⟩ := hD.comp hU (hA 1) (mapsTo_univ _ _)
  refine ⟨κ, hκ, _, ht hψ, p, U, m, hU, ⟨⟨⟨_, hu⟩, hpW₁⟩, ⟨_, hq⟩⟩, rfl, ?_, hm,
    .of_hasRadialDeriv hU isOpen_univ (hD₂.clm_comp (ContinuousLinearMap.fst ℝ V' (ℝ × V))) hD₁
      (fun p _ m => (finite_singleton m).preimage (hs.injective_of_hasRadialDeriv hD₁ p).injOn)
        (hψe.isInducing.continuousOn_iff.2 (hgc.continuousOn.congr hm)) (mapsTo_univ _ _)
          (fun z hz => ?_) (f := fun q' => (v₀ (c (l (q', OpenCone.apex)).1)).1) ?_
            fun q' hq' => ?_⟩
  · exact congrArg Prod.snd (hmp p ⟨⟨⟨_, hu⟩, hpW₁⟩, ⟨_, hq⟩⟩)
  · show (ψ (m z)).1 = (Φ (φ.map (l z))).1
    rw [hm z hz, hl z hz.1.1, hΦ₀]
  · have hlc : ContDiffOn ℝ ∞ (fun q' => (l (q', OpenCone.apex)).1)
        {q' | (q', OpenCone.apex) ∈ U} := contDiffOn_infty.2 fun k => (hA k).contDiffOn hU
    exact (hv₀.comp (hc.comp hlc fun q' _ => trivial) fun q' hq' => ⟨_, (hcl q' hq').symm⟩).fst
  · rw [hcl q' hq', hv₀ψ]
    exact hmp q' hq'

/-- **The target of the map is embedded in the open mapping cylinder**, as a closed union of strata.
-/
theorem isConicallySmoothEmbedding_closed {U : Set V} {p : V → V'}
    (hc : IsOpenCylinder X₀ X₁ U p i₀ i₁) (ht : wallCharts hW ⊆ t.charts)
    (hX₀ : ∀ x, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hW, x ∈ range φ.map ∧ range φ.map ⊆ O)
    (h₀ : ∀ x, ∃ φ ∈ S.charts, (∃ u, φ.map (u, OpenCone.apex) = i₀ x) ∧
      IsConeChart i₀ i₁ univ φ.map)
    (F : StratifiedHom (StratifiedSpace.withWalls hW).strat S.toStratifiedSpace.strat)
    (hF : ⇑F.toContinuousMap = i₀)
    (hle : ∀ x x', S.toStratifiedSpace.strat (i₀ x) ≤ S.toStratifiedSpace.strat (i₀ x') →
      (StratifiedSpace.withWalls hW).strat x ≤ (StratifiedSpace.withWalls hW).strat x')
    (hr : ∀ y ∈ range i₀, ∀ y', S.toStratifiedSpace.strat y' = S.toStratifiedSpace.strat y →
      y' ∈ range i₀) : @IsConicallySmoothEmbedding ⟨_, t⟩ S i₀ := by
  have hi := hc.injective
  refine ⟨isConicallySmoothMap_closed hi ht hX₀ h₀ F hF, ⟨isInducing_iff_nhds.2 fun x => ?_, hi⟩,
    hle, fun K g ⟨G, hG⟩ h => isConicallySmoothMap_of_comp hi ht hX₀ h₀ G hG h,
      isStratifiedSubspace_of_isClosed ?_ hr⟩
  · refine le_antisymm (hF ▸ F.toContinuousMap.continuous).continuousAt.tendsto.le_comap
      fun O hO => ?_
    obtain ⟨O', hO', hO⟩ := (mem_nhds_subtype _ _ _).1 hO
    refine ⟨_, (hc.hasBasis x).mem_of_mem (i := (O', 1)) ⟨hO', one_pos⟩, fun y hy => hO ?_⟩
    rcases hy with ⟨y', hy', h⟩ | ⟨z, -, h⟩
    · exact hi h ▸ hy'
    · exact absurd ⟨z, h⟩ (hc.range_eq.le ⟨y, rfl⟩)
  · exact hc.range_eq ▸ hc.isOpenEmbedding.isOpen_range.isClosed_compl

end Fold

end Topology
