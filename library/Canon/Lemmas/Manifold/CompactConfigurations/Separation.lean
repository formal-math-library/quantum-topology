/-
Points of the compactified space of configurations are separated by their directions.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Lifts
import Canon.Lemmas.Manifold.CompactConfigurations.Rigidity

/-!
# Configurations are determined by their directions

A point of the compactified space of configurations is determined by its configuration and by the
directions of the points of each set, in the real blow-ups of the diagonals.

## Main results

* `Manifold.CompactConfigurations.StratumChart.exists_tendsto`: a point of a stratum is the limit of
  configurations that depend on the stratum and the screens alone.
* `Manifold.CompactConfigurations.eq_of_toBlowUp_eq`: the directions determine the point.
-/

open Set Filter Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
  ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Manifold.CompactConfigurations

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {c c' : CompactConfigurations m M} {x : Fin m → M}

namespace StratumChart

variable {𝒮 : Finset (Finset (Fin m))} {u : ↥𝒮 → Fin m → E3} (K : StratumChart c x 𝒮 u)

include K

/-- A point of a stratum is the limit of configurations that depend on the points, the family and
the screens alone. -/
theorem exists_tendsto :
    ∃ σ : ℝ → CompactConfigurations m M, Tendsto σ (𝓝[>] 0) (𝓝 c) ∧ ∀ᶠ t in 𝓝[>] 0,
      Function.Injective (points (σ t)) ∧ points (σ t) = fun i => (extChartAt (𝓡 3) (x i)).symm
        (placement ((fun i => extChartAt (𝓡 3) (x i) (x i), u, fun _ => t) : StratumParameters 𝒮)
          i) := by
  let χ := K.chart
  let I := configurationModel m
  let q : ℝ → StratumParameters 𝒮 := fun t => (fun i => extChartAt (𝓡 3) (x i) (x i), u, fun _ => t)
  have hq : ∀ t, χ.toFun (χ.invFun (q t)) = q t := fun t =>
    χ.right_inv _ (K.isStratumPoint.isCoordinates (fun i j e => by rw [e]) fun _ => t)
  have hc : Continuous fun t => χ.invFun (q t) := χ.contDiff_invFun.continuous.comp (by fun_prop)
  have h0 : χ.invFun (q 0) = K.center.1.1 :=
    (congrArg χ.invFun K.toFun_center).symm.trans (χ.left_inv _)
  have hI : I.symm (χ.invFun (q 0)) = K.center.1 :=
    (congrArg I.symm h0).trans (I.left_inv K.center.1)
  refine ⟨fun t => atCoordinates K.piece (I.symm (χ.invFun (q t))), ?_, ?_⟩
  · have h1 := (contMDiffAt_atCoordinates K.piece K.center).continuousAt.tendsto
    rw [atCoordinates_coe, K.ofPiece_center, ← hI] at h1
    exact (h1.comp ((I.continuous_symm.comp hc).tendsto 0)).mono_left nhdsWithin_le_nhds
  · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), χ.invFun (q t) ∈ K.piece.domain :=
      hc.continuousAt.eventually (K.piece.isOpen_domain.mem_nhds (mem_of_eq_of_mem h0 K.center.2))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with t ht ht0
    have hpos : ∀ k, 0 < χ.invFun (q t) k := fun k => by
      by_cases hk : k ∈ range χ.face
      · obtain ⟨S, rfl⟩ := hk
        rw [← χ.scale_toFun, hq]
        exact ht0
      · exact ht.1 k hk
    let w : (configurationPieces m M).dom K.piece :=
      ⟨⟨χ.invFun (q t), fun k => (hpos k).le⟩, ht⟩
    have hw : atCoordinates K.piece (I.symm (χ.invFun (q t))) = ofPiece K.piece w :=
      (congrArg (atCoordinates K.piece) (I.left_inv w.1)).trans (atCoordinates_coe K.piece w)
    rw [hw]
    refine ⟨(ConfigurationPiece.injective_points_iff ht w.1.2).2 hpos, funext fun i => ?_⟩
    exact congrArg (fun q => (extChartAt (𝓡 3) (x i)).symm (placement q i)) (hq t)

/-- Points of strata with the same direction in the blow-up of a diagonal have the same screen, up
to translation and scaling. -/
theorem exists_smul_eq_of_toBlowUp_eq {𝒮' : Finset (Finset (Fin m))} {u' : ↥𝒮' → Fin m → E3}
    (K' : StratumChart c' x 𝒮' u') {A : Finset (Fin m)} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    (B : RealBlowUp (ModelWithCorners.pi fun _ : ↥A => 𝓡 3) I' (𝓡 3) fun (p : M) (_ : ↥A) => p)
    (hA : 2 ≤ A.card) (hcc : toBlowUp B hA c = toBlowUp B hA c') {T : ↥𝒮} (hT : A ⊆ T.1)
    (hmin : ∀ R ∈ 𝒮, A ⊆ R → T.1 ⊆ R) {T' : ↥𝒮'} (hT' : A ⊆ T'.1)
    (hmin' : ∀ R ∈ 𝒮', A ⊆ R → T'.1 ⊆ R) {k : Fin m} (hk : k ∈ A) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ∈ A, u' T' i - u' T' k = r • (u T i - u T k) := by
  obtain ⟨d, ⟨e⟩⟩ := exists_offsetCoordinates hA ⟨k, hk⟩
  have hn := isNormalAt_diagonal (S := ↥A) (mem_extChartAt_source (I := 𝓡 3) (x k)) e
  have ha := K.approachesAt e hA hT hmin
  have ha' := K'.approachesAt e hA hT' hmin'
  have h1 := B.eq_normalRay_of_approachesAt (dense_notMem_range_diagonal hA) hn ha
    (contMDiff_toBlowUp B hA c) (.of_forall (blowDown_toBlowUp B hA))
  have h2 := B.eq_normalRay_of_approachesAt (dense_notMem_range_diagonal hA) hn ha'
    (contMDiff_toBlowUp B hA c') (.of_forall (blowDown_toBlowUp B hA))
  have h3 := congrArg Subtype.val (RealBlowUp.injective_normalRay _ (B.sphereEquiv.symm.injective
    (Subtype.ext (h1.symm.trans (hcc.trans h2)))))
  have hu := ha.ne_zero
  have hu' := ha'.ne_zero
  rw [direction_self] at hu hu'
  rw [direction_self, direction_self, Schoenflies.coe_sphereRetraction hu,
    Schoenflies.coe_sphereRetraction hu', eq_inv_smul_iff₀ (norm_ne_zero_iff.2 hu'), smul_smul,
    ← map_smul, e.symm.injective.eq_iff] at h3
  refine ⟨_, mul_pos (norm_pos_iff.2 hu') (inv_pos.2 (norm_pos_iff.2 hu)), fun i hi => ?_⟩
  by_cases hik : i = k
  · rw [hik, sub_self, sub_self, smul_zero]
  · exact (congrFun h3 ⟨⟨i, hi⟩, fun e => hik (congrArg Subtype.val e)⟩).symm

end StratumChart

/-- **The directions determine the point**: two points of the compactified space with the same
configuration and the same directions of the points of each set coincide. -/
theorem eq_of_toBlowUp_eq {E' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*}
    [∀ A, NormedAddCommGroup (E' A)] [∀ A, NormedSpace ℝ (E' A)]
    {H' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*} [∀ A, TopologicalSpace (H' A)]
    {I' : ∀ A, ModelWithCorners ℝ (E' A) (H' A)}
    (B : ∀ A : {A : Finset (Fin m) // 2 ≤ A.card},
      RealBlowUp (ModelWithCorners.pi fun _ : ↥A.1 => 𝓡 3) (I' A) (𝓡 3)
        fun (p : M) (_ : ↥A.1) => p)
    (hp : points c = points c') (hcc : ∀ A, toBlowUp (B A) A.2 c = toBlowUp (B A) A.2 c') :
    c = c' := by
  obtain ⟨𝒮, u, ⟨K⟩⟩ := exists_stratumChart hp
  obtain ⟨𝒮', u', ⟨K'⟩⟩ := exists_stratumChart (c := c') rfl
  have H : IsStratumPoint.SameDirections u u' := fun A T T' hA hT hmin hT' hmin' k hk =>
    K.exists_smul_eq_of_toBlowUp_eq K' (B ⟨A, hA⟩) hA (hcc _) hT hmin hT' hmin' hk
  obtain rfl := K.isStratumPoint.sets_eq K'.isStratumPoint H
  obtain rfl := K.isStratumPoint.screen_eq K'.isStratumPoint H
  obtain ⟨σ, hσ, hσi⟩ := K.exists_tendsto
  obtain ⟨σ', hσ', hσi'⟩ := K'.exists_tendsto
  refine tendsto_nhds_unique_of_eventuallyEq hσ hσ' ?_
  filter_upwards [hσi, hσi'] with t h2 h3
  exact injOn_points h2.1 h3.1 (h2.2.trans h3.2.symm)

end Manifold.CompactConfigurations

end
