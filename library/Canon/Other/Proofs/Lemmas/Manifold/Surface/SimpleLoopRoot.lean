import Canon.Other.Proofs.Lemmas.Manifold.LocalHomeomorphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CyclicLoop
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCover
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# A simple closed curve is not a proper power

On an oriented surface the class of a simple closed curve, if it is not trivial, is no proper
power in the fundamental group: in the covering of a root the curve lifts to a simple closed curve
on a surface with cyclic fundamental group.

## Main results

* `Canon.SimpleClosedCurve.natAbs_eq_one_of_zpow_eq`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- A simple closed curve of non-trivial class is no proper power in the fundamental group. -/
theorem SimpleClosedCurve.natAbs_eq_one_of_zpow_eq [ConnectedSpace M]
    (o : ManifoldOrientation (𝓡 2) M) (γ : SimpleClosedCurve (𝓡 2) M) {x : M} (p : Path x x)
    (hp : ∀ t : I, p t = γ t) (h1 : FundamentalGroup.fromPath (.mk p) ≠ 1)
    {d : FundamentalGroup M x} {n : ℤ} (hn : d ^ n = FundamentalGroup.fromPath (.mk p)) :
    n.natAbs = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p₀, hp₀, hp₀s, _, _⟩ := exists_simplyConnected_covering (X := M) fun y => by
    obtain ⟨V, hV, hl⟩ := exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 2)) (U := univ)
      isOpen_univ (⟨y, trivial⟩ : (univ : Set M))
    refine ⟨(fun z => (⟨z, trivial⟩ : (univ : Set M))) ⁻¹' V,
      (continuous_id.subtype_mk fun _ => trivial).continuousAt.preimage_mem_nhds hV,
      fun a l hl' => ?_⟩
    let l' : Path (⟨a, trivial⟩ : (univ : Set M)) ⟨a, trivial⟩ :=
      l.map (f := fun z => (⟨z, trivial⟩ : (univ : Set M)))
        (continuous_id.subtype_mk fun _ => trivial)
    exact (hl _ l' fun t => hl' (mem_range_self t)).map ⟨Subtype.val, continuous_subtype_val⟩
  have hq₀ := isQuotientCoveringMap_deckTransformations hp₀ hp₀s
  obtain ⟨e₀, he₀⟩ := hp₀s x
  have hγ0 : γ 0 = x := by simpa using (hp 0).symm.trans p.source
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hp₀.existsUnique_continuousMap_lifts
    ⟨γ.toFun, γ.contMDiff_toFun.continuous⟩ (0 : ℝ) e₀ (he₀.trans hγ0.symm)
  have hLγ : ∀ t, p₀ (L t) = γ t := congrFun hL
  set Φ := hq₀.fundamentalGroupToMulOpposite (x := x) ⟨e₀, he₀⟩
  set δ := (Φ d).unop
  set δc := (Φ (FundamentalGroup.fromPath (.mk p))).unop
  have hδc : δc = δ ^ n := by rw [show δc = (Φ (d ^ n)).unop by rw [hn], map_zpow]; rfl
  have hmon : δc • e₀ = L 1 := by
    refine (hq₀.unop_fundamentalGroupToMulOpposite_smul (e := ⟨e₀, he₀⟩)
      (γ := FundamentalGroup.fromPath (.mk p))).trans ?_
    show hp₀.liftPath p.toContinuousMap e₀ _ 1 = L 1
    rw [← (hp₀.eq_liftPath_iff' (Γ := L.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (by rw [p.coe_toContinuousMap, p.source, he₀])).2
        ⟨funext fun t => (hLγ t).trans (hp t).symm, hL0⟩]
    rfl
  obtain ⟨π, hq, hπ, _, hπq⟩ := hq₀.exists_subgroupCover (Subgroup.zpowers δ)
  set q : E → MulAction.orbitRel.Quotient (Subgroup.zpowers δ) E :=
    Quotient.mk (MulAction.orbitRel (Subgroup.zpowers δ) E)
  obtain ⟨_, _, hπd⟩ : ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      (MulAction.orbitRel.Quotient (Subgroup.zpowers δ) E))
      (_ : IsManifold (𝓡 2) ∞ (MulAction.orbitRel.Quotient (Subgroup.zpowers δ) E)),
        IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π :=
    hπ.exists_isManifold_pullback
  have hπs : ContMDiff (𝓡 2) (𝓡 2) ∞ π := hπd.contMDiff
  let oY : ManifoldOrientation (𝓡 2) (MulAction.orbitRel.Quotient (Subgroup.zpowers δ) E) :=
    o.comap π (hπs.of_le (by simp)) fun y =>
    ((hπd y).mfderivToContinuousLinearEquiv (by simp)).bijective
  have : PathConnectedSpace (MulAction.orbitRel.Quotient (Subgroup.zpowers δ) E) :=
    hq.surjective.pathConnectedSpace hq.toIsQuotientMap.continuous
  -- the lift of the curve
  let δc' : Subgroup.zpowers δ := ⟨δc, hδc ▸ Subgroup.zpow_mem_zpowers δ n⟩
  have hshift : ∀ t, L (t + 1) = δc • L t := by
    refine congrFun (hp₀.eq_of_comp_eq (L.continuous.comp (continuous_add_const 1))
      ((δc.1.continuous).comp L.continuous) (funext fun t => ?_) (0 : ℝ) ?_)
    · show p₀ (L (t + 1)) = p₀ (δc • L t)
      rw [show p₀ (δc • L t) = p₀ (L t) from δc.2 _, hLγ, hLγ, γ.periodic t]
    · show L (0 + 1) = δc • L 0
      rw [zero_add, hL0, hmon]
  have hγY : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => q (L t) := fun t => by
    have hloc := hπd (q (L t))
    have hc : Continuous fun t => q (L t) := hq.toIsQuotientMap.continuous.comp L.continuous
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s => hloc.localInverse (γ s)) t := by
      refine (hloc.localInverse.contMDiffOn_toFun.contMDiffAt
        (hloc.localInverse.open_source.mem_nhds ?_)).comp t (γ.contMDiff_toFun t)
      rw [← hLγ, ← hπq]
      exact hloc.localInverse_mem_source
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually hloc.localInverse_eventuallyEq_left] with s hs
    rw [← hLγ, ← hπq]
    exact hs.symm
  let γY : SimpleClosedCurve (𝓡 2) (MulAction.orbitRel.Quotient (Subgroup.zpowers δ) E) :=
    { toFun := fun t => q (L t)
      contMDiff_toFun := hγY
      periodic := fun t => (congrArg q (hshift t)).trans (hq.map_smul δc')
      injective_mod := fun s t h => γ.injective_mod s t (by
        rw [← hLγ, ← hLγ, ← hπq, ← hπq]; exact congrArg π h)
      immersion := fun t h0 => by
        refine γ.immersion t ?_
        have hcomp : γ.toFun = π ∘ fun t => q (L t) :=
          funext fun s => (hLγ s).symm.trans (hπq _).symm
        rw [hcomp, mfderiv_comp t (hπs.mdifferentiableAt (by simp))
          (hγY.mdifferentiableAt (by simp))]
        exact (congrArg (mfderiv (𝓡 2) (𝓡 2) π (q (L t))) h0).trans (map_zero _) }
  let pY : Path (q e₀) (q e₀) :=
    { toFun := fun t => q (L t)
      continuous_toFun :=
        hq.toIsQuotientMap.continuous.comp (L.continuous.comp continuous_subtype_val)
      source' := by simp [hL0]
      target' := by
        show q (L ((1 : I) : ℝ)) = q e₀
        rw [show ((1 : I) : ℝ) = 1 from rfl, ← hmon]
        exact hq.map_smul δc' }
  set Ψ := hq.fundamentalGroupToMulOpposite (x := q e₀) ⟨e₀, rfl⟩
  obtain ⟨g, hg⟩ := hq.fundamentalGroupToMulOpposite_surjective (x := q e₀) ⟨e₀, rfl⟩
    (MulOpposite.op ⟨δ, Subgroup.mem_zpowers δ⟩)
  have hΨi : Injective Ψ := hq.fundamentalGroupToMulOpposite_injective ⟨e₀, rfl⟩
  have hΨp : Ψ (FundamentalGroup.fromPath (.mk pY)) = MulOpposite.op δc' := by
    rw [show Ψ = hq.fundamentalGroupToMulOpposite (x := q e₀) ⟨e₀, rfl⟩ from rfl,
      hq.fundamentalGroupToMulOpposite_apply_eq_Iff]
    show δc • e₀ = hq.isCoveringMap.liftPath pY.toContinuousMap e₀ _ 1
    rw [← (hq.isCoveringMap.eq_liftPath_iff' (Γ := L.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (by rw [pY.coe_toContinuousMap, pY.source])).2 ⟨funext fun t => rfl, hL0⟩]
    exact hmon
  refine γY.natAbs_eq_one_of_zpowers_eq_top oY pY (fun t => rfl) (fun h => h1 ?_) (g := g)
    (fun a => ?_) (hΨi ?_)
  · have hh : δc' = 1 := MulOpposite.op_injective (by rw [← hΨp, h, map_one]; rfl)
    refine hq₀.fundamentalGroupToMulOpposite_injective ⟨e₀, he₀⟩ ?_
    rw [map_one]
    exact MulOpposite.unop_injective (congrArg Subtype.val hh)
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 ((Ψ a).unop).2
    refine ⟨k, hΨi ?_⟩
    show Ψ (g ^ k) = _
    rw [map_zpow, hg]
    exact MulOpposite.unop_injective (Subtype.ext hk)
  · rw [map_zpow, hg, hΨp]
    exact MulOpposite.unop_injective (Subtype.ext hδc.symm)

end Canon
