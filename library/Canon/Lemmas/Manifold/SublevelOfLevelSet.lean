/-
Sublevel sets on submersive level sets are manifolds with boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Lemmas.Manifold.SubmersiveLevelSetMaps
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation
import Canon.Lemmas.Manifold.SublevelDomainChart

/-!
# Sublevel sets on submersive level sets

Let `Φ : V → F` be a smooth map with surjective differential on its zeros and `H : V → ℝ` a
smooth function such that `(Φ, H)` has surjective differential at their common zeros.  Then the
set `K` of the zeros of `Φ` with `0 ≤ H` is an oriented manifold with boundary, whose boundary is
the submersive level set `S` of `(Φ, H)`; if `K` is compact, every fundamental cycle of `S`, for
a suitable orientation, is the boundary of one of `K`.

## Main results

* `Manifold.isSubmersiveLevelSet_boundary`: the boundary as a level set.
* `Manifold.exists_manifold_sublevel`: the manifold, its boundary and the fundamental cycles.
-/

open Set Filter Topology Module Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m : ℕ} {K S : Set V} {Φ : V → F} {H : V → ℝ}

variable (hΦ : ContDiff ℝ ∞ Φ) (hs : ∀ x, Φ x = 0 → Surjective (fderiv ℝ Φ x))
  (hH : ContDiff ℝ ∞ H) (hK : ∀ x, x ∈ K ↔ Φ x = 0 ∧ 0 ≤ H x)
  (hs₀ : ∀ x, Φ x = 0 → H x = 0 → Surjective (fderiv ℝ (fun y => (Φ y, H y)) x))
  (hV : finrank ℝ V = m + 1 + finrank ℝ F)
  (hS : ∀ x, x ∈ S ↔ Φ x = 0 ∧ H x = 0)

include hΦ hs hH hK hs₀ hV

omit hK hs hV [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
include hS in
/-- The boundary is a submersive level set. -/
theorem isSubmersiveLevelSet_boundary :
    IsSubmersiveLevelSet S fun x => (Φ x, H x) where
  mem_iff x := (hS x).trans Prod.mk_eq_zero.symm
  contDiff := hΦ.prodMk hH
  surjective_fderiv x hx := hs₀ x ((hS x).1 hx).1 ((hS x).1 hx).2

include hS in
/-- **The sublevel set is an oriented manifold with boundary**, and the boundary carries the
boundary of its fundamental cycles. -/
theorem exists_manifold_sublevel [NeZero m] [CompactSpace K]
    (hE : finrank ℝ V = m + finrank ℝ (F × ℝ)) :
    let hSb := isSubmersiveLevelSet_boundary hΦ hH hs₀ hS
    let _ := hSb.chartedSpace hE
    have := hSb.isManifold hE
    ∃ (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) K) (_ : IsManifold (𝓡∂ (m + 1)) ∞ K)
      (j : C(S, K)), (∀ s : S, (j s : V) = s) ∧
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V) ∞ (Subtype.val : K → V) ∧
      ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j ∧
      (∀ s, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j s)) ∧
      range j = (𝓡∂ (m + 1)).boundary K ∧
      ∃ (o : Orientation (𝓡∂ (m + 1)) K) (oS : Orientation (𝓡 m) S),
        ∀ y : singularChain S m, IsFundamentalCycle oS y →
          ∃ w : singularChain K (m + 1), IsFundamentalCycle o w ∧
            singularChainBoundary K (m + 1) w = singularChainPush m j y := by
  intro hSb _ _
  have hc := exists_domainChart_sublevel hΦ hs hH hK hs₀ hV
  let h : ∀ x : K, ∃ c : DomainChart (𝓡∂ (m + 1)) K, (x : V) ∈ c.source :=
    fun x => ⟨_, (hc x).choose_spec.1⟩
  let _ := DomainChart.chartedSpace h
  have := DomainChart.isManifold h
  have hSK : ∀ x ∈ S, x ∈ K := fun x hx => (hK x).2 ⟨((hS x).1 hx).1, ((hS x).1 hx).2.ge⟩
  let j : C(S, K) := ⟨Set.inclusion hSK, continuous_inclusion hSK⟩
  have hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j := fun s =>
    DomainChart.contMDiffAt_of_comp_val h (𝓡 m) j s (hSb.contMDiff_val hE s)
  have hjd : ∀ s, Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j s) := fun s v w hvw => by
    apply hSb.injective_mfderiv_val hE s
    rw [show (Subtype.val : S → V) = Subtype.val ∘ j from rfl,
      mfderiv_comp s ((DomainChart.contMDiff_val h _).mdifferentiableAt (by simp))
        ((hj s).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, V) (Subtype.val : K → V) (j s)) hvw
  have hjb : range j = (𝓡∂ (m + 1)).boundary K := by
    ext x
    obtain ⟨c, hcs, hcx⟩ := hc x
    have hmem := (c.coord_mem x ⟨x.2, hcs⟩).2
    rw [range_modelWithCornersEuclideanHalfSpace] at hmem
    show _ ↔ (𝓡∂ (m + 1)).IsBoundaryPoint x
    rw [(𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint,
      DomainChart.isInteriorPoint_iff h c x hcs, interior_range_modelWithCornersEuclideanHalfSpace]
    show _ ↔ ¬ (0 < c.coord x 0)
    rw [hcx, not_lt]
    constructor
    · rintro ⟨s, rfl⟩
      exact ((hS _).1 s.2).2.le
    · exact fun h0 => ⟨⟨x, (hS _).2 ⟨((hK _).1 x.2).1, h0.antisymm ((hK _).1 x.2).2⟩⟩, rfl⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1
    ((isCompact_iff_compactSpace.2 ‹_› : IsCompact K).of_isClosed_subset
      (by
        rw [Set.ext hSb.mem_iff]
        exact isClosed_eq (hΦ.prodMk hH).continuous continuous_const) hSK)
  -- the orientation
  have hZ : IsSubmersiveLevelSet {x | Φ x = 0} Φ := ⟨fun _ => Iff.rfl, hΦ, hs⟩
  let _ := hZ.chartedSpace hV
  have := hZ.isManifold hV
  obtain ⟨oZ⟩ := hZ.nonempty_orientation hV
  let e : K → {x | Φ x = 0} := Set.inclusion fun x hx => ((hK x).1 hx).1
  have he : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ e := fun x =>
    hZ.contMDiffAt_of_val hV (continuous_inclusion _).continuousAt (DomainChart.contMDiff_val h x)
  have hed : ∀ x, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) e x) := fun x => by
    have hi : Injective (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) e x) := fun v w hvw => by
      apply DomainChart.injective_mfderiv_val h x
      rw [show (Subtype.val : K → V) = Subtype.val ∘ e from rfl,
        mfderiv_comp x ((hZ.contMDiff_val hV _).mdifferentiableAt (by simp))
          ((he x).mdifferentiableAt (by simp))]
      exact congrArg (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, V) (Subtype.val : {x | Φ x = 0} → V) (e x)) hvw
    let D : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) e x
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩
  let o : Orientation (𝓡∂ (m + 1)) K := oZ.comap e (he.of_le (by simp)) hed
  obtain ⟨oS, ho⟩ := o.exists_fundamentalCycle_boundary_of_embedding hj
    (Set.inclusion_injective hSK) hjd hjb
  exact ⟨inferInstance, inferInstance, j, fun _ => rfl, DomainChart.contMDiff_val h, hj, hjd, hjb,
    o, oS, ho⟩

end Manifold

end
