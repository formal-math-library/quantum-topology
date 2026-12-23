/-
Bifolds that are singular along the cone on a tetrahedron in the sphere.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Atlas
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.Topology.QuotientHomeomorph
import Canon.Lemmas.WebFoams.Atlas.Reindex
import Canon.Lemmas.WebFoams.Tetrahedral.Norm

/-!
# Bifolds along the cone on a tetrahedron

A chart of the cone on a tetrahedron that squares the distance from the tetrahedral point makes
space-time a bifold, which is in normal coordinates along the cone.

## Main results

* `WebFoams.IsConeChart.isNormalAt_of_norm`: normal coordinates.
* `WebFoams.IsConeChart.exists_bifoldAtlas`: the bifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas StatementNotions.ConicalBifold

noncomputable section

namespace WebFoams.IsConeChart

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space} {q : Coord 4 → SpaceTime} {x : Coord 4}

/-- A cone chart that squares the distance is in normal coordinates at the singular points. -/
theorem isNormalAt_of_norm (h : IsConeChart v mid q) (hv : IsTetrahedralData v mid)
    (hn : ∀ x, (q x).1 ^ 2 + ‖(q x).2‖ ^ 2 = (‖x‖ ^ 2) ^ 2)
    (hx : ¬ IsFree (Finset.univ : Finset (Fin 4)) x) :
    IsNormalAt 𝓘(ℝ, SpaceTime) ({k | x k = 0} : Finset (Fin 4)) q x := by
  by_cases hJ : ({k | x k = 0} : Finset (Fin 4)).card = 2
  · exact h.isNormalAt x _ rfl hJ
  obtain rfl | hx0 := eq_or_ne x 0
  · -- the tetrahedral point
    have hs (r : ℝ) (v : Coord 4) :
        stretch ({k | (0 : Coord 4) k = 0} : Finset (Fin 4)) r v = r • v := by
      ext k
      simp [stretch]
    have hJ : ({k | (0 : Coord 4) k = 0} : Finset (Fin 4)).card = 4 := by simp
    refine ⟨id, timeEquiv.symm, timeEquiv ∘ q, (Diffeomorph.refl _ _ _).isLocalDiffeomorph 0, rfl,
      timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph 0,
      ⟨fun v => by rw [hs, hs, zero_smul, zero_smul], fun r hr v => ?_, fun v => ?_,
        fun h => absurd (hJ.symm.trans h) (by decide),
        fun h => absurd (hJ.symm.trans h) (by decide)⟩, .of_forall fun v => ?_⟩
    · rw [hs, hs, Function.comp_apply, Function.comp_apply, h.smul r hr, map_smul]
    · have h1 (p : SpaceTime) : ‖timeEquiv p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, timeEquiv_apply, CylinderModel.joinTime, Fin.sum_univ_succ]
      rw [hs, zero_smul, sub_zero, sub_zero]
      exact (pow_left_inj₀ (norm_nonneg _) (sq_nonneg _) two_ne_zero).1 ((h1 _).trans (hn v))
    · exact (timeEquiv.symm_apply_apply _).symm
  · -- seams
    obtain ⟨k, hk, hl⟩ := exists_axis hx0 hx hJ
    obtain ⟨j, A, L, ρ, φ, hA, hL, -, hφ, rfl, he⟩ := h.exists_coordinates hv hl hk
    obtain ⟨Λ, hΛ⟩ := hA.exists_equiv (hv.1 j)
    have h0 : timeEquiv.symm 0 = 0 := map_zero _
    refine IsNormalAt.of_card_eq (J := (Finset.univ : Finset (Fin 3)).map (Fin.succEmb 3))
      ⟨φ ∘ timeEquiv.symm, fun z => Λ (timeEquiv.symm (timeEquiv (ρ, 0) + z)),
        overTime fun y => radial L (corner y), ?_, ?_, ?_, isSquareAcross_overTime
          (isSquareAcross_radial_corner hL.1
            (IsFutureLorentz.null (L := LinearMap.toContinuousLinearMap L) hL)), ?_⟩ ?_
    · exact (timeEquiv.symm.toDiffeomorph.isLocalDiffeomorph 0).comp (g := φ) _ _ (h0.symm ▸ hφ)
    · exact congrArg φ h0
    · exact (isLocalDiffeomorphAt_add _ 0).comp _ _
        ((timeEquiv.symm.trans Λ).toDiffeomorph.isLocalDiffeomorph _)
    · filter_upwards [(timeEquiv.symm.continuous.tendsto' 0 0 h0).eventually he] with z hz
      rw [Function.comp_apply, hz, map_add, timeEquiv.symm_apply_apply, overTime_eq,
        Function.comp_apply, timeEquiv.symm_apply_apply, hΛ]
      simp
    · have h1 : ({l | φ 0 l = 0} : Finset (Fin 4)) = Finset.univ.erase k := by
        ext l
        obtain rfl | hl' := eq_or_ne l k
        · simp [hk]
        · simp [hl l hl', hl']
      simp [h1]

/-- Cone charts are open. -/
private theorem isOpenMap (h : IsConeChart v mid q)
    (hn : ∀ x, (q x).1 ^ 2 + ‖(q x).2‖ ^ 2 = (‖x‖ ^ 2) ^ 2) : IsOpenMap q := fun U hU => by
  have h1 : Tendsto q (cocompact (Coord 4)) (cocompact SpaceTime) := by
    rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f := fun x => ‖x‖ ^ 2 / 2) (fun x => ?_) (((tendsto_pow_atTop
      two_ne_zero).comp tendsto_norm_cobounded_atTop).atTop_div_const two_pos)
    have h1 : |(q x).1| ≤ ‖q x‖ := norm_fst_le (q x)
    have h2 := norm_snd_le (q x)
    have h3 := hn x
    rw [← sq_abs] at h3
    nlinarith [norm_nonneg (q x), norm_nonneg (q x).2, abs_nonneg (q x).1, sq_nonneg ‖x‖]
  have h2 := (isProperMap_iff_tendsto_cocompact.2 ⟨h.continuous, h1⟩).isClosedMap.isQuotientMap
    h.continuous h.surjective
  rw [← h2.isOpen_preimage]
  have h3 : q ⁻¹' (q '' U) = ⋃ s ∈ signGroup (Finset.univ : Finset (Fin 4)), signAct s ⁻¹' U := by
    ext x
    rw [mem_preimage, mem_iUnion₂]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨s, hs, rfl⟩ := (h.eq_iff x y).1 e.symm
      exact ⟨s, hs, hy⟩
    · rintro ⟨s, hs, hy⟩
      exact ⟨_, hy, ((h.eq_iff x _).2 ⟨s, hs, rfl⟩).symm⟩
  rw [h3]
  exact isOpen_biUnion fun s _ => hU.preimage (GaugeAnalysis.contDiff_signAct s).continuous

/-- **Space-time is a bifold** in normal coordinates along the cone.  Up to a homeomorphism it is
the one of the regular tetrahedron. -/
theorem exists_bifoldAtlas (h : IsConeChart v mid q) (hv : IsTetrahedralData v mid) :
    ∃ (A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime (tetrahedralModel v mid))
      (e : SpaceTime ≃ₜ SpaceTime), (∀ p ∈ tetrahedralModel v mid, A.IsConicalAt p) ∧ e 0 = 0 ∧
        GaugeAnalysis.TetrahedralCone.atlas.IsIsoAt A e 0 := by
  obtain ⟨q, h, hn⟩ := h.exists_norm_eq hv
  let A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime (tetrahedralModel v mid) :=
    { Index := Unit
      axes := fun _ => Finset.univ
      card_axes := fun _ => by simp
      domain := fun _ => univ
      isOpen_domain := fun _ => isOpen_univ
      stable_domain := fun _ _ _ => mapsTo_univ _ _
      chart := fun _ => q
      continuousOn_chart := fun _ => h.continuous.continuousOn
      isOpen_image := fun _ U hU _ => h.isOpenMap hn U hU
      chart_eq_iff := fun _ x _ y _ => h.eq_iff x y
      chart_mem_iff := fun _ x _ => h.mem_iff x
      exists_chart := fun p => ⟨(), (h.surjective p).imp fun x hx => ⟨trivial, hx⟩⟩
      contMDiffAt_chart := fun _ x _ hx => (h.isLocalDiffeomorphAt x hx).contMDiffAt
      bijective_mfderiv := fun _ x _ hx =>
        ((h.isLocalDiffeomorphAt x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
      exists_lift := fun _ _ x _ y _ e => by
        obtain ⟨s, hs, rfl⟩ := (h.eq_iff x y).1 e
        exact ⟨univ, signAct s, isOpen_univ, trivial, subset_rfl, rfl, mapsTo_univ _ _,
          (GaugeAnalysis.contDiff_signAct s).contDiffOn, fun r _ =>
            ((h.eq_iff r _).2 ⟨s, hs, rfl⟩).symm⟩ }
  let B := GaugeAnalysis.TetrahedralCone.atlas
  have hB : Topology.IsQuotientMap (B.chart ()) :=
    IsOpenMap.isQuotientMap (fun U hU => B.isOpen_image () U hU (subset_univ U))
      (continuousOn_univ.1 (B.continuousOn_chart ())) fun p =>
        let ⟨_, x, _, hx⟩ := B.exists_chart p
        ⟨x, hx⟩
  obtain ⟨e, he⟩ := hB.exists_homeomorph ((h.isOpenMap hn).isQuotientMap h.continuous h.surjective)
    fun x y => (B.chart_eq_iff () x trivial y trivial).trans (h.eq_iff x y).symm
  refine ⟨A, e, fun p hp => ?_, ?_, (), (), id, 0, trivial, GaugeAnalysis.TetrahedralCone.chart_zero,
    trivial, (Diffeomorph.refl _ _ _).isLocalDiffeomorph 0, .of_forall fun y => (he y).symm⟩
  · obtain ⟨x, rfl⟩ := h.surjective p
    obtain ⟨φ, ψ, g, h1, rfl, h2, h3, h4⟩ := h.isNormalAt_of_norm hv hn ((h.mem_iff x).1 hp)
    exact ⟨(), φ, ψ, g, trivial, rfl, h1, h2, h3, h4⟩
  · exact (congrArg e GaugeAnalysis.TetrahedralCone.chart_zero.symm).trans ((he 0).trans h.apply_zero)

end WebFoams.IsConeChart
