import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothableDisc
import Canon.Other.Proofs.Lemmas.Topology.Plane.SmoothStraightening

/-!
# Smoothing a disc in a surface with any model

A continuous map of the closed disc into a manifold modelled on the plane with or without
corners, injective on the open disc and sending it to interior points, can be changed, keeping its
values on the circle and its image, so as to be a local diffeomorphism at every point of the open
disc.

Route: the charts of the surface pulled back along the map make a smooth family on the open disc,
and the inverse of a homeomorphism regular for it is composed with the map.

## Main results

* `Canon.exists_disc_reparametrisation`, `Canon.exists_smooth_disc`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A regular map of an open set of the plane is a local diffeomorphism there. -/
lemma isLocalDiffeomorphAt_of_isRegularAt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ z ∈ U, IsRegularAt f z) {z : ℂ} (hz : z ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z :=
  isLocalDiffeomorphAt_of_bijective_mfderiv hU
    (ContDiffOn.contMDiffOn fun u hu => (hf u hu).contDiffAt.contDiffWithinAt) hz
    (by rw [mfderiv_eq_fderiv]; exact (hf z hz).bijective)

/-- A plane chart at an interior point, smooth both ways. -/
lemma exists_planeDiffeomorph {x : M} (hx : I.IsInteriorPoint x) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞, x ∈ Φ.source := by
  obtain ⟨Φ, hΦ, -⟩ := isLocalDiffeomorphAt_extChartAt hx
  let L := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  exact ⟨Φ.trans L.toDiffeomorph.toPartialDiffeomorph, hΦ, mem_univ _⟩

/-- A map of the open disc, injective and continuous with values at interior points, becomes a
local diffeomorphism after a homeomorphism of the closed disc which fixes the circle. -/
theorem exists_disc_reparametrisation [T2Space M] {G : ℂ → M} (hGo : ContinuousOn G (ball 0 1))
    (hi : InjOn G (ball 0 1)) (hint : MapsTo G (ball 0 1) (I.interior M)) :
    ∃ τ : ℂ → ℂ, ContinuousOn τ (closedBall 0 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, τ z = z) ∧
      MapsTo τ (closedBall 0 1) (closedBall 0 1) ∧ BijOn τ (ball 0 1) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ (G ∘ τ) z := by
  choose Φ hΦ using fun z : ball (0 : ℂ) 1 => exists_planeDiffeomorph (hint z.2)
  set V : ball (0 : ℂ) 1 → Set ℂ := fun w => ball 0 1 ∩ G ⁻¹' (Φ w).source
  have hV : ∀ w, IsOpen (V w) := fun w => hGo.isOpen_inter_preimage isOpen_ball (Φ w).open_source
  have hΦc : ∀ w, ContinuousOn (Φ w ∘ G) (V w) := fun w =>
    (Φ w).contMDiffOn.continuousOn.comp (hGo.mono inter_subset_left) fun z hz => hz.2
  have hΦi : ∀ w, InjOn (Φ w ∘ G) (V w) := fun w a ha b hb h =>
    hi ha.1 hb.1 ((Φ w).injOn ha.2 hb.2 h)
  let χ : ball (0 : ℂ) 1 → OpenPartialHomeomorph ℂ ℂ := fun w =>
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hΦi w).toPartialEquiv _ (V w)) (hΦc w)
      (fun U hU => by
        rw [domRestrict_eq, image_comp]
        refine isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_plane ?_ ?_ ?_
        · exact (hV w).isOpenMap_subtype_val U hU
        · exact (hΦc w).mono (Subtype.coe_image_subset _ _)
        · exact (hΦi w).mono (Subtype.coe_image_subset _ _)) (hV w)
  have hχs : ∀ w, (χ w).source = V w := fun w => rfl
  have hχf : ∀ w z, χ w z = Φ w (G z) := fun w z => rfl
  have hsymm : ∀ w u, u ∈ (χ w).target →
      G ((χ w).symm u) = (Φ w).symm u ∧ (χ w).symm u ∈ V w := fun w u hu => by
    have hm := (χ w).map_target hu
    rw [hχs] at hm
    refine ⟨?_, hm⟩
    conv_rhs => rw [← (χ w).right_inv hu, hχf]
    exact ((Φ w).left_inv hm.2).symm
  have hfam : IsSmoothFamily (range χ) := by
    rintro e ⟨w, rfl⟩ z hz e' ⟨w', rfl⟩ hz'
    set u₀ := χ w' z
    have hu₀ : u₀ ∈ (χ w').target := (χ w').map_source hz'
    have hd' : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ (Φ w').symm u₀ :=
      ⟨(Φ w').symm, (Φ w').map_source hz'.2, fun _ _ => rfl⟩
    have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ w ∘ (Φ w').symm) u₀ := by
      refine hd'.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) ⟨Φ w, ?_, fun _ _ => rfl⟩
      rw [show (Φ w').symm u₀ = G z from (Φ w').left_inv hz'.2]
      exact hz.2
    refine IsRegularAt.congr_of_eventuallyEq ⟨hd.contMDiffAt.contDiffAt, ?_⟩ ?_
      (f := Φ w ∘ (Φ w').symm)
    · have h := (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
      rwa [← mfderiv_eq_fderiv, ← hd.mfderivToContinuousLinearEquiv_coe (by simp)]
    · filter_upwards [(χ w').open_target.mem_nhds hu₀] with u hu
      rw [comp_apply, comp_apply, hχf, (hsymm w' u hu).1]
  have hcov : ∀ z ∈ ball (0 : ℂ) 1, ∃ e ∈ range χ, z ∈ e.source := fun z hz =>
    ⟨χ ⟨z, hz⟩, mem_range_self _, show z ∈ V ⟨z, hz⟩ from ⟨hz, hΦ ⟨z, hz⟩⟩⟩
  obtain ⟨σ, hσc, hσS, hσb, hσr⟩ := hfam.exists_regular_disc hcov
  have hσB : BijOn σ (closedBall 0 1) (closedBall 0 1) := by
    have h : BijOn σ (sphere 0 1) (sphere 0 1) :=
      (bijOn_id _).congr fun z hz => (hσS z hz).symm
    rw [← ball_union_sphere]
    refine hσb.union h ?_
    rw [injOn_union (by exact disjoint_left.2 fun z h1 h2 => by simp_all)]
    exact ⟨hσb.injOn, h.injOn, fun a ha b hb hab => by
      have h1 := mem_ball_zero_iff.1 (hσb.mapsTo ha)
      rw [hab, hσS b hb, mem_sphere_zero_iff_norm.1 hb] at h1
      exact lt_irrefl _ h1⟩
  set τ := invFunOn σ (closedBall 0 1)
  have hτ : InvOn τ σ (closedBall 0 1) (closedBall 0 1) := hσB.invOn_invFunOn
  have hτc : ContinuousOn τ (closedBall 0 1) := by
    have := continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hσc hσB.injOn
    rwa [hσB.image_eq] at this
  have hτb : BijOn τ (ball 0 1) (ball 0 1) :=
    hσb.symm ⟨hτ.2.mono ball_subset_closedBall, hτ.1.mono ball_subset_closedBall⟩
  refine ⟨τ, hτc, fun z hz => ?_, (hσB.symm ⟨hτ.2, hτ.1⟩).mapsTo, hτb, fun w hw => ?_⟩
  · conv_lhs => rw [← hσS z hz]
    exact hτ.1 (sphere_subset_closedBall hz)
  · obtain ⟨z, hz, rfl⟩ := hσb.surjOn hw
    obtain ⟨e, ⟨v, rfl⟩, hzv⟩ := hcov z hz
    set q := σ ∘ (χ v).symm
    set U := (χ v).target
    have hreg : ∀ u ∈ U, IsRegularAt q u := fun u hu => by
      have hs := (hsymm v u hu).2
      simpa [(χ v).right_inv hu] using hσr _ hs.1 _ (mem_range_self v) (hs : _ ∈ (χ v).source)
    have hu₀ : χ v z ∈ U := (χ v).map_source hzv
    have hq := isLocalDiffeomorphAt_of_isRegularAt (χ v).open_target hreg hu₀
    have hGq : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ((G ∘ τ) ∘ q) (χ v z) := by
      refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := (Φ v).symm)
        ⟨(Φ v).symm, by rw [hχf]; exact (Φ v).map_source hzv.2, fun _ _ => rfl⟩ ?_
      filter_upwards [(χ v).open_target.mem_nhds hu₀] with u hu
      show G (τ (σ ((χ v).symm u))) = _
      rw [hτ.1 (ball_subset_closedBall (hsymm v u hu).2.1),
        (hsymm v u hu).1]
    have := hq.of_comp_right hGq
    rwa [show q (χ v z) = σ z from congrArg σ ((χ v).left_inv hzv)] at this

/-- **Smoothing a disc.** A continuous map of the closed disc, injective on the open disc and
sending it to interior points, has a replacement with the same values on the circle and the same
image of the open disc that is a local diffeomorphism on the open disc. -/
theorem exists_smooth_disc [T2Space M] {G : ℂ → M} (hG : ContinuousOn G (closedBall 0 1))
    (hi : InjOn G (ball 0 1)) (hint : MapsTo G (ball 0 1) (I.interior M)) :
    ∃ G' : ℂ → M, ContinuousOn G' (closedBall 0 1) ∧ EqOn G' G (sphere 0 1) ∧
      InjOn G' (ball 0 1) ∧ G' '' ball 0 1 = G '' ball 0 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ G' z := by
  obtain ⟨τ, hτc, hτS, hτm, hτb, hτd⟩ :=
    exists_disc_reparametrisation (hG.mono ball_subset_closedBall) hi hint
  exact ⟨G ∘ τ, hG.comp hτc hτm, fun z hz => congrArg G (hτS z hz),
    hi.comp hτb.injOn hτb.mapsTo, by rw [image_comp, hτb.image_eq], hτd⟩

end Canon

end
