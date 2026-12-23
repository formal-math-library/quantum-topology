/-
The smooth structure of the compactified space of configurations is that of the blow-ups.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Lifts

/-!
# The smooth structure of the compactified space

A map to the compactified space of configurations is smooth if its points are and if the directions
of the points of each set are, as maps to the real blow-ups of the diagonals.

## Main results

* `Manifold.CompactConfigurations.contMDiffAt_of_toBlowUp`
-/

open Set Filter Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
  ComplementaryLemmas.RealBlowUp
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Manifold.CompactConfigurations

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M]

/-- The points of a set of the family seen from near are, up to translation and scaling, a smooth
function of their direction in the blow-up of the diagonal. -/
theorem StratumChart.exists_closeUp_eq {c : CompactConfigurations m M} {x : Fin m → M}
    {𝒮 : Finset (Finset (Fin m))} {u : ↥𝒮 → Fin m → E3} (K : StratumChart c x 𝒮 u) (S : ↥𝒮)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    (B : RealBlowUp (ModelWithCorners.pi fun _ : ↥S.1 => 𝓡 3) I' (𝓡 3) fun (p : M) (_ : ↥S.1) => p)
    (hA : 2 ≤ S.1.card) :
    ∃ V : B.carrier → Fin m → E3, ContMDiffAt I' 𝓘(ℝ, Fin m → E3) ∞ V (toBlowUp B hA c) ∧
      ∀ᶠ c' in 𝓝 c, ∃ (a : E3) (κ : ℝ), ∀ j ∈ S.1,
        closeUp S.1 (K.parameters c') j = a + κ • V (toBlowUp B hA c') j := by
  obtain ⟨k, hk⟩ : S.1.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨d, ⟨e⟩⟩ := exists_offsetCoordinates hA ⟨k, hk⟩
  have ha := K.approachesAt (T := S) e hA Finset.Subset.rfl fun _ _ => id
  obtain ⟨δ, hδ, hδv⟩ := B.exists_direction (dense_notMem_range_diagonal hA)
    (isNormalAt_diagonal (mem_extChartAt_source _) e) ha
    (contMDiff_toBlowUp B hA c) (.of_forall (blowDown_toBlowUp B hA))
  refine ⟨fun b j => if hj : j ∈ S.1 then offset e (δ b) ⟨j, hj⟩ else 0,
    contMDiffAt_pi_space.2 fun j => ?_, ?_⟩
  · split_ifs with hj
    · exact (contDiff_offset e ⟨j, hj⟩).contMDiff.contMDiffAt.comp _ hδ
    · exact contMDiffAt_const
  · filter_upwards [hδv, ha.contMDiffAt.continuousAt.eventually_ne ha.ne_zero] with c' hc' hne
    refine ⟨closeUp S.1 (K.parameters c') k, ‖K.direction e S c'‖, fun j hj => ?_⟩
    rw [dif_pos hj, hc', offset]
    split_ifs with hjk
    · rw [smul_zero, add_zero, show j = k from congrArg Subtype.val hjk]
    · rw [map_smul, Pi.smul_apply, smul_inv_smul₀ (norm_ne_zero_iff.2 hne), direction,
        e.apply_symm_apply, add_sub_cancel]

/-- **The smooth structure of the compactified space**: a continuous map to it is smooth where its
points and the directions of the points of each set are. -/
theorem contMDiffAt_of_toBlowUp {E' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*}
    [∀ A, NormedAddCommGroup (E' A)] [∀ A, NormedSpace ℝ (E' A)]
    {H' : {A : Finset (Fin m) // 2 ≤ A.card} → Type*} [∀ A, TopologicalSpace (H' A)]
    {I' : ∀ A, ModelWithCorners ℝ (E' A) (H' A)}
    (B : ∀ A : {A : Finset (Fin m) // 2 ≤ A.card},
      RealBlowUp (ModelWithCorners.pi fun _ : ↥A.1 => 𝓡 3) (I' A) (𝓡 3)
        fun (p : M) (_ : ↥A.1) => p)
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {L : Type*} [TopologicalSpace L]
    {J : ModelWithCorners ℝ D L} {N : Type*} [TopologicalSpace N] [ChartedSpace L N]
    {φ : N → CompactConfigurations m M} {n : N} (hφ : ContinuousAt φ n)
    (hp : ∀ i, ContMDiffAt J (𝓡 3) ∞ (fun a => points (φ a) i) n)
    (hl : ∀ A, ContMDiffAt J (I' A) ∞ (fun a => toBlowUp (B A) A.2 (φ a)) n) :
    ContMDiffAt J (configurationModel m) ∞ φ n := by
  obtain ⟨𝒮, u, ⟨K⟩⟩ := exists_stratumChart (c := φ n) rfl
  refine K.contMDiffAt_of_parameters hφ rfl ?_
  have h := K.isStratumPoint
  let G := h.screenFamily
  let q : N → StratumParameters 𝒮 := fun a => K.parameters (φ a)
  have hq : ∀ a, G.IsCoordinates (q a) := fun a => K.isCoordinates (φ a)
  -- the points in the charts
  let ψ : N → Fin m → E3 := fun a i => extChartAt (𝓡 3) (points (φ n) i) (points (φ a) i)
  have hψ : ContMDiffAt J 𝓘(ℝ, Fin m → E3) ∞ ψ n :=
    contMDiffAt_pi_space.2 fun i => contMDiffAt_extChartAt.comp n (hp i)
  have hψq : ∀ᶠ a in 𝓝 n, placement (q a) = ψ a := by
    filter_upwards [hφ.eventually K.eventually_points] with a ha
    funext i
    exact ((congrArg _ (ha.2 i).2).trans ((extChartAt _ _).right_inv (ha.2 i).1)).symm
  -- the points of the sets of the family, seen from near
  choose V hV hVq using fun S : ↥𝒮 =>
    K.exists_closeUp_eq S (B ⟨S.1, h.two_le_card S.1 S.2⟩) (h.two_le_card S.1 S.2)
  let W : ↥𝒮 → N → Fin m → E3 := fun S a => V S (toBlowUp _ (h.two_le_card S.1 S.2) (φ a))
  have hW : ∀ S, ContMDiffAt J 𝓘(ℝ, Fin m → E3) ∞ (W S) n := fun S => (hV S).comp n (hl _)
  have hWs : ∀ S R, ContMDiffAt J 𝓘(ℝ) ∞ (fun a => G.scale R (W S a)) n := fun S R =>
    (G.scale R).contDiff.contMDiff.contMDiffAt.comp n (hW S)
  have hWq : ∀ᶠ a in 𝓝 n, ∀ S : ↥𝒮, G.scale S (W S a) ≠ 0 ∧
      (q a).2.1 S = (G.scale S (W S a))⁻¹ • screenProjection 𝒮 S.1 (W S a) ∧
      ∀ R : ↥𝒮, R.1 ⊆ S.1 → scaleRatio (q a).2.2 S.1 R.1 =
        (G.scale S (W S a))⁻¹ * G.scale R (W S a) := by
    filter_upwards [hφ.eventually (eventually_all.2 hVq)] with a ha S
    obtain ⟨b, κ, hb⟩ := ha S
    have h1 : κ * G.scale S (W S a) = 1 := (G.scale_of_eq_add hb).symm.trans
      ((ScreenFamily.scale_closeUp (hq a) Finset.Subset.rfl).trans (scaleRatio_self _ _))
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact ⟨right_ne_zero_of_mul_eq_one h1,
      (ScreenFamily.screenProjection_closeUp (hq a) S).symm.trans
        (funext (screenProjection_smul hb)),
      fun R hR => (ScreenFamily.scale_closeUp (hq a) hR).symm.trans
        (G.scale_of_eq_add fun j hj => hb j (hR hj))⟩
  have hWi : ∀ S, ContMDiffAt J 𝓘(ℝ) ∞ (fun a => (G.scale S (W S a))⁻¹) n := fun S =>
    (hWs S S).inv₀ (hWq.self_of_nhds S).1
  refine ContMDiffAt.prodMk_space (contMDiffAt_pi_space.2 fun i => ?_) (ContMDiffAt.prodMk_space
    (contMDiffAt_pi_space.2 fun S => ?_) (contMDiffAt_pi_space.2 fun R => ?_))
  · refine ((contDiff_blockMean (nestedBlock 𝒮 i)).contMDiff.contMDiffAt.comp n
      hψ).congr_of_eventuallyEq ?_
    filter_upwards [hψq] with a ha
    exact (ScreenFamily.blockMean_placement (hq a) i).symm.trans (congrArg _ ha)
  · refine ContMDiffAt.congr_of_eventuallyEq ((hWi S).smul (contMDiffAt_pi_space.2 fun i =>
      (contDiff_screenProjection (𝒮 := 𝒮) S.1 i).contMDiff.contMDiffAt.comp n (hW S))) ?_
    filter_upwards [hWq] with a ha using (ha S).2.1
  · rcases exists_scale_eq h.nested R (Finset.card_pos.1 (two_pos.trans_le
      (h.two_le_card R.1 R.2))) with hR | ⟨S, hRS, hR⟩
    · refine ((G.scale R).contDiff.contMDiff.contMDiffAt.comp n hψ).congr_of_eventuallyEq ?_
      filter_upwards [hψq] with a ha
      exact (hR _).symm.trans ((ScreenFamily.scale_placement (hq a) R).symm.trans (congrArg _ ha))
    · refine ContMDiffAt.congr_of_eventuallyEq ((hWi S).mul (hWs S R)) ?_
      filter_upwards [hWq] with a ha using (hR _).symm.trans ((ha S).2.2 R hRS)

end Manifold.CompactConfigurations

end
