/-
Boxes in the three-sphere.
-/
import Canon.Lemmas.Manifold.DiscTheoremSphere
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereCharts

/-!
# Boxes in the three-sphere

Any box in a three-sphere is the standard one, up to a diffeomorphism.

## Main results

* `SeibergWitten.HeegaardPlug.exists_box`: the space as an open box about the cylinder.
* `SeibergWitten.HeegaardPlug.exists_diffeomorph_sphere`
-/

open Complex Filter Function Manifold Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The space as an open box about the cylinder. -/
theorem exists_box {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (h : cylinder r s t ⊆ U) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ, IsLocalDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ κ ∧
      Injective κ ∧ (∀ v, κ v ∈ U) ∧ cylinder r s t ⊆ κ '' ball 0 1 := by
  obtain ⟨u, v, hu, hv, hu1, hv1, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) r)
    (isCompact_Icc (a := s) (b := t)) hU h
  obtain ⟨δ, hδ, hδu⟩ := (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hu hu1
  rw [Real.Icc_eq_closedBall] at hv1
  obtain ⟨ε, hε, hεv⟩ := (isCompact_closedBall _ _).exists_thickening_subset_open hv hv1
  rw [thickening_closedBall hδ hr] at hδu
  have hst' : 0 ≤ (t - s) / 2 := div_nonneg (sub_nonneg.2 hst) zero_le_two
  rw [thickening_closedBall hε hst'] at hεv
  have hδ1 : 0 < δ + r := by positivity
  have hε1 : 0 < ε + (t - s) / 2 := by positivity
  let J := (OpenPartialHomeomorph.univBall (0 : ℂ) (δ + r)).prod
    (OpenPartialHomeomorph.univBall ((s + t) / 2 : ℝ) (ε + (t - s) / 2))
  have hJs : J.source = univ := by simp [J]
  have hJt : J.target = ball 0 (δ + r) ×ˢ ball ((s + t) / 2 : ℝ) (ε + (t - s) / 2) :=
    congrArg₂ (· ×ˢ ·) (OpenPartialHomeomorph.univBall_target _ hδ1)
      (OpenPartialHomeomorph.univBall_target _ hε1)
  have hJ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) J := by
    refine ⟨((OpenPartialHomeomorph.contDiff_univBall.comp contDiff_fst).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contMDiff.contMDiffOn, ?_⟩
    rw [hJt]
    exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm.comp contDiff_fst.contDiffOn
      fun q hq => hq.1).prodMk (OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
        contDiff_snd.contDiffOn fun q hq => hq.2)).contMDiffOn
  have hK : cylinder r s t ⊆ J.target := by
    rw [hJt, cylinder, Real.Icc_eq_closedBall]
    exact prod_mono (closedBall_subset_ball (lt_add_of_pos_left _ hδ))
      (closedBall_subset_ball (lt_add_of_pos_left _ hε))
  have hKc : IsCompact (cylinder r s t) := (isCompact_closedBall 0 r).prod isCompact_Icc
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  obtain ⟨R, hR, hR1⟩ : ∃ R > 0, ∀ q ∈ cylinder r s t, ‖e.symm (J.symm q)‖ < R := by
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (e.symm.continuous.comp_continuousOn
      (J.continuousOn_symm.mono hK))
    exact ⟨max C 0 + 1, by positivity, fun q hq => (hC q hq).trans_lt
      ((le_max_left _ _).trans_lt (lt_add_one _))⟩
  let d := (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne') :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)).trans e
  refine ⟨J ∘ d, fun x => (d.toDiffeomorph.isLocalDiffeomorph x).comp _ _
    (hJ.isLocalDiffeomorphAt (hJs ▸ mem_univ _)), fun x y hxy => ?_, fun x => ?_, fun q hq => ?_⟩
  · exact d.injective (J.injOn (hJs ▸ mem_univ _) (hJs ▸ mem_univ _) hxy)
  · exact huv (prod_mono hδu hεv (hJt ▸ J.map_source (hJs ▸ mem_univ _)))
  · refine ⟨R⁻¹ • e.symm (J.symm q), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_lt_one₀ hR]
      exact hR1 q hq
    · have h1 : d (R⁻¹ • e.symm (J.symm q)) = J.symm q :=
        (congrArg e (smul_inv_smul₀ hR.ne' _)).trans (e.apply_symm_apply _)
      rw [comp_apply, h1, J.right_inv (hK hq)]

/-- **Any box in a three-sphere is the standard one.** -/
theorem exists_diffeomorph_sphere {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (hX : Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {β : OpenPartialHomeomorph (ℂ × ℝ) X} (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β)
    (hβs : cylinder 1 0 3 ⊆ β.source) :
    ∃ G : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ᶠ q in 𝓝ˢ (cylinder 1 0 3), (G (β q) : EuclideanSpace ℝ (Fin 4)) = boxPoint q := by
  obtain ⟨Φ⟩ := hX
  obtain ⟨κ, hκ, hκi, hκU, hκc⟩ := exists_box zero_le_one (show (0 : ℝ) ≤ 3 by norm_num)
    (β.open_source.inter
      (isOpen_Ioo.preimage continuous_snd : IsOpen {q : ℂ × ℝ | q.2 ∈ Ioo (-1 : ℝ) 4}))
      fun q hq => ⟨hβs hq, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨β₀, hβ₀, hβ₀s, hβ₀b⟩ := exists_boxChart
  have hκ₀ (v) : κ v ∈ β₀.source := hβ₀s ▸ ⟨mem_univ _, (hκU v).2⟩
  obtain ⟨g, -, hg, -⟩ := exists_diffeomorph_sphere_eqOn_ball (i := fun v => Φ (β (κ v)))
    (fun v => ((hκ v).comp _ _ (hβ.isLocalDiffeomorphAt (hκU v).1)).comp _ _
      (Φ.isLocalDiffeomorph _))
    (fun v w h => hκi (β.injOn (hκU v).1 (hκU w).1 (Φ.injective h)))
    (fun v => (hκ v).comp _ _ (hβ₀.isLocalDiffeomorphAt (hκ₀ v)))
    fun v w h => hκi (β₀.injOn (hκ₀ v) (hκ₀ w) h)
  refine ⟨Φ.trans g, ?_⟩
  filter_upwards [(hκ.isOpenMap _ isOpen_ball).mem_nhdsSet.2 hκc] with q ⟨v, hv, hvq⟩
  rw [← hvq, ← hβ₀b _ (hκ₀ v)]
  exact congrArg Subtype.val (hg v (ball_subset_closedBall hv))

end SeibergWitten.HeegaardPlug
