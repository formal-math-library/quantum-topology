/-
Coordinates of a piece and parameters near a stratum.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Central

/-!
# Coordinates of a piece and parameters near a stratum

The coordinates of a piece of the compactified configurations and the parameters near its stratum,
in which the screens count through their normalisations, are smooth functions of each other.

## Main results

* `Manifold.ScreenFamily.Chart.exists_parameters`: parameters from coordinates.
* `Manifold.ScreenFamily.Chart.exists_coordinates`: coordinates from parameters.
-/

open Set Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.ScreenFamily

variable {m : ℕ} {F : ScreenFamily m}

theorem nonempty_of_mem {S : Finset (Fin m)} (hS : S ∈ F.sets) : S.Nonempty :=
  Finset.card_pos.1 (two_pos.trans_le (F.two_le_card S hS))

/-- The screens of coordinates do not vanish. -/
theorem IsCoordinates.mem_screenDomain {q : StratumParameters F.sets} (hq : F.IsCoordinates q) :
    q ∈ screenDomain F.sets := fun S h => by
  have h1 : q.2.1 S = 0 := funext fun j => by
    by_cases hj : j ∈ S.1
    · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h j hj
      rw [(hq.isScreen S).screenProjection_self] at h2
      simpa using h2
    · exact (hq.isScreen S).eq_zero j hj
  have h2 := hq.scale_eq_one S
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

/-- The normalisation of a screen. -/
theorem sqrt_smul_normalisedScreen {q : StratumParameters F.sets} (hq : F.IsCoordinates q)
    (S : ↥F.sets) (i : Fin m) : √(∑ j ∈ S.1, ‖screenProjection F.sets S.1 (q.2.1 S) j‖ ^ 2) •
      normalisedScreen F.sets S.1 (q.2.1 S) i = q.2.1 S i := by
  rw [normalisedScreen, smul_inv_smul₀, (hq.isScreen S).screenProjection_self]
  exact (Real.sqrt_pos.2 ((Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne
    (hq.mem_screenDomain S).symm)).ne'

namespace Chart

variable (χ : F.Chart)

/-- **Parameters near the stratum** as functions of the coordinates of a piece. -/
theorem exists_parameters : ∃ Λ : EuclideanSpace ℝ (Fin (3 * m)) → StratumParameters F.sets,
    ContDiff ℝ ∞ Λ ∧ ∀ z, stratumDisplacement (Λ z) = placement (χ.toFun z) ∧
      (∀ p, χ.toFun z = (p, F.screen, 0) → Λ z = (p, F.screen, 0)) ∧
        ∀ S, 0 < z (χ.face S) → 0 < (Λ z).2.2 S := by
  have hpos : ∀ (S : ↥F.sets) z,
      0 < ∑ j ∈ S.1, ‖screenProjection F.sets S.1 ((χ.toFun z).2.1 S) j‖ ^ 2 := fun S z =>
    (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne
      ((χ.isCoordinates z).mem_screenDomain S).symm
  obtain ⟨σ, hσ, hσpos, hσprod⟩ := exists_scaleProduct_eq F.nested (fun S => nonempty_of_mem)
    (N := univ) (ρ := fun S z => √(∑ j ∈ S.1,
      ‖screenProjection F.sets S.1 ((χ.toFun z).2.1 S) j‖ ^ 2))
    (fun S => (((contDiff_screenNormSq S).comp χ.contDiff_toFun).sqrt
      fun z => (hpos S z).ne').contDiffOn) fun S z _ => Real.sqrt_pos.2 (hpos S z)
  have h1 : ContDiff ℝ ∞ fun z => (χ.toFun z).2.2 := contDiff_snd.comp
    (contDiff_snd.comp χ.contDiff_toFun)
  refine ⟨fun z => ((χ.toFun z).1, (χ.toFun z).2.1, fun S => (χ.toFun z).2.2 S * σ S z),
    (contDiff_fst.comp χ.contDiff_toFun).prodMk ((contDiff_fst.comp
      (contDiff_snd.comp χ.contDiff_toFun)).prodMk (contDiff_pi.2 fun S =>
        ((contDiff_apply ℝ ℝ S).comp h1).mul (contDiffOn_univ.1 (hσ S)))), fun z =>
    ⟨funext fun i => ?_, fun p hp => ?_, fun S hS => ?_⟩⟩
  · refine congrArg₂ (· + ·) (blockMean_nestedBlock (χ.isCoordinates z).constant i)
      (Finset.sum_congr rfl fun S _ => ?_)
    show scaleProduct (fun S => (χ.toFun z).2.2 S * σ S z) S • _ = _
    rw [scaleProduct_mul, hσprod S z (mem_univ z), mul_smul,
      sqrt_smul_normalisedScreen (χ.isCoordinates z) S i]
  · simp only [hp, Pi.zero_apply, zero_mul]
    rfl
  · show 0 < (χ.toFun z).2.2 S * σ S z
    rw [χ.scale_toFun]
    exact mul_pos hS (hσpos S z (mem_univ z))

/-- **Coordinates of a piece** as functions of the parameters near the stratum. -/
theorem exists_coordinates {p : Fin m → E3} (hp : ∀ S ∈ F.sets, ∀ i ∈ S, ∀ j ∈ S, p i = p j) :
    ∃ (N : Set (StratumParameters F.sets))
      (Ψ : StratumParameters F.sets → EuclideanSpace ℝ (Fin (3 * m))), IsOpen N ∧
        (p, F.screen, 0) ∈ N ∧ ContDiffOn ℝ ∞ Ψ N ∧
        χ.toFun (Ψ (p, F.screen, 0)) = (p, F.screen, 0) ∧
        ∀ q ∈ N, placement (χ.toFun (Ψ q)) = stratumDisplacement q ∧
          ∀ S, 0 < q.2.2 S → 0 < Ψ q (χ.face S) := by
  have hscreen : ∀ S, normalisedScreen F.sets S.1 (F.screen S) = F.screen S := fun S =>
    funext fun i => by
      rw [normalisedScreen, (F.isScreen S).screenProjection_self, Finset.sum_subset
        (Finset.subset_univ S.1) fun j _ hj => by simp [(F.isScreen S).eq_zero j hj],
        F.sum_norm_sq, Real.sqrt_one, inv_one, one_smul]
  have hnorm : ∀ S, ContDiffOn ℝ ∞ (fun q : StratumParameters F.sets =>
      normalisedScreen F.sets S.1 (q.2.1 S)) (screenDomain F.sets) := fun S =>
    contDiffOn_pi.2 fun i => contDiffOn_normalisedScreen S i
  set g : StratumParameters F.sets → ↥F.sets → ℝ := fun q S =>
    F.scale S (normalisedScreen F.sets S.1 (q.2.1 S))
  have hg : ContDiffOn ℝ ∞ g (screenDomain F.sets) := contDiffOn_pi.2 fun S =>
    (F.scale S).contDiff.comp_contDiffOn (hnorm S)
  have hg0 : ∀ S, g (p, F.screen, 0) S = 1 := fun S => by
    rw [show g (p, F.screen, 0) S = F.scale S (normalisedScreen F.sets S.1 (F.screen S)) from rfl,
      hscreen, F.scale_screen]
  set N : Set (StratumParameters F.sets) := screenDomain F.sets ∩ g ⁻¹' {r | ∀ S, 0 < r S}
  have hN : IsOpen N := hg.continuousOn.isOpen_inter_preimage isOpen_screenDomain (by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun S => isOpen_lt continuous_const (continuous_apply S))
  have hq₀ : (p, F.screen, 0) ∈ N := ⟨fun S => by
    show ∑ j ∈ S.1, ‖screenProjection F.sets S.1 (F.screen S) j‖ ^ 2 ≠ 0
    rw [(F.isScreen S).screenProjection_self, Finset.sum_subset (Finset.subset_univ S.1)
      fun j _ hj => by simp [(F.isScreen S).eq_zero j hj], F.sum_norm_sq]
    exact one_ne_zero, fun S => by
      rw [hg0]
      exact one_pos⟩
  obtain ⟨Q, σ, hQ, h⟩ := exists_isCoordinates_of_screens (F := F) (N := N)
    (Q := fun q => (fun i => blockMean (nestedBlock F.sets i) q.1,
      fun S => normalisedScreen F.sets S.1 (q.2.1 S), q.2.2))
    ((contDiff_pi.2 fun i => (contDiff_blockMean _).comp contDiff_fst).contDiffOn.prodMk
      ((contDiffOn_pi.2 fun S => (hnorm S).mono inter_subset_left).prodMk
        (contDiff_snd.comp contDiff_snd).contDiffOn))
    (fun q _ S hS i hi j hj => congrArg (blockMean · q.1) (nestedBlock_congr F.nested hS hi hj))
    (fun q _ S => (isScreen_screenProjection F.nested S.1 (q.2.1 S)).smul _) fun q hq => hq.2
  have hΨ : ∀ q ∈ N, χ.toFun (χ.invFun (Q q)) = Q q := fun q hq => χ.right_inv _ (h q hq).1
  refine ⟨N, fun q => χ.invFun (Q q), hN, hq₀, χ.contDiff_invFun.comp_contDiffOn hQ, ?_,
    fun q hq => ⟨?_, fun S hS => ?_⟩⟩
  · obtain ⟨-, -, ⟨h1, h2⟩, h3⟩ := h _ hq₀
    refine (hΨ _ hq₀).trans (Prod.ext (h1.trans (funext fun i => blockMean_nestedBlock hp i))
      (Prod.ext (funext fun S => ?_) (funext fun S => (h3 S).2.trans (zero_mul _))))
    rw [h2]
    show (g (p, F.screen, 0) S)⁻¹ • normalisedScreen F.sets S.1 (F.screen S) = F.screen S
    rw [hg0, inv_one, one_smul, hscreen]
  · rw [hΨ q hq, (h q hq).2.1]
    rfl
  · rw [← χ.scale_toFun, hΨ q hq, ((h q hq).2.2.2 S).2]
    exact mul_pos hS ((h q hq).2.2.2 S).1

end Chart

end Manifold.ScreenFamily

end
