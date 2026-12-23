/-
Coordinates near a stratum from the points of its sets seen from near.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.CloseUp
import Canon.Lemmas.Manifold.CompactConfigurations.Compactness

/-!
# Coordinates from points seen from near

Near a stratum of the compactified configurations positions, screens and scales are smooth functions
of the points and, for each set of the family, of its points seen from near, which may be given up
to translation and scaling.

## Main results

* `Manifold.ScreenFamily.exists_coordinates_of_similar`
-/

open Set Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped ContDiff

noncomputable section

namespace Manifold.ScreenFamily

variable {m : ℕ} {F : ScreenFamily m} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {ψ : X → Fin m → E3} {W : ↥F.sets → X → Fin m → E3}

/-- **Coordinates from points seen from near.** Where the points of each set of the family are
translates of multiples of other points with positive component along the fixed screen, the
coordinates of the points are smooth functions of both. -/
theorem exists_coordinates_of_similar (hψ : ContDiffOn ℝ ∞ ψ O)
    (hW : ∀ S, ContDiffOn ℝ ∞ (W S) O) (hpos : ∀ z ∈ O, ∀ S, 0 < F.scale S (W S z)) :
    ∃ Q : X → StratumParameters F.sets, ContDiffOn ℝ ∞ Q O ∧ ∀ z ∈ O,
      (∀ S, ∃ (a : E3) (r : ℝ), 0 < r ∧ ∀ j ∈ S.1, ψ z j = a + r • W S z j) →
        F.IsCoordinates (Q z) ∧ placement (Q z) = ψ z ∧ ∀ S, 0 < (Q z).2.2 S := by
  have hne : ∀ S ∈ F.sets, S.Nonempty := fun S hS =>
    Finset.card_pos.1 (two_pos.trans_le (F.two_le_card S hS))
  have hWS : ∀ S R, ContDiffOn ℝ ∞ (fun z => F.scale R (W S z)) O := fun S R =>
    (F.scale R).contDiff.comp_contDiffOn (hW S)
  -- the scale of a set from those of the larger ones
  have hτ : ∀ S : ↥F.sets, ∃ τ : X → ℝ, ContDiffOn ℝ ∞ τ O ∧ ∀ z ∈ O,
      (∀ S, ∃ (a : E3) (r : ℝ), 0 < r ∧ ∀ j ∈ S.1, ψ z j = a + r • W S z j) →
        0 < τ z ∧ ∀ t : ↥F.sets → ℝ, t S = τ z →
          (∀ R : ↥F.sets, S.1 ⊂ R.1 → scaleProduct t R = F.scale R (ψ z)) →
            scaleProduct t S = F.scale S (ψ z) := by
    intro S
    have hS : ∀ z ∈ O, (∀ S, ∃ (a : E3) (r : ℝ), 0 < r ∧ ∀ j ∈ S.1, ψ z j = a + r • W S z j) →
        0 < F.scale S (ψ z) := fun z hz hzψ => by
      obtain ⟨a, r, hr, h⟩ := hzψ S
      rw [F.scale_of_eq_add h]
      exact mul_pos hr (hpos z hz S)
    rcases scaleProduct_eq_or F.nested (hne S.1 S.2) with h | ⟨R, hSR, h⟩
    · exact ⟨fun z => F.scale S (ψ z), (F.scale S).contDiff.comp_contDiffOn hψ, fun z hz hzψ =>
        ⟨hS z hz hzψ, fun t ht _ => (h t).trans ht⟩⟩
    · refine ⟨fun z => (F.scale R (W R z))⁻¹ * F.scale S (W R z),
        ((hWS R R).inv fun z hz => (hpos z hz R).ne').mul (hWS R S), fun z hz hzψ => ?_⟩
      obtain ⟨a, r, hr, hj⟩ := hzψ R
      have h1 := F.scale_of_eq_add hj
      have h2 := F.scale_of_eq_add (R := S) fun j hj' => hj j (hSR.1 hj')
      have h3 := h2 ▸ hS z hz hzψ
      refine ⟨mul_pos (inv_pos.2 (hpos z hz R)) (pos_of_mul_pos_right h3 hr.le), fun t ht hR => ?_⟩
      rw [h t, hR R hSR, ht, h1, h2, mul_assoc, mul_inv_cancel_left₀ (hpos z hz R).ne']
  choose τ hτ hτv using hτ
  refine ⟨fun z => (fun i => blockMean (nestedBlock F.sets i) (ψ z),
    fun S => (F.scale S (W S z))⁻¹ • screenProjection F.sets S.1 (W S z), fun S => τ S z), ?_,
      fun z hz hzψ => ?_⟩
  · exact (contDiffOn_pi.2 fun i => (contDiff_blockMean _).comp_contDiffOn hψ).prodMk
      ((contDiffOn_pi.2 fun S => ((hWS S S).inv fun z hz => (hpos z hz S).ne').smul
        (contDiffOn_pi.2 fun i => (contDiff_screenProjection S.1 i).comp_contDiffOn (hW S))).prodMk
          (contDiffOn_pi.2 hτ))
  · have hprod : ∀ A (hA : A ∈ F.sets), scaleProduct (fun S => τ S z) ⟨A, hA⟩ =
        F.scale ⟨A, hA⟩ (ψ z) := fun A => by
      induction A using WellFoundedGT.induction with
      | ind A ih => exact fun hA => (hτv ⟨A, hA⟩ z hz hzψ).2 _ rfl fun R hR => ih R.1 hR R.2
    refine ⟨⟨fun S hS i hi j hj => congrArg (blockMean · (ψ z)) (nestedBlock_congr F.nested hS hi
      hj), fun S => (isScreen_screenProjection F.nested S.1 _).smul _, fun S => ?_⟩,
        funext fun i => ?_, fun S => (hτv S z hz hzψ).1⟩
    · rw [map_smul, scale_screenProjection, smul_eq_mul, inv_mul_cancel₀ (hpos z hz S).ne']
    · refine Eq.trans ?_ (eq_blockMean_add_sum (ψ z) F.nested i).symm
      rw [← Finset.sum_coe_sort F.sets fun S => screenProjection F.sets S (ψ z) i]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun S _ => ?_)
      obtain ⟨a, r, hr, hj⟩ := hzψ S
      show scaleProduct (fun S => τ S z) S • ((F.scale S (W S z))⁻¹ •
        screenProjection F.sets S.1 (W S z) i) = _
      rw [hprod S.1 S.2, F.scale_of_eq_add hj, screenProjection_smul hj, smul_smul,
        mul_inv_cancel_right₀ (hpos z hz S).ne']

end Manifold.ScreenFamily

end
