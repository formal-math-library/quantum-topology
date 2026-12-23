/-
Relative positions of the points of a configuration with given coordinates.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Coordinates
import Canon.Lemmas.Manifold.CompactConfigurations.Scales

/-!
# Relative positions of the points of a configuration

A configuration with given positions, screens and scales has its points at the positions moved by
the screens times the products of the scales.  The difference of two of its points is the product of
the scales of all sets that contain both, times a polynomial in the coordinates.

## Main definitions

* `Manifold.placement q`: the configuration with coordinates `q`.
* `Manifold.placementGap q i k`: the difference of two points without the common scales.

## Main results

* `Manifold.ScreenFamily.placement_sub_placement`: the difference of two points.
* `Manifold.ScreenFamily.exists_isCoordinates_of_screens`: coordinates with screens of any size.
-/

open Set Jacobi.PointClusters Gauge.AxelrodSinger FurtherNotions.StratumCoordinates
open scoped ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))}

/-- The configuration with positions `q.1`, screens `q.2.1` and scales `q.2.2`. -/
def placement (q : StratumParameters 𝒮) (i : Fin m) : E3 :=
  q.1 i + ∑ S, scaleProduct q.2.2 S • q.2.1 S i

/-- The difference of two points of a configuration without their common scales. -/
def placementGap (q : StratumParameters 𝒮) (i k : Fin m) : E3 :=
  q.1 i - q.1 k + ∑ S : ↥𝒮, scaleRatio q.2.2 {i, k} S.1 • (q.2.1 S i - q.2.1 S k)

/-- The points depend smoothly on the coordinates. -/
theorem contDiff_placement (i : Fin m) :
    ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => placement q i :=
  ((contDiff_apply ℝ E3 i).comp contDiff_fst).add (ContDiff.sum fun S _ =>
    (contDiff_scaleProduct S).smul ((contDiff_apply_apply ℝ E3 S i).comp
      (contDiff_fst.comp contDiff_snd)))

/-- The differences without their common scales depend smoothly on the coordinates. -/
theorem contDiff_placementGap (i k : Fin m) :
    ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => placementGap q i k := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => q.1 i := fun i =>
    (contDiff_apply ℝ E3 i).comp contDiff_fst
  have h2 : ∀ S i, ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => q.2.1 S i := fun S i =>
    (contDiff_apply_apply ℝ E3 S i).comp (contDiff_fst.comp contDiff_snd)
  exact ((h1 i).sub (h1 k)).add (ContDiff.sum fun S _ =>
    ((contDiff_scaleRatio _ _).comp (contDiff_snd.comp contDiff_snd)).smul
      ((h2 S i).sub (h2 S k)))

namespace ScreenFamily

variable {F : ScreenFamily m} {q : StratumParameters F.sets}

/-- **The difference of two points** is the product of the scales of the sets that contain both
times a polynomial in the coordinates. -/
theorem placement_sub_placement (hq : F.IsCoordinates q) (i k : Fin m) :
    placement q i - placement q k = commonScale q.2.2 {i, k} • placementGap q i k := by
  have h1 : q.1 i - q.1 k = commonScale q.2.2 {i, k} • (q.1 i - q.1 k) := by
    by_cases h : ∃ S ∈ F.sets, {i, k} ⊆ S
    · obtain ⟨S, hS, hik⟩ := h
      rw [hq.constant S hS i (hik (by simp)) k (hik (by simp)), sub_self, smul_zero]
    · push Not at h
      rw [commonScale, Finset.prod_eq_one fun T _ => if_neg (h T.1 T.2), one_smul]
  have h2 : ∀ S : ↥F.sets, scaleProduct q.2.2 S • (q.2.1 S i - q.2.1 S k) =
      commonScale q.2.2 {i, k} • scaleRatio q.2.2 {i, k} S.1 • (q.2.1 S i - q.2.1 S k) := by
    intro S
    by_cases h : q.2.1 S i = q.2.1 S k
    · rw [h, sub_self, smul_zero, smul_zero, smul_zero]
    · rw [smul_smul, commonScale_mul_scaleRatio _ fun T hT hik => ?_]
      · rfl
      have hi : i ∈ T := hik (by simp)
      have hk : k ∈ T := hik (by simp)
      rcases F.nested S.1 S.2 T hT with h3 | h3 | h3
      · exact h3
      · rcases h3.eq_or_ssubset with h3 | h3
        · exact h3.ge
        · exact absurd ((hq.isScreen S).constant T hT h3 i hi k hk) h
      · exact absurd (((hq.isScreen S).eq_zero i fun e => Finset.disjoint_left.1 h3 e hi).trans
          ((hq.isScreen S).eq_zero k fun e => Finset.disjoint_left.1 h3 e hk).symm) h
  rw [placementGap, smul_add, ← h1, Finset.smul_sum, ← Finset.sum_congr rfl fun S _ => h2 S]
  simp only [placement, smul_sub, Finset.sum_sub_distrib]
  abel

variable (hq : F.IsCoordinates q)

include hq

/-- The screens of the configuration with given coordinates. -/
theorem screenProjection_placement (S : ↥F.sets) :
    screenProjection F.sets S.1 (placement q) = scaleProduct q.2.2 S • q.2.1 S :=
  screenProjection_sum_screens F.nested hq.constant (v := fun S => scaleProduct q.2.2 S • q.2.1 S)
    (fun S => (hq.isScreen S).smul _) S

theorem scale_placement (S : ↥F.sets) : F.scale S (placement q) = scaleProduct q.2.2 S := by
  refine (scale_sum_screens hq.constant (v := fun S => scaleProduct q.2.2 S • q.2.1 S)
    (fun S => (hq.isScreen S).smul _) S).trans ?_
  rw [map_smul, hq.scale_eq_one, smul_eq_mul, mul_one]

theorem blockMean_placement (i : Fin m) :
    blockMean (nestedBlock F.sets i) (placement q) = q.1 i :=
  blockMean_sum_screens F.nested hq.constant (v := fun S => scaleProduct q.2.2 S • q.2.1 S)
    (fun S => (hq.isScreen S).smul _) i

/-- Coordinates with positive scales are determined by the configuration. -/
theorem eq_of_placement_eq {q' : StratumParameters F.sets} (hq' : F.IsCoordinates q')
    (h : ∀ S, 0 < q.2.2 S) (he : placement q = placement q') : q = q' := by
  have h1 : ∀ S, scaleProduct q.2.2 S = scaleProduct q'.2.2 S := fun S => by
    rw [← scale_placement hq, he, scale_placement hq']
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun S => ?_)
    (funext (eq_of_scaleProduct_eq h h1)))
  · rw [← blockMean_placement hq, he, blockMean_placement hq']
  · refine smul_right_injective (Fin m → E3) (commonScale_pos h S.1).ne' ?_
    refine (screenProjection_placement hq S).symm.trans ?_
    rw [he, screenProjection_placement hq', ← h1]
    rfl

omit hq

/-- **Screens of any size.**  A smooth family of positions, screens with positive components along
the fixed screens and scales has smooth coordinates with the same configurations; the new scales are
the old ones times positive functions. -/
theorem exists_isCoordinates_of_screens {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : Set W} {Q : W → StratumParameters F.sets} (hQ : ContDiffOn ℝ ∞ Q N)
    (hc : ∀ x ∈ N, ∀ S ∈ F.sets, ∀ i ∈ S, ∀ j ∈ S, (Q x).1 i = (Q x).1 j)
    (hs : ∀ x ∈ N, ∀ S, IsScreen F.sets S.1 ((Q x).2.1 S))
    (hpos : ∀ x ∈ N, ∀ S, 0 < F.scale S ((Q x).2.1 S)) :
    ∃ (Q' : W → StratumParameters F.sets) (σ : ↥F.sets → W → ℝ), ContDiffOn ℝ ∞ Q' N ∧
      ∀ x ∈ N, F.IsCoordinates (Q' x) ∧ placement (Q' x) = placement (Q x) ∧
        ((Q' x).1 = (Q x).1 ∧
          ∀ S, (Q' x).2.1 S = (F.scale S ((Q x).2.1 S))⁻¹ • (Q x).2.1 S) ∧
        ∀ S, 0 < σ S x ∧ (Q' x).2.2 S = (Q x).2.2 S * σ S x := by
  have h1 : ContDiffOn ℝ ∞ (fun x => (Q x).1) N := contDiff_fst.comp_contDiffOn hQ
  have h2 : ∀ S, ContDiffOn ℝ ∞ (fun x => (Q x).2.1 S) N := fun S =>
    ((contDiff_apply ℝ (Fin m → E3) S).comp (contDiff_fst.comp contDiff_snd)).comp_contDiffOn hQ
  have h3 : ∀ S, ContDiffOn ℝ ∞ (fun x => (Q x).2.2 S) N := fun S =>
    ((contDiff_apply ℝ ℝ S).comp (contDiff_snd.comp contDiff_snd)).comp_contDiffOn hQ
  have h4 : ∀ S, ContDiffOn ℝ ∞ (fun x => F.scale S ((Q x).2.1 S)) N := fun S =>
    (F.scale S).contDiff.comp_contDiffOn (h2 S)
  obtain ⟨σ, hσ, hσpos, hσprod⟩ := exists_scaleProduct_eq F.nested
    (fun S hS => Finset.card_pos.1 (two_pos.trans_le (F.two_le_card S hS))) h4
    fun S x hx => hpos x hx S
  refine ⟨fun x => ((Q x).1, fun S => (F.scale S ((Q x).2.1 S))⁻¹ • (Q x).2.1 S,
    fun S => (Q x).2.2 S * σ S x), σ, h1.prodMk ((contDiffOn_pi.2 fun S =>
      ((h4 S).inv fun x hx => (hpos x hx S).ne').smul (h2 S)).prodMk
        (contDiffOn_pi.2 fun S => (h3 S).mul (hσ S))), fun x hx =>
      ⟨⟨hc x hx, fun S => (hs x hx S).smul _, fun S => ?_⟩, funext fun i => ?_,
        ⟨rfl, fun _ => rfl⟩, fun S => ⟨hσpos S x hx, rfl⟩⟩⟩
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hpos x hx S).ne']
  · refine congrArg ((Q x).1 i + ·) (Finset.sum_congr rfl fun S _ => ?_)
    show scaleProduct (fun S => (Q x).2.2 S * σ S x) S • (_ • (Q x).2.1 S) i = _
    rw [scaleProduct_mul, hσprod S x hx, Pi.smul_apply, smul_smul, mul_assoc,
      mul_inv_cancel₀ (hpos x hx S).ne', mul_one]

end ScreenFamily

end Manifold

end
