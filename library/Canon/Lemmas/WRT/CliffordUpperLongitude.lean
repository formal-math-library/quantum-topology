/-
The longitude of the Clifford torus bounds a disc in the second solid torus.
-/
import Canon.Lemmas.WRT.CliffordLongitude

/-!
# The longitude of the Clifford torus in the second solid torus

The curve `S¹ × {1}` of the Clifford torus is a longitude of the first solid torus
`|z₂| < |z₁|` and a meridian of the second solid torus `|z₁| < |z₂|`: pushed into the second
solid torus through its collar, it bounds a disc there.  The coordinate ball of
`Canon.Lemmas.WRT.CliffordSplitting` around a meridian disc of the first solid torus, with the
two complex coordinates exchanged, is a coordinate ball of the second solid torus, and it
carries the standard flat annulus onto the band over this curve.  So the band is a trivial
framed knot of the second solid torus: its class in the skein module is `-(A² + A⁻²)` times the
class of the empty link.

## Main definitions and results

* `WRT.Clifford.upperBall`: a coordinate ball of the second solid torus around a meridian disc,
  with `WRT.Clifford.image_upperCollar_longitude`: it carries the standard flat annulus onto the
  band over the longitude in the collar of the second solid torus.
* `WRT.Clifford.mk_upper_longitude`: the class of this band in the skein module of the second
  solid torus.
-/

open scoped Manifold ContDiff
open Metric Module Set

noncomputable section

namespace WRT

namespace Clifford

/-- The Euclidean space `EuclideanSpace ℝ (Fin 4)` has dimension `3 + 1` over `ℝ`. -/
local instance finrank_euclideanSpace_four_fact_upper :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### A ball around a meridian disc of the second solid torus, inside it -/

/-- The ball with parameters `7/3` and `8/3`, with the two complex coordinates exchanged, lies
in the second solid torus. -/
theorem exchange_ballFun_mem_upper (p : EuclideanSpace ℝ (Fin 3)) :
    (⟨exchange (ballFun (7 / 3) (8 / 3) p),
      exchange_mem_sphere (ballFun_mem_sphere (by norm_num) (by norm_num) p)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ upper :=
  ballFun_mem_lower p

/-- A coordinate ball of the second solid torus around a meridian disc: the meridian ball of
the first solid torus with the two complex coordinates exchanged.  The plane `z = 0` of `ℝ³`
goes into the disc of the points whose second complex coordinate is a positive number, and the
standard flat annulus goes onto the part of this disc where the squared modulus of the second
complex coordinate lies between `9/13` and `4/5`. -/
def upperBall (p : EuclideanSpace ℝ (Fin 3)) : upper :=
  ⟨⟨exchange (ballFun (7 / 3) (8 / 3) p),
      exchange_mem_sphere (ballFun_mem_sphere (by norm_num) (by norm_num) p)⟩,
    exchange_ballFun_mem_upper p⟩

/-- The ball of the second solid torus, as a map into `ℝ⁴`. -/
theorem coe_upperBall (p : EuclideanSpace ℝ (Fin 3)) :
    ((upperBall p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      exchange (ballFun (7 / 3) (8 / 3) p) := rfl

/-- The ball of the second solid torus is smooth. -/
theorem contMDiff_upperBall :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ upperBall := by
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) =>
        (⟨exchange (ballFun (7 / 3) (8 / 3) p),
          exchange_mem_sphere (ballFun_mem_sphere (by norm_num) (by norm_num) p)⟩ :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ContMDiff.codRestrict_sphere
      (contDiff_exchange.comp (contDiff_ballFun (by norm_num) (by norm_num))).contMDiff _
  exact contMDiff_of_coe_eq (fun _ => rfl) h1

/-- The ball of the second solid torus is injective. -/
theorem injective_upperBall : Function.Injective upperBall := fun p p' h => by
  have h1 : exchange (ballFun (7 / 3) (8 / 3) p) = exchange (ballFun (7 / 3) (8 / 3) p') := by
    rw [← coe_upperBall, ← coe_upperBall, h]
  have h2 := congrArg exchange h1
  rw [exchange_exchange, exchange_exchange] at h2
  exact injective_ballFun (k := 7 / 3) (m := 8 / 3) (by norm_num) (by norm_num) h2

/-- The differential of the ball of the second solid torus is invertible at every point. -/
theorem bijective_mfderiv_upperBall (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) upperBall p) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : upper => ballInv (7 / 3) (8 / 3)
        (exchange ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))))
      (upperBall p) := by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun x : upper => ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4))) (upperBall p) :=
      ((contMDiff_coe_sphere (n := 3)).comp contMDiff_subtype_val).mdifferentiableAt hn
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun a : EuclideanSpace ℝ (Fin 4) => ballInv (7 / 3) (8 / 3) (exchange a))
        (((upperBall p : upper) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) := by
      have h3 : DifferentiableAt ℝ (ballInv (7 / 3) (8 / 3))
          (exchange (((upperBall p : upper) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) := by
        rw [coe_upperBall, exchange_exchange]
        exact differentiableAt_ballInv (by norm_num) (by norm_num) p
      exact (h3.comp _ (contDiff_exchange.differentiable (by simp) _)).mdifferentiableAt
    have h4 := MDifferentiableAt.comp (upperBall p) h2 h1
    exact h4
  exact QuantumRep.bijective_mfderiv_of_leftInverse (f := upperBall)
    (g := fun x : upper => ballInv (7 / 3) (8 / 3)
      (exchange ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))))
    (fun q => by
      show ballInv (7 / 3) (8 / 3) (exchange (exchange (ballFun (7 / 3) (8 / 3) q))) = q
      rw [exchange_exchange]
      exact ballInv_ballFun (by norm_num) (by norm_num) q) rfl
    (contMDiff_upperBall.mdifferentiableAt hn) hg

/-! ### The band over the longitude in the collar of the second solid torus -/

/-- The weight of the height `5/12` is `9/13`. -/
theorem weight_five_twelfths : weight (5 / 12) = 9 / 13 := by
  have h : √(1 + (5 / 12 : ℝ) ^ 2) = 13 / 12 := by
    rw [show (1 + (5 / 12 : ℝ) ^ 2) = (13 / 12) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold weight
  rw [h]
  norm_num

/-- The weight of the height `3/4` is `4/5`. -/
theorem weight_three_quarters : weight (3 / 4) = 4 / 5 := by
  have h : √(1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  unfold weight
  rw [h]
  norm_num

/-- The collar of the second solid torus sends the height `-log (7/5)` to the height `5/12` of
the two-sided collar. -/
theorem upperCollar_neg_log_seven_fifths : upperCollar (-Real.log (7 / 5)) = 5 / 12 := by
  unfold upperCollar
  rw [neg_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The collar of the second solid torus sends the height `log 3` to the height `3/4` of the
two-sided collar. -/
theorem upperCollar_log_three : upperCollar (Real.log 3) = 3 / 4 := by
  unfold upperCollar
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Every height strictly between `0` and `1` is a value of the upper collar coordinate. -/
theorem exists_upperCollar_eq {t : ℝ} (h1 : 0 < t) (h2 : t < 1) : ∃ s, upperCollar s = t := by
  have h3 : 0 < 1 / t - 1 := by
    rw [sub_pos, lt_div_iff₀ h1]
    linarith
  refine ⟨-Real.log (1 / t - 1), ?_⟩
  unfold upperCollar
  rw [neg_neg, Real.exp_log h3]
  have h4 : (1 : ℝ) + (1 / t - 1) = 1 / t := by ring
  rw [h4, one_div_one_div]

/-- The band over the longitude of the torus between the heights `-log (7/5)` and `log 3`, seen
in the 3-sphere through the collar of the second solid torus, is the image of the standard flat
annulus under the ball of the second solid torus: an annulus in the disc of the points whose
second complex coordinate is a positive number. -/
theorem image_upperCollar_longitude :
    (fun x : (Circle × Circle) × ℝ => bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
        (Skein.torusCurve 1 0 ×ˢ Icc (-Real.log (7 / 5)) (Real.log 3)) =
      (Subtype.val : upper → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ''
        (upperBall '' Skein.standardAnnulus) := by
  have hD : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ (Subtype.val : upper → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ''
          (upperBall '' Skein.standardAnnulus) ↔
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 4)) 2 ∧
          9 / 13 ≤ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ∧
          normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ≤ 4 / 5 := by
    intro x
    have himg := image_ballFun_standardAnnulus (k := 7 / 3) (m := 8 / 3) (by norm_num)
      (by norm_num)
    have hx : x ∈ (Subtype.val : upper → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ''
          (upperBall '' Skein.standardAnnulus) ↔
        exchange (x : EuclideanSpace ℝ (Fin 4)) ∈
          ballFun (7 / 3) (8 / 3) '' Skein.standardAnnulus := by
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, (exchange_exchange _).symm⟩
      · rintro ⟨p, hp, hpx⟩
        refine ⟨upperBall p, ⟨p, hp, rfl⟩, Subtype.ext ?_⟩
        rw [coe_upperBall, hpx, exchange_exchange]
    rw [hx, himg]
    have hs := normSq_add x
    constructor
    · rintro ⟨h1, h0, -, hlo, hhi⟩
      rw [normSq₂_exchange] at hlo hhi
      exact ⟨h1, h0, by norm_num at hhi; linarith, by norm_num at hlo; linarith⟩
    · rintro ⟨h1, h0, hlo, hhi⟩
      refine ⟨h1, h0, ?_, ?_, ?_⟩
      · rw [normSq₁_exchange, normSq₂_exchange, add_comm]
        exact hs
      · rw [normSq₂_exchange]
        norm_num
        linarith
      · rw [normSq₂_exchange]
        norm_num
        linarith
  ext x
  rw [hD]
  constructor
  · rintro ⟨⟨⟨u, w⟩, t⟩, ⟨⟨z, hz⟩, ht⟩, rfl⟩
    have hw : w = 1 := by
      have := congrArg Prod.snd hz
      simpa using this.symm
    subst hw
    change (bicollar ((u, 1), upperCollar t) : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧
      0 < (bicollar ((u, 1), upperCollar t) : EuclideanSpace ℝ (Fin 4)) 2 ∧
      9 / 13 ≤ normSq₂ (bicollar ((u, 1), upperCollar t) : EuclideanSpace ℝ (Fin 4)) ∧
      normSq₂ (bicollar ((u, 1), upperCollar t) : EuclideanSpace ℝ (Fin 4)) ≤ 4 / 5
    have hτ1 : 5 / 12 ≤ upperCollar t := by
      rw [← upperCollar_neg_log_seven_fifths]
      exact isReparam_upperCollar.strictMono.monotone ht.1
    have hτ2 : upperCollar t ≤ 3 / 4 := by
      rw [← upperCollar_log_three]
      exact isReparam_upperCollar.strictMono.monotone ht.2
    have hc : coord₂ (bicollar ((u, 1), upperCollar t) : EuclideanSpace ℝ (Fin 4)) =
        ((√(weight (upperCollar t)) : ℝ) : ℂ) := by
      rw [coord₂_bicollar]
      simp
    have hpos : 0 < √(weight (upperCollar t)) := Real.sqrt_pos.2 (weight_pos _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg Complex.im hc
      simpa [coord₂] using this
    · have := congrArg Complex.re hc
      have h0 : (bicollar ((u, 1), upperCollar t) : EuclideanSpace ℝ (Fin 4)) 2 =
          √(weight (upperCollar t)) := by simpa [coord₂] using this
      rw [h0]
      exact hpos
    · rw [normSq₂_bicollar, ← weight_five_twelfths]
      exact strictMono_weight.monotone hτ1
    · rw [normSq₂_bicollar, ← weight_three_quarters]
      exact strictMono_weight.monotone hτ2
  · rintro ⟨h1, h0, hlo, hhi⟩
    have hs := normSq_add x
    have hr : x ∈ range bicollar := by
      rw [range_bicollar]
      exact ⟨(normSq₁_pos_iff _).1 (by linarith), (normSq₂_pos_iff _).1 (by linarith)⟩
    obtain ⟨⟨⟨u, w⟩, τ⟩, hq⟩ := hr
    have hpos : 0 < √(weight τ) := Real.sqrt_pos.2 (weight_pos τ)
    have hc : coord₂ (x : EuclideanSpace ℝ (Fin 4)) = ((√(weight τ) : ℝ) : ℂ) * (w : ℂ) := by
      rw [← hq]
      exact coord₂_bicollar _
    have hre : (x : EuclideanSpace ℝ (Fin 4)) 2 = √(weight τ) * (w : ℂ).re := by
      have := congrArg Complex.re hc
      simpa [coord₂] using this
    have him : (x : EuclideanSpace ℝ (Fin 4)) 3 = √(weight τ) * (w : ℂ).im := by
      have := congrArg Complex.im hc
      simpa [coord₂] using this
    have hwim : (w : ℂ).im = 0 := by
      rw [h1] at him
      rcases mul_eq_zero.1 him.symm with h | h
      · exact absurd h hpos.ne'
      · exact h
    have hwre : 0 < (w : ℂ).re := by
      rw [hre] at h0
      exact (pos_iff_pos_of_mul_pos h0).1 hpos
    have hw : w = 1 := by
      apply Circle.ext
      have hn : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
        have := Circle.normSq_coe w
        rwa [Complex.normSq_apply] at this
      rw [hwim] at hn
      have hre1 : (w : ℂ).re = 1 := by nlinarith
      exact Complex.ext (by simpa using hre1) (by simpa using hwim)
    subst hw
    have hwt : weight τ = normSq₂ (x : EuclideanSpace ℝ (Fin 4)) := by
      rw [← hq]
      exact (normSq₂_bicollar ((u, 1), τ)).symm
    have hτ1 : 5 / 12 ≤ τ := by
      rw [← strictMono_weight.le_iff_le, weight_five_twelfths, hwt]
      exact hlo
    have hτ2 : τ ≤ 3 / 4 := by
      rw [← strictMono_weight.le_iff_le, weight_three_quarters, hwt]
      exact hhi
    obtain ⟨t, ht⟩ := exists_upperCollar_eq (t := τ) (by linarith) (by linarith)
    refine ⟨((u, 1), t), ⟨⟨u, by simp⟩, ?_, ?_⟩, ?_⟩
    · rw [← isReparam_upperCollar.strictMono.le_iff_le, upperCollar_neg_log_seven_fifths, ht]
      exact hτ1
    · rw [← isReparam_upperCollar.strictMono.le_iff_le, upperCollar_log_three, ht]
      exact hτ2
    · change bicollar ((u, 1), upperCollar t) = _
      rw [ht, hq]

variable {R : Type*} [CommRing R]

/-- **The longitude bounds a disc in the second solid torus.**  A framed link of the second
solid torus whose set of points is the band over the longitude of the torus between the heights
`-log (7/5)` and `log 3`, seen through the collar of the second solid torus, is a trivial framed
knot: its class in the skein module is `-(A² + A⁻²)` times the class of the empty link, for
every orientation of the solid torus. -/
theorem mk_upper_longitude (o : Manifold.Orientation (𝓡 3) upper) (A : Rˣ)
    {K : Skein.FramedLink (𝓡 3) upper}
    (hK : Subtype.val '' (K : Set upper) =
      (fun x : (Circle × Circle) × ℝ => bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
        (Skein.torusCurve 1 0 ×ˢ Icc (-Real.log (7 / 5)) (Real.log 3))) :
    Skein.SkeinModule.mk o R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Skein.SkeinModule.mk o R A ∅) := by
  refine Skein.SkeinModule.mk_tiltedBand_of_bijective o R A contMDiff_upperBall
    bijective_mfderiv_upperBall injective_upperBall.injOn 0 ?_
  have hK' : (K : Set upper) = upperBall '' Skein.standardAnnulus :=
    Subtype.val_injective.image_injective (hK.trans image_upperCollar_longitude)
  rw [hK', Skein.bandSet_comp upperBall fun _ : Fin 1 => Skein.tiltedBand 0,
    Skein.bandSet_tiltedBand_zero]

end Clifford

end WRT
