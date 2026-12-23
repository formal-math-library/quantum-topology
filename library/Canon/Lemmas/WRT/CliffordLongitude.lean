/-
The longitude of the Clifford torus is a trivial framed knot of the 3-sphere.
-/
import Canon.Lemmas.WRT.CliffordSplitting

/-!
# The longitude of the Clifford torus in the 3-sphere

The curve `S¹ × {1}` of the Clifford torus is a longitude of the first solid torus
`|z₂| < |z₁|`: it runs once along its core.  In the 3-sphere it bounds a disc, a meridian disc of
the second solid torus: the band over this curve, pushed into the first solid torus by its
collar, is an annulus in the disc of the points whose second complex coordinate is a positive
number.  The coordinate ball of `Canon.Lemmas.WRT.CliffordSplitting` around a meridian disc,
with the two complex coordinates exchanged, carries the standard flat annulus onto this band.
So the band is a trivial framed knot of the 3-sphere: its class in the skein module of the
sphere is `-(A² + A⁻²)` times the class of the empty link.

## Main definitions and results

* `WRT.Clifford.exchange`: the exchange of the two complex coordinates of `ℝ⁴`.
* `WRT.Clifford.longitudeBall`: a coordinate ball of the 3-sphere around a meridian disc of the
  second solid torus, with `WRT.Clifford.image_collar_longitude`: it carries the standard flat
  annulus onto the band over the longitude.
* `WRT.Clifford.mk_longitude_sphere`: the class of this band in the skein module of the
  3-sphere.
-/

open scoped Manifold ContDiff
open Metric Module Set

noncomputable section

namespace WRT

namespace Clifford

/-- The Euclidean space `EuclideanSpace ℝ (Fin 4)` has dimension `3 + 1` over `ℝ`. -/
local instance finrank_euclideanSpace_four_fact :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### The exchange of the two complex coordinates -/

/-- The exchange of the two complex coordinates of `ℝ⁴`: the point `(z₁, z₂)` goes to
`(z₂, z₁)`. -/
def exchange (a : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[a 2, a 3, a 0, a 1]

/-- The exchange of the two complex coordinates is an involution. -/
theorem exchange_exchange (a : EuclideanSpace ℝ (Fin 4)) : exchange (exchange a) = a := by
  ext i
  fin_cases i <;> rfl

/-- The exchange of the two complex coordinates is smooth. -/
theorem contDiff_exchange : ContDiff ℝ ∞ exchange := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_euclidean.1 contDiff_id 2
  · exact contDiff_euclidean.1 contDiff_id 3
  · exact contDiff_euclidean.1 contDiff_id 0
  · exact contDiff_euclidean.1 contDiff_id 1

/-- The squared modulus of the first complex coordinate after the exchange. -/
theorem normSq₁_exchange (a : EuclideanSpace ℝ (Fin 4)) : normSq₁ (exchange a) = normSq₂ a :=
  rfl

/-- The squared modulus of the second complex coordinate after the exchange. -/
theorem normSq₂_exchange (a : EuclideanSpace ℝ (Fin 4)) : normSq₂ (exchange a) = normSq₁ a :=
  rfl

/-- The exchange of the two complex coordinates maps the unit sphere into itself. -/
theorem exchange_mem_sphere {a : EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    exchange a ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_iff_normSq] at ha ⊢
  rw [normSq₁_exchange, normSq₂_exchange, add_comm]
  exact ha

/-! ### A ball around a meridian disc of the second solid torus -/

/-- A coordinate ball of the 3-sphere around a meridian disc of the second solid torus: the
ball with parameters `7/27` and `32/27` around a meridian disc of the first solid torus, with the
two complex coordinates exchanged.  The plane `z = 0` of `ℝ³` goes into the disc of the points
whose second complex coordinate is a positive number, and the standard flat annulus goes onto
the part of this disc where the squared modulus of the first complex coordinate lies between
`9/13` and `4/5`. -/
def longitudeBall (p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨exchange (ballFun (7 / 27) (32 / 27) p),
    exchange_mem_sphere (ballFun_mem_sphere (by norm_num) (by norm_num) p)⟩

/-- The ball around the longitude disc, as a map into `ℝ⁴`. -/
theorem coe_longitudeBall (p : EuclideanSpace ℝ (Fin 3)) :
    (longitudeBall p : EuclideanSpace ℝ (Fin 4)) = exchange (ballFun (7 / 27) (32 / 27) p) :=
  rfl

/-- The ball around the longitude disc is smooth. -/
theorem contMDiff_longitudeBall :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ longitudeBall :=
  ContMDiff.codRestrict_sphere
    (contDiff_exchange.comp (contDiff_ballFun (by norm_num) (by norm_num))).contMDiff _

/-- The ball around the longitude disc is injective. -/
theorem injective_longitudeBall : Function.Injective longitudeBall := fun p p' h => by
  have h1 : exchange (ballFun (7 / 27) (32 / 27) p) = exchange (ballFun (7 / 27) (32 / 27) p') :=
    congrArg Subtype.val h
  have h2 := congrArg exchange h1
  rw [exchange_exchange, exchange_exchange] at h2
  exact injective_ballFun (k := 7 / 27) (m := 32 / 27) (by norm_num) (by norm_num) h2

/-- The differential of the ball around the longitude disc is invertible at every point. -/
theorem bijective_mfderiv_longitudeBall (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) longitudeBall p) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        ballInv (7 / 27) (32 / 27) (exchange (x : EuclideanSpace ℝ (Fin 4))))
      (longitudeBall p) := by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4)))
        (longitudeBall p) :=
      (contMDiff_coe_sphere (n := 3)).mdifferentiableAt hn
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun a : EuclideanSpace ℝ (Fin 4) => ballInv (7 / 27) (32 / 27) (exchange a))
        ((longitudeBall p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) := by
      have h3 : DifferentiableAt ℝ (ballInv (7 / 27) (32 / 27))
          (exchange ((longitudeBall p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) := by
        rw [coe_longitudeBall, exchange_exchange]
        exact differentiableAt_ballInv (by norm_num) (by norm_num) p
      exact (h3.comp _ (contDiff_exchange.differentiable (by simp) _)).mdifferentiableAt
    have h4 := MDifferentiableAt.comp (longitudeBall p) h2 h1
    exact h4
  exact QuantumRep.bijective_mfderiv_of_leftInverse (f := longitudeBall)
    (g := fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ballInv (7 / 27) (32 / 27) (exchange (x : EuclideanSpace ℝ (Fin 4))))
    (fun q => by
      show ballInv (7 / 27) (32 / 27) (exchange (exchange (ballFun (7 / 27) (32 / 27) q))) = q
      rw [exchange_exchange]
      exact ballInv_ballFun (by norm_num) (by norm_num) q) rfl
    (contMDiff_longitudeBall.mdifferentiableAt hn) hg

/-! ### The band over the longitude -/

/-- The band over the longitude of the torus between the heights `-log 3` and `log (7/5)`, seen
in the 3-sphere through the collar of the first solid torus, is the image of the standard flat
annulus under the ball around the longitude disc: an annulus in the disc of the points whose
second complex coordinate is a positive number. -/
theorem image_collar_longitude :
    (Subtype.val : lower → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ''
        (collar '' (Skein.torusCurve 1 0 ×ˢ Icc (-Real.log 3) (Real.log (7 / 5)))) =
      longitudeBall '' Skein.standardAnnulus := by
  have hD : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ longitudeBall '' Skein.standardAnnulus ↔
        (x : EuclideanSpace ℝ (Fin 4)) 3 = 0 ∧ 0 < (x : EuclideanSpace ℝ (Fin 4)) 2 ∧
          1 / 5 ≤ normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ∧
          normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ≤ 4 / 13 := by
    intro x
    have himg := image_ballFun_standardAnnulus (k := 7 / 27) (m := 32 / 27) (by norm_num)
      (by norm_num)
    have hx : x ∈ longitudeBall '' Skein.standardAnnulus ↔
        exchange (x : EuclideanSpace ℝ (Fin 4)) ∈
          ballFun (7 / 27) (32 / 27) '' Skein.standardAnnulus := by
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, (exchange_exchange _).symm⟩
      · rintro ⟨p, hp, hpx⟩
        refine ⟨p, hp, Subtype.ext ?_⟩
        rw [coe_longitudeBall, hpx, exchange_exchange]
    rw [hx, himg]
    have hs := normSq_add x
    constructor
    · rintro ⟨h1, h0, -, hlo, hhi⟩
      rw [normSq₂_exchange] at hlo hhi
      exact ⟨h1, h0, by norm_num at hlo; linarith, by norm_num at hhi; linarith⟩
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
  · rintro ⟨_, ⟨⟨⟨u, w⟩, t⟩, ⟨⟨z, hz⟩, ht⟩, rfl⟩, rfl⟩
    have hw : w = 1 := by
      have := congrArg Prod.snd hz
      simpa using this.symm
    subst hw
    have hτ1 : -3 / 4 ≤ lowerCollar t := by
      rw [← lowerCollar_neg_log_three]
      exact isReparam_lowerCollar.strictMono.monotone ht.1
    have hτ2 : lowerCollar t ≤ -5 / 12 := by
      rw [← lowerCollar_log_seven_fifths]
      exact isReparam_lowerCollar.strictMono.monotone ht.2
    have hc : coord₂ (bicollar ((u, 1), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) =
        ((√(weight (lowerCollar t)) : ℝ) : ℂ) := by
      rw [coord₂_bicollar]
      simp
    have hpos : 0 < √(weight (lowerCollar t)) := Real.sqrt_pos.2 (weight_pos _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg Complex.im hc
      change (bicollar ((u, 1), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) 3 = 0
      simpa [coord₂] using this
    · have := congrArg Complex.re hc
      have h0 : (bicollar ((u, 1), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) 2 =
          √(weight (lowerCollar t)) := by simpa [coord₂] using this
      change 0 < (bicollar ((u, 1), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) 2
      rw [h0]
      exact hpos
    · change 1 / 5 ≤ normSq₂ (bicollar ((u, 1), lowerCollar t) : EuclideanSpace ℝ (Fin 4))
      rw [normSq₂_bicollar, ← weight_neg_three_quarters]
      exact strictMono_weight.monotone hτ1
    · change normSq₂ (bicollar ((u, 1), lowerCollar t) : EuclideanSpace ℝ (Fin 4)) ≤ 4 / 13
      rw [normSq₂_bicollar, ← weight_neg_five_twelfths]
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
    have hτ1 : -3 / 4 ≤ τ := by
      rw [← strictMono_weight.le_iff_le, weight_neg_three_quarters, hwt]
      exact hlo
    have hτ2 : τ ≤ -5 / 12 := by
      rw [← strictMono_weight.le_iff_le, weight_neg_five_twelfths, hwt]
      exact hhi
    obtain ⟨t, ht⟩ := exists_lowerCollar_eq (t := τ) (by linarith) (by linarith)
    refine ⟨collar ((u, 1), t), ⟨((u, 1), t), ⟨⟨u, by simp⟩, ?_, ?_⟩, rfl⟩, ?_⟩
    · rw [← isReparam_lowerCollar.strictMono.le_iff_le, lowerCollar_neg_log_three, ht]
      exact hτ1
    · rw [← isReparam_lowerCollar.strictMono.le_iff_le, lowerCollar_log_seven_fifths, ht]
      exact hτ2
    · change bicollar ((u, 1), lowerCollar t) = _
      rw [ht, hq]

variable {R : Type*} [CommRing R]

/-- **The longitude bounds a disc in the 3-sphere.**  A framed link of the 3-sphere whose set
of points is the band over the longitude of the torus between the heights `-log 3` and
`log (7/5)`, seen through the collar of the first solid torus, is a trivial framed knot: its
class in the skein module of the sphere is `-(A² + A⁻²)` times the class of the empty link, for
every orientation of the sphere. -/
theorem mk_longitude_sphere
    (oN : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : Rˣ)
    {K : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Subtype.val ''
        (collar '' (Skein.torusCurve 1 0 ×ˢ Icc (-Real.log 3) (Real.log (7 / 5))))) :
    Skein.SkeinModule.mk oN R A K =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Skein.SkeinModule.mk oN R A ∅) := by
  refine Skein.SkeinModule.mk_tiltedBand_of_bijective oN R A contMDiff_longitudeBall
    bijective_mfderiv_longitudeBall injective_longitudeBall.injOn 0 ?_
  rw [hK, image_collar_longitude, Skein.bandSet_comp longitudeBall fun _ : Fin 1 =>
    Skein.tiltedBand 0, Skein.bandSet_tiltedBand_zero]

end Clifford

end WRT
