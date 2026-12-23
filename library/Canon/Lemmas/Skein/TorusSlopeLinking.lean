/-
The total self-linking numbers of the images in `ℝ³` of the vertical bands over the slope curves
of the torus.
-/
import Canon.Lemmas.Skein.TorusTwistLinking
import Canon.Lemmas.Analysis.GaussLinking.TorusSlope

/-!
# Vertical bands over the slope curves of the torus, seen in `ℝ³`

The embedding `Skein.TorusChart.thickTorusEmbedding` of the thickened torus into `ℝ³` carries the
vertical band of heights `[-1, 1]` over the slope-`(p, q)` curve of the torus to a band whose two
edges are slope-`(p, q)` curves on nested tori of revolution, which wind `pq` times around each
other.  So for coprime `p` and `q` a framed link of `ℝ³` with this underlying set has total
self-linking number `pq` modulo `4` (`Skein.selfLinking_of_coe_eq_torusCurve`).

The slope-`(k, 1)` curve is the image of the longitude under the `k`-th power of the Dehn twist
`(z, w) ↦ (z * w, w)`: the powers of the Dehn twist give the longitude band the total
self-linking numbers `k` modulo `4` (`Skein.selfLinking_of_coe_eq_slope`).
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

open GaussLinking TorusChart

/-- The framing integral of the band over the slope-`(p, q)` curve of the torus is `4πpq`. -/
theorem framingIntegral_torusBand (p q : ℤ) :
    framingIntegral (fun _ : Fin 1 => torusBand p q) = 4 * Real.pi * ((p * q : ℤ) : ℝ) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have e : ∀ t, edgeCurve (fun _ : Fin 1 => torusBand p q) 0 t =
      fun s => torusPoint (radius t) (p * (2 * Real.pi * s)) (q * (2 * Real.pi * s)) := fun t => by
    funext s
    rw [edgeCurve_torusBand]
  have h := gaussLinking_comp_mul_left hpi (2 * Real.pi)
    (fun u => torusPoint (radius 1) (p * u) (q * u))
    (fun u => torusPoint (radius (-1)) (p * u) (q * u))
  rw [div_self hpi, gaussLinking_torusPoint_slope p q (radius_pos (-1)).le
    radius_neg_one_lt_radius_one (radius_lt_four 1)] at h
  simp [framingIntegral, e, h]
  ring

variable {N : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- **The band over the slope-`(p, q)` curve has total self-linking number `pq`.**  For coprime
integers `p` and `q`, a framed link of `ℝ³` whose underlying set is the image of the vertical
band over the slope-`(p, q)` curve of the torus has total self-linking number `pq` modulo `4`. -/
theorem selfLinking_of_coe_eq_torusCurve {p q : ℤ} (hpq : IsCoprime p q)
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) =
      thickTorusEmbedding '' (torusCurve p q ×ˢ Icc (-1 : ℝ) 1)) :
    N.selfLinking = ((p * q : ℤ) : ZMod 4) := by
  have hb := isBandFamily_torusBand hpq
  have hN' := hN.trans (bandSet_torusBand p q).symm
  rw [N.selfLinking_eq_framing hb hN',
    N.framing_eq_of_framingIntegral_eq hb hN' (framingIntegral_torusBand p q)]

/-- **The `k` times twisted longitude band has total self-linking number `k`.**  A framed link of
`ℝ³` whose underlying set is the image of the vertical band over the slope-`(k, 1)` curve of the
torus has total self-linking number `k` modulo `4`. -/
theorem selfLinking_of_coe_eq_slope {k : ℕ}
    (hN : (N : Set (EuclideanSpace ℝ (Fin 3))) =
      thickTorusEmbedding '' (torusCurve k 1 ×ˢ Icc (-1 : ℝ) 1)) :
    N.selfLinking = (k : ZMod 4) := by
  rw [selfLinking_of_coe_eq_torusCurve isCoprime_one_right hN]
  simp

end Skein
