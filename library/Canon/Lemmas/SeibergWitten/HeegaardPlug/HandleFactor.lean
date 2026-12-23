/-
A function on the neck of a handle that separates a line from the other side of the axis.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# A function of the angle in a handle

In the neck of a handle we define a smooth function of the angle and of the distance from the axis.
It is zero near a given line, and one on the other side of the axis.

## Main result

* `SeibergWitten.HeegaardPlug.Handle.exists_factor`
-/

open Complex Filter Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **A function of the angle in the neck of a handle.** It is zero near the line `ℓ`, and one near
the line on the other side of the axis. -/
theorem Handle.exists_factor {w d : ℝ} (H : Handle w d) (hw : 0 < w) (hd : 2 < d) {h : ℝ}
    (hh : 0 < h) {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ ∞ ℓ) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f ∧ (∀ p, f p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, H.radius d ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * h ≤ |p 2| → f p = 0) ∧
      ∀ t ∈ Icc 1 (d - 1), (∀ᶠ p in 𝓝 (neckPoint w H.radius (ℓ t, t)), f p = 0) ∧
        (∀ᶠ p in 𝓝 (neckPoint w H.radius (ℓ t + (w / 2 : ℝ), t)), f p = 1) ∧
        ∀ z, |neckPoint w H.radius (z, t) 2| ≤ h → f (neckPoint w H.radius (z, t)) =
          Real.smoothTransition (1 / 2 - Real.cos (2 * π * (z.re - ℓ t) / w)) := by
  obtain ⟨T, hTa, hTb, hT⟩ := exists_neckTime hw H.contDiff_radius H.deriv_radius_pos
    (H.radius_pos le_rfl) (by linarith : 0 < d)
  let q : ℝ → ℝ := Real.smoothTransition
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  let G (p : ℝ × ℝ × ℝ) : ℝ :=
    q p.2.2 * q (d - p.2.2) * (1 / 2 - Real.cos (2 * π * (p.2.1 - ℓ p.2.2) / w))
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hG : ContDiff ℝ ∞ G := ((hq.comp ht).mul (hq.comp (contDiff_const.sub ht))).mul
    (contDiff_const.sub (((contDiff_const.mul
      ((contDiff_fst.comp contDiff_snd).sub (hℓ.comp ht))).div_const w).cos))
  obtain ⟨h1, h2⟩ := hT hG (fun s x t => by
    have h1 : 2 * π * (x + w - ℓ t) / w = 2 * π * (x - ℓ t) / w + 2 * π := by
      field_simp
      ring
    simp only [G, h1, Real.cos_add_two_pi])
    (fun s x t ht => by simp [G, q, Real.smoothTransition.zero_of_nonpos ht]) fun s x t ht => by
      simp [G, q, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)]
  let k : ContDiffBump (0 : ℝ) := ⟨h, 2 * h, hh, by linarith⟩
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_euclidean.1 contDiff_id i
  let u (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    G (0, w * (arg ⟨p 0, p 1⟩ / (2 * π)), T ‖(⟨p 0, p 1⟩ : ℂ)‖)
  have hu : ContDiff ℝ ∞ u := h1.comp (contDiff_const.prodMk
    (equivRealProdCLM.symm.contDiff.comp ((hc 0).prodMk (hc 1))))
  have hut (t : ℝ) (ht : t ∈ Icc 1 (d - 1)) (z : ℂ) : u (neckPoint w H.radius (z, t)) =
      1 / 2 - Real.cos (2 * π * (z.re - ℓ t) / w) := by
    refine (h2 0 z.re t (H.radius_pos (by linarith [ht.1])) ⟨neckPoint w H.radius (z, t) 0,
      neckPoint w H.radius (z, t) 1⟩ rfl).trans ?_
    simp only [G, q, Real.smoothTransition.one_of_one_le ht.1,
      Real.smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ d - t), one_mul]
  have hk {p : EuclideanSpace ℝ (Fin 3)} (hp : |p 2| ≤ h) : k (p 2) = 1 :=
    k.one_of_mem_closedBall (by simpa [Real.dist_eq] using hp)
  refine ⟨fun p => k (p 2) * q (u p), (k.contDiff.comp (hc 2)).mul (hq.comp hu), fun p =>
    ⟨mul_nonneg k.nonneg (Real.smoothTransition.nonneg _),
      mul_le_one₀ k.le_one (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩,
    fun p hp => ?_, fun t ht => ⟨?_, ?_, fun z hz => by simp only [hk hz, one_mul, hut t ht]; rfl⟩⟩
  · obtain hp | hp := hp
    · simp [u, G, q, hTb _ (hp.trans_eq (norm_eq_sqrt_sq_add_sq ⟨p 0, p 1⟩).symm)]
    · simp [k.zero_of_le_dist (by simpa [Real.dist_eq] using hp)]
  · filter_upwards [hu.continuous.continuousAt.eventually_lt_const
      (show u (neckPoint w H.radius (ℓ t, t)) < 0 by rw [hut t ht]; norm_num)] with p hp
    simp [q, Real.smoothTransition.zero_of_nonpos hp.le]
  · have h3 : 2 * π * (w / 2) / w = π := by field_simp
    filter_upwards [hu.continuous.continuousAt.eventually_const_lt
      (show 1 < u (neckPoint w H.radius (ℓ t + (w / 2 : ℝ), t)) by
        rw [hut t ht, add_re, ofReal_re, ofReal_re, add_sub_cancel_left, h3]; norm_num),
      ((hc 2).continuous.abs.continuousAt).eventually_lt_const
        (show |neckPoint w H.radius (ℓ t + (w / 2 : ℝ), t) 2| < h by
          simpa [neckPoint, spacePoint] using hh)] with p hp hp2
    simp [hk hp2.le, q, Real.smoothTransition.one_of_one_le hp.le]

end SeibergWitten.HeegaardPlug
