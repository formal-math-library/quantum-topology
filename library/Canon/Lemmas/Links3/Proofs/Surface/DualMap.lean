/-
Dual maps of a circle: the degrees follow from the changes of sign.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.CircleSwap
import Canon.Published3.Surface.DualMap

/-!
# Dual maps of a circle

The proof that knot Floer homology detects the genus uses maps to the circle that are dual to a
closed curve. They are the official ones. The degrees along transverse curves, which the proof keeps
with the map, follow from the changes of sign at the crossings.

## Main results

* `Published3.Links.DualMap.isDualMap_iff`
-/

open Filter Set Topology
open HeegaardFloer HeegaardFloer.ClassMaslov
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.GenusDetection
  FurtherProofs.RationalSurgery.HeegaardFloer.ClassMaslov
open scoped ComplexConjugate Manifold

namespace Published3.Links.DualMap

/-- The sign of a crossing is that of the area spanned by the two velocities. -/
theorem lineSign_mul_neg_iff {a b : ℂ} (h : (conj a * b).im ≠ 0) (x : ℝ) :
    ((lineSign a b : ℤ) : ℝ) * x < 0 ↔ (conj a * b).im * x < 0 := by
  rw [lineSign_eq]
  split_ifs with h₀
  · rw [Units.val_one, Int.cast_one, one_mul, ← neg_pos, ← neg_pos (a := _ * x), ← mul_neg,
      mul_pos_iff_of_pos_left h₀]
  · have h₁ := lt_of_le_of_ne (not_lt.1 h₀) h
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_zero,
      ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_left (neg_pos.2 h₁)]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Dual maps.** A map to the circle is dual to a closed curve in the sense of the proof exactly
when it is so in the official sense. -/
theorem isDualMap_iff {c : Circle → S} {u : C(S, Circle)} :
    IsDualMap c u ↔ IsPoincareDualMap c u := by
  constructor
  · refine fun h => ⟨h.eq_neg_one_iff, fun δ hδ s t hst htr => ?_⟩
    filter_upwards [h.sign_change δ hδ s _ hst htr t rfl] with θ hθ
    rw [mul_assoc] at hθ ⊢
    exact (lineSign_mul_neg_iff htr _).1 hθ
  · intro h
    have hs : ∀ (δ : C(Circle, S)),
        (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) →
        ∀ (a v : Circle), c a = δ v → (conj (velocity c a) * velocity δ v).im ≠ 0 →
          ∀ t, Circle.exp t = v → ∀ᶠ w in 𝓝[≠] t,
            ((lineSign (velocity c a) (velocity δ v) : ℤ) : ℝ) * (w - t) *
              (u (δ (Circle.exp w)) : ℂ).im < 0 := by
      rintro δ hδ a _ hav htr t rfl
      filter_upwards [h.im_change δ hδ a t hav htr] with θ hθ
      rw [mul_assoc] at hθ ⊢
      exact (lineSign_mul_neg_iff htr _).2 hθ
    refine ⟨h.eq_neg_one_iff, hs, fun δ hδ P σ hP hσ => ?_⟩
    rw [← Finset.sum_coe_sort P fun v => ((lineSign (velocity c (σ v)) (velocity δ v) : ℤˣ) : ℤ)]
    refine BDC.degree_eq_sum_of_crossings (fun v : P => (v : Circle)) Subtype.val_injective
      (fun w => ?_) (fun v => lineSign (velocity c (σ v)) (velocity δ v))
      (fun v t ht => ?_) fun v t ht => ?_
    · rw [ContinuousMap.comp_apply, h.eq_neg_one_iff, hP]
      exact ⟨fun h => ⟨⟨w, h⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩
    · filter_upwards [nhdsGT_le_nhdsNE t (hs δ hδ _ v (hσ v v.2).1 (hσ v v.2).2 t ht),
        self_mem_nhdsWithin] with θ hθ (h : t < θ)
      simp only [ContinuousMap.comp_apply]
      nlinarith [sub_pos.2 h]
    · filter_upwards [nhdsLT_le_nhdsNE t (hs δ hδ _ v (hσ v v.2).1 (hσ v v.2).2 t ht),
        self_mem_nhdsWithin] with θ hθ (h : θ < t)
      simp only [ContinuousMap.comp_apply]
      nlinarith [sub_pos.2 h]

end Published3.Links.DualMap
