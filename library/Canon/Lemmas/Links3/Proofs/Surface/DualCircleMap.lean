/-
Maps to the circle dual to a closed curve, as the proof that Floer homology detects the genus has
them.
-/
import Canon.Lemmas.KnotFloer.GenusDetection.Proofs.CircleSwap
import Canon.Published3.Surface.DualMap

/-!
# Dual maps of a closed curve

The proof keeps with a dual map the degrees along transverse curves.  They follow from the change of
sign at the crossings, so its dual maps are the official ones.

## Main results

* `Published3.Links.DualCircleMap.isDualMap_iff`
-/

open Filter Set Topology HeegaardFloer HeegaardFloer.ClassMaslov
open scoped ComplexConjugate ContDiff Manifold

namespace Published3.Links.DualCircleMap

/-- The sign of a crossing is that of the area spanned by the two velocities. -/
theorem lineSign_mul_neg_iff {a b : ℂ} (h : (conj a * b).im ≠ 0) (x : ℝ) :
    ((lineSign a b : ℤ) : ℝ) * x < 0 ↔ (conj a * b).im * x < 0 := by
  rw [lineSign_eq]
  split_ifs with h₀
  · rw [Units.val_one, Int.cast_one, one_mul]
    exact ⟨fun hx => mul_neg_of_pos_of_neg h₀ hx, fun hx => (pos_iff_neg_of_mul_neg hx).1 h₀⟩
  · have h₁ := lt_of_le_of_ne (not_lt.1 h₀) h
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_zero]
    exact ⟨fun hx => mul_neg_of_neg_of_pos h₁ hx, fun hx => (neg_iff_pos_of_mul_neg hx).1 h₁⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {c : Circle → S}
  {u : C(S, Circle)}

/-- A dual map passes through `-1` at a crossing as the sign of the crossing says. -/
theorem sign_change (h : IsPoincareDualMap c u) (δ : C(Circle, S))
    (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => δ (Circle.exp θ)) (a v : Circle)
    (hav : c a = δ v) (hne : (conj (velocity c a) * velocity δ v).im ≠ 0) (t : ℝ)
    (ht : Circle.exp t = v) : ∀ᶠ w in 𝓝[≠] t,
      ((lineSign (velocity c a) (velocity δ v) : ℤ) : ℝ) * (w - t) *
        (u (δ (Circle.exp w)) : ℂ).im < 0 := by
  subst ht
  filter_upwards [h.im_change δ hδ a t hav hne] with θ hθ
  rw [mul_assoc] at hθ ⊢
  exact (lineSign_mul_neg_iff hne _).2 hθ

/-- **The dual maps of the proof are the official dual maps**: the degree along transverse curves
is determined by the local condition. -/
theorem isDualMap_iff : FloerAnalysis.GenusDetection.IsDualMap c u ↔ IsPoincareDualMap c u := by
  refine ⟨fun h => ⟨h.eq_neg_one_iff, fun δ hδ s t hst htr => ?_⟩,
    fun h => ⟨h.eq_neg_one_iff, sign_change h, fun δ hδ P σ hP hσ => ?_⟩⟩
  · filter_upwards [h.sign_change δ hδ s _ hst htr t rfl] with θ hθ
    rw [mul_assoc] at hθ ⊢
    exact (lineSign_mul_neg_iff htr _).1 hθ
  · classical
    have key (v : P) (t : ℝ) (ht : Circle.exp t = v) :=
      sign_change h δ hδ (σ v) v (hσ v v.2).1 (hσ v v.2).2 t ht
    rw [← Finset.sum_coe_sort P fun v => (lineSign (velocity c (σ v)) (velocity δ v) : ℤ)]
    refine FloerAnalysis.BDC.degree_eq_sum_of_crossings (fun v : P => (v : Circle))
      Subtype.val_injective (fun w => ?_)
      (fun v => lineSign (velocity c (σ v)) (velocity δ v)) (fun v t ht => ?_) fun v t ht => ?_
    · rw [ContinuousMap.comp_apply, h.eq_neg_one_iff, hP]
      exact ⟨fun hw => ⟨⟨w, hw⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩
    · filter_upwards [nhdsGT_le_nhdsNE t (key v t ht), self_mem_nhdsWithin] with w hw (hw' : t < w)
      rw [mul_right_comm] at hw
      exact (neg_iff_pos_of_mul_neg hw).2 (sub_pos.2 hw')
    · filter_upwards [nhdsLT_le_nhdsNE t (key v t ht), self_mem_nhdsWithin] with w hw (hw' : w < t)
      rw [mul_right_comm] at hw
      exact (pos_iff_neg_of_mul_neg hw).2 (sub_neg.2 hw')

end Published3.Links.DualCircleMap
