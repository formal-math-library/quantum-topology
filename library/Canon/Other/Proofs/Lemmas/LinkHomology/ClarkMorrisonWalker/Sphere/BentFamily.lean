import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentShadow
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events

/-!
# Moving bent arcs

A moving angle and bend give a moving link, whose projections are those of the bent arcs. The
opposite angles give the same moving projection.

## Main definitions

* `Link.FarArc.bentFamily`.

## Main results

* `Link.FarArc.link_bentFamily`, `Link.FarArc.bentFamily_neg_plane`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

namespace Link.FarArc

variable {L : Link} (F : L.FarArc) {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ}

/-- The moving link of a moving angle and bend. -/
def bentFamily (hθ : ContDiff ℝ ∞ θ) (hd : ContDiff ℝ ∞ (uncurry d))
    (hf : ∀ s, F.Fits (θ s) (d s)) : CurveFamily where
  numComponents := L.numComponents
  plane i z := (F.bentCurve (θ z.1) (d z.1) i z.2 0, F.bentCurve (θ z.1) (d z.1) i z.2 1)
  height i z := F.bentCurve (θ z.1) (d z.1) i z.2 2
  contDiff_plane i := (contDiff_euclidean.1 (F.contDiff_bentCurve hθ hd i) 0).prodMk
    (contDiff_euclidean.1 (F.contDiff_bentCurve hθ hd i) 1)
  contDiff_height i := contDiff_euclidean.1 (F.contDiff_bentCurve hθ hd i) 2
  periodic_plane i τ t := by rw [F.periodic_bentCurve _ _ i t]
  periodic_height i τ t := by rw [F.periodic_bentCurve _ _ i t]
  injective τ _ i j s t hp hh := F.bentCurve_eq_imp (hf τ) i j s t (by
    obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hp
    ext l
    fin_cases l
    exacts [h₀, h₁, hh])
  immersed τ _ i t := by
    by_contra h
    simp only [not_or, not_not] at h
    have hc := ((F.bentLink (θ τ) (d τ) (hd.comp (contDiff_const.prodMk contDiff_id))
      (hf τ)).smooth i).differentiable (by simp) t
    have hcl : ∀ l, HasDerivAt (fun s => F.bentCurve (θ τ) (d τ) i s l)
        (deriv (F.bentCurve (θ τ) (d τ) i) t l) t := fun l =>
      (EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt
    have hp := (hasDerivAt_param (((contDiff_euclidean.1 (F.contDiff_bentCurve hθ hd i) 0).prodMk
      (contDiff_euclidean.1 (F.contDiff_bentCurve hθ hd i) 1)).differentiable (by simp) (τ, t)))
    have hh := hasDerivAt_param
      ((contDiff_euclidean.1 (F.contDiff_bentCurve hθ hd i) 2).differentiable (by simp) (τ, t))
    rw [h.1] at hp
    rw [h.2] at hh
    obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 (((hcl 0).prodMk (hcl 1)).unique hp)
    refine F.deriv_bentCurve_ne_zero
      ((hd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) (hf τ) i t ?_
    ext l
    fin_cases l
    exacts [e₀, e₁, (hcl 2).unique hh]

variable (hθ : ContDiff ℝ ∞ θ) (hd : ContDiff ℝ ∞ (uncurry d))
  (hf : ∀ s, F.Fits (θ s) (d s))

/-- The stages of the moving link are the bent arcs. -/
theorem link_bentFamily {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (F.bentFamily hθ hd hf).link hτ =
      F.bentLink (θ τ) (d τ) (hd.comp (contDiff_const.prodMk contDiff_id)) (hf τ) := by
  simp only [CurveFamily.link, bentFamily, bentLink]
  congr 1
  funext i t
  ext l
  fin_cases l <;> simp

/-- Opposite angles move the projection in the same way. -/
theorem bentFamily_neg_plane (hf' : ∀ s, F.Fits (-θ s) (d s)) :
    (F.bentFamily (θ := fun s => -θ s) hθ.neg hd hf').plane = (F.bentFamily hθ hd hf).plane := by
  funext i z
  exact Prod.ext (F.bentCurve_neg_apply_zero _ _ i z.2).1 (F.bentCurve_neg_apply_zero _ _ i z.2).2

end Link.FarArc

end Canon

end
