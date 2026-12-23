import Canon.Lemmas.JonesDichotomy.Proj
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.PathModel

/-!
# The idempotents of the path model

At the loop value `δ` the square of a Temperley–Lieb generator is `δ` times the generator, so the
generator divided by `δ` is idempotent. In the path model at a generic loop value these idempotents
are the official matrices of the generators, divided by `δ`.

## Main results

* `Published3.Links.PathProjection.proj_eq_smul_generator`: the idempotent of a generator.
* `Published3.Links.PathProjection.proj_eq_zero`: it is zero when there is no such generator.
-/

open JonesRep.Generic

namespace Published3.Links.PathProjection

variable {K : Type*} [Field K] (δ : K) (r n ℓ : ℕ)

/-- **The idempotents of the path model.** The idempotent of a generator is the official matrix of
the generator divided by the loop value, when a minimum contributes the ratio of the weights on its
two sides and a maximum contributes `1`. -/
theorem proj_eq_smul_generator (i : Fin (n - 1)) :
    proj δ r n ℓ i = δ⁻¹ • Published3.PathModel.generator (fun z x => weight δ x / weight δ z)
      (fun _ _ => 1) r n ℓ i := by
  rw [proj_of_lt δ r n ℓ i.isLt, PathModel.tl_eq_generator]

/-- When there is no generator of a given number, the idempotent is zero. -/
theorem proj_eq_zero {i : ℕ} (h : n - 1 ≤ i) : proj δ r n ℓ i = 0 := by
  rw [proj, tlOrZero, dif_neg h.not_gt, smul_zero]

end Published3.Links.PathProjection
