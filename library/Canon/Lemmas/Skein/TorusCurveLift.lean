/-
Simple closed curves of the torus lift to the plane, in the coordinates of an integer frame.
-/
import Canon.Lemmas.Skein.PlanarLift
import Canon.Lemmas.Skein.TorusFrameCover
import Canon.Lemmas.Surface.TorusLinkLift

/-!
# Lifting the components of a link of the torus

A component of a link of the torus `Circle × Circle` is a smooth simple closed curve.  It lifts
to the plane, and its lift advances in one turn by an integer vector, the class of the curve;
this class is zero or primitive (`Knot.Link.exists_torus_lift`).  In the coordinates of an
integer frame of determinant `1` whose first vector is the class (any frame, if the class is
zero) the lift advances by `(1, 0)`, respectively closes up.

## Main results

* `Skein.isPlanarLift_frame`: the coordinates of a lifted curve in an integer frame of
  determinant `1` form a `Skein.IsPlanarLift`, if the period of the lift is a multiple of the
  first vector of the frame.
* `Skein.frameCover_image_bandSet_liftBand`: the covering of the thickened torus in the
  coordinates of the frame maps the upright band over the lift onto the product of the component
  with the segment of heights `[-1, 1]`.
* `Skein.exists_isPlanarLift_component`: the lift, with the frame, as a `Skein.IsPlanarLift`
  whose upright band covers the upright band over the component.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- **The coordinates of a lifted curve in an integer frame.**  Let `c` be a smooth curve of the
plane with nowhere vanishing velocity which advances by the integer vector `(p, q)` in one turn
and is injective modulo `ℤ²` on a period, and let `(P, Q)`, `(R, S)` be an integer frame of
determinant `1` with `(p, q) = d (P, Q)`.  Then the coordinates `x = S c₁ - R c₂` and
`y = -Q c₁ + P c₂` of `c` in the frame, for which `c = x (P, Q) + y (R, S)`, are the coordinates
of a lifted curve advancing by `(d, 0)`. -/
theorem isPlanarLift_frame {c : ℝ → ℝ × ℝ} {p q P Q R S d : ℤ} (hc : ContDiff ℝ ∞ c)
    (hper : ∀ s, c (s + 1) = c s + ((p : ℝ), (q : ℝ))) (hder : ∀ s, deriv c s ≠ 0)
    (hinj : ∀ s s' (a b : ℤ), c s' = c s + ((a : ℝ), (b : ℝ)) → ∃ k : ℤ, s' = s + k)
    (hdet : P * S - Q * R = 1) (hp : p = d * P) (hq : q = d * Q) :
    IsPlanarLift (fun s => S * (c s).1 - R * (c s).2) (fun s => -(Q * (c s).1) + P * (c s).2)
      d := by
  have hdetR : (P : ℝ) * S - Q * R = 1 := by exact_mod_cast hdet
  have hpR : (p : ℝ) = d * P := by exact_mod_cast hp
  have hqR : (q : ℝ) = d * Q := by exact_mod_cast hq
  have h1 : ContDiff ℝ ∞ fun s => (c s).1 := hc.fst
  have h2 : ContDiff ℝ ∞ fun s => (c s).2 := hc.snd
  have hx : ContDiff ℝ ∞ fun s => (S : ℝ) * (c s).1 - R * (c s).2 := by fun_prop
  have hy : ContDiff ℝ ∞ fun s => -((Q : ℝ) * (c s).1) + P * (c s).2 := by fun_prop
  refine ⟨hx, hy, fun s => ?_, fun s => ?_, fun s => ?_, fun s s' ⟨m, n, hm, hn⟩ => ?_⟩
  · simp only [hper, Prod.fst_add, Prod.snd_add, hpR, hqR]
    linear_combination (d : ℝ) * hdetR
  · simp only [hper, Prod.fst_add, Prod.snd_add, hpR, hqR]
    ring
  · by_contra h
    rw [not_or, not_not, not_not] at h
    apply hder s
    have hdx := (hx.differentiable (by simp) s).hasDerivAt
    have hdy := (hy.differentiable (by simp) s).hasDerivAt
    rw [h.1] at hdx
    rw [h.2] at hdy
    have hc' : c = fun s => (((S : ℝ) * (c s).1 - R * (c s).2) * P +
        (-((Q : ℝ) * (c s).1) + P * (c s).2) * R,
        ((S : ℝ) * (c s).1 - R * (c s).2) * Q + (-((Q : ℝ) * (c s).1) + P * (c s).2) * S) := by
      funext s
      ext
      · linear_combination -(c s).1 * hdetR
      · linear_combination -(c s).2 * hdetR
    have h3 : HasDerivAt c ((0 * P + 0 * R, 0 * Q + 0 * S) : ℝ × ℝ) s := by
      rw [hc']
      exact ((hdx.mul_const (P : ℝ)).add (hdy.mul_const (R : ℝ))).prodMk
        ((hdx.mul_const (Q : ℝ)).add (hdy.mul_const (S : ℝ)))
    rw [h3.deriv]
    ext <;> simp
  · obtain ⟨k, hk⟩ := hinj s' s (m * P + n * R) (m * Q + n * S) (by
      ext
      · simp only [Prod.fst_add]
        push_cast
        linear_combination -((c s).1 - (c s').1) * hdetR + (P : ℝ) * hm + (R : ℝ) * hn
      · simp only [Prod.snd_add]
        push_cast
        linear_combination -((c s).2 - (c s').2) * hdetR + (Q : ℝ) * hm + (S : ℝ) * hn)
    exact ⟨-k, by push_cast; linarith⟩

/-- **The band over the lift covers the band over the component.**  If the curve `c` of the
plane lifts the `i`-th component of a link `K` of the torus through the covering
`(a, b) ↦ (exp (2πi a), exp (2πi b))`, then for an integer frame `(P, Q)`, `(R, S)` of
determinant `1` the covering of the thickened torus in the coordinates of the frame maps the
upright band over the curve of coordinates `x = S c₁ - R c₂`, `y = -Q c₁ + P c₂` onto the
product of the component with the segment of heights `[-1, 1]`. -/
theorem frameCover_image_bandSet_liftBand {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) (i : Fin n) {c : ℝ → ℝ × ℝ}
    (hK : ∀ s, (Circle.exp (2 * Real.pi * (c s).1), Circle.exp (2 * Real.pi * (c s).2)) =
      K i (2 * Real.pi * s)) {P Q R S : ℤ} (hdet : P * S - Q * R = 1) :
    frameCover ((P : ℝ), (Q : ℝ)) ((R : ℝ), (S : ℝ)) '' bandSet
        ![liftBand (fun s => S * (c s).1 - R * (c s).2)
          (fun s => -(Q * (c s).1) + P * (c s).2)] =
      range (K i) ×ˢ Icc (-1 : ℝ) 1 := by
  have hdetR : (P : ℝ) * S - Q * R = 1 := by exact_mod_cast hdet
  have key : ∀ s t : ℝ, frameCover ((P : ℝ), (Q : ℝ)) ((R : ℝ), (S : ℝ))
      (liftBand (fun s => S * (c s).1 - R * (c s).2)
        (fun s => -(Q * (c s).1) + P * (c s).2) (s, t)) = (K i (2 * Real.pi * s), t) := by
    intro s t
    rw [frameCover_apply, ← hK]
    have h0 : liftBand (fun s => S * (c s).1 - R * (c s).2)
        (fun s => -(Q * (c s).1) + P * (c s).2) (s, t) 0 = S * (c s).1 - R * (c s).2 := rfl
    have h1 : liftBand (fun s => S * (c s).1 - R * (c s).2)
        (fun s => -(Q * (c s).1) + P * (c s).2) (s, t) 1 = -(Q * (c s).1) + P * (c s).2 := rfl
    have h2 : liftBand (fun s => S * (c s).1 - R * (c s).2)
        (fun s => -(Q * (c s).1) + P * (c s).2) (s, t) 2 = t := rfl
    rw [h0, h1, h2]
    congr 3
    · linear_combination (2 * Real.pi * (c s).1) * hdetR
    · linear_combination (2 * Real.pi * (c s).2) * hdetR
  ext z
  constructor
  · rintro ⟨v, ⟨j, s, t, ht, rfl⟩, rfl⟩
    rw [Matrix.cons_val_fin_one, key]
    exact ⟨⟨_, rfl⟩, abs_le.1 ht⟩
  · rintro ⟨⟨τ, hτ⟩, ht⟩
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    refine ⟨_, ⟨0, τ / (2 * Real.pi), z.2, abs_le.2 ht, rfl⟩, ?_⟩
    rw [Matrix.cons_val_fin_one, key, mul_div_cancel₀ _ hpi, hτ]

/-- **Lifting a component of a link of the torus.**  For every component of a link of the torus
`Circle × Circle` there are an integer frame `(p, q)`, `(r, s)` of determinant `1` and a lifted
curve `s ↦ (x s, y s)` in the coordinates of this frame which closes up (`d = 0`) or advances by
the first vector of the frame (`d = 1`), such that the covering of the thickened torus in these
coordinates maps the upright band over the lift onto the product of the component with the
segment of heights `[-1, 1]`. -/
theorem exists_isPlanarLift_component {n : ℕ}
    (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) n) (i : Fin n) :
    ∃ (p q r s d : ℤ) (x y : ℝ → ℝ), p * s - q * r = 1 ∧ (d = 0 ∨ d = 1) ∧ IsPlanarLift x y d ∧
      frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) '' bandSet ![liftBand x y] =
        range (K i) ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨c, p, q, hc, hK, hper, hder, hinj, hpq⟩ := K.exists_torus_lift i
  rcases hpq with ⟨hp, hq⟩ | ⟨u, v, huv⟩
  · exact ⟨1, 0, 0, 1, 0, _, _, by norm_num, Or.inl rfl,
      isPlanarLift_frame hc hper hder hinj (P := 1) (Q := 0) (R := 0) (S := 1) (by norm_num)
        (by simp [hp]) (by simp [hq]),
      frameCover_image_bandSet_liftBand K i hK (by norm_num)⟩
  · exact ⟨p, q, -v, u, 1, _, _, by linear_combination huv, Or.inr rfl,
      isPlanarLift_frame hc hper hder hinj (R := -v) (S := u) (by linear_combination huv)
        (by simp) (by simp),
      frameCover_image_bandSet_liftBand K i hK (by linear_combination huv)⟩

end Skein
