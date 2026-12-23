/-
The Laplacians of the two parts of the spinor of a monopole on the twisted solid torus.
-/
import Canon.Lemmas.SeibergWitten.SolidTorus.Equations

/-!
# The two Laplacians on the twisted solid torus

At a point let `d k`, `b k` be the derivatives of the spinor and of the gauge field along `e k`,
`S l k` that of `d k` along `e l` and `G l k` that of the spin coefficient `c k`.  On a monopole of
the perturbation `r + K` the two equations for `|β|²` and `|α|²` follow by applying the Dirac
operator twice; `∑ₖ e k (e k u)` differs from the Laplacian of `u` by `g₁ e 1 u + g₂ e 2 u`.

## Main results

* `SeibergWitten.SolidTorus.torus_laplacians`: the identities.
-/

open scoped Quaternion
open Quaternion

noncomputable section

namespace SeibergWitten.SolidTorus

variable {r K s g₁ g₂ : ℝ} {p : ℍ[ℝ]} {a : Fin 3 → ℝ} {d : Fin 3 → ℍ[ℝ]}
  {b G : Fin 3 → Fin 3 → ℝ} {S : Fin 3 → Fin 3 → ℍ[ℝ]}

/-- Half the sums of the second derivatives of `|β|²` and of `|α|²` on a monopole. -/
theorem torus_laplacians (hS01 : S 0 1 = S 1 0 + s • d 2) (hS20 : S 2 0 = S 0 2 + s • d 1)
    (hS12 : S 1 2 = S 2 1 + g₁ • d 2 - g₂ • d 1)
    (hG0 : ∀ l, G l 0 = 0) (hG01 : G 0 1 = -(s * g₁)) (hG02 : G 0 2 = -(s * g₂))
    (hK : G 2 1 - G 1 2 - (g₁ ^ 2 + g₂ ^ 2) = K)
    (hd : diracSum (fun k => torusCovDeriv (a k) (![s, g₂, -g₁] k) p (d k)) = 0)
    (ht : ∀ l, diracSum (fun k => torusCovDeriv (a k) (![s, g₂, -g₁] k) (d l) (S l k) +
      torusCovDeriv (b l k) (G l k) p 0) = 0)
    (f0 : b 1 2 - b 2 1 + g₂ * a 1 - g₁ * a 2 =
      (p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2) / 4 - (r + K))
    (f1 : b 2 0 - b 0 2 - s * a 1 = (p.imI * p.imJ + p.re * p.imK) / 2)
    (f2 : b 0 1 - b 1 0 - s * a 2 = (p.imI * p.imK - p.re * p.imJ) / 2) :
    ∑ k, ((d k).imJ ^ 2 + (d k).imK ^ 2 + p.imJ * (S k k).imJ + p.imK * (S k k).imK) =
        ∑ k, Cylinder.betaSq (torusCovDeriv (a k) (![s, g₂, -g₁] k) p (d k)) +
          ((p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) / 8 + r / 2 + K) * Cylinder.betaSq p +
          g₁ * (p.imJ * (d 1).imJ + p.imK * (d 1).imK) +
          g₂ * (p.imJ * (d 2).imJ + p.imK * (d 2).imK) ∧
      ∑ k, ((d k).re ^ 2 + (d k).imI ^ 2 + p.re * (S k k).re + p.imI * (S k k).imI) =
        ∑ k, Cylinder.alphaSq (torusCovDeriv (a k) (![s, g₂, -g₁] k) p (d k)) +
          ((p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) / 8 - r / 2) * Cylinder.alphaSq p +
          g₁ * (p.re * (d 1).re + p.imI * (d 1).imI) +
          g₂ * (p.re * (d 2).re + p.imI * (d 2).imI) := by
  have h0 := congrArg (fun q : ℍ[ℝ] => q.re) hd
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) hd
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hd
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) hd
  have t0 := fun l => congrArg (fun q : ℍ[ℝ] => q.re) (ht l)
  have t1 := fun l => congrArg (fun q : ℍ[ℝ] => q.imI) (ht l)
  have t2 := fun l => congrArg (fun q : ℍ[ℝ] => q.imJ) (ht l)
  have t3 := fun l => congrArg (fun q : ℍ[ℝ] => q.imK) (ht l)
  simp [diracSum] at h0 h1 h2 h3 t0 t1 t2 t3
  simp only [Cylinder.alphaSq, Cylinder.betaSq, torusCovDeriv_re, torusCovDeriv_imI,
    torusCovDeriv_imJ, torusCovDeriv_imK,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · linear_combination (norm := (simp [hS01, hS20, hS12, hG0, hG01, hG02, ← hK]; ring))
      (-p.imJ) * (-(t3 0 + ((a 0 + s) / 2) * h2) + (t0 1 + ((a 1 - g₂) / 2) * h1) +
        (t1 2 - ((a 2 + g₁) / 2) * h0))
      - p.imK * ((t2 0 - ((a 0 + s) / 2) * h3) - (t1 1 - ((a 1 - g₂) / 2) * h0) +
        (t0 2 + ((a 2 + g₁) / 2) * h1))
      - (1 / 2) * ((p.imJ ^ 2 + p.imK ^ 2) * f0 + (-p.imI * p.imJ - p.re * p.imK) * f1
        + (p.re * p.imJ - p.imI * p.imK) * f2)
  · linear_combination (norm := (simp [hS01, hS20, hS12, hG0, hG01, hG02, ← hK]; ring))
      (-p.re) * (-(t1 0 - ((a 0 - s) / 2) * h0) - (t2 1 - ((a 1 + g₂) / 2) * h3) -
        (t3 2 + ((a 2 - g₁) / 2) * h2))
      - p.imI * ((t0 0 + ((a 0 - s) / 2) * h1) + (t3 1 + ((a 1 + g₂) / 2) * h2) -
        (t2 2 - ((a 2 - g₁) / 2) * h3))
      - (1 / 2) * ((-p.re ^ 2 - p.imI ^ 2) * f0 + (-p.imI * p.imJ - p.re * p.imK) * f1
        + (p.re * p.imJ - p.imI * p.imK) * f2)

end SeibergWitten.SolidTorus

end
