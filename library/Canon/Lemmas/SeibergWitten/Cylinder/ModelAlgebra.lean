/-
Pointwise identities for monopoles on flat three-space with the spin-c structure of a constant
field.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.SeibergWitten.Monopole

/-!
# Flat monopole equations at a point

On flat three-space with the coordinate frame and the spin-c structure of the first field `e 0`
the spinor is `ψ = α + β j` with `α`, `β` in the span of `1`, `i`.  With `A k` the covariant
derivative along `e k` and `S k l` the plain second derivative, the equations perturbed by
`r ⋆ dx₀` give one identity for each of `|α|²` and `|β|²`.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_flat`, `seibergWittenAt_flat_eq_zero_iff`: the map
  and the equations in coordinates.
* `SeibergWitten.Cylinder.beta_laplacian`: half the Laplacian of `|β|²` on a monopole.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten.Cylinder

/-- The covariant derivative along a coordinate field. -/
def covDeriv (a : ℝ) (p d : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨d.re + a / 2 * p.imI, d.imI - a / 2 * p.re, d.imJ - a / 2 * p.imK, d.imK + a / 2 * p.imJ⟩

/-- The square of the norm of the part `α`. -/
def alphaSq (p : ℍ[ℝ]) : ℝ := p.re ^ 2 + p.imI ^ 2

/-- The square of the norm of the part `β`. -/
def betaSq (p : ℍ[ℝ]) : ℝ := p.imJ ^ 2 + p.imK ^ 2

/-- The Seiberg–Witten map in coordinates. -/
theorem seibergWittenAt_flat {r : ℝ}
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ} (x : Fin 3 → ℝ)
    (hη : ∀ k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (p : ℍ[ℝ]) (a : Fin 3 → ℝ) (d : Fin 3 → ℍ[ℝ]) (b : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x ((p, a), fun i => (d i, b i)) =
      (⟨-(covDeriv (a 0) p (d 0)).imI - (covDeriv (a 1) p (d 1)).imJ
          - (covDeriv (a 2) p (d 2)).imK,
        (covDeriv (a 0) p (d 0)).re + (covDeriv (a 1) p (d 1)).imK
          - (covDeriv (a 2) p (d 2)).imJ,
        -(covDeriv (a 0) p (d 0)).imK + (covDeriv (a 1) p (d 1)).re
          + (covDeriv (a 2) p (d 2)).imI,
        (covDeriv (a 0) p (d 0)).imJ - (covDeriv (a 1) p (d 1)).imI
          + (covDeriv (a 2) p (d 2)).re⟩,
      ![(p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2) / 4 - r - (b 1 2 - b 2 1),
        (p.imI * p.imJ + p.re * p.imK) / 2 - (b 2 0 - b 0 2),
        (p.imI * p.imK - p.re * p.imJ) / 2 - (b 0 1 - b 1 0)]) := by
  have hdir : direction isLocalFrameOn_stdFrame (stdFrame 0) = fun _ => Pi.single 0 1 := by
    funext y k
    have h : ∀ j, isLocalFrameOn_stdFrame.coeff j y (stdFrame 0 y) =
        (Pi.single 0 1 : Fin 3 → ℝ) j := fun j => by
      refine (coeff_stdFrame j y _).trans ?_
      simp [stdFrame, diagFrame]
    simp [direction, h, Fin.sum_univ_three]
  have hc : ∀ i j k, structureFunction isLocalFrameOn_stdFrame i j k x = 0 := fun i j k => by
    simp [structureFunction, mlieBracket_stdFrame]
  have hs : ∀ i, spinCoeff isLocalFrameOn_stdFrame i x = 0 := fun i => by
    ext <;> simp [spinCoeff, frameLeviCivitaCoeff, hc]
  have hd : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (i : Fin 3) (w : W),
      frameDeriv stdFrame i (fun _ : Fin 3 → ℝ => w) x = 0 := fun i w => by
    simp [frameDeriv_stdFrame_apply]
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  refine Prod.ext ?_ (funext fun k => ?_)
  · ext <;>
      simp [seibergWittenAt, dirac, spinorDeriv, hdir, hs, hd, Fin.sum_univ_three, clifford,
        covDeriv, q₀, q₁, q₂, q₃] <;>
      ring
  · simp only [seibergWittenAt, curvature, hdir, hd, hc, hη]
    fin_cases k <;>
      simp [clifford, quadratic, spinorInner, spinorSMul, q₀, q₁, q₂, q₃, Complex.mul_im] <;>
      ring

/-- **The equations in coordinates.** -/
theorem seibergWittenAt_flat_eq_zero_iff {r : ℝ}
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ} (x : Fin 3 → ℝ)
    (hη : ∀ k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (p : ℍ[ℝ]) (a : Fin 3 → ℝ) (d : Fin 3 → ℍ[ℝ]) (b : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x ((p, a), fun i => (d i, b i)) = 0 ↔
      (-(covDeriv (a 0) p (d 0)).imI - (covDeriv (a 1) p (d 1)).imJ
          - (covDeriv (a 2) p (d 2)).imK = 0 ∧
        (covDeriv (a 0) p (d 0)).re + (covDeriv (a 1) p (d 1)).imK
          - (covDeriv (a 2) p (d 2)).imJ = 0 ∧
        -(covDeriv (a 0) p (d 0)).imK + (covDeriv (a 1) p (d 1)).re
          + (covDeriv (a 2) p (d 2)).imI = 0 ∧
        (covDeriv (a 0) p (d 0)).imJ - (covDeriv (a 1) p (d 1)).imI
          + (covDeriv (a 2) p (d 2)).re = 0) ∧
      b 1 2 - b 2 1 = (p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2) / 4 - r ∧
        b 2 0 - b 0 2 = (p.imI * p.imJ + p.re * p.imK) / 2 ∧
        b 0 1 - b 1 0 = (p.imI * p.imK - p.re * p.imJ) / 2 := by
  rw [seibergWittenAt_flat x hη]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have e0 := congrFun h2 0
    have e1 := congrFun h2 1
    have e2 := congrFun h2 2
    simp at e0 e1 e2
    exact ⟨⟨congrArg (fun q : ℍ[ℝ] => q.re) h1, congrArg (fun q : ℍ[ℝ] => q.imI) h1,
      congrArg (fun q : ℍ[ℝ] => q.imJ) h1, congrArg (fun q : ℍ[ℝ] => q.imK) h1⟩,
      by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨h0, h1, h2, h3⟩, f0, f1, f2⟩
    refine Prod.ext ?_ (funext fun k => ?_)
    · ext
      exacts [h0, h1, h2, h3]
    fin_cases k <;> simp <;> linarith

variable {r : ℝ} {p : ℍ[ℝ]} {a : Fin 3 → ℝ} {d : Fin 3 → ℍ[ℝ]} {b : Fin 3 → Fin 3 → ℝ}
  {S : Fin 3 → Fin 3 → ℍ[ℝ]}

/-- Half the Laplacian of `|β|²` on a monopole, from the two components along `j`, `k` of the
Dirac equation and their derivatives; `b l k` is the derivative along `e l` of `a k` and `S l k`
the derivative along `e l` of `d k`. -/
theorem beta_laplacian (hS : ∀ k l, S k l = S l k)
    (h2 : -(covDeriv (a 0) p (d 0)).imK + (covDeriv (a 1) p (d 1)).re
      + (covDeriv (a 2) p (d 2)).imI = 0)
    (h3 : (covDeriv (a 0) p (d 0)).imJ - (covDeriv (a 1) p (d 1)).imI
      + (covDeriv (a 2) p (d 2)).re = 0)
    (h0 : -(covDeriv (a 0) p (d 0)).imI - (covDeriv (a 1) p (d 1)).imJ
      - (covDeriv (a 2) p (d 2)).imK = 0)
    (h1 : (covDeriv (a 0) p (d 0)).re + (covDeriv (a 1) p (d 1)).imK
      - (covDeriv (a 2) p (d 2)).imJ = 0)
    (t0 : ∀ l, -((S l 0).imI - b l 0 / 2 * p.re - a 0 / 2 * (d l).re)
      - ((S l 1).imJ - b l 1 / 2 * p.imK - a 1 / 2 * (d l).imK)
      - ((S l 2).imK + b l 2 / 2 * p.imJ + a 2 / 2 * (d l).imJ) = 0)
    (t1 : ∀ l, ((S l 0).re + b l 0 / 2 * p.imI + a 0 / 2 * (d l).imI)
      + ((S l 1).imK + b l 1 / 2 * p.imJ + a 1 / 2 * (d l).imJ)
      - ((S l 2).imJ - b l 2 / 2 * p.imK - a 2 / 2 * (d l).imK) = 0)
    (t2 : ∀ l, -((S l 0).imK + b l 0 / 2 * p.imJ + a 0 / 2 * (d l).imJ)
      + ((S l 1).re + b l 1 / 2 * p.imI + a 1 / 2 * (d l).imI)
      + ((S l 2).imI - b l 2 / 2 * p.re - a 2 / 2 * (d l).re) = 0)
    (t3 : ∀ l, ((S l 0).imJ - b l 0 / 2 * p.imK - a 0 / 2 * (d l).imK)
      - ((S l 1).imI - b l 1 / 2 * p.re - a 1 / 2 * (d l).re)
      + ((S l 2).re + b l 2 / 2 * p.imI + a 2 / 2 * (d l).imI) = 0)
    (f0 : b 1 2 - b 2 1 = (p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2) / 4 - r)
    (f1 : b 2 0 - b 0 2 = (p.imI * p.imJ + p.re * p.imK) / 2)
    (f2 : b 0 1 - b 1 0 = (p.imI * p.imK - p.re * p.imJ) / 2) :
    ∑ k, ((d k).imJ ^ 2 + (d k).imK ^ 2 + p.imJ * (S k k).imJ + p.imK * (S k k).imK) =
        ∑ k, betaSq (covDeriv (a k) p (d k)) +
          ((p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) / 8 + r / 2) * betaSq p ∧
      ∑ k, ((d k).re ^ 2 + (d k).imI ^ 2 + p.re * (S k k).re + p.imI * (S k k).imI) =
        ∑ k, alphaSq (covDeriv (a k) p (d k)) +
          ((p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) / 8 - r / 2) * alphaSq p := by
  simp only [covDeriv, alphaSq, betaSq, Fin.sum_univ_three] at *
  constructor
  · linear_combination (norm := (simp only [hS 1 0, hS 2 0, hS 2 1]; ring))
      (-p.imJ) * (-(t3 0 + (a 0 / 2) * h2) + (t0 1 + (a 1 / 2) * h1) + (t1 2 - (a 2 / 2) * h0))
      - p.imK * ((t2 0 - (a 0 / 2) * h3) - (t1 1 - (a 1 / 2) * h0) + (t0 2 + (a 2 / 2) * h1))
      - (1 / 2) * ((p.imJ ^ 2 + p.imK ^ 2) * f0 + (-p.imI * p.imJ - p.re * p.imK) * f1
        + (p.re * p.imJ - p.imI * p.imK) * f2)
  · linear_combination (norm := (simp only [hS 1 0, hS 2 0, hS 2 1]; ring))
      (-p.re) * (-(t1 0 - (a 0 / 2) * h0) - (t2 1 - (a 1 / 2) * h3) - (t3 2 + (a 2 / 2) * h2))
      - p.imI * ((t0 0 + (a 0 / 2) * h1) + (t3 1 + (a 1 / 2) * h2) - (t2 2 - (a 2 / 2) * h3))
      - (1 / 2) * ((-p.re ^ 2 - p.imI ^ 2) * f0 + (-p.imI * p.imJ - p.re * p.imK) * f1
        + (p.re * p.imJ - p.imI * p.imK) * f2)

end SeibergWitten.Cylinder
