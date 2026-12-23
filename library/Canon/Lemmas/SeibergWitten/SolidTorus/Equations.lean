/-
The monopole equations on the twisted solid torus, at a point.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAlgebra
import Canon.Lemmas.SeibergWitten.SolidTorus.Frame

/-!
# The monopole equations on the twisted solid torus

With the spin-c structure of the field `e 0` the spinor is `α + β j`.  The spin connection of the
frame is `c = (s, g₂, -g₁)` times the rotation about `e 0`, and the covariant derivatives are
`d α - i ((a - c) / 2) α` and `d β + i ((a + c) / 2) β`.  The perturbation is `r + K` times the
area of the plane, `K` its curvature, so that `a - c` has curvature `(|α|² - |β|²) / 4 - r`.

## Main results

* `SeibergWitten.SolidTorus.seibergWittenAt_torus_eq_zero_iff`: the equations in coordinates.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s : ℝ}

/-- The coefficients of the spin connection. -/
def spinScalar (q : ℝ → ℝ) (s : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![s, scaleDeriv q 2 y, -scaleDeriv q 1 y]

/-- The covariant derivative with gauge component `a` and spin coefficient `c`. -/
def torusCovDeriv (a c : ℝ) (p d : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨(Cylinder.covDeriv (a - c) p d).re, (Cylinder.covDeriv (a - c) p d).imI,
    (Cylinder.covDeriv (a + c) p d).imJ, (Cylinder.covDeriv (a + c) p d).imK⟩

@[simp] theorem torusCovDeriv_re (a c : ℝ) (p d : ℍ[ℝ]) :
    (torusCovDeriv a c p d).re = d.re + (a - c) / 2 * p.imI := rfl

@[simp] theorem torusCovDeriv_imI (a c : ℝ) (p d : ℍ[ℝ]) :
    (torusCovDeriv a c p d).imI = d.imI - (a - c) / 2 * p.re := rfl

@[simp] theorem torusCovDeriv_imJ (a c : ℝ) (p d : ℍ[ℝ]) :
    (torusCovDeriv a c p d).imJ = d.imJ - (a + c) / 2 * p.imK := rfl

@[simp] theorem torusCovDeriv_imK (a c : ℝ) (p d : ℍ[ℝ]) :
    (torusCovDeriv a c p d).imK = d.imK + (a + c) / 2 * p.imJ := rfl

/-- The Dirac operator in terms of the three covariant derivatives. -/
def diracSum (A : Fin 3 → ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨-(A 0).imI - (A 1).imJ - (A 2).imK, (A 0).re + (A 1).imK - (A 2).imJ,
    -(A 0).imK + (A 1).re + (A 2).imI, (A 0).imJ - (A 1).imI + (A 2).re⟩

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)

/-- The direction of the first field is constant. -/
theorem direction_torusFrame :
    direction (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) =
      fun _ => Pi.single 0 1 := by
  funext y k
  have h : ∀ j, (isLocalFrameOn_torusFrame (s := s) hqs hq).coeff j y (torusFrame q s 0 y) =
      (Pi.single 0 1 : Fin 3 → ℝ) j := fun j => by
    rw [IsLocalFrameOn.coeff_self _ (mem_univ y)]
    simp [Pi.single_apply, eq_comm]
  simp [direction, h, Fin.sum_univ_three]

/-- The spin connection of the frame. -/
theorem spinCoeff_torusFrame (i : Fin 3) (y : Fin 3 → ℝ) :
    spinCoeff (isLocalFrameOn_torusFrame (s := s) hqs hq) i y =
      imQ ![spinScalar q s y i, 0, 0] := by
  fin_cases i <;> ext <;>
    simp [spinCoeff, frameLeviCivitaCoeff, structureFunction_torusFrame hqs hq, spinScalar, imQ]
  ring

/-- The divergences of the fields. -/
theorem frameDivergence_torusFrame (i : Fin 3) (y : Fin 3 → ℝ) :
    frameDivergence (isLocalFrameOn_torusFrame (s := s) hqs hq) i y =
      ![0, -scaleDeriv q 1 y, -scaleDeriv q 2 y] i := by
  simp only [frameDivergence, structureFunction_torusFrame hqs hq, Fin.sum_univ_three]
  fin_cases i <;> simp

/-- The covariant derivative of the frame model. -/
theorem spinorDeriv_torusFrame (y : Fin 3 → ℝ) (a : Fin 3 → ℝ) (p : ℍ[ℝ]) (d : Fin 3 → ℍ[ℝ])
    (i : Fin 3) :
    spinorDeriv (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y a p d i =
      torusCovDeriv (a i) (spinScalar q s y i) p (d i) := by
  have hd : frameDeriv (torusFrame q s) i (fun _ : Fin 3 → ℝ => imQ (Pi.single 0 1)) y = 0 := by
    simp [frameDeriv_torusFrame]
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  simp only [spinorDeriv, direction_torusFrame hqs hq, spinCoeff_torusFrame hqs hq, hd]
  ext <;> simp [q₀, q₁, q₂, q₃] <;> ring

/-- **The equations in coordinates**, for the perturbation with component `η₀` on the plane of
`e 1`, `e 2` and no other: `d k` and `b k` are the derivatives along `e k`. -/
theorem seibergWittenAt_torus_eq_zero_iff {η₀ : ℝ}
    {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ} (y : Fin 3 → ℝ)
    (hη : ∀ k, η y ![torusFrame q s (k + 1) y, torusFrame q s (k + 2) y] =
      η₀ * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (p : ℍ[ℝ]) (a : Fin 3 → ℝ) (d : Fin 3 → ℍ[ℝ]) (b : Fin 3 → Fin 3 → ℝ) :
    seibergWittenAt (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) η y
        ((p, a), fun i => (d i, b i)) = 0 ↔
      diracSum (fun i => torusCovDeriv (a i) (spinScalar q s y i) p (d i)) = 0 ∧
      b 1 2 - b 2 1 + scaleDeriv q 2 y * a 1 - scaleDeriv q 1 y * a 2 =
          (p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2) / 4 - η₀ ∧
        b 2 0 - b 0 2 - s * a 1 = (p.imI * p.imJ + p.re * p.imK) / 2 ∧
        b 0 1 - b 1 0 - s * a 2 = (p.imI * p.imK - p.re * p.imJ) / 2 := by
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  have hd : ∀ i, frameDeriv (torusFrame q s) i
      (fun _ : Fin 3 → ℝ => (Pi.single 0 1 : Fin 3 → ℝ)) y = 0 := fun i => by
    simp [frameDeriv_torusFrame]
  have hD : dirac (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y a p d =
      diracSum fun i => torusCovDeriv (a i) (spinScalar q s y i) p (d i) := by
    simp only [dirac, spinorDeriv_torusFrame hqs hq, Fin.sum_univ_three, diracSum]
    ext <;> simp [clifford, q₀, q₁, q₂, q₃] <;> ring
  have hF : ∀ k : Fin 3, (1 / 2) * (quadratic (Pi.single 0 1) p (Pi.single k 1)).im
      - (curvature (isLocalFrameOn_torusFrame (s := s) hqs hq) (torusFrame q s 0) y a b
            (k + 1) (k + 2) + η₀ * (Pi.single 0 1 : Fin 3 → ℝ) k) =
      ![(p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2) / 4 - η₀ -
          (b 1 2 - b 2 1 + scaleDeriv q 2 y * a 1 - scaleDeriv q 1 y * a 2),
        (p.imI * p.imJ + p.re * p.imK) / 2 - (b 2 0 - b 0 2 - s * a 1),
        (p.imI * p.imK - p.re * p.imJ) / 2 - (b 0 1 - b 1 0 - s * a 2)] k := fun k => by
    simp only [curvature, direction_torusFrame hqs hq, hd,
      structureFunction_torusFrame hqs hq, Fin.sum_univ_three]
    fin_cases k <;>
      simp [clifford, quadratic, spinorInner, spinorSMul, q₀, q₁, q₂, q₃, Complex.mul_im] <;>
      ring
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have e : ∀ k : Fin 3, _ = (0 : ℝ) := fun k => congrFun h2 k
    simp only [seibergWittenAt, hη, direction_torusFrame hqs hq, hF] at e
    simp only [seibergWittenAt, hD] at h1
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp at e0 e1 e2
    exact ⟨h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h, f0, f1, f2⟩
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [seibergWittenAt, hD]
      exact h
    simp only [seibergWittenAt, hη, direction_torusFrame hqs hq, hF]
    fin_cases k <;> simp <;> linarith

end SeibergWitten.SolidTorus

end
