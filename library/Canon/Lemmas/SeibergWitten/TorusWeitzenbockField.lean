/-
The Weitzenböck formula on the flat three-torus for the spin-c structure of any field.
-/
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.Manifold.TorusComplexProduct
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Canon.Lemmas.SeibergWitten.SpinRotation
import Canon.Lemmas.SeibergWitten.TorusWeitzenbock

/-!
# The Weitzenböck formula for monopoles of the flat three-torus

For a smooth field without zeros on the flat three-torus, with direction `n`, the covariant
derivative of spinors along the `i`-th coordinate field is `∂ᵢ ψ + ψ pᵢ` with the imaginary
quaternion `pᵢ = -(1/2) (∂ᵢ n × n + aᵢ n)`, and `∂ᵢ pⱼ - ∂ⱼ pᵢ + 2 pⱼ × pᵢ` is `-(1/2)` times
the curvature of the gauge field times `n`.  The square of the Dirac operator is then the sum
of the squares of the covariant derivatives, a term in the curvature and a divergence.  For the
unperturbed equations the curvature term is a square, so the spinor of a solution vanishes.

* `SeibergWitten.weitzenbock_connection_algebra`: the pointwise identity, for any connection
  `ψ ↦ dψ + ψ p`.
* `SeibergWitten.connectionCurvature_eq_smul`: the curvature of the connection of a field.
* `SeibergWitten.weitzenbock_field_of_equations`: the identity where the equations hold.
* `SeibergWitten.IsMonopole.integralZero_weitzenbock_torusFrame`: the integrated identity for a
  monopole of any perturbation.
* `SeibergWitten.IsMonopole.ae_spinor_eq_zero_torusFrame`: the spinor of an unperturbed monopole
  of the flat three-torus vanishes almost everywhere.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

open Manifold.FlatTorus

/-! ### Algebra -/

/-- The scalar product of `X` and `e k * Y * e r`, for the imaginary units `e k` and `e r`. -/
def unitPairing (k r : Fin 3) (X Y : ℍ[ℝ]) : ℝ :=
  (star X * (imQ (Pi.single k 1) * Y * imQ (Pi.single r 1))).re

/-- The scalar product of `X` and `e k * Y`, for the imaginary unit `e k`. -/
def cliffordPairing (k : Fin 3) (X Y : ℍ[ℝ]) : ℝ :=
  (star X * (imQ (Pi.single k 1) * Y)).re

/-- The bilinear form of `unitPairing` in the coordinates of the two quaternions. -/
theorem unitPairing_eq_sum (k r : Fin 3) (X Y : ℍ[ℝ]) :
    unitPairing k r X Y = ∑ p, ∑ p',
      unitPairing k r (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] p)
        (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] p') *
        (quaternionCoord p X * quaternionCoord p' Y) := by
  have h0 : ∀ Z : ℍ[ℝ], quaternionCoord 0 Z = Z.re := fun _ => rfl
  have h1 : ∀ Z : ℍ[ℝ], quaternionCoord 1 Z = Z.imI := fun _ => rfl
  have h2 : ∀ Z : ℍ[ℝ], quaternionCoord 2 Z = Z.imJ := fun _ => rfl
  have h3 : ∀ Z : ℍ[ℝ], quaternionCoord 3 Z = Z.imK := fun _ => rfl
  simp only [Fin.sum_univ_four, h0, h1, h2, h3]
  fin_cases k <;> fin_cases r <;>
    simp [unitPairing, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The bilinear form of `cliffordPairing` in the coordinates of the two quaternions. -/
theorem cliffordPairing_eq_sum (k : Fin 3) (X Y : ℍ[ℝ]) :
    cliffordPairing k X Y = ∑ p, ∑ p',
      cliffordPairing k (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] p)
        (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] p') *
        (quaternionCoord p X * quaternionCoord p' Y) := by
  have h0 : ∀ Z : ℍ[ℝ], quaternionCoord 0 Z = Z.re := fun _ => rfl
  have h1 : ∀ Z : ℍ[ℝ], quaternionCoord 1 Z = Z.imI := fun _ => rfl
  have h2 : ∀ Z : ℍ[ℝ], quaternionCoord 2 Z = Z.imJ := fun _ => rfl
  have h3 : ∀ Z : ℍ[ℝ], quaternionCoord 3 Z = Z.imK := fun _ => rfl
  simp only [Fin.sum_univ_four, h0, h1, h2, h3]
  fin_cases k <;> simp [cliffordPairing, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The two terms of the divergence in the Weitzenböck formula for the imaginary unit `e k`. -/
def divergenceTerm (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (p : Fin 3 → Fin 3 → ℝ)
    (dp : Fin 3 → Fin 3 → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  (cliffordPairing k (dψ (k + 1)) (dψ (k + 2)) - cliffordPairing k (dψ (k + 2)) (dψ (k + 1)))
    + (∑ r, (p (k + 2) r * (unitPairing k r (dψ (k + 1)) ψ + unitPairing k r ψ (dψ (k + 1)))
        + dp (k + 1) (k + 2) r * unitPairing k r ψ ψ)
      - ∑ r, (p (k + 1) r * (unitPairing k r (dψ (k + 2)) ψ + unitPairing k r ψ (dψ (k + 2)))
        + dp (k + 2) (k + 1) r * unitPairing k r ψ ψ))

/-- The `k`-th component of the curvature of the connection `∂ + p` on spinors, `p` acting on
the right: the vector `∂ᵢ pⱼ - ∂ⱼ pᵢ + 2 pⱼ × pᵢ`, `(i, j) = (k + 1, k + 2)`. -/
def connectionCurvature (p : Fin 3 → Fin 3 → ℝ) (dp : Fin 3 → Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    Fin 3 → ℝ :=
  fun r => dp (k + 1) (k + 2) r - dp (k + 2) (k + 1) r
    + 2 * crossProduct (p (k + 2)) (p (k + 1)) r

/-- **The pointwise Weitzenböck identity of a connection** `ψ ↦ dψ + ψ p` on spinors of flat
space, with the imaginary quaternions `p i` acting on the right. -/
theorem weitzenbock_connection_algebra (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (p : Fin 3 → Fin 3 → ℝ) (dp : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    normSq (∑ i, imQ (Pi.single i 1) * (dψ i + ψ * imQ (p i))) =
      (∑ i, normSq (dψ i + ψ * imQ (p i)))
        + (∑ k, ∑ r, connectionCurvature p dp k r * unitPairing k r ψ ψ)
        - ∑ k, divergenceTerm ψ dψ p dp k := by
  simp only [Quaternion.normSq_def', connectionCurvature, divergenceTerm, unitPairing,
    cliffordPairing, Fin.sum_univ_three]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply]
  ring

/-- Two vectors orthogonal to a unit vector `n` have their vector product along `n`. -/
theorem crossProduct_eq_smul_of_dotProduct_eq_zero {n A B : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hA : n ⬝ᵥ A = 0) (hB : n ⬝ᵥ B = 0) :
    crossProduct A B = (n ⬝ᵥ crossProduct A B) • n := by
  simp only [dotProduct, Fin.sum_univ_three] at hn hA hB
  funext r
  fin_cases r
  · simp [dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination (A 2 * B 1 - A 1 * B 2) * hn + (n 1 * B 2 - n 2 * B 1) * hA
      + (n 2 * A 1 - n 1 * A 2) * hB
  · simp [dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination (A 0 * B 2 - A 2 * B 0) * hn + (n 2 * B 0 - n 0 * B 2) * hA
      + (n 0 * A 2 - n 2 * A 0) * hB
  · simp [dotProduct, Fin.sum_univ_three, cross_apply]
    linear_combination (A 1 * B 0 - A 0 * B 1) * hn + (n 0 * B 1 - n 1 * B 0) * hA
      + (n 1 * A 0 - n 0 * A 1) * hB

/-- **The curvature of the connection of a field.**  For a unit vector `n` with derivatives
`dn i` orthogonal to it and symmetric second derivatives `ddn`, the connection
`p i = -(1/2) (dn i × n + a i • n)` has the curvature `-(1/2) (da - n · (dn × dn)) • n`, the
curvature of the gauge field `A₀ + i a` times `-(1/2) n`. -/
theorem connectionCurvature_eq_smul {n : Fin 3 → ℝ} {dn : Fin 3 → Fin 3 → ℝ}
    {ddn : Fin 3 → Fin 3 → Fin 3 → ℝ} (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (hn : n ⬝ᵥ n = 1) (hdn : ∀ i, n ⬝ᵥ dn i = 0) (hddn : ∀ i j, ddn i j = ddn j i)
    (k : Fin 3) :
    connectionCurvature (fun i => -(1 / 2 : ℝ) • (crossProduct (dn i) n + a i • n))
        (fun m i => -(1 / 2 : ℝ) • ((crossProduct (ddn m i) n + crossProduct (dn i) (dn m))
          + (a i • dn m + da m i • n))) k =
      (-(1 / 2) * (da (k + 1) (k + 2) - da (k + 2) (k + 1)
        - n ⬝ᵥ crossProduct (dn (k + 1)) (dn (k + 2)))) • n := by
  have hJ := crossProduct_eq_smul_of_dotProduct_eq_zero hn (hdn (k + 1)) (hdn (k + 2))
  have hP : ∀ i, crossProduct (crossProduct (dn i) n) n = -dn i := by
    intro i
    have h := hdn i
    simp only [dotProduct, Fin.sum_univ_three] at hn h
    funext r
    fin_cases r
    · simp [cross_apply]
      linear_combination -(dn i 0) * hn + n 0 * h
    · simp [cross_apply]
      linear_combination -(dn i 1) * hn + n 1 * h
    · simp [cross_apply]
      linear_combination -(dn i 2) * hn + n 2 * h
  have hQ : crossProduct (crossProduct (dn (k + 2)) n) (crossProduct (dn (k + 1)) n) =
      -(n ⬝ᵥ crossProduct (dn (k + 1)) (dn (k + 2))) • n := by
    funext r
    fin_cases r <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  have hB : ∀ A B : Fin 3 → ℝ, crossProduct A B = -crossProduct B A :=
    fun A B => (neg_cross _ _).symm
  have hN : crossProduct n n = 0 := cross_self n
  funext r
  simp only [connectionCurvature, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    hddn (k + 2) (k + 1), hP, hQ, hB n (crossProduct (dn (k + 1)) n), hN,
    hB (dn (k + 1)) (dn (k + 2))]
  have hJr := congrFun hJ r
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply] at hJr ⊢
  rw [hB (dn (k + 2)) (dn (k + 1)), Pi.neg_apply]
  simp only [neg_neg]
  linear_combination hJr

/-- The sum of the squares of the three pairings `⟨ψ, e k ψ n⟩` is `|ψ|⁴ |n|²`. -/
theorem sum_sq_unitPairing (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) :
    ∑ k, (∑ r, n r * unitPairing k r ψ ψ) ^ 2 = normSq ψ ^ 2 * (n ⬝ᵥ n) := by
  simp only [Quaternion.normSq_def', unitPairing, Fin.sum_univ_three, dotProduct]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The quadratic map in terms of the pairing `⟨ψ, e k ψ n⟩`. -/
theorem im_quadratic_single_eq (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (k : Fin 3) :
    (quadratic n ψ (Pi.single k 1)).im = -(1 / 2) * ∑ r, n r * unitPairing k r ψ ψ := by
  rw [im_quadratic]
  fin_cases k <;>
    simp [unitPairing, Fin.sum_univ_three, imVec, dotProduct, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      <;> ring

/-- Right multiplication by the derivative of a unit imaginary quaternion times itself. -/
theorem imQ_mul_imQ_of_dotProduct_eq_zero {v n : Fin 3 → ℝ} (h : n ⬝ᵥ v = 0) :
    imQ v * imQ n = imQ (crossProduct v n) := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  ext <;> simp [cross_apply, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> linarith

/-! ### Integration -/

/-- A finite sum of functions with integral zero has integral zero. -/
theorem integralZero_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → FlatTorus d → ℝ}
    (h : ∀ i ∈ s, IntegralZero (f i)) : IntegralZero fun q => ∑ i ∈ s, f i q :=
  ⟨integrable_finsetSum _ fun i hi => (h i hi).1, by
    rw [integral_finsetSum _ fun i hi => (h i hi).1, Finset.sum_eq_zero fun i hi => (h i hi).2]⟩

section Integration

variable {ψ : FlatTorus 3 → ℍ[ℝ]} {dψ : Fin 3 → FlatTorus 3 → ℍ[ℝ]}

/-- The divergence term of the Weitzenböck formula has integral zero, for functions of class
`L²_1` on the flat three-torus. -/
theorem integralZero_divergenceTerm
    (hψ : MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 ψ)
    (hdψ : ∀ i, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i ψ (dψ i))
    (hdψ2 : ∀ i, MemLp (dψ i) 2 (haar 3))
    {p : Fin 3 → Fin 3 → FlatTorus 3 → ℝ} {dp : Fin 3 → Fin 3 → Fin 3 → FlatTorus 3 → ℝ}
    (hp : ∀ j r, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (p j r))
    (hdp : ∀ i j r, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i (p j r) (dp i j r))
    (hdp2 : ∀ i j r, MemLp (dp i j r) 2 (haar 3)) (k : Fin 3) :
    IntegralZero fun q => divergenceTerm (ψ q) (fun i => dψ i q) (fun j r => p j r q)
      (fun i j r => dp i j r q) k := by
  have hφ : ∀ t, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1
      fun q => quaternionCoord t (ψ q) := fun t => hψ.clm_comp (quaternionCoord t)
  have hdφ : ∀ i t, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) i
      (fun q => quaternionCoord t (ψ q)) (fun q => quaternionCoord t (dψ i q)) :=
    fun i t => (hdψ i).clm_comp (quaternionCoord t)
  have hdφ2 : ∀ i t, MemLp (fun q => quaternionCoord t (dψ i q)) 2 (haar 3) :=
    fun i t => (quaternionCoord t).comp_memLp' (hdψ2 i)
  have hfirst : ∀ i j, IntegralZero fun q =>
      cliffordPairing k (dψ i q) (dψ j q) - cliffordPairing k (dψ j q) (dψ i q) := by
    intro i j
    refine (integralZero_sum Finset.univ fun t _ => integralZero_sum Finset.univ fun t' _ =>
      (integralZero_deriv_mul_sub hdφ hdφ2 i j t t').const_mul
        (cliffordPairing k (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] t)
          (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] t'))).congr
      (ae_of_all _ fun q => ?_)
    rw [cliffordPairing_eq_sum k (dψ i q), cliffordPairing_eq_sum k (dψ j q),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t' _ => by ring
  have hsecond : ∀ i j, IntegralZero fun q =>
      ∑ r, (p j r q * (unitPairing k r (dψ i q) (ψ q) + unitPairing k r (ψ q) (dψ i q))
        + dp i j r q * unitPairing k r (ψ q) (ψ q)) := by
    intro i j
    refine integralZero_sum _ fun r _ => ?_
    have hparts := integralZero_parts (a := fun j => p j r) (da := fun i j => dp i j r)
      hφ (fun j => hp j r) hdφ hdφ2 (fun i j => hdp i j r) (fun i j => hdp2 i j r) i j
    refine (integralZero_sum Finset.univ fun t _ => integralZero_sum Finset.univ fun t' _ =>
      (hparts t t').const_mul
        (unitPairing k r (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] t)
          (![1, imQ ![1, 0, 0], imQ ![0, 1, 0], imQ ![0, 0, 1]] t'))).congr
      (ae_of_all _ fun q => ?_)
    rw [unitPairing_eq_sum k r (dψ i q), unitPairing_eq_sum k r (ψ q) (dψ i q),
      unitPairing_eq_sum k r (ψ q) (ψ q)]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => by ring
  exact (hfirst (k + 1) (k + 2)).add
    ((hsecond (k + 1) (k + 2)).sub (hsecond (k + 2) (k + 1)))

end Integration

/-- The connection of a field with direction `n`, derivatives `dn` of `n` and one-form `a`:
the vectors `-(1/2) (dn i × n + a i • n)`. -/
def fieldConnection (n : Fin 3 → ℝ) (dn : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) (i : Fin 3) :
    Fin 3 → ℝ :=
  -(1 / 2 : ℝ) • (crossProduct (dn i) n + a i • n)

/-- The derivatives of the connection of a field. -/
def fieldConnectionDeriv (n : Fin 3 → ℝ) (dn : Fin 3 → Fin 3 → ℝ)
    (ddn : Fin 3 → Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (m i : Fin 3) :
    Fin 3 → ℝ :=
  -(1 / 2 : ℝ) • ((crossProduct (ddn m i) n + crossProduct (dn i) (dn m))
    + (a i • dn m + da m i • n))

/-- The Weitzenböck identity at a point where the two equations hold for a perturbation with the
components `h`: the squares of the covariant derivatives, `|ψ|⁴ / 8` and the pairing of the
perturbation with the spinor add up to the divergence. -/
theorem weitzenbock_field_of_equations {n : Fin 3 → ℝ} {dn : Fin 3 → Fin 3 → ℝ}
    {ddn : Fin 3 → Fin 3 → Fin 3 → ℝ} (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (h : Fin 3 → ℝ)
    (hn : n ⬝ᵥ n = 1) (hdn : ∀ i, n ⬝ᵥ dn i = 0) (hddn : ∀ i j, ddn i j = ddn j i)
    (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (hD : ∑ i, imQ (Pi.single i 1) * (dψ i + ψ * imQ (fieldConnection n dn a i)) = 0)
    (hF : ∀ k, da (k + 1) (k + 2) - da (k + 2) (k + 1)
        - n ⬝ᵥ crossProduct (dn (k + 1)) (dn (k + 2)) =
      -(1 / 4) * (∑ r, n r * unitPairing k r ψ ψ) - h k) :
    (∑ i, normSq (dψ i + ψ * imQ (fieldConnection n dn a i))) + (1 / 8) * normSq ψ ^ 2
        + (1 / 2) * ∑ k, h k * ∑ r, n r * unitPairing k r ψ ψ =
      ∑ k, divergenceTerm ψ dψ (fieldConnection n dn a)
        (fieldConnectionDeriv n dn ddn a da) k := by
  have hW := weitzenbock_connection_algebra ψ dψ (fieldConnection n dn a)
    (fieldConnectionDeriv n dn ddn a da)
  rw [hD, map_zero] at hW
  have hT : ∑ k, ∑ r, connectionCurvature (fieldConnection n dn a)
      (fieldConnectionDeriv n dn ddn a da) k r * unitPairing k r ψ ψ =
      (1 / 8) * normSq ψ ^ 2 + (1 / 2) * ∑ k, h k * ∑ r, n r * unitPairing k r ψ ψ := by
    have hQ := sum_sq_unitPairing n ψ
    rw [hn, mul_one] at hQ
    rw [← hQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h' := connectionCurvature_eq_smul a da hn hdn hddn k
    rw [hF k] at h'
    calc ∑ r, connectionCurvature (fieldConnection n dn a)
          (fieldConnectionDeriv n dn ddn a da) k r * unitPairing k r ψ ψ
        = ∑ r, (1 / 8 * (∑ r, n r * unitPairing k r ψ ψ) + 1 / 2 * h k) *
            (n r * unitPairing k r ψ ψ) :=
          Finset.sum_congr rfl fun r _ => by
            have hr := congrFun h' r
            simp only [Pi.smul_apply, smul_eq_mul] at hr
            unfold fieldConnection fieldConnectionDeriv
            rw [hr]
            ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [hT] at hW
  linarith

/-- The direction of a smooth field without zeros on the flat three-torus is a smooth unit
vector, orthogonal to its derivatives along the coordinate fields. -/
theorem direction_torusFrame_unit {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ q, u q ≠ 0) :
    ContDiff ℝ ∞ (direction (isLocalFrameOn_torusFrame (d := 3)) u ∘ proj) ∧
      ∀ q, direction isLocalFrameOn_torusFrame u q ⬝ᵥ direction isLocalFrameOn_torusFrame u q
          = 1 ∧
        ∀ i, direction isLocalFrameOn_torusFrame u q ⬝ᵥ
          frameDeriv torusFrame i (direction (isLocalFrameOn_torusFrame (d := 3)) u) q = 0 := by
  set n : FlatTorus 3 → Fin 3 → ℝ := direction (isLocalFrameOn_torusFrame (d := 3)) u with hndef
  set dn : FlatTorus 3 → Fin 3 → Fin 3 → ℝ := fun q i => frameDeriv torusFrame i n q with hdndef
  have hns : ContDiff ℝ ∞ (n ∘ proj) :=
    (contMDiff_iff_contDiff_comp_proj _).1 (contMDiff_direction _ u hu hu0)
  have hn : ∀ r, ContDiff ℝ ∞ ((fun q => n q r) ∘ proj) := fun r =>
    (ContinuousLinearMap.proj r : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp hns
  have hnd : ∀ m r q, frameDeriv torusFrame m (fun y => n y r) q = dn q m r := fun m r q =>
    frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.proj r : (Fin 3 → ℝ) →L[ℝ] ℝ)
      (hns.of_le (by simp)) m q
  have hnn : ∀ q, n q ⬝ᵥ n q = 1 := by
    intro q
    have hS : ∑ j, (isLocalFrameOn_torusFrame (d := 3)).coeff j q (u q) ^ 2 ≠ 0 := by
      intro h0
      apply hu0 q
      rw [(isLocalFrameOn_torusFrame (d := 3)).coeff_sum_eq u (mem_univ q)]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [pow_eq_zero_iff (two_ne_zero) |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 j hj), zero_smul]
    have hS0 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      sq_nonneg ((isLocalFrameOn_torusFrame (d := 3)).coeff j q (u q))
    simp only [hndef, direction, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [show ∀ (s : ℝ) (f : Fin 3 → ℝ), ∑ i, s * f i * (s * f i) = (s * s) * ∑ i, f i ^ 2 from
      fun s f => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
      ← mul_inv, Real.mul_self_sqrt hS0, inv_mul_cancel₀ hS]
  have hortho : ∀ q i, n q ⬝ᵥ dn q i = 0 := by
    intro q i
    have h1 : ∀ r, ContDiff ℝ 1 ((fun q => n q r) ∘ proj) := fun r => (hn r).of_le (by simp)
    have h2 : ∀ r, ContDiff ℝ 1 ((fun q => n q r * n q r) ∘ proj) := fun r => (h1 r).mul (h1 r)
    have h := frameDeriv_torusFrame_const (d := 3) i (1 : ℝ) q
    have e : (fun _ : FlatTorus 3 => (1 : ℝ)) =
        fun y => n y 0 * n y 0 + n y 1 * n y 1 + n y 2 * n y 2 := by
      funext y
      rw [← hnn y, dotProduct, Fin.sum_univ_three]
    have h4 : ContDiff ℝ 1 ((fun y => n y 0 * n y 0 + n y 1 * n y 1) ∘ proj) := (h2 0).add (h2 1)
    have hm : ∀ {f : FlatTorus 3 → ℝ}, ContDiff ℝ 1 (f ∘ proj) →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ) f q := fun hf =>
      ((contMDiff_iff_contDiff_comp_proj _).2 hf).mdifferentiableAt one_ne_zero
    rw [e, frameDeriv_fun_add torusFrame i (hm h4) (hm (h2 2)),
      frameDeriv_fun_add torusFrame i (hm (h2 0)) (hm (h2 1)),
      frameDeriv_torusFrame_mul (h1 0) (h1 0), frameDeriv_torusFrame_mul (h1 1) (h1 1),
      frameDeriv_torusFrame_mul (h1 2) (h1 2)] at h
    simp only [hnd] at h
    simp only [dotProduct, Fin.sum_univ_three]
    linarith
  exact ⟨hns, fun q => ⟨hnn q, hortho q⟩⟩

/-- **The integrated Weitzenböck formula.**  Let `u` be a smooth field without zeros on the flat
three-torus with its coordinate frame, with direction `n`, and `c` a monopole of class `L²_1`
for a two-form whose components are `h`.  For a nonnegative function `N`, the sum of the squares
of the covariant derivatives of the spinor `ψ` of `c`, the function
`N + |ψ|⁴ / 8 + (1 / 2) ∑ h k ⟨ψ, e k ψ n⟩` is integrable with integral zero. -/
theorem IsMonopole.integralZero_weitzenbock_torusFrame
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ q, u q ≠ 0)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    {c : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hc : IsMonopole (isLocalFrameOn_torusFrame (d := 3)) u η c) :
    ∃ N : FlatTorus 3 → ℝ, (∀ q, 0 ≤ N q) ∧ IntegralZero fun q =>
      N q + (1 / 8) * normSq (c.1 q).1.1 ^ 2
        + (1 / 2) * ∑ k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] *
          ∑ r, direction (isLocalFrameOn_torusFrame (d := 3)) u q r *
            unitPairing k r (c.1 q).1.1 (c.1 q).1.1 := by
  set n : FlatTorus 3 → Fin 3 → ℝ := direction (isLocalFrameOn_torusFrame (d := 3)) u with hndef
  set dn : FlatTorus 3 → Fin 3 → Fin 3 → ℝ := fun q i => frameDeriv torusFrame i n q with hdndef
  set ddn : FlatTorus 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun q m i => frameDeriv torusFrame m (fun y => dn y i) q with hddndef
  obtain ⟨hns, hunit⟩ := direction_torusFrame_unit hu hu0
  have hn : ∀ r, ContDiff ℝ ∞ ((fun q => n q r) ∘ proj) := fun r =>
    (ContinuousLinearMap.proj r : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp hns
  have hnd : ∀ m r q, frameDeriv torusFrame m (fun y => n y r) q = dn q m r := fun m r q =>
    frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.proj r : (Fin 3 → ℝ) →L[ℝ] ℝ)
      (hns.of_le (by simp)) m q
  have hdd : ∀ i r, ContDiff ℝ ∞ ((fun q => dn q i r) ∘ proj) := fun i r =>
    (ContinuousLinearMap.proj r : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp
      (contDiff_frameDeriv_torusFrame hns i)
  have hddd : ∀ m i r q, frameDeriv torusFrame m (fun y => dn y i r) q = ddn q m i r :=
    fun m i r q => frameDeriv_torusFrame_clm_comp
      (ContinuousLinearMap.proj r : (Fin 3 → ℝ) →L[ℝ] ℝ)
      ((contDiff_frameDeriv_torusFrame hns i).of_le (by simp)) m q
  have hsymm : ∀ q m i, ddn q m i = ddn q i m :=
    fun q m i => frameDeriv_torusFrame_comm hns m i q
  set cr : FlatTorus 3 → Fin 3 → Fin 3 → ℝ :=
    fun q i => crossProduct (dn q i) (n q) with hcrdef
  have hcre : ∀ q i r, cr q i r =
      dn q i (r + 1) * n q (r + 2) - dn q i (r + 2) * n q (r + 1) := by
    intro q i r
    fin_cases r <;> simp [hcrdef, cross_apply]
  have hcrs : ∀ i r, ContDiff ℝ ∞ ((fun q => cr q i r) ∘ proj) := by
    intro i r
    simp only [hcre]
    exact ((hdd i (r + 1)).mul (hn (r + 2))).sub ((hdd i (r + 2)).mul (hn (r + 1)))
  have hcrd : ∀ m i r q, frameDeriv torusFrame m (fun y => cr y i r) q =
      (crossProduct (ddn q m i) (n q) + crossProduct (dn q i) (dn q m)) r := by
    intro m i r q
    have h1 : ∀ r, ContDiff ℝ 1 ((fun q => n q r) ∘ proj) := fun r => (hn r).of_le (by simp)
    have h2 : ∀ r, ContDiff ℝ 1 ((fun q => dn q i r) ∘ proj) :=
      fun r => (hdd i r).of_le (by simp)
    have h3 : ∀ a b : Fin 3, ContDiff ℝ 1 ((fun q => dn q i a * n q b) ∘ proj) :=
      fun a b => (h2 a).mul (h1 b)
    simp only [hcre]
    have h4 : ∀ a b : Fin 3, ContDiff ℝ 1 ((fun q => -dn q i a * n q b) ∘ proj) :=
      fun a b => (h2 a).neg.mul (h1 b)
    have h5 : ∀ a, frameDeriv torusFrame m (fun y => -dn y i a) q = -ddn q m i a := fun a => by
      rw [← hddd m i a q]
      exact frameDeriv_torusFrame_clm_comp (-ContinuousLinearMap.id ℝ ℝ) (h2 a) m q
    simp only [sub_eq_add_neg, ← neg_mul]
    rw [frameDeriv_fun_add torusFrame m
      (((contMDiff_iff_contDiff_comp_proj _).2 (h3 _ _)).mdifferentiableAt one_ne_zero)
      (((contMDiff_iff_contDiff_comp_proj _).2 (h4 _ _)).mdifferentiableAt one_ne_zero),
      frameDeriv_torusFrame_mul (h2 _) (h1 _), frameDeriv_torusFrame_mul (h2 _).neg (h1 _), h5]
    simp only [hnd, hddd]
    fin_cases r <;> simp [cross_apply] <;> ring
  -- the connection of the field and its derivatives
  set p : Fin 3 → Fin 3 → FlatTorus 3 → ℝ :=
    fun i r q => fieldConnection (n q) (dn q) (c.1 q).1.2 i r with hpdef
  set dp : Fin 3 → Fin 3 → Fin 3 → FlatTorus 3 → ℝ := fun m i r q =>
    fieldConnectionDeriv (n q) (dn q) (ddn q) (c.1 q).1.2 (fun m i => ((c.1 q).2 m).2 i) m i r
    with hdpdef
  have hp : ∀ i r, MemFrameL2Sobolev (isLocalFrameOn_torusFrame (d := 3)) 1 (p i r) := by
    intro i r
    have h1 := memFrameL2Sobolev_torusFrame 1 ((hcrs i r).of_le (by simp))
    have h2 := MemFrameL2Sobolev.smul_of_contMDiff
      ((contMDiff_iff_contDiff_comp_proj _).2 (hn r))
      (configuration_clm_memFrameL2Sobolev c (formCoord i))
    refine ((h1.add h2).const_smul (-(1 / 2 : ℝ))).congr_ae (ae_of_all _ fun q => ?_)
    simp [hpdef, hcrdef, fieldConnection, mul_comm]
  have hdp : ∀ m i r, IsWeakFrameDeriv (isLocalFrameOn_torusFrame (d := 3)) m (p i r) (dp m i r) ∧
      MemLp (dp m i r) 2 (haar 3) := by
    intro m i r
    have h1 := isWeakFrameDeriv_torusFrame ((hcrs i r).of_le (by simp)) m
    obtain ⟨-, g2, hw2⟩ := isWeakFrameDeriv_smul_of_contDiff (d := 3) (j := m)
      ((hn r).of_le (by simp)) (configuration_clm_memLp c (formCoord i))
      (configuration_clm_memLp_deriv c (formCoord i) m)
      (configuration_clm_isWeakFrameDeriv c (formCoord i) m)
    have g1 : MemLp (frameDeriv torusFrame m fun y => cr y i r) 2 (haar 3) :=
      memLp_haar_of_continuous (continuous_frameDeriv_torusFrame ((hcrs i r).of_le (by simp)) m) 2
    refine ⟨((h1.add hw2).const_smul (-(1 / 2 : ℝ))).congr (ae_of_all _ fun q => ?_)
      (ae_of_all _ fun q => ?_), ((g1.add g2).const_smul (-(1 / 2 : ℝ))).ae_eq
      (ae_of_all _ fun q => ?_)⟩
    · simp [hpdef, hcrdef, fieldConnection, mul_comm]
    · simp [hdpdef, hcrd, hnd, fieldConnectionDeriv]; ring
    · simp [hdpdef, hcrd, hnd, fieldConnectionDeriv]; ring
  -- the divergence term has integral zero
  have hG : IntegralZero fun q => ∑ k, divergenceTerm (c.1 q).1.1 (fun i => ((c.1 q).2 i).1)
      (fun j r => p j r q) (fun i j r => dp i j r q) k := by
    refine integralZero_sum _ fun k _ => integralZero_divergenceTerm
      (configuration_clm_memFrameL2Sobolev c (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
      (fun i => configuration_clm_isWeakFrameDeriv c
        (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) i)
      (fun i => configuration_clm_memLp_deriv c (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) i)
      hp (fun i j r => (hdp i j r).1) (fun i j r => (hdp i j r).2) k
  -- the density of the Weitzenböck formula
  let N : FlatTorus 3 → ℝ := fun q =>
    ∑ i, normSq (((c.1 q).2 i).1 + (c.1 q).1.1 * imQ fun r => p i r q)
  refine ⟨N, fun q => Finset.sum_nonneg fun i _ => Quaternion.normSq_nonneg, ?_⟩
  have hc' : ∀ᵐ q ∂haar 3, seibergWittenAt (isLocalFrameOn_torusFrame (d := 3)) u η q
      (c.1 q) = 0 := by
    rw [← frameVolume_torusFrame_eq_haar]
    exact hc
  have hNG : ∀ᵐ q ∂haar 3, N q + (1 / 8) * normSq (c.1 q).1.1 ^ 2
      + (1 / 2) * ∑ k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] *
          ∑ r, n q r * unitPairing k r (c.1 q).1.1 (c.1 q).1.1 =
      ∑ k, divergenceTerm (c.1 q).1.1 (fun i => ((c.1 q).2 i).1)
        (fun j r => p j r q) (fun i j r => dp i j r q) k := by
    filter_upwards [hc'] with q hq
    rw [seibergWittenAt, Prod.mk_eq_zero] at hq
    obtain ⟨hD, hF⟩ := hq
    obtain ⟨hnn, hortho⟩ := hunit q
    refine weitzenbock_field_of_equations (c.1 q).1.2 (fun m i => ((c.1 q).2 m).2 i)
      (fun k => η q ![torusFrame (k + 1) q, torusFrame (k + 2) q]) hnn hortho
      (hsymm q) (c.1 q).1.1 (fun i => ((c.1 q).2 i).1) ?_ fun k => ?_
    · rw [← hD, dirac]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdir := frameDeriv_imQ_direction_of_contMDiff (isLocalFrameOn_torusFrame (d := 3))
        (u := u) ((contMDiff_iff_contDiff_comp_proj _).2 (hns.of_le (by simp))) i q
      simp only [← hndef] at hdir
      simp only [clifford, spinorDeriv, spinCoeff_torusFrame, zero_mul, smul_zero, add_zero,
        ← hndef, hdir]
      rw [mul_assoc (c.1 q).1.1, imQ_mul_imQ_of_dotProduct_eq_zero (hortho i)]
      congr 1
      have e : imQ (fieldConnection (n q) (dn q) (c.1 q).1.2 i) = -(1 / 2 : ℝ) •
          (imQ (crossProduct (dn q i) (n q)) + (c.1 q).1.2 i • imQ (n q)) := by
        ext <;> simp [fieldConnection, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      rw [e, hdndef]
      simp only [mul_smul_comm, mul_add, smul_add]
      module
    · have h := congrFun hF k
      simp only [curvature, structureFunction_torusFrame, zero_mul, Finset.sum_const_zero,
        sub_zero, im_quadratic_single_eq, Pi.zero_apply, ← hndef] at h
      linarith
  exact hG.congr hNG

/-- **Unperturbed monopoles of the flat three-torus have no spinor.**  Let `u` be a smooth field
without zeros on the flat three-torus with its coordinate frame.  The spinor of every monopole
of class `L²_1` for a two-form with vanishing components vanishes almost everywhere. -/
theorem IsMonopole.ae_spinor_eq_zero_torusFrame
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ q, u q ≠ 0)
    {η : (q : FlatTorus 3) → TangentSpace (𝓡 3) q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ᵐ q ∂haar 3, ∀ k, η q ![torusFrame (k + 1) q, torusFrame (k + 2) q] = 0)
    {c : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hc : IsMonopole (isLocalFrameOn_torusFrame (d := 3)) u η c) :
    ∀ᵐ q ∂haar 3, (c.1 q).1.1 = 0 := by
  obtain ⟨N, hN0, hN⟩ := hc.integralZero_weitzenbock_torusFrame hu hu0
  have h : IntegralZero fun q => N q + (1 / 8) * normSq (c.1 q).1.1 ^ 2 :=
    hN.congr (hη.mono fun q hq => by simp [hq])
  filter_upwards [h.ae_eq_zero fun q => add_nonneg (hN0 q) (by positivity)] with q hq
  have h2 : normSq (c.1 q).1.1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (normSq (c.1 q).1.1), hN0 q]
  exact Quaternion.normSq_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

end SeibergWitten
