/-
The unitary gauge of a monopole on a flat neck.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAlgebra
import Canon.Lemmas.SeibergWitten.Cylinder.EndDecayAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The unitary gauge

Where the part `α` of a spinor has no zero, the phase `P = conj α / |α|` is a gauge transformation
of modulus one which makes `α` real and positive.  It moves the gauge field to `-2 Im (conj α ∇α)`
over `|α|²`, so the new configuration is made of gauge invariants, solves the flat equations where
the old one does and is close to the constant solution as soon as `|α|²` is close to `4 r`, `|β|²`
and the covariant derivatives of `α` are small.  On flat space a phase acts linearly, so its
equivariance is checked in coordinates; `SeibergWitten.seibergWittenAt_gaugeJet` is the general
frame form.

## Main definitions

* `SeibergWitten.Cylinder.phaseRotate`: the action of a phase on a spinor.
* `SeibergWitten.Cylinder.unitaryField`: the configuration in the unitary gauge, less `2 √r`.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_phaseRotate`: a phase preserves the flat equations.
* `SeibergWitten.Cylinder.seibergWittenAt_unitaryField`: the monopole in the unitary gauge.
* `SeibergWitten.Cylinder.pairing_unitaryField_le`: it is close to the constant solution.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold Real

noncomputable section

namespace SeibergWitten.Cylinder

/-- The phase `p + q i` acting on a spinor. -/
def phaseRotate (p q : ℝ) (ψ : ℍ[ℝ]) : ℍ[ℝ] :=
  ⟨p * ψ.re - q * ψ.imI, p * ψ.imI + q * ψ.re, p * ψ.imJ + q * ψ.imK, p * ψ.imK - q * ψ.imJ⟩

/-- The coordinates of a rotated spinor. -/
theorem phaseRotate_components (p q : ℝ) (ψ : ℍ[ℝ]) :
    (phaseRotate p q ψ).re = p * ψ.re - q * ψ.imI ∧
      (phaseRotate p q ψ).imI = p * ψ.imI + q * ψ.re ∧
      (phaseRotate p q ψ).imJ = p * ψ.imJ + q * ψ.imK ∧
      (phaseRotate p q ψ).imK = p * ψ.imK - q * ψ.imJ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The phase `i` as a continuous linear map. -/
private def quarterTurn : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := phaseRotate 0 1
      map_add' := fun u v => by
        ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
          Quaternion.imK_add] <;> simp [phaseRotate] <;> ring
      map_smul' := fun c u => by
        ext <;> simp only [RingHom.id_apply, Quaternion.re_smul, Quaternion.imI_smul,
          Quaternion.imJ_smul, Quaternion.imK_smul] <;> simp [phaseRotate] }

/-- A rotated spinor in terms of the quarter turn. -/
private theorem phaseRotate_eq (p q : ℝ) (ψ : ℍ[ℝ]) :
    phaseRotate p q ψ = p • ψ + q • quarterTurn ψ := by
  ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul] <;> simp [phaseRotate, quarterTurn] <;> ring

/-- A phase with derivative `dp + dq i` commutes with the covariant derivative when the gauge field
moves by twice its angle. -/
theorem covDeriv_phaseRotate {p q dp dq : ℝ} (hu : p ^ 2 + q ^ 2 = 1) (hd : p * dp + q * dq = 0)
    (a : ℝ) (ψ d : ℍ[ℝ]) :
    covDeriv (a + 2 * (p * dq - q * dp)) (phaseRotate p q ψ)
        (phaseRotate p q d + phaseRotate dp dq ψ) =
      phaseRotate p q (covDeriv a ψ d) := by
  obtain ⟨r0, r1, r2, r3⟩ := phaseRotate_components p q ψ
  obtain ⟨d0, d1, d2, d3⟩ := phaseRotate_components p q d
  obtain ⟨s0, s1, s2, s3⟩ := phaseRotate_components dp dq ψ
  obtain ⟨t0, t1, t2, t3⟩ := phaseRotate_components p q (covDeriv a ψ d)
  ext <;> simp only [t0, t1, t2, t3] <;>
    simp only [covDeriv, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, r0, r1, r2, r3, d0, d1, d2, d3, s0, s1, s2, s3]
  · linear_combination (p * ψ.re - q * ψ.imI) * hd + (-(dp * ψ.re) + dq * ψ.imI) * hu
  · linear_combination (p * ψ.imI + q * ψ.re) * hd - (dp * ψ.imI + dq * ψ.re) * hu
  · linear_combination (p * ψ.imJ + q * ψ.imK) * hd - (dp * ψ.imJ + dq * ψ.imK) * hu
  · linear_combination (p * ψ.imK - q * ψ.imJ) * hd - (dp * ψ.imK - dq * ψ.imJ) * hu

variable {r : ℝ} {η : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **A phase preserves the flat equations**: if the first derivatives of the phase are `dp`, `dq`
and the new derivatives `b'` of the gauge field have the same curl. -/
theorem seibergWittenAt_phaseRotate (x : Fin 3 → ℝ)
    (hη : ∀ k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    {p q : ℝ} {dp dq : Fin 3 → ℝ} (hu : p ^ 2 + q ^ 2 = 1) (hd : ∀ k, p * dp k + q * dq k = 0)
    {ψ : ℍ[ℝ]} {a : Fin 3 → ℝ} {d : Fin 3 → ℍ[ℝ]} {b b' : Fin 3 → Fin 3 → ℝ}
    (hb : ∀ k l, b' k l - b' l k = b k l - b l k)
    (h : seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((ψ, a), fun i => (d i, b i)) = 0) :
    seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((phaseRotate p q ψ, fun k => a k + 2 * (p * dq k - q * dp k)),
        fun i => (phaseRotate p q (d i) + phaseRotate (dp i) (dq i) ψ, b' i)) = 0 := by
  obtain ⟨⟨e0, e1, e2, e3⟩, f0, f1, f2⟩ := (seibergWittenAt_flat_eq_zero_iff x hη _ _ _ _).1 h
  obtain ⟨r0, r1, r2, r3⟩ := phaseRotate_components p q ψ
  refine (seibergWittenAt_flat_eq_zero_iff x hη _ _ _ _).2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [covDeriv_phaseRotate hu (hd _), (phaseRotate_components p q _).1,
      (phaseRotate_components p q _).2.1, (phaseRotate_components p q _).2.2.1,
      (phaseRotate_components p q _).2.2.2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination p * e0 - q * e1
    · linear_combination p * e1 + q * e0
    · linear_combination p * e2 + q * e3
    · linear_combination p * e3 - q * e2
  · rw [hb, f0, r0, r1, r2, r3]
    linear_combination -((ψ.re ^ 2 + ψ.imI ^ 2 - ψ.imJ ^ 2 - ψ.imK ^ 2) / 4) * hu
  · rw [hb, f1, r0, r1, r2, r3]
    linear_combination -((ψ.imI * ψ.imJ + ψ.re * ψ.imK) / 2) * hu
  · rw [hb, f2, r0, r1, r2, r3]
    linear_combination -((ψ.imI * ψ.imK - ψ.re * ψ.imJ) / 2) * hu

variable (r) in
/-- The configuration `(ψ, a)` in the unitary gauge, less the constant solution `(2 √r, 0)`.  It is
meaningful where the part `α` of `ψ` is not zero. -/
def unitaryField (ψ : (Fin 3 → ℝ) → ℍ[ℝ]) (a : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ℍ[ℝ] × (Fin 3 → ℝ) :=
  (phaseRotate ((ψ x).re / √(alphaSq (ψ x))) (-(ψ x).imI / √(alphaSq (ψ x))) (ψ x) -
      ((2 * √r : ℝ) : ℍ[ℝ]),
    fun k => a x k + 2 *
      ((ψ x).re / √(alphaSq (ψ x)) *
          fderiv ℝ (fun y => -(ψ y).imI / √(alphaSq (ψ y))) x (Pi.single k 1) -
        -(ψ x).imI / √(alphaSq (ψ x)) *
          fderiv ℝ (fun y => (ψ y).re / √(alphaSq (ψ y))) x (Pi.single k 1)))

variable {ψ : (Fin 3 → ℝ) → ℍ[ℝ]} {a : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}

/-- A coordinate of a smooth spinor is smooth. -/
private theorem contDiff_coord {n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ) (P : ℍ[ℝ] →ₗ[ℝ] ℝ) :
    ContDiff ℝ n fun y => P (ψ y) :=
  (LinearMap.toContinuousLinearMap P).contDiff.comp hψ

/-- The phase is smooth where `α` is not zero. -/
theorem contDiffAt_phase {n : WithTop ℕ∞} (hψ : ContDiff ℝ n ψ) (hx : alphaSq (ψ x) ≠ 0) :
    ContDiffAt ℝ n (fun y => (ψ y).re / √(alphaSq (ψ y))) x ∧
      ContDiffAt ℝ n (fun y => -(ψ y).imI / √(alphaSq (ψ y))) x := by
  have h0 : ContDiff ℝ n fun y => (ψ y).re := contDiff_coord hψ (QuaternionAlgebra.reₗ (-1) 0 (-1))
  have h1 : ContDiff ℝ n fun y => (ψ y).imI :=
    contDiff_coord hψ (QuaternionAlgebra.imIₗ (-1) 0 (-1))
  have hS : ContDiffAt ℝ n (fun y => √(alphaSq (ψ y))) x :=
    ((h0.pow 2).add (h1.pow 2)).contDiffAt.sqrt hx
  have hne : √(alphaSq (ψ x)) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by unfold alphaSq; positivity) (Ne.symm hx))
  exact ⟨h0.contDiffAt.div hS hne, h1.contDiffAt.neg.div hS hne⟩

/-- The configuration in the unitary gauge is one derivative less smooth. -/
theorem contDiffAt_unitaryField (hψ : ContDiff ℝ 3 ψ) (ha : ContDiff ℝ 2 a)
    (hx : alphaSq (ψ x) ≠ 0) : ContDiffAt ℝ 2 (unitaryField r ψ a) x := by
  obtain ⟨hp, hq⟩ := contDiffAt_phase hψ hx
  have hp2 := hp.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hq2 := hq.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)
  have hψ2 := (hψ.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).contDiffAt (x := x)
  refine ContDiffAt.prodMk (ContDiffAt.sub ?_ contDiffAt_const)
    (contDiffAt_pi.2 fun k => ?_)
  · simp only [phaseRotate_eq]
    exact (hp2.smul hψ2).add (hq2.smul (quarterTurn.contDiff.contDiffAt.comp x hψ2))
  exact ((contDiff_pi.1 ha k).contDiffAt).add (contDiffAt_const.mul
    ((hp2.mul ((hq.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const)).sub
      (hq2.mul ((hp.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const))))

/-- **The monopole in the unitary gauge** solves the flat equations, and its part `α` is real. -/
theorem seibergWittenAt_unitaryField (hψ : ContDiff ℝ 2 ψ) (ha : ContDiff ℝ 1 a)
    (hη : ∀ k, η x ![stdFrame (k + 1) x, stdFrame (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (hx : alphaSq (ψ x) ≠ 0)
    (h : seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
      ((ψ x, a x), fun i => (fderiv ℝ ψ x (Pi.single i 1), fderiv ℝ a x (Pi.single i 1))) = 0) :
    (unitaryField r ψ a x).1.imI = 0 ∧
      seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 0) η x
        ((((2 * √r : ℝ) : ℍ[ℝ]) + (unitaryField r ψ a x).1, (unitaryField r ψ a x).2),
          fun i => ((fderiv ℝ (unitaryField r ψ a) x (Pi.single i 1)).1,
            (fderiv ℝ (unitaryField r ψ a) x (Pi.single i 1)).2)) = 0 := by
  obtain ⟨hp, hq⟩ := contDiffAt_phase hψ hx
  set p : (Fin 3 → ℝ) → ℝ := fun y => (ψ y).re / √(alphaSq (ψ y))
  set q : (Fin 3 → ℝ) → ℝ := fun y => -(ψ y).imI / √(alphaSq (ψ y))
  refine ⟨?_, ?_⟩
  · simp [unitaryField, (phaseRotate_components _ _ _).2.1]
    ring
  set dp : Fin 3 → ℝ := fun k => fderiv ℝ p x (Pi.single k 1)
  set dq : Fin 3 → ℝ := fun k => fderiv ℝ q x (Pi.single k 1)
  have hunit : ∀ y, alphaSq (ψ y) ≠ 0 → p y ^ 2 + q y ^ 2 = 1 := fun y hy => by
    simp only [p, q, div_pow, neg_sq]
    rw [Real.sq_sqrt (by unfold alphaSq; positivity), ← add_div, ← alphaSq, div_self hy]
  have hev : ∀ᶠ y in 𝓝 x, p y ^ 2 + q y ^ 2 = 1 := by
    have hc : Continuous fun y => alphaSq (ψ y) :=
      ((Quaternion.continuous_re.comp hψ.continuous).pow 2).add
        ((Quaternion.continuous_imI.comp hψ.continuous).pow 2)
    filter_upwards [hc.continuousAt.eventually_ne hx] with y hy using hunit y hy
  have hpd := (hp.differentiableAt two_ne_zero).hasFDerivAt
  have hqd := (hq.differentiableAt two_ne_zero).hasFDerivAt
  have hψd := (hψ.differentiable two_ne_zero x).hasFDerivAt
  have hd : ∀ k, p x * dp k + q x * dq k = 0 := fun k => by
    have h1 := ((hpd.pow 2).add (hqd.pow 2)).unique
      ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev)
    have := DFunLike.congr_fun h1 (Pi.single k 1)
    simp at this
    simp only [dp, dq]
    linarith
  have hrot : HasFDerivAt (fun y => p y • ψ y + q y • quarterTurn (ψ y)) _ x :=
    (hpd.smul hψd).add (hqd.smul (quarterTurn.hasFDerivAt.comp x hψd))
  have hP : ∀ k, fderiv ℝ (fun y => phaseRotate (p y) (q y) (ψ y) - ((2 * √r : ℝ) : ℍ[ℝ])) x
      (Pi.single k 1) = phaseRotate (p x) (q x) (fderiv ℝ ψ x (Pi.single k 1)) +
        phaseRotate (dp k) (dq k) (ψ x) := fun k => by
    simp only [phaseRotate_eq]
    rw [(hrot.sub_const ((2 * √r : ℝ) : ℍ[ℝ])).fderiv]
    simp [dp, dq]
    abel
  let g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun l y => a y l + 2 *
    (p y * fderiv ℝ q y (Pi.single l 1) - q y * fderiv ℝ p y (Pi.single l 1))
  have hp2 := ((hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hq2 := ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hg : ∀ l, HasFDerivAt (g l) _ x := fun l =>
    ((hasFDerivAt_pi'.1 (ha.differentiable one_ne_zero x).hasFDerivAt) l).add
      (((hpd.mul (hq2.clm_apply (hasFDerivAt_const (Pi.single l 1 : Fin 3 → ℝ) x))).sub
        (hqd.mul (hp2.clm_apply (hasFDerivAt_const (Pi.single l 1 : Fin 3 → ℝ) x)))).const_mul 2)
  have hW : HasFDerivAt (unitaryField r ψ a)
      ((fderiv ℝ (fun y => phaseRotate (p y) (q y) (ψ y) - ((2 * √r : ℝ) : ℍ[ℝ])) x).prod
        (fderiv ℝ (fun y l => g l y) x)) x :=
    HasFDerivAt.prodMk (DifferentiableAt.hasFDerivAt (by
      simp only [phaseRotate_eq]
      exact (hrot.sub_const _).differentiableAt))
      (hasFDerivAt_pi.2 hg).differentiableAt.hasFDerivAt
  rw [hW.fderiv]
  have hs := hp.isSymmSndFDerivAt (by simp)
  have ht := hq.isSymmSndFDerivAt (by simp)
  have := seibergWittenAt_phaseRotate x hη (hunit x hx) hd
    (b' := fun k l => fderiv ℝ (fun y l => g l y) x (Pi.single k 1) l)
    (b := fun k l => fderiv ℝ a x (Pi.single k 1) l) (fun k l => ?_) h
  · simp only [ContinuousLinearMap.prod_apply, hP]
    simpa [unitaryField, p, q, dp, dq, g] using this
  · rw [(hasFDerivAt_pi.2 hg).fderiv]
    simp only [ContinuousLinearMap.pi_apply]
    simp [hs.eq (Pi.single l 1) (Pi.single k 1), ht.eq (Pi.single l 1) (Pi.single k 1)]
    linear_combination (-4 * (dp k * dq l - dp l * dq k)) * hunit x hx +
      (4 * (p x * dq l - q x * dp l)) * hd k - (4 * (p x * dq k - q x * dp k)) * hd l

/-- The real part in the unitary gauge is `|α| - 2 √r`. -/
theorem unitaryField_re (hx : alphaSq (ψ x) ≠ 0) :
    (unitaryField r ψ a x).1.re = √(alphaSq (ψ x)) - 2 * √r := by
  set R := (ψ x).re
  set I := (ψ x).imI
  set T := √(alphaSq (ψ x))
  have hα : 0 < alphaSq (ψ x) := lt_of_le_of_ne (by unfold alphaSq; positivity) (Ne.symm hx)
  have hT : 0 < T := Real.sqrt_pos.2 hα
  have hT2 : T ^ 2 = R ^ 2 + I ^ 2 := Real.sq_sqrt hα.le
  have e : R / T * R - -I / T * I = T := by
    field_simp
    linear_combination -hT2
  rw [← e]
  simp [unitaryField, phaseRotate_components, R, I, T]

/-- The derivatives of `α` in the unitary gauge are at most the covariant derivatives of `α`. -/
theorem sq_fderiv_unitaryField_re_le (hψ : ContDiff ℝ 3 ψ) (ha : ContDiff ℝ 2 a)
    (hx : alphaSq (ψ x) ≠ 0) (k : Fin 3) :
    (fderiv ℝ (unitaryField r ψ a) x (Pi.single k 1)).1.re ^ 2 ≤
      alphaSq (covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (Pi.single k 1))) := by
  let re' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1) 0 (-1))
  let imI' : ℍ[ℝ] →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1) 0 (-1))
  have hre : ∀ v : ℍ[ℝ], re' v = v.re := fun _ => rfl
  have himI : ∀ v : ℍ[ℝ], imI' v = v.imI := fun _ => rfl
  have hψd := (hψ.differentiable three_ne_zero x).hasFDerivAt
  have hα : 0 < alphaSq (ψ x) := lt_of_le_of_ne (by unfold alphaSq; positivity) (Ne.symm hx)
  have h0 : HasFDerivAt (fun y => (ψ y).re) (re'.comp (fderiv ℝ ψ x)) x :=
    re'.hasFDerivAt.comp x hψd
  have h1 : HasFDerivAt (fun y => (ψ y).imI) (imI'.comp (fderiv ℝ ψ x)) x :=
    imI'.hasFDerivAt.comp x hψd
  have hS := (((h0.pow 2).add (h1.pow 2)).sqrt hx).sub_const (2 * √r)
  have hW := (re'.comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))).hasFDerivAt.comp x
    ((contDiffAt_unitaryField (r := r) hψ ha hx).differentiableAt two_ne_zero).hasFDerivAt
  have hc : Continuous fun y => alphaSq (ψ y) :=
    ((Quaternion.continuous_re.comp hψ.continuous).pow 2).add
      ((Quaternion.continuous_imI.comp hψ.continuous).pow 2)
  have hev : (fun y => √(((fun x => (ψ x).re ^ 2) + fun x => (ψ x).imI ^ 2) y) - 2 * √r) =ᶠ[𝓝 x]
      (re'.comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) ∘ unitaryField r ψ a) := by
    filter_upwards [hc.continuousAt.eventually_ne hx] with y hy
    exact (unitaryField_re (r := r) (a := a) hy).symm
  have e := DFunLike.congr_fun (hW.unique (hS.congr_of_eventuallyEq hev.symm)) (Pi.single k 1)
  simp [hre, himI] at e
  set c := covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (Pi.single k 1)) with hc_def
  set R := (ψ x).re
  set I := (ψ x).imI
  have hT : 0 < √(R ^ 2 + I ^ 2) := Real.sqrt_pos.2 hα
  have e' : (fderiv ℝ (unitaryField r ψ a) x (Pi.single k 1)).1.re * √(R ^ 2 + I ^ 2) =
      R * c.re + I * c.imI := by
    rw [e]
    field_simp
    simp [hc_def, covDeriv, R, I]
    ring
  refine le_of_mul_le_mul_right ?_ (pow_pos hT 2)
  rw [← mul_pow, e', Real.sq_sqrt (by positivity)]
  simp only [alphaSq]
  nlinarith [sq_nonneg (R * c.imI - I * c.re)]

/-- **Closeness in the unitary gauge** through the gauge invariant quantities. -/
theorem pairing_unitaryField_le (hr : 0 < r) (hψ : ContDiff ℝ 1 ψ)
    (hx : r ≤ alphaSq (ψ x)) :
    pairing (unitaryField r ψ a x) (unitaryField r ψ a x) ≤
      (alphaSq (ψ x) - 4 * r) ^ 2 / (4 * r) + betaSq (ψ x) +
        4 / r * ∑ k, alphaSq (covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (Pi.single k 1))) := by
  set R := (ψ x).re
  set I := (ψ x).imI
  set T := √(alphaSq (ψ x))
  have hα : 0 < alphaSq (ψ x) := hr.trans_le hx
  have hT : 0 < T := Real.sqrt_pos.2 hα
  have hT2 : T ^ 2 = R ^ 2 + I ^ 2 := Real.sq_sqrt hα.le
  have hd : ∀ k, (unitaryField r ψ a x).2 k =
      -2 * (R * (covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (Pi.single k 1))).imI -
        I * (covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (Pi.single k 1))).re) / T ^ 2 := fun k => by
    let re' : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1) 0 (-1))
    let imI' : ℍ[ℝ] →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ (-1) 0 (-1))
    have hψd := (hψ.differentiable one_ne_zero x).hasFDerivAt
    have h0 : HasFDerivAt (fun y => (ψ y).re) (re'.comp (fderiv ℝ ψ x)) x :=
      re'.hasFDerivAt.comp x hψd
    have h1 : HasFDerivAt (fun y => (ψ y).imI) (imI'.comp (fderiv ℝ ψ x)) x :=
      imI'.hasFDerivAt.comp x hψd
    have hS := ((h0.pow 2).add (h1.pow 2)).sqrt hα.ne'
    have hne : √(((fun x => (ψ x).re ^ 2) + fun x => (ψ x).imI ^ 2) x) ≠ 0 := hT.ne'
    have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt x hS
    have hp := h0.mul hinv
    have hq := h1.neg.mul hinv
    simp only [unitaryField, div_eq_mul_inv]
    rw [HasFDerivAt.fderiv (show HasFDerivAt (fun y => -(ψ y).imI * (√(alphaSq (ψ y)))⁻¹) _ x
        from hq),
      HasFDerivAt.fderiv (show HasFDerivAt (fun y => (ψ y).re * (√(alphaSq (ψ y)))⁻¹) _ x
        from hp)]
    have hre : ∀ v : ℍ[ℝ], re' v = v.re := fun _ => rfl
    have himI : ∀ v : ℍ[ℝ], imI' v = v.imI := fun _ => rfl
    simp [covDeriv, hre, himI, alphaSq] at hT2 ⊢
    simp only [R, I, T, alphaSq] at *
    field_simp
    linear_combination (a x k * √((ψ x).re ^ 2 + (ψ x).imI ^ 2) ^ 2) * hT2
  have hb : ∀ k, ((unitaryField r ψ a x).2 k) ^ 2 ≤
      4 / r * alphaSq (covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (Pi.single k 1))) := fun k => by
    set c := covDeriv (a x k) (ψ x) (fderiv ℝ ψ x (Pi.single k 1))
    have hn : 0 ≤ alphaSq c := by unfold alphaSq; positivity
    rw [hd, div_pow, div_le_iff₀ (by positivity)]
    calc (-2 * (R * c.imI - I * c.re)) ^ 2 ≤ 4 * (T ^ 2 * alphaSq c) := by
          rw [hT2]
          simp only [alphaSq]
          nlinarith [sq_nonneg (R * c.re + I * c.imI)]
      _ ≤ 4 * (T ^ 2 * alphaSq c) * (T ^ 2 / r) :=
          le_mul_of_one_le_right (by positivity) ((one_le_div hr).2 (by rw [hT2]; exact hx))
      _ = _ := by ring
  have e0 : (unitaryField r ψ a x).1.re = T - 2 * √r := unitaryField_re hα.ne'
  have e1 : (unitaryField r ψ a x).1.imI = 0 := by
    simp [unitaryField, phaseRotate_components]
    ring
  have e2 : (unitaryField r ψ a x).1.imJ ^ 2 + (unitaryField r ψ a x).1.imK ^ 2 = betaSq (ψ x) := by
    have hu : (R / T) ^ 2 + (-I / T) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, ← add_div, ← hT2, div_self (by positivity)]
    simp [unitaryField, phaseRotate_components, betaSq]
    linear_combination ((ψ x).imJ ^ 2 + (ψ x).imK ^ 2) * hu
  have hs : (T - 2 * √r) ^ 2 ≤ (alphaSq (ψ x) - 4 * r) ^ 2 / (4 * r) := by
    rw [le_div_iff₀ (by positivity), show alphaSq (ψ x) - 4 * r = (T - 2 * √r) * (T + 2 * √r) by
      rw [← Real.sq_sqrt hα.le]; linear_combination 4 * Real.sq_sqrt hr.le, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg r]
  rw [Finset.mul_sum]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hb k
  simp only [pairing, ← pow_two, e0, e1]
  linarith

/-- Periods of a configuration are periods of it in the unitary gauge. -/
theorem unitaryField_periodic {l : Fin 3 → ℝ} (hψ : ∀ y, ψ (y + l) = ψ y)
    (ha : ∀ y, a (y + l) = a y) (y : Fin 3 → ℝ) :
    unitaryField r ψ a (y + l) = unitaryField r ψ a y := by
  simp only [unitaryField, hψ, ha, ← fderiv_comp_add_right]

end SeibergWitten.Cylinder
