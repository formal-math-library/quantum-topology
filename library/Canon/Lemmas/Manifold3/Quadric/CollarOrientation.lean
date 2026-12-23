/-
The sign of the collar of the disc bundle of the quadric against the standard orientation of
real projective three-space.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereChart
import Canon.Lemmas.Manifold3.ProjectiveCover
import Canon.Lemmas.Manifold3.Quadric.CollarSmooth
import Canon.Lemmas.Manifold3.Quadric.RulingDeriv

/-!
# The orientation of the collar of the quadric

At the point `(0, ±1)` the collar `(s, ±p) ↦ (√(1 + t²) p i p̄, t p j p̄)`, `t = 1/8 - s`, read
through the immersion of the quadric in `ℝ⁴` and the central projection `v ↦ ±(1 + v) / |1 + v|`,
has a derivative of positive determinant.  So on `(-1/16, 1/16) × ℝP³` it carries the product of
the line with `Manifold3.projectiveOrientation` to the complex orientation of the quadric.

## Main results

* `Manifold3.Quadric.preservesAt_collar`: the collar reverses orientation for the orientation
  `-projectiveOrientation` of projective space.
-/

open Metric Module
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace Manifold3

namespace Quadric

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four

/-- The point `±(1 + v) / |1 + v|` of projective space over a vector `v` of `ℝ³`. -/
def centralPoint (v : EuclideanSpace ℝ (Fin 3)) : SphereQuotient Quaternion.signSubgroup :=
  projectiveCover (Manifold.gnomonicChart.symm v)

/-- The parametrisation `centralPoint` is differentiable. -/
theorem mdifferentiable_centralPoint : MDifferentiable (𝓡 3) (𝓡 3) centralPoint := by
  have h : ContMDiff (𝓡 3) (𝓡 3) ω (fun v => Manifold.gnomonicChart.symm v) :=
    ContMDiff.codRestrict_sphere Manifold.contDiff_gnomonicInvFun.contMDiff
      fun v => (Manifold.gnomonicChart.symm v).2
  exact fun v => ((contMDiff_projectiveCover.comp h) v).mdifferentiableAt (by simp)

/-- The parametrisation `centralPoint` preserves orientation at `0`. -/
theorem preservesAt_centralPoint :
    (Manifold.Orientation.euclidean 3).PreservesAt projectiveOrientation centralPoint 0 := by
  have h : ContMDiff (𝓡 3) (𝓡 3) ω (fun v => Manifold.gnomonicChart.symm v) :=
    ContMDiff.codRestrict_sphere Manifold.contDiff_gnomonicInvFun.contMDiff
      fun v => (Manifold.gnomonicChart.symm v).2
  refine (preserves_projectiveCover _).comp (f := fun v => Manifold.gnomonicChart.symm v) ?_
    ((contMDiff_projectiveCover _).mdifferentiableAt (by simp))
    ((h 0).mdifferentiableAt (by simp))
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 ((h 0).mdifferentiableAt (by simp))]
  have hn : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => 1 + ‖v‖ ^ 2)
        (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 3))).norm_sq.const_add 1).congr_fderiv
        (by simp)
    have h2 := h1.sqrt (by simp)
    rw [smul_zero] at h2
    have h3 := (hasDerivAt_inv (x := Real.sqrt (1 + ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2))
      (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 3)) h2
    rwa [smul_zero] at h3
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[0, v 0, v 1, v 2]
        map_add' := fun v w => by ext i; fin_cases i <;> simp
        map_smul' := fun r v => by ext i; fin_cases i <;> simp }
  have hv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) =>
      (!₂[1, v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 4))) D 0 := by
    have he : (fun v : EuclideanSpace ℝ (Fin 3) =>
        (!₂[1, v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 4))) =
        fun v => EuclideanSpace.single 0 1 + D v := by
      funext v
      ext i
      fin_cases i <;> simp [D]
    rw [he]
    exact D.hasFDerivAt.const_add _
  have hD : HasFDerivAt
      (fun v => (Manifold.gnomonicChart.symm v : EuclideanSpace ℝ (Fin 4))) D 0 :=
    (hn.fun_smul hv).congr_fderiv (by simp)
  have hcons : (Fin.cons (Manifold.gnomonicChart.symm 0 : EuclideanSpace ℝ (Fin 4))
      fun j => D (EuclideanSpace.single j (1 : ℝ)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · ext k
      fin_cases k <;> simp [Manifold.coe_gnomonicChart_symm, Manifold.gnomonicInvFun]
    · rw [Fin.cons_succ]
      ext k
      fin_cases j <;> fin_cases k <;> simp [D]
  rw [hD.fderiv, hcons, Basis.det_self]
  exact one_pos

/-- The collar at `(s, centralPoint v)` in coordinates: with `t = 1/8 - s`, `N = 1 + |v|²` and
`p = 1 + v` it is `(√(1 + t²) p i p̄ / N, t p j p̄ / N)`. -/
theorem collar_val_centralPoint {s : ℝ} (hs : |s| < 1 / 16) (v : EuclideanSpace ℝ (Fin 3)) :
    (collar (s, centralPoint v)).val =
      (√(1 + (1 / 8 - s) ^ 2) • ((1 + ‖v‖ ^ 2)⁻¹ •
          !₂[1 + v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2, 2 * (v 0 * v 1 + v 2), 2 * (v 0 * v 2 - v 1)]),
        (1 / 8 - s) • ((1 + ‖v‖ ^ 2)⁻¹ •
          !₂[2 * (v 0 * v 1 - v 2), 1 - v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2,
            2 * (v 1 * v 2 + v 0)])) := by
  rw [centralPoint, projectiveCover_def, collar_val_mk hs]
  obtain ⟨r, hr⟩ : ∃ r, r = (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℍ[ℝ], p = ((Quaternion.unitSphereHomeomorph.symm
      (Manifold.gnomonicChart.symm v) : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) := ⟨_, rfl⟩
  have hq : p.re = r ∧ p.imI = r * v 0 ∧ p.imJ = r * v 1 ∧ p.imK = r * v 2 := by
    have h : Quaternion.linearIsometryEquivTuple p = Manifold.gnomonicInvFun v := by
      rw [hp, ← Quaternion.coe_unitSphereHomeomorph, Homeomorph.apply_symm_apply,
        Manifold.coe_gnomonicChart_symm]
    have h' : (!₂[p.re, p.imI, p.imJ, p.imK] : EuclideanSpace ℝ (Fin 4)) =
        !₂[r, r * v 0, r * v 1, r * v 2] := by
      refine h.trans ?_
      ext k
      fin_cases k <;> simp [Manifold.gnomonicInvFun, hr]
    exact ⟨by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h',
      by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) h',
      by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h',
      by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) h'⟩
  have h2 : (1 + ‖v‖ ^ 2)⁻¹ = r ^ 2 := by
    rw [hr, inv_pow, Real.sq_sqrt (by positivity)]
  obtain ⟨q0, q1, q2, q3⟩ := hq
  rw [h2]
  have hconj : ∀ e : ℍ[ℝ], e.re = 0 → imVec (p * e * star p) =
      r ^ 2 • !₂[(1 + v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) * e.imI + 2 * (v 0 * v 1 - v 2) * e.imJ +
          2 * (v 0 * v 2 + v 1) * e.imK,
        2 * (v 0 * v 1 + v 2) * e.imI + (1 - v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) * e.imJ +
          2 * (v 1 * v 2 - v 0) * e.imK,
        2 * (v 0 * v 2 - v 1) * e.imI + 2 * (v 1 * v 2 + v 0) * e.imJ +
          (1 - v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2) * e.imK] := by
    intro e he
    refine ext_three ?_ ?_ ?_ <;>
      simp [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul,
        he, q0, q1, q2, q3] <;> ring
  refine Prod.ext ?_ ?_ <;> simp only [collarPair, Quaternion.adPair, ← hp]
  · refine (congrArg (√(1 + (1 / 8 - s) ^ 2) • ·) (hconj ⟨0, 1, 0, 0⟩ rfl)).trans ?_
    congr 2
    refine ext_three ?_ ?_ ?_ <;> simp
  · refine (congrArg ((1 / 8 - s) • ·) (hconj ⟨0, 0, 1, 0⟩ rfl)).trans ?_
    congr 2
    refine ext_three ?_ ?_ ?_ <;> simp

/-- The derivative at `(0, 0)` of the collar in the coordinates `(s, v)` of the source and the
immersion in `ℝ⁴`. -/
theorem exists_hasFDerivAt_flat_collar_centralPoint :
    ∃ D : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4),
      HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => flat (collar (q.1, centralPoint q.2)))
        D 0 ∧
      ∀ h : ℝ × EuclideanSpace ℝ (Fin 3),
        D h 0 = -(1 / 8 / √(1 + (1 / 8) ^ 2)) * h.1 - √(1 + (1 / 8) ^ 2) / 4 * h.2 0 ∧
        D h 1 = -(1 / 4) * h.2 2 - 2 * √(1 + (1 / 8) ^ 2) ^ 2 * h.2 1 ∧
        D h 2 = 2 * √(1 + (1 / 8) ^ 2) * h.2 2 + √(1 + (1 / 8) ^ 2) / 4 * h.2 1 ∧
        D h 3 = -h.1 - 1 / 32 * h.2 0 := by
  have hs : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))) 0 := hasFDerivAt_fst
  have hv : ∀ i : Fin 3, HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) 0 := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt
  have hN : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 + ‖q.2‖ ^ 2)⁻¹)
      (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => 1 + ‖q.2‖ ^ 2)
        (0 : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_snd.norm_sq.const_add 1).congr_fderiv (by simp)
    have h2 := (hasDerivAt_inv (x := 1 + ‖(0 : ℝ × EuclideanSpace ℝ (Fin 3)).2‖ ^ 2)
      (by simp)).comp_hasFDerivAt (0 : ℝ × EuclideanSpace ℝ (Fin 3)) h1
    rwa [smul_zero] at h2
  have eN : (1 + ‖(0 : ℝ × EuclideanSpace ℝ (Fin 3)).2‖ ^ 2)⁻¹ = 1 := by simp
  have ht := hs.const_sub (1 / 8)
  have hS := ((ht.pow 2).const_add 1).sqrt (ne_of_gt (by positivity))
  have hu0 := hasFDerivAt_mul_of_eq_one hN eN
    (((((hv 0).pow 2).const_add 1).fun_sub ((hv 1).pow 2)).fun_sub ((hv 2).pow 2))
  have hu1 := hasFDerivAt_mul_of_eq_one hN eN
    ((((hv 0).fun_mul (hv 1)).fun_add (hv 2)).const_mul 2)
  have hu2 := hasFDerivAt_mul_of_eq_one hN eN
    ((((hv 0).fun_mul (hv 2)).fun_sub (hv 1)).const_mul 2)
  have hw0 := hasFDerivAt_mul_of_eq_one hN eN
    ((((hv 0).fun_mul (hv 1)).fun_sub (hv 2)).const_mul 2)
  have hw1 := hasFDerivAt_mul_of_eq_one hN eN
    (((((hv 0).pow 2).const_sub 1).fun_add ((hv 1).pow 2)).fun_sub ((hv 2).pow 2))
  have hw2 := hasFDerivAt_mul_of_eq_one hN eN
    ((((hv 1).fun_mul (hv 2)).fun_add (hv 0)).const_mul 2)
  have ha0 := hS.fun_mul hu0
  have ha1 := hS.fun_mul hu1
  have ha2 := hS.fun_mul hu2
  have hb0 := ht.fun_mul hw0
  have hb1 := ht.fun_mul hw1
  have hb2 := ht.fun_mul hw2
  have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => flat (collar (q.1, centralPoint q.2)))
      =ᶠ[𝓝 0] fun q => flatMap
        (√(1 + (1 / 8 - q.1) ^ 2) • ((1 + ‖q.2‖ ^ 2)⁻¹ •
            !₂[1 + q.2 0 ^ 2 - q.2 1 ^ 2 - q.2 2 ^ 2, 2 * (q.2 0 * q.2 1 + q.2 2),
              2 * (q.2 0 * q.2 2 - q.2 1)]),
          (1 / 8 - q.1) • ((1 + ‖q.2‖ ^ 2)⁻¹ •
            !₂[2 * (q.2 0 * q.2 1 - q.2 2), 1 - q.2 0 ^ 2 + q.2 1 ^ 2 - q.2 2 ^ 2,
              2 * (q.2 1 * q.2 2 + q.2 0)])) + EuclideanSpace.single 0 4 := by
    have hopen : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 3) | |q.1| < 1 / 16} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds (show |(0 : ℝ × EuclideanSpace ℝ (Fin 3)).1| < 1 / 16 by simp)]
      with q hq
    rw [flat, chartMap_val, collar_val_centralPoint hq]
  have k0 := ((hb2.const_sub 1).fun_mul ha0).fun_sub (ha2.fun_mul hb0)
  have k1 := ((hb2.const_sub 1).fun_mul hb0).fun_add (ha2.fun_mul ha0)
  have k2 := ((hb2.const_sub 1).fun_mul ha1).fun_sub (ha2.fun_mul hb1)
  have k3 := ((hb2.const_sub 1).fun_mul hb1).fun_add (ha2.fun_mul ha1)
  have hmain : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      flat (collar (q.1, centralPoint q.2))) 0 := by
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.add_const _ ?_) hfun
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    exacts [k0.differentiableAt, k1.differentiableAt, k2.differentiableAt, k3.differentiableAt]
  refine ⟨_, hmain.hasFDerivAt, fun h => ?_⟩
  have hD := hmain.hasFDerivAt.congr_of_eventuallyEq hfun.symm
  have hcoord : ∀ i : Fin 4, HasFDerivAt _ _ (0 : ℝ × EuclideanSpace ℝ (Fin 3)) := fun i =>
    hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.1
      ((hasFDerivAt_add_const_iff _).1 hD).hasFDerivWithinAt i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (DFunLike.congr_fun ((hcoord 0).unique k0) h).trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun ((hcoord 1).unique k1) h).trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun ((hcoord 2).unique k2) h).trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun ((hcoord 3).unique k3) h).trans ?_
    simp
    ring

/-- The standard basis of the product of the line and `ℝ³`. -/
def lineSpaceBasis : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  ((Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
    (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4)

/-- The collar carries the product of the line with `projectiveOrientation` to the complex
orientation of the quadric at `(0, ±1)`. -/
theorem preservesAt_collar_centralPoint :
    (Manifold.lineOrientation.prod projectiveOrientation).PreservesAt Space.orientation collar
      (0, centralPoint 0) := by
  obtain ⟨D, hD, hDapp⟩ := exists_hasFDerivAt_flat_collar_centralPoint
  have hn : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have hmD : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => flat (collar (q.1, centralPoint q.2))) 0 D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hasMFDerivAt_iff_hasFDerivAt.2 hD
  have hG : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (Manifold.Orientation.euclidean 4)
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => flat (collar (q.1, centralPoint q.2))) 0 := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hn finrank_euclideanSpace_fin
      lineSpaceBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ?_ ?_ ?_
    · have h := _root_.Orientation.prod_reindex_orientation (finrank_self ℝ)
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) (Basis.singleton (Fin 1) ℝ)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (hn.symm : 1 + 3 = _)
      rw [Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at h
      exact h
    · exact (Basis.orientation_reindex _ _).symm
    rw [hmD.mfderiv]
    set S := √(1 + (1 / 8 : ℝ) ^ 2) with hS
    have hS0 : 0 < S := Real.sqrt_pos.2 (by norm_num)
    have hS2 : S ^ 2 = 65 / 64 := by
      rw [hS, Real.sq_sqrt (by norm_num)]
      norm_num
    have hval : ∀ i : Fin 4, D (lineSpaceBasis i) =
        ![!₂[-(1 / 8 / S), 0, 0, -1], !₂[-(S / 4), 0, 0, -(1 / 32)],
          !₂[0, -(2 * S ^ 2), S / 4, 0], !₂[0, -(1 / 4), 2 * S, 0]] i := by
      intro i
      have e : ∀ (j : Fin 4) (x : Fin 1 ⊕ Fin 3),
          (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm j = x → lineSpaceBasis j =
            Sum.elim (fun _ => ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))))
              (fun k => (0, EuclideanSpace.single k 1)) x := by
        intro j x hx
        rw [lineSpaceBasis, Basis.reindex_apply, hx, Basis.prod_apply]
        rcases x with x | x <;> simp
      have e0 := e 0 (Sum.inl 0) (by decide)
      have e1 := e 1 (Sum.inr 0) (by decide)
      have e2 := e 2 (Sum.inr 1) (by decide)
      have e3 := e 3 (Sum.inr 2) (by decide)
      obtain ⟨h0, h1, h2, h3⟩ := hDapp (lineSpaceBasis i)
      fin_cases i <;> simp [e0, e1, e2, e3] at h0 h1 h2 h3 ⊢ <;>
        (ext k; fin_cases k <;> simp [h0, h1, h2, h3])
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (![!₂[-(1 / 8 / S), 0, 0, -1], !₂[-(S / 4), 0, 0, -(1 / 32)],
          !₂[0, -(2 * S ^ 2), S / 4, 0], !₂[0, -(1 / 4), 2 * S, 0]] :
            Fin 4 → EuclideanSpace ℝ (Fin 4)) := by
      rw [Basis.det_apply, Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Basis.toMatrix_apply]
      field_simp
      nlinarith
    exact lt_of_lt_of_eq hdet (congrArg _ (funext hval)).symm
  have hq : Prod.map id centralPoint (0 : ℝ × EuclideanSpace ℝ (Fin 3)) = (0, centralPoint 0) := rfl
  have hid : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.map id centralPoint) (0 : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    mdifferentiableAt_id.prodMap (mdifferentiable_centralPoint _)
  have hcd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) collar (0, centralPoint 0) :=
    (isLocalDiffeomorphAt_collar _ (by simp)).contMDiffAt.mdifferentiableAt (by simp)
  have hflat : MDifferentiableAt (𝓡∂ 4) (𝓡 4) flat (collar (0, centralPoint 0)) :=
    (contMDiff_flat _).mdifferentiableAt (by simp)
  have hP : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (Manifold.lineOrientation.prod projectiveOrientation) (Prod.map id centralPoint)
      (0 : ℝ × EuclideanSpace ℝ (Fin 3)) :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
      preservesAt_centralPoint mdifferentiableAt_id (mdifferentiable_centralPoint _)
  have h1 := hP.of_comp_right (ψ := flat ∘ collar) hG (hflat.comp _ hcd) hid
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := flat)
    (preserves_flat _) h1 hflat hcd

/-- **With `-projectiveOrientation` on projective space the collar reverses orientation** on
`(-1/16, 1/16) × ℝP³`. -/
theorem preservesAt_collar {p : ℝ × SphereQuotient Quaternion.signSubgroup}
    (hp : |p.1| < 1 / 16) :
    (Manifold.lineOrientation.prod (-projectiveOrientation)).PreservesAt (-Space.orientation)
      collar p := by
  have hU : IsPreconnected {p : ℝ × SphereQuotient Quaternion.signSubgroup | |p.1| < 1 / 16} := by
    have h : {p : ℝ × SphereQuotient Quaternion.signSubgroup | |p.1| < 1 / 16} =
        Set.Ioo (-(1 / 16 : ℝ)) (1 / 16) ×ˢ Set.univ := by
      ext p
      simp [abs_lt]
    rw [h]
    exact isPreconnected_Ioo.prod isPreconnected_univ
  rw [Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.preservesAt_neg_neg_iff.2
    (preservesAt_collar_centralPoint.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      hU (fun x hx => isLocalDiffeomorphAt_collar x hx)
      (show ((0 : ℝ), centralPoint 0) ∈ {p : ℝ × SphereQuotient Quaternion.signSubgroup |
        |p.1| < 1 / 16} by simp) hp)

end Quadric

end Manifold3
