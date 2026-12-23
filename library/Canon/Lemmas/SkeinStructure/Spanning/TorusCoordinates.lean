/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusPlacement
import Canon.Lemmas.Homfly.FramedSkein.ClosedBraid
import Canon.Lemmas.SkeinStructure.Spanning.AnnulusCoordinates

/-!
# Coordinates of closed curves on the torus

A smooth closed curve on `Circle × Circle` has two smooth angle functions, which advance by
integers over a period.  In the coordinates of a matrix of `SL₂(ℤ)` whose first column is parallel
to these integers the second angle is periodic.

## Main results

* `SkeinStructure.Spanning.exists_adapted_coordinates`: coordinates with periodic second angle.
* `SkeinStructure.Spanning.thickMatrix_expPair`: a matrix on the point with given angles.
* `SkeinStructure.Spanning.injective_mfderiv_expPair`: immersed curves by their angles.
* `SkeinStructure.Spanning.injective_mfderiv_thickMatrix`: matrices act by immersions.
-/

open Set Filter Topology Function Real Matrix
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.Spanning

open Homfly Homfly.TorusPlacement Goldman

/-- A matrix of `SL₂(ℤ)` whose first column is parallel to a given vector. -/
theorem exists_specialLinearGroup_parallel (p q : ℤ) :
    ∃ A : SpecialLinearGroup (Fin 2) ℤ, A 0 0 * q = A 1 0 * p := by
  rcases eq_or_ne (Int.gcd p q) 0 with h | h
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h
    exact ⟨1, by simp⟩
  · obtain ⟨p₀, hp⟩ : (Int.gcd p q : ℤ) ∣ p := Int.gcd_dvd_left p q
    obtain ⟨q₀, hq⟩ : (Int.gcd p q : ℤ) ∣ q := Int.gcd_dvd_right p q
    have hb := Int.gcd_eq_gcd_ab p q
    have hdet : p₀ * Int.gcdA p q + q₀ * Int.gcdB p q = 1 := by
      refine mul_left_cancel₀ (a := (Int.gcd p q : ℤ)) (by exact_mod_cast h) ?_
      calc (Int.gcd p q : ℤ) * (p₀ * Int.gcdA p q + q₀ * Int.gcdB p q)
          = ((Int.gcd p q : ℤ) * p₀) * Int.gcdA p q +
            ((Int.gcd p q : ℤ) * q₀) * Int.gcdB p q := by ring
        _ = Int.gcd p q * 1 := by rw [← hp, ← hq, ← hb, mul_one]
    refine ⟨⟨!![p₀, -Int.gcdB p q; q₀, Int.gcdA p q], by
      rw [Matrix.det_fin_two_of]; linarith⟩, ?_⟩
    show p₀ * q = q₀ * p
    linear_combination p₀ * hq - q₀ * hp

/-- A matrix on the point of the thickened torus with given angles. -/
theorem thickMatrix_expPair (A : SpecialLinearGroup (Fin 2) ℤ) (u w h : ℝ) :
    thickMatrix A ((Circle.exp (2 * π * u), Circle.exp (2 * π * w)), h) =
      ((Circle.exp (2 * π * (A 0 0 * u + A 0 1 * w)),
        Circle.exp (2 * π * (A 1 0 * u + A 1 1 * w))), h) := by
  have hlin : ∀ m n : ℤ, Circle.exp (2 * π * (m * u + n * w)) =
      Circle.exp (2 * π * u) ^ m * Circle.exp (2 * π * w) ^ n := fun m n => by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    ring_nf
  simp only [thickMatrix, hlin]

/-- A closed curve on the torus in adapted coordinates: the second angle is periodic. -/
theorem exists_adapted_coordinates {c : ℝ → Circle × Circle}
    (hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c) (hper : Periodic c 1) :
    ∃ (A : SpecialLinearGroup (Fin 2) ℤ) (u w : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ w ∧
      (∀ s, u (s + 1) = u s + k) ∧ Periodic w 1 ∧ ∀ s, (c s, (0 : ℝ)) =
        thickMatrix A ((Circle.exp (2 * π * u s), Circle.exp (2 * π * w s)), 0) := by
  obtain ⟨x, p, hx, hxp, hxc⟩ := exists_circle_coordinate (contMDiff_fst.comp hc)
    fun s => congrArg Prod.fst (hper s)
  obtain ⟨y, q, hy, hyq, hyc⟩ := exists_circle_coordinate (contMDiff_snd.comp hc)
    fun s => congrArg Prod.snd (hper s)
  obtain ⟨A, hA⟩ := exists_specialLinearGroup_parallel p q
  have hA' : (A 0 0 : ℝ) * q = (A 1 0 : ℝ) * p := by exact_mod_cast hA
  have hdet : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  refine ⟨A, fun s => A 1 1 * x s - A 0 1 * y s, fun s => A 0 0 * y s - A 1 0 * x s,
    A 1 1 * p - A 0 1 * q, (contDiff_const.mul hx).sub (contDiff_const.mul hy),
    (contDiff_const.mul hy).sub (contDiff_const.mul hx), fun s => ?_, fun s => ?_, fun s => ?_⟩
  · show (A 1 1 : ℝ) * x (s + 1) - A 0 1 * y (s + 1) = _
    rw [hxp, hyq]
    push_cast
    ring
  · show (A 0 0 : ℝ) * y (s + 1) - A 1 0 * x (s + 1) = _
    rw [hxp, hyq]
    linear_combination hA'
  · rw [thickMatrix_expPair]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · refine (hxc s).trans (congrArg (fun t => Circle.exp (2 * π * t)) ?_)
      linear_combination (-x s) * hdet
    · refine (hyc s).trans (congrArg (fun t => Circle.exp (2 * π * t)) ?_)
      linear_combination (-y s) * hdet

/-- A curve of the torus given by smooth angles is immersed exactly where the velocity of the
angles is not zero. -/
theorem injective_mfderiv_expPair {u w : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (s : ℝ) : Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1))
      (fun s => (Circle.exp (2 * π * u s), Circle.exp (2 * π * w s))) s) ↔
      deriv u s ≠ 0 ∨ deriv w s ≠ 0 := by
  set c : ℝ → Circle × Circle := fun s => (Circle.exp (2 * π * u s), Circle.exp (2 * π * w s))
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c :=
    (contMDiff_circleExp.comp (contDiff_const.mul hu).contMDiff).prodMk
      (contMDiff_circleExp.comp (contDiff_const.mul hw).contMDiff)
  constructor
  · intro hinj
    by_contra hz
    push Not at hz
    set e : ℝ × ℝ → Circle × Circle := fun p => (Circle.exp p.1, Circle.exp p.2)
    have he : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ e :=
      (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
        (contMDiff_circleExp.comp contDiff_snd.contMDiff)
    have hd : HasDerivAt (fun s => (2 * π * u s, 2 * π * w s)) (0 : ℝ × ℝ) s := by
      have h1 := ((hu.differentiable (by simp)) s).hasDerivAt.const_mul (2 * π)
      have h2 := ((hw.differentiable (by simp)) s).hasDerivAt.const_mul (2 * π)
      rw [hz.1, mul_zero] at h1
      rw [hz.2, mul_zero] at h2
      exact h1.prodMk h2
    have hcomp := mfderiv_comp s (he.mdifferentiableAt (x := (2 * π * u s, 2 * π * w s)) (by simp))
      hd.hasFDerivAt.differentiableAt.mdifferentiableAt
    change mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c s = _ at hcomp
    rw [hcomp] at hinj
    refine (one_ne_zero : (1 : ℝ) ≠ 0) (hinj (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) ?_)
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_zero]
    show mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) e (2 * π * u s, 2 * π * w s) 0 = _
    exact (map_zero _).trans (map_zero _).symm
  · intro hne
    let flat : Circle × Circle → ℂ × ℂ := fun p => ((p.1 : ℂ), (p.2 : ℂ))
    have hflat : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ flat :=
      (ClosedBraidBand.contMDiff_circleCoe.comp contMDiff_fst).prodMk_space
        (ClosedBraidBand.contMDiff_circleCoe.comp contMDiff_snd)
    have hexp : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
        HasDerivAt (fun t => Complex.exp (((2 * π * f t : ℝ) : ℂ) * Complex.I))
          ((((2 * π * deriv f s : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * π * f s : ℝ) : ℂ) * Complex.I)) s := fun hf => by
      simpa only [mul_comm] using
        ((((hf.differentiable (by simp)) s).hasDerivAt.const_mul (2 * π)).ofReal_comp.mul_const
          Complex.I).cexp
    have hd : HasDerivAt (flat ∘ c) (_, _) s := (hexp hu).prodMk (hexp hw)
    have hcomp := mfderiv_comp s (hflat.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (x := s) (by simp))
    refine Injective.of_comp (f := mfderiv _ 𝓘(ℝ, ℂ × ℂ) flat (c s)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hcomp, mfderiv_eq_fderiv]
    show Injective (fderiv ℝ (flat ∘ c) s)
    rw [hd.hasFDerivAt.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_zero] at ht
    refine ht.resolve_right fun h0 => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
    rcases hne with h | h
    · exact h (by simpa [pi_ne_zero, Complex.exp_ne_zero, Complex.I_ne_zero] using h1)
    · exact h (by simpa [pi_ne_zero, Complex.exp_ne_zero, Complex.I_ne_zero] using h2)

/-- The action of a matrix on the thickened torus is an immersion. -/
theorem injective_mfderiv_thickMatrix (A : SpecialLinearGroup (Fin 2) ℤ)
    (p : (Circle × Circle) × ℝ) :
    Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (thickMatrix A) p) := by
  have hinv : thickMatrix A⁻¹ ∘ thickMatrix A = id := by
    funext ⟨⟨a, b⟩, h⟩
    obtain ⟨u, rfl⟩ := Circle.exists_exp_two_pi_mul a
    obtain ⟨w, rfl⟩ := Circle.exists_exp_two_pi_mul b
    have hdet : (A 0 0 : ℝ) * A 1 1 - A 0 1 * A 1 0 = 1 := by
      have h := A.2
      rw [Matrix.det_fin_two] at h
      exact_mod_cast h
    rw [Function.comp_apply, thickMatrix_expPair, thickMatrix_expPair, id_eq]
    have h00 : A⁻¹ 0 0 = A 1 1 := by simp [Matrix.adjugate_fin_two]
    have h01 : A⁻¹ 0 1 = -A 0 1 := by simp [Matrix.adjugate_fin_two]
    have h10 : A⁻¹ 1 0 = -A 1 0 := by simp [Matrix.adjugate_fin_two]
    have h11 : A⁻¹ 1 1 = A 0 0 := by simp [Matrix.adjugate_fin_two]
    rw [h00, h01, h10, h11]
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;>
      refine congrArg (fun t => Circle.exp (2 * π * t)) ?_ <;> push_cast
    · linear_combination u * hdet
    · linear_combination w * hdet
  have hA := (contMDiff_thickMatrix A).mdifferentiableAt (x := p) (by simp)
  have hcomp := mfderiv_comp p
    ((contMDiff_thickMatrix A⁻¹).mdifferentiableAt (x := thickMatrix A p) (by simp)) hA
  rw [hinv, mfderiv_id] at hcomp
  intro v v' hvv
  have := congrArg (fun L => L v) hcomp
  have h' := congrArg (fun L => L v') hcomp
  exact this.trans ((congrArg _ hvv).trans h'.symm)

end SkeinStructure.Spanning
