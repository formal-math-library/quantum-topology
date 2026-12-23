/-
The tube of a cable in orbit coordinates.
-/
import Canon.Knot.Cable
import Canon.Lemmas.Knot.TubeLinkingSphere
import Canon.Lemmas.Manifold3.CableSurgery.IntoTube
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumTube

/-!
# The tube of a cable in orbit coordinates

Let `C` be the curve of type `(s, r)` on the boundary torus of a tube `T`.  The tube of `T(s, r)`
in orbit coordinates misses the circle `a = 0`, so `intoTube T` carries it to a tube of `C`.  When
`T` is zero-framed and preserves orientation so does the new tube, and its framing is `s r`, as
linking numbers of curves in zero-framed tubes do not depend on the tube.

## Main results

* `Manifold3.CableSurgery.exists_cableTube`
-/

open Set Filter Topology
open scoped Manifold ContDiff
open Metric Manifold3.WeightedAction Manifold3.TorusKnotSum Knot

noncomputable section

namespace Manifold3.CableSurgery

variable {u v r s : ℤ}

/-- At a real disc coordinate the tube of the torus knot follows a curve in the tube of the great
circle. -/
theorem exists_sumTubeFun_eq_tubeMap (x : ℝ) :
    ∃ ρ : ℝ, ∀ t : ℝ, sumTubeFun u v r s (t, (x : ℂ)) =
      SphereTube.tubeMap 0 ((r : ℝ) * t, (ρ : ℂ) * Complex.exp (((s : ℝ) * t : ℝ) * Complex.I)) := by
  set a : ℝ := sumRadius r s / Real.sqrt (1 + x ^ 2) * x with ha_def
  have ha : bendDisc (sumRadius r s) (x : ℂ) = (a : ℂ) := by
    rw [bendDisc, ha_def, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
  set α := Real.pi / 4 - Real.arctan a with hα_def
  have hα : 0 < Real.cos α := by
    have h : |a| < 1 := by
      have := norm_bendDisc_sumRadius_lt r s (x : ℂ)
      rwa [ha, Complex.norm_real, Real.norm_eq_abs] at this
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    have h3 : Real.arctan a < Real.pi / 4 := Real.arctan_one ▸ Real.arctan_strictMono h2
    have h4 : -(Real.pi / 4) < Real.arctan a := by
      rw [← Real.arctan_one, ← Real.arctan_neg]
      exact Real.arctan_strictMono h1
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨Real.sin α / Real.cos α, fun t => ?_⟩
  obtain ⟨e1, e2⟩ := coord_of_coe_eq_torusPoint (coe_sumTubeFun_real (u := u) (v := v) t ha)
  have hρ : 0 < (SphereTube.rho ((r : ℝ) * t, ((Real.sin α / Real.cos α : ℝ) : ℂ) *
      Complex.exp (((s : ℝ) * t : ℝ) * Complex.I)))⁻¹ := inv_pos.2 (SphereTube.rho_pos _)
  rw [← ofPair_coord (SphereTube.tubeMap 0 _), fstCoord_tubeMap, sndCoord_tubeMap, ofPair_smul hρ,
    ← ofPair_coord (sumTubeFun u v r s (t, (x : ℂ))), e1, e2, ← hα_def,
    ← ofPair_smul hα (Complex.exp _)]
  congr 1
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hα.ne']

variable {K C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The tube of a cable in orbit coordinates.** -/
theorem exists_cableTube (T : Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (h : Int.gcd s r = 1)
    (huv : u * r + v * s = 1) (hC : T.IsTorusCurve s r C) :
    ∃ τ : Tube C, (∀ z, τ 0 z = intoTube T (sumTube h huv 0 z)) ∧
      τ.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, (τ.corePair i).sphereLinkingNumber 0 1 = s * r := by
  have hne : ∀ z : ℝ × ℂ, fstCoord (sumTube h huv 0 z) ≠ 0 := fun z =>
    point_fst_ne_zero (Complex.exp_ne_zero _) (sumTubeFun_orbit_ne_zero z)
  have hd : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sumTube h huv 0) z :=
    fun z => (sumTube h huv).isLocalDiffeomorphAt_self 0 z
  have hg : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (intoTube T ∘ sumTube h huv 0) z := fun z =>
    (hd z).comp (K := 𝓡 3) (P := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (isLocalDiffeomorphAt_intoTube T (hne z)).1
  let τ : Tube C :=
    { toFun := fun _ z => intoTube T (sumTube h huv 0 z)
      contMDiff' := fun _ => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact fun z => (hg z).contMDiffAt
      periodic' := fun _ t w => by rw [(sumTube h huv).periodic 0 t w]
      mfderiv_injective' := fun _ z => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact ((hg z).mfderivToContinuousLinearEquiv (by simp)).injective
      injective' := fun i j t t' w w' e =>
        ⟨Subsingleton.elim i j,
          ((sumTube h huv).injective (injOn_intoTube T (hne _) (hne _) e)).2⟩
      core' := fun i t => by
        rw [Subsingleton.elim i 0, (sumTube h huv).core 0 t, SphereTube.torusKnot_apply_eq_tube]
        exact (intoTube_tubeMap T _).trans (hC t).symm }
  refine ⟨τ, fun z => rfl, fun i z => ?_, fun i => ?_⟩
  · exact ((isLocalDiffeomorphAt_intoTube T (hne z)).2 hT').comp
      (preservesOrientation_sumTube h huv 0 z)
      ((isLocalDiffeomorphAt_intoTube T (hne z)).1.contMDiffAt.mdifferentiableAt (by simp))
      ((hd z).contMDiffAt.mdifferentiableAt (by simp))
  rw [← sphereLinkingNumber_sumTube h huv i, Subsingleton.elim i 0]
  choose ρ hρ using fun j : Fin 2 => exists_sumTubeFun_eq_tubeMap (u := u) (v := v) (r := r)
    (s := s) ((j : ℕ) : ℝ)
  set c : Fin 2 → ℝ → ℝ × ℂ := fun j t =>
    ((r : ℝ) * t, (ρ j : ℂ) * Complex.exp (((s : ℝ) * t : ℝ) * Complex.I))
  have hsum : ∀ (j : Fin 2) (t : ℝ), sumTube h huv 0 (t, ((j : ℕ) : ℂ)) = SphereTube.tubeMap 0 (c j t) := by
    intro j t
    rw [sumTube_apply, ← Complex.ofReal_natCast]
    exact hρ j t
  refine Tube.sphereLinkingNumber_eq_of_tubes (c := c) T hT hT' (SphereTube.tube 0)
    ((SphereTube.isZeroFramed_iff_sphereLinkingNumber_eq_zero _).2
      (SphereTube.sphereLinkingNumber_corePair_tube 0))
    (SphereTube.preservesOrientation_tube 0) (fun j => ?_) (fun j t => ?_) (fun j t => hsum j t)
    (by decide)
  · exact (contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)
  · show intoTube T (sumTube h huv 0 (t, ((j : ℕ) : ℂ))) = _
    rw [hsum, intoTube_tubeMap]

end Manifold3.CableSurgery

end
