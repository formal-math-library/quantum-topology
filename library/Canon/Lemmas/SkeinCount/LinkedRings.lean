/-
Lemmas only: two linked flat rings in three-space.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Analysis.GaussLinking.HopfValue
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.QuantumRep.Plane
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Two linked flat rings in three-space

The flat ring and a standing ring which runs through it form a Hopf link.

* `SkeinsOnBranes.totalLinkingIntegral_linkedRings`: their linking.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Homfly Skein GaussLinking
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- Space turned so that the flat ring stands, and moved so that it runs through the flat ring. -/
def standUp (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 + x 0, -x 2, x 1]

/-- The flat ring is a band. -/
theorem isBandFamily_flatRing :
    IsBandFamily (𝓡 3) (circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))) := by
  have e : circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun _ p => tiltedBand 0 p := by
    funext i p
    simp [circleBand, tiltedBand, flatRing]
  exact e ▸ isBandFamily_tiltedBand 0

/-- The standing ring is a band. -/
theorem isBandFamily_standingRing : IsBandFamily (𝓡 3) (circleBand standUp) := by
  let τ (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[x 0 - 3 / 2, x 2, -x 1]
  have h : LeftInverse τ standUp := fun x => by
    ext i
    fin_cases i <;> simp [τ, standUp]
  have hs : ContDiff ℝ ∞ standUp := (contDiff_piLp 2).2 fun i => by
    fin_cases i
    exacts [(by fun_prop : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => 3 / 2 + x 0),
      (by fun_prop : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => -x 2),
      (by fun_prop : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 1)]
  have hτ : ContDiff ℝ ∞ τ := (contDiff_piLp 2).2 fun i => by
    fin_cases i
    exacts [(by fun_prop : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 0 - 3 / 2),
      (by fun_prop : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x 2),
      (by fun_prop : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => -x 1)]
  exact isBandFamily_flatRing.comp_of_injOn hs.contMDiff h.injective.injOn
    (fun x _ => (QuantumRep.bijective_mfderiv_of_leftInverse h (by simp)
      (hs.contMDiff.mdifferentiableAt (by simp))
      (hτ.contMDiff.mdifferentiableAt (by simp))).injective)
    fun x _ => BoundarylessManifold.isInteriorPoint

/-- The two rings are disjoint. -/
theorem isBandFamily_linkedRings :
    IsBandFamily (𝓡 3) (Fin.append (circleBand standUp) (circleBand id)) := by
  refine isBandFamily_standingRing.append isBandFamily_flatRing (disjoint_left.2 ?_)
  rintro _ ⟨i, s, t, ht, rfl⟩ ⟨i', s', t', ht', h⟩
  have h0 : (3 / 2 + t' / 2) * Real.cos (2 * Real.pi * s') =
      3 / 2 + (3 / 2 + t / 2) * Real.cos (2 * Real.pi * s) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : (3 / 2 + t' / 2) * Real.sin (2 * Real.pi * s') = -0 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : 0 = (3 / 2 + t / 2) * Real.sin (2 * Real.pi * s) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  rw [abs_le] at ht ht'
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have hs' := Real.sin_sq_add_cos_sq (2 * Real.pi * s')
  rw [(mul_eq_zero.1 h2.symm).resolve_left (by linarith), zero_pow two_ne_zero, zero_add,
    sq_eq_one_iff] at hs
  rw [(mul_eq_zero.1 (h1.trans neg_zero)).resolve_left (by linarith), zero_pow two_ne_zero,
    zero_add, sq_eq_one_iff] at hs'
  rcases hs with h3 | h3 <;> rcases hs' with h4 | h4 <;> rw [h3, h4] at h0 <;> linarith

/-- The linking of the two rings. -/
theorem totalLinkingIntegral_linkedRings :
    totalLinkingIntegral (Fin.append (circleBand standUp) (circleBand id)) =
      totalLinkingIntegral (circleBand standUp) + 4 * Real.pi * (-2) := by
  set b := Fin.append (circleBand standUp) (circleBand id) with hb
  have hB : IsBandFamily (𝓡 3) b := isBandFamily_linkedRings
  have hl : edgeCurve b (Fin.castAdd 1 0) = edgeCurve (circleBand standUp) 0 := by
    funext t s
    exact congrArg (fun f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) => Knot.coords3 (f (s, t)))
      (Fin.append_left _ _ 0)
  have hr : edgeCurve b (Fin.natAdd 1 0) =
      edgeCurve (circleBand (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))) 0 := by
    funext t s
    exact congrArg (fun f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) => Knot.coords3 (f (s, t)))
      (Fin.append_right _ _ 0)
  have hne : (Fin.castAdd 1 0 : Fin (1 + 1)) ≠ Fin.natAdd 1 0 := by decide
  have h1 : gaussLinking 1 (edgeCurve b (Fin.natAdd 1 0) 0) (edgeCurve b (Fin.castAdd 1 0) 0) =
      -(4 * Real.pi) := by
    have e1 : edgeCurve b (Fin.natAdd 1 0) 0 = fun s : ℝ => (3 / 2 : ℝ) •
        (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), (0 : ℝ)) := by
      rw [hr]
      funext s
      simp [edgeCurve, circleBand, flatRing, Knot.coords3_apply]
    have e2 : edgeCurve b (Fin.castAdd 1 0) 0 = fun s : ℝ => (3 / 2 : ℝ) •
        (1 + Real.cos (2 * Real.pi * s), (0 : ℝ), Real.sin (2 * Real.pi * s)) := by
      rw [hl]
      funext s
      simp [edgeCurve, circleBand, standUp, flatRing, Knot.coords3_apply, mul_add]
    have h := gaussLinking_comp_mul_left Real.two_pi_pos.ne' (2 * Real.pi)
      (fun s => (Real.cos s, Real.sin s, 0)) fun t => (1 + Real.cos t, 0, Real.sin t)
    rw [div_self Real.two_pi_pos.ne', gaussLinking_hopf_eq] at h
    rw [e1, e2, gaussLinking_const_smul (by norm_num)]
    exact h
  have h2 : gaussLinking 1 (edgeCurve b (Fin.castAdd 1 0) 0) (edgeCurve b (Fin.natAdd 1 0) 0) =
      -(4 * Real.pi) :=
    (gaussLinking_symm zero_le_one (hB.contDiff_edgeCurve_apply _ _ ENat.LEInfty.out)
      (hB.contDiff_edgeCurve_apply _ _ ENat.LEInfty.out)
      fun s t => hB.edgeCurve_ne (by simp) (by simp) (Or.inl hne) s t).trans h1
  have h3 : gaussLinking 1 (edgeCurve b (Fin.natAdd 1 0) 1) (edgeCurve b (Fin.natAdd 1 0) (-1)) =
      0 := by
    rw [hr]
    exact gaussLinking_eq_zero_of_coplanar (k := 0) (fun _ => rfl) fun _ => rfl
  rw [totalLinkingIntegral, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_add,
    Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, h3,
    hB.gaussLinking_edgeCurve_eq hne (by simp) (by simp),
    hB.gaussLinking_edgeCurve_eq hne.symm (by simp) (by simp), h1, h2, hl, totalLinkingIntegral,
    Fin.sum_univ_one, Fin.sum_univ_one]
  ring

end SkeinsOnBranes
