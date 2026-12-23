/-
The pillowcase field of the half-turn manifold and the wall of its spin-c structure.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.SeibergWitten.ClosedTwoForms
import Canon.Lemmas.SeibergWitten.HalfTurnWall
import Canon.Lemmas.SeibergWitten.PillowField
import Canon.SeibergWitten.Chamber

/-!
# The pillowcase field of the half-turn manifold

The half-turn manifold is a closed flat three-manifold with first Betti number one.  For the
spin-c structure of the first field of its twisted frame the class `c(σ)` is torsion and the
wall in the space of closed two-forms passes through the zero form
(`Canon.Lemmas.SeibergWitten.HalfTurnWall`).  This file gives a spin-c structure on the same
manifold whose class is not torsion, and computes its wall: an affine hyperplane which misses
the zero form, so that the perturbations near zero fill an open half-space.

With `Y = 2 π q₁` and `Z = 2 π q₂` the field is `cos Y • e 0 + cos Z • e 1 + (sin Y sin Z) • e 2`
in the twisted frame `e`.  The coefficients do not depend on the first coordinate and are even
in the two others, so they are functions on the quotient of the torus by the half turn.  The
direction `n` of the field maps each torus fibre onto the sphere, twice; the rotation of `e 1`
and `e 2` along the first coordinate cancels in the triple product `n · (e 1 n × e 2 n)`, which
is the Jacobian `4 π² (1 - w²) / (1 + w²) ^ (3/2)`, `w = cos Y cos Z`, and the other two triple
products vanish.  So the curvature of the base gauge field is minus the Jacobian on `e 1, e 2`,
a closed form whose period is not zero, and the wall is the wall of the flat spin-c structure
translated by that form.

## Main definitions and results

* `SeibergWitten.halfTurnPillowField`: the field; it is smooth
  (`SeibergWitten.contMDiff_halfTurnPillowField`) and vanishes nowhere
  (`SeibergWitten.halfTurnPillowField_ne_zero`).
* `SeibergWitten.halfTurnPillowJacobian`: the Jacobian of its direction on the torus fibres;
  `SeibergWitten.integral_halfTurnPillowJacobian_pos`: its integral is positive.
* `SeibergWitten.curvature_halfTurnPillowField`: the curvature of the gauge fields.
* `SeibergWitten.mem_restrictedPerturbations_iff_sub_of_curvature_eq`: on any manifold, the
  wall of a spin-c structure whose curvatures differ from those of a flat one by a closed form
  is the translate of the flat wall by that form.
* `SeibergWitten.mem_restrictedPerturbations_halfTurnPillowField_iff`: a two-form is a
  restricted perturbation for the pillowcase field exactly when it is a closed two-form of the
  Sobolev class whose period is not the integral of the Jacobian.
* `SeibergWitten.sameComponent_iff_of_wall_eq_affine`: on any manifold, when the wall is the level
  set of a function which is affine along segments of closed forms, the chambers are the two
  sides of it.
* `SeibergWitten.sameComponent_halfTurnPillowField_iff`,
  `SeibergWitten.sameComponent_zero_halfTurnPillowField_iff`: the two chambers of the pillowcase
  field are the open half-spaces on the two sides of the period of the Jacobian form, and the
  chamber of the zero form is the one where the period is smaller.
-/

open scoped Manifold ContDiff
open Set MeasureTheory Manifold Manifold.FlatTorus Matrix

noncomputable section

namespace Manifold

namespace HalfTurn

/-- The half turn conjugates the characters of the three-torus whose frequency is carried by one
of the last two coordinates: these coordinates change sign. -/
theorem torusPhase_single_halfTurn_of_ne {i : Fin 3} (hi : i ≠ 0) (k : ℤ) (q : FlatTorus 3) :
    FlatTorus.torusPhase (Pi.single i k) (FlatTorus.halfTurn q) =
      (starRingEnd ℂ) (FlatTorus.torusPhase (Pi.single i k) q) := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective q
  have e : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∑ l, (((Pi.single i k : Fin 3 → ℤ) l : ℤ) : ℂ) * (x l : ℂ) = (k : ℂ) * (x i : ℂ) := by
    intro x
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  rw [← proj_screw, FlatTorus.torusPhase_proj, FlatTorus.torusPhase_proj, e, e, screw_apply,
    if_neg hi, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  push_cast
  ring

end HalfTurn

end Manifold

namespace SeibergWitten

/-- The pair of the characters `exp (2 π i q₁)` and `exp (2 π i q₂)` of the three-torus, the
characters of the two coordinates which the half turn reverses. -/
def halfTurnPillowPhase (q : FlatTorus 3) : ℂ × ℂ :=
  (torusPhase (Pi.single 1 1) q, torusPhase (Pi.single 2 1) q)

/-- The half turn conjugates both characters of `SeibergWitten.halfTurnPillowPhase`. -/
theorem halfTurnPillowPhase_halfTurn (q : FlatTorus 3) :
    halfTurnPillowPhase (halfTurn q) =
      ((starRingEnd ℂ) (halfTurnPillowPhase q).1, (starRingEnd ℂ) (halfTurnPillowPhase q).2) := by
  unfold halfTurnPillowPhase
  rw [HalfTurn.torusPhase_single_halfTurn_of_ne (by decide),
    HalfTurn.torusPhase_single_halfTurn_of_ne (by decide)]

/-- The vector `SeibergWitten.pillowVec` does not change when both complex numbers are
conjugated. -/
theorem pillowVec_conj (p : ℂ × ℂ) :
    pillowVec ((starRingEnd ℂ) p.1, (starRingEnd ℂ) p.2) = pillowVec p := by
  funext j
  fin_cases j <;> simp [pillowVec]

/-- The factor `SeibergWitten.pillowScale` does not change when both complex numbers are
conjugated. -/
theorem pillowScale_conj (p : ℂ × ℂ) :
    pillowScale ((starRingEnd ℂ) p.1, (starRingEnd ℂ) p.2) = pillowScale p := by
  simp [pillowScale]

/-- The square of the length of `SeibergWitten.pillowVec` at a pair of complex numbers of
modulus one. -/
theorem sum_pillowVec_sq_of_norm {p : ℂ × ℂ} (h1 : ‖p.1‖ = 1) (h2 : ‖p.2‖ = 1) :
    ∑ j, pillowVec p j ^ 2 = 1 + p.1.re ^ 2 * p.2.re ^ 2 := by
  have k1 : p.1.re ^ 2 + p.1.im ^ 2 = 1 := by
    have h := Complex.sq_norm p.1
    rw [h1, Complex.normSq_apply] at h
    linarith
  have k2 : p.2.re ^ 2 + p.2.im ^ 2 = 1 := by
    have h := Complex.sq_norm p.2
    rw [h2, Complex.normSq_apply] at h
    linarith
  simp only [Fin.sum_univ_three, pillowVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  nlinarith [k1, k2]

/-- The map `SeibergWitten.pillowVec` is smooth. -/
theorem contDiff_pillowVec : ContDiff ℝ ∞ pillowVec := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  rw [contDiff_pi]
  intro j
  fin_cases j
  · exact h1
  · exact h2
  · exact h3.mul h4

/-- The pair of characters `SeibergWitten.halfTurnPillowPhase` is smooth. -/
theorem contDiff_halfTurnPillowPhase : ContDiff ℝ ∞ (halfTurnPillowPhase ∘ proj) :=
  (contDiff_torusPhase (Pi.single 1 1 : Fin 3 → ℤ)).prodMk
    (contDiff_torusPhase (Pi.single 2 1 : Fin 3 → ℤ))

/-- The coefficients in the twisted frame of the pillowcase field of the half-turn manifold: the
function induced on the quotient by the vector `(cos Y, cos Z, sin Y * sin Z)` on the torus, with
`Y = 2 π q₁` and `Z = 2 π q₂`, which is invariant under the half turn. -/
def halfTurnPillowCoeff (Q : HalfTurn) : Fin 3 → ℝ :=
  HalfTurn.fiberAvg (fun q => pillowVec (halfTurnPillowPhase q)) Q

/-- The coefficients of the pillowcase field of the half-turn manifold at the image of a point
of the torus. -/
theorem halfTurnPillowCoeff_mk (q : FlatTorus 3) :
    halfTurnPillowCoeff (HalfTurn.mk q) = pillowVec (halfTurnPillowPhase q) := by
  rw [halfTurnPillowCoeff, HalfTurn.fiberAvg_mk, halfTurnPillowPhase_halfTurn, pillowVec_conj,
    ← two_smul ℝ, smul_smul]
  norm_num

/-- The coefficients of the pillowcase field of the half-turn manifold are smooth functions. -/
theorem contMDiff_halfTurnPillowCoeff :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ halfTurnPillowCoeff := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q : FlatTorus 3 => pillowVec (halfTurnPillowPhase q)) :=
    (contMDiff_iff_contDiff_comp_proj _).2 (contDiff_pillowVec.comp contDiff_halfTurnPillowPhase)
  exact HalfTurn.contMDiff_fiberAvg h

/-- The pillowcase field of the half-turn manifold: with `Y = 2 π q₁` and `Z = 2 π q₂` it is
`cos Y • e 0 + cos Z • e 1 + (sin Y * sin Z) • e 2` in the twisted frame `e`.  The coefficients
do not depend on the first coordinate and are even in the two others, so they are functions on
the quotient of the torus by the half turn.  The field vanishes nowhere, and its direction maps
each torus fibre of the half-turn manifold onto the sphere, twice. -/
def halfTurnPillowField (Q : HalfTurn) : TangentSpace (𝓡 3) Q :=
  halfTurnPillowCoeff Q 0 • HalfTurn.frame 0 Q + halfTurnPillowCoeff Q 1 • HalfTurn.frame 1 Q +
    halfTurnPillowCoeff Q 2 • HalfTurn.frame 2 Q

/-- The coordinates of the pillowcase field of the half-turn manifold in the twisted frame. -/
theorem coeff_halfTurnPillowField
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ)
    (j : Fin 3) (Q : HalfTurn) :
    hframe.coeff j Q (halfTurnPillowField Q) = halfTurnPillowCoeff Q j := by
  have hx : Q ∈ (univ : Set HalfTurn) := mem_univ Q
  unfold halfTurnPillowField
  rw [map_add, map_add, map_smul, map_smul, map_smul, hframe.coeff_self hx,
    hframe.coeff_self hx, hframe.coeff_self hx]
  fin_cases j <;> simp

/-- The pillowcase field of the half-turn manifold is a smooth vector field. -/
theorem contMDiff_halfTurnPillowField :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q : HalfTurn => (⟨Q, halfTurnPillowField Q⟩ : TangentBundle (𝓡 3) HalfTurn)) := by
  have hc : ∀ j : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun Q : HalfTurn => halfTurnPillowCoeff Q j :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contMDiff.comp
      contMDiff_halfTurnPillowCoeff
  exact (((hc 0).smul_section (HalfTurn.contMDiff_frame 0)).add_section
    ((hc 1).smul_section (HalfTurn.contMDiff_frame 1))).add_section
    ((hc 2).smul_section (HalfTurn.contMDiff_frame 2))

/-- The characters of `SeibergWitten.halfTurnPillowPhase` have modulus one. -/
theorem norm_halfTurnPillowPhase (q : FlatTorus 3) :
    ‖(halfTurnPillowPhase q).1‖ = 1 ∧ ‖(halfTurnPillowPhase q).2‖ = 1 :=
  ⟨norm_torusPhase _ q, norm_torusPhase _ q⟩

/-- The pillowcase field of the half-turn manifold vanishes nowhere: the square of its length
is `1 + cos² Y * cos² Z`. -/
theorem halfTurnPillowField_ne_zero (Q : HalfTurn) : halfTurnPillowField Q ≠ 0 := by
  obtain ⟨q, rfl⟩ := HalfTurn.mk_surjective Q
  intro h
  have h1 := sum_pillowVec_sq_of_norm (norm_halfTurnPillowPhase q).1 (norm_halfTurnPillowPhase q).2
  have h2 : ∀ j, pillowVec (halfTurnPillowPhase q) j = 0 := fun j => by
    rw [← halfTurnPillowCoeff_mk, ← coeff_halfTurnPillowField HalfTurn.isLocalFrameOn_frame j, h,
      map_zero]
  simp only [h2] at h1
  have h3 : (0 : ℝ) < 1 + (halfTurnPillowPhase q).1.re ^ 2 * (halfTurnPillowPhase q).2.re ^ 2 := by
    positivity
  simp at h1
  linarith

/-- The direction of the pillowcase field of the half-turn manifold, in the twisted frame: the
vector `(cos Y, cos Z, sin Y * sin Z)` divided by its length `√(1 + cos² Y * cos² Z)`. -/
theorem direction_halfTurnPillowField
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ)
    (q : FlatTorus 3) :
    direction hframe halfTurnPillowField (HalfTurn.mk q) =
      pillowScale (halfTurnPillowPhase q) • pillowVec (halfTurnPillowPhase q) := by
  unfold direction
  simp only [coeff_halfTurnPillowField, halfTurnPillowCoeff_mk,
    sum_pillowVec_sq_of_norm (norm_halfTurnPillowPhase q).1 (norm_halfTurnPillowPhase q).2]
  rfl

/-- The pair of characters `SeibergWitten.halfTurnPillowPhase` is continuously differentiable. -/
theorem contDiff_one_halfTurnPillowPhase : ContDiff ℝ 1 (halfTurnPillowPhase ∘ proj) :=
  contDiff_halfTurnPillowPhase.of_le (by simp)

/-- The derivatives of the pair of characters `SeibergWitten.halfTurnPillowPhase` along the
coordinate fields of the torus. -/
theorem frameDeriv_halfTurnPillowPhase (m : Fin 3) (q : FlatTorus 3) :
    frameDeriv torusFrame m halfTurnPillowPhase q =
      ((2 * Real.pi * ((Pi.single 1 1 : Fin 3 → ℤ) m) * Complex.I) * (halfTurnPillowPhase q).1,
        (2 * Real.pi * ((Pi.single 2 1 : Fin 3 → ℤ) m) * Complex.I) *
          (halfTurnPillowPhase q).2) := by
  have h1 := frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
    contDiff_one_halfTurnPillowPhase m q
  have h2 := frameDeriv_torusFrame_clm_comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
    contDiff_one_halfTurnPillowPhase m q
  exact Prod.ext (h1.symm.trans (frameDeriv_torusPhase _ m q))
    (h2.symm.trans (frameDeriv_torusPhase _ m q))

/-- The Jacobian of the direction of the pillowcase field of the half-turn manifold on the torus
fibres: the function induced on the quotient by `4 π² (1 - w²) / (1 + w²) ^ (3/2)` with
`w = cos Y * cos Z`, the triple product `n · (e 1 n × e 2 n)` of the direction `n` with its
derivatives along the last two fields of the twisted frame. -/
def halfTurnPillowJacobian (Q : HalfTurn) : ℝ :=
  HalfTurn.fiberAvg (fun q => 4 * Real.pi ^ 2 * pillowScale (halfTurnPillowPhase q) ^ 3 *
    (1 - ((halfTurnPillowPhase q).1.re * (halfTurnPillowPhase q).2.re) ^ 2)) Q

/-- The Jacobian of the direction of the pillowcase field of the half-turn manifold at the image
of a point of the torus. -/
theorem halfTurnPillowJacobian_mk (q : FlatTorus 3) :
    halfTurnPillowJacobian (HalfTurn.mk q) =
      4 * Real.pi ^ 2 * pillowScale (halfTurnPillowPhase q) ^ 3 *
        (1 - ((halfTurnPillowPhase q).1.re * (halfTurnPillowPhase q).2.re) ^ 2) := by
  rw [halfTurnPillowJacobian, HalfTurn.fiberAvg_mk, halfTurnPillowPhase_halfTurn,
    pillowScale_conj]
  simp only [Complex.conj_re, smul_eq_mul]
  ring

/-- The derivatives of the direction of the pillowcase field of the half-turn manifold along the
twisted frame: up to a multiple of the direction, the derivative along the `i`-th field is the
combination, with the coefficients of the `i`-th row of the rotation, of the derivatives of
`(cos Y, cos Z, sin Y * sin Z)` along the coordinate fields, divided by the length of that
vector. -/
theorem frameDeriv_direction_halfTurnPillowField
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ)
    (i : Fin 3) (q : FlatTorus 3) :
    ∃ s : ℝ, frameDeriv HalfTurn.frame i (direction hframe halfTurnPillowField) (HalfTurn.mk q) =
      pillowScale (halfTurnPillowPhase q) •
          (∑ m, HalfTurn.torusTwist q i m • pillowVecDeriv (halfTurnPillowPhase q)
            (frameDeriv torusFrame m halfTurnPillowPhase q)) +
        s • pillowVec (halfTurnPillowPhase q) := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_pillowScale_smul_pillowVec (halfTurnPillowPhase q)
  have hfun : direction hframe halfTurnPillowField ∘ HalfTurn.mk =
      fun q => (fun p => pillowScale p • pillowVec p) (halfTurnPillowPhase q) :=
    funext (direction_halfTurnPillowField hframe)
  choose s hs using hDv
  refine ⟨∑ m, HalfTurn.torusTwist q i m * s (frameDeriv torusFrame m halfTurnPillowPhase q), ?_⟩
  rw [HalfTurn.frameDeriv_frame_mk, HalfTurn.torusTwistDeriv, hfun, Finset.smul_sum,
    Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [frameDeriv_torusFrame_comp contDiff_one_halfTurnPillowPhase m q hD.differentiableAt,
    hD.fderiv, hs, smul_add, smul_smul, smul_smul, smul_smul, mul_comm]

/-- **The curvature of the gauge fields of the pillowcase field of the half-turn manifold.**
For the spin-c structure of the pillowcase field, the curvature of `A₀ + i a` on the fields
`e (i + 1), e (i + 2)` of the twisted frame is that of the flat spin-c structure of `e 0`, the
exterior derivative of `a`, minus the Jacobian of the direction on the pair `e 1, e 2`: the
rotation of `e 1` and `e 2` along the first coordinate cancels in the triple product. -/
theorem curvature_halfTurnPillowField
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ)
    (Q : HalfTurn) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    curvature hframe halfTurnPillowField Q a da (i + 1) (i + 2) =
      curvature hframe (HalfTurn.frame 0) Q a da (i + 1) (i + 2) -
        if i = 0 then halfTurnPillowJacobian Q else 0 := by
  obtain ⟨q, rfl⟩ := HalfTurn.mk_surjective Q
  obtain ⟨s1, h1⟩ := frameDeriv_direction_halfTurnPillowField hframe (i + 1) q
  obtain ⟨s2, h2⟩ := frameDeriv_direction_halfTurnPillowField hframe (i + 2) q
  have k1 : (halfTurnPillowPhase q).1.re ^ 2 + (halfTurnPillowPhase q).1.im ^ 2 = 1 :=
    torusPhase_re_sq_add_im_sq (Pi.single 1 1 : Fin 3 → ℤ) q
  have k2 : (halfTurnPillowPhase q).2.re ^ 2 + (halfTurnPillowPhase q).2.im ^ 2 = 1 :=
    torusPhase_re_sq_add_im_sq (Pi.single 2 1 : Fin 3 → ℤ) q
  have kcs := Real.cos_sq_add_sin_sq (2 * Real.pi * FlatTorus.lift q 0)
  rw [curvature_frame]
  unfold curvature
  rw [h1, h2, direction_halfTurnPillowField, smul_dotProduct_crossProduct_add_smul,
    halfTurnPillowJacobian_mk]
  simp only [frameDeriv_halfTurnPillowPhase]
  congr 1
  generalize pillowScale (halfTurnPillowPhase q) = g
  generalize halfTurnPillowPhase q = p at k1 k2 ⊢
  obtain ⟨z, w⟩ := p
  simp only at k1 k2
  fin_cases i
  · simp [pillowVecDeriv, pillowVec, cross_apply, dotProduct, Fin.sum_univ_three,
      HalfTurn.torusTwist, HalfTurn.twistMatrix]
    linear_combination
      (4 * Real.pi ^ 2 * g ^ 3 *
          (z.re ^ 2 * w.im ^ 2 + z.im ^ 2 * w.re ^ 2 + z.im ^ 2 * w.im ^ 2)) * kcs +
        (4 * Real.pi ^ 2 * g ^ 3 * (w.re ^ 2 + w.im ^ 2)) * k1 + (4 * Real.pi ^ 2 * g ^ 3) * k2
  · simp [pillowVecDeriv, pillowVec, cross_apply, dotProduct, Fin.sum_univ_three,
      HalfTurn.torusTwist, HalfTurn.twistMatrix]
  · simp [pillowVecDeriv, pillowVec, cross_apply, dotProduct, Fin.sum_univ_three,
      HalfTurn.torusTwist, HalfTurn.twistMatrix]

/-- The function of a pair of complex numbers which gives the Jacobian of the direction of the
pillowcase field is smooth. -/
theorem contDiff_pillowJacobianFun :
    ContDiff ℝ ∞ fun p : ℂ × ℂ =>
      4 * Real.pi ^ 2 * pillowScale p ^ 3 * (1 - (p.1.re * p.2.re) ^ 2) := by
  have hpos : ∀ p : ℂ × ℂ, 0 < 1 + p.1.re ^ 2 * p.2.re ^ 2 := fun p => by positivity
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ pillowScale :=
    ((contDiff_const.add ((h1.pow 2).mul (h2.pow 2))).sqrt fun p => (hpos p).ne').inv
      fun p => Real.sqrt_ne_zero'.2 (hpos p)
  exact (contDiff_const.mul (hs.pow 3)).mul (contDiff_const.sub ((h1.mul h2).pow 2))

/-- The Jacobian of the direction of the pillowcase field of the half-turn manifold is a smooth
function. -/
theorem contMDiff_halfTurnPillowJacobian :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ halfTurnPillowJacobian := by
  have h : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun q : FlatTorus 3 =>
      4 * Real.pi ^ 2 * pillowScale (halfTurnPillowPhase q) ^ 3 *
        (1 - ((halfTurnPillowPhase q).1.re * (halfTurnPillowPhase q).2.re) ^ 2)) :=
    (contMDiff_iff_contDiff_comp_proj _).2
      (contDiff_pillowJacobianFun.comp contDiff_halfTurnPillowPhase)
  exact HalfTurn.contMDiff_fiberAvg h

/-- The Jacobian of the direction of the pillowcase field of the half-turn manifold is nowhere
negative. -/
theorem halfTurnPillowJacobian_nonneg (Q : HalfTurn) : 0 ≤ halfTurnPillowJacobian Q := by
  obtain ⟨q, rfl⟩ := HalfTurn.mk_surjective Q
  have k1 : (halfTurnPillowPhase q).1.re ^ 2 + (halfTurnPillowPhase q).1.im ^ 2 = 1 :=
    torusPhase_re_sq_add_im_sq (Pi.single 1 1 : Fin 3 → ℤ) q
  have k2 : (halfTurnPillowPhase q).2.re ^ 2 + (halfTurnPillowPhase q).2.im ^ 2 = 1 :=
    torusPhase_re_sq_add_im_sq (Pi.single 2 1 : Fin 3 → ℤ) q
  have hs : 0 ≤ pillowScale (halfTurnPillowPhase q) := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hw : 1 - ((halfTurnPillowPhase q).1.re * (halfTurnPillowPhase q).2.re) ^ 2 =
      (halfTurnPillowPhase q).1.im ^ 2 +
        (halfTurnPillowPhase q).1.re ^ 2 * (halfTurnPillowPhase q).2.im ^ 2 := by
    linear_combination (-1 : ℝ) * k1 - (halfTurnPillowPhase q).1.re ^ 2 * k2
  rw [halfTurnPillowJacobian_mk, hw]
  positivity

/-- The Jacobian of the direction of the pillowcase field of the half-turn manifold is `4 π²` at
the image of the point with `Y = π / 2` and `Z = 0`. -/
theorem exists_halfTurnPillowJacobian_pos : ∃ Q : HalfTurn, 0 < halfTurnPillowJacobian Q := by
  refine ⟨HalfTurn.mk (proj (EuclideanSpace.single 1 (1 / 4 : ℝ))), ?_⟩
  have hz : (torusPhase (Pi.single 1 1 : Fin 3 → ℤ)
      (proj (EuclideanSpace.single 1 (1 / 4 : ℝ)))).re = 0 := by
    rw [torusPhase_proj]
    have h : (2 * Real.pi * Complex.I * ∑ j : Fin 3, (((Pi.single 1 1 : Fin 3 → ℤ) j : ℤ) : ℂ) *
        (((EuclideanSpace.single 1 (1 / 4 : ℝ) : EuclideanSpace ℝ (Fin 3)) j : ℝ) : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      simp [Fin.sum_univ_three]
      ring
    rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  rw [halfTurnPillowJacobian_mk]
  unfold pillowScale
  simp only [halfTurnPillowPhase, hz]
  norm_num
  positivity

/-- **The degree of the direction of the pillowcase field on the torus fibres is not zero**: the
integral of its Jacobian over the half-turn manifold is positive, the Jacobian being continuous,
nowhere negative and not identically zero. -/
theorem integral_halfTurnPillowJacobian_pos :
    0 < ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  have := isOpenPosMeasure_haar (d := 3)
  obtain ⟨Q, hQ⟩ := exists_halfTurnPillowJacobian_pos
  obtain ⟨q, rfl⟩ := HalfTurn.mk_surjective Q
  have hcont : Continuous fun q : FlatTorus 3 => halfTurnPillowJacobian (HalfTurn.mk q) :=
    contMDiff_halfTurnPillowJacobian.continuous.comp HalfTurn.continuous_mk
  have hpos : 0 < ∫ q, halfTurnPillowJacobian (HalfTurn.mk q) ∂haar 3 :=
    hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun q => halfTurnPillowJacobian_nonneg _) hQ.ne'
  rw [HalfTurn.integral_comp_mk, smul_eq_mul] at hpos
  linarith

/-- The Jacobian of the direction of the pillowcase field of the half-turn manifold does not
depend on the first coordinate: its derivative along the first field of the twisted frame
vanishes. -/
theorem frameDeriv_halfTurnPillowJacobian_zero (Q : HalfTurn) :
    frameDeriv HalfTurn.frame 0 halfTurnPillowJacobian Q = 0 := by
  obtain ⟨q, rfl⟩ := HalfTurn.mk_surjective Q
  have hfun : halfTurnPillowJacobian ∘ HalfTurn.mk = fun q =>
      (fun p : ℂ × ℂ => 4 * Real.pi ^ 2 * pillowScale p ^ 3 * (1 - (p.1.re * p.2.re) ^ 2))
        (halfTurnPillowPhase q) :=
    funext halfTurnPillowJacobian_mk
  have h0 : ∀ m : Fin 3, HalfTurn.torusTwist q 0 m ≠ 0 →
      frameDeriv torusFrame m halfTurnPillowPhase q = 0 := by
    intro m hm
    fin_cases m
    · rw [frameDeriv_halfTurnPillowPhase]
      simp
    · exact absurd (by simp [HalfTurn.torusTwist, HalfTurn.twistMatrix]) hm
    · exact absurd (by simp [HalfTurn.torusTwist, HalfTurn.twistMatrix]) hm
  rw [HalfTurn.frameDeriv_frame_mk, HalfTurn.torusTwistDeriv, hfun]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : HalfTurn.torusTwist q 0 m = 0
  · rw [hm, zero_smul]
  · rw [frameDeriv_torusFrame_comp contDiff_one_halfTurnPillowPhase m q
      ((contDiff_pillowJacobianFun.differentiable (by simp)) (halfTurnPillowPhase q)),
      h0 m hm, map_zero, smul_zero]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {k : ℕ}
  {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

/-- **A translated wall.**  Let `u` be a vector field whose spin-c structure has gauge fields
with the curvature of those of a field `e j` of the frame, for which the base gauge field is
flat, minus a two-form with components `c` in the frame which is closed of class `L²_k`.  Then a
two-form `η` is a restricted perturbation for `u` if and only if it is closed of class `L²_k`
and `η` minus that form is a restricted perturbation for `e j`: the wall of `u` is the wall of
`e j` translated by the form. -/
theorem mem_restrictedPerturbations_iff_sub_of_curvature_eq
    {u : (x : M) → TangentSpace I x} {j : Fin 3} {c : M → Fin 3 → ℝ}
    (hcurv : ∀ (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i : Fin 3),
      curvature he u x a da (i + 1) (i + 2) = curvature he (e j) x a da (i + 1) (i + 2) - c x i)
    (hc : frameTwoForm he c ∈ closedTwoForms he k) :
    η ∈ restrictedPerturbations he u k ↔
      η ∈ closedTwoForms he k ∧ η - frameTwoForm he c ∈ restrictedPerturbations he (e j) k := by
  have key : ∀ (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (i : Fin 3),
      curvature he (e j) x a da (i + 1) (i + 2)
        + (η - frameTwoForm he c) x ![e (i + 1) x, e (i + 2) x] =
      curvature he u x a da (i + 1) (i + 2) + η x ![e (i + 1) x, e (i + 2) x] := by
    intro x a da i
    have h2 : (η - frameTwoForm he c) x ![e (i + 1) x, e (i + 2) x] =
        η x ![e (i + 1) x, e (i + 2) x] - c x i := by
      rw [← frameTwoForm_apply_succ he c x i]
      rfl
    rw [h2, hcurv]
    ring
  constructor
  · rintro ⟨hη, hno⟩
    refine ⟨hη, sub_mem_closedTwoForms hη hc, fun ⟨a, ha⟩ => hno ⟨a, ?_⟩⟩
    filter_upwards [ha] with x hx i
    rw [← key]
    exact hx i
  · rintro ⟨hη, -, hno⟩
    refine ⟨hη, fun ⟨a, ha⟩ => hno ⟨a, ?_⟩⟩
    filter_upwards [ha] with x hx i
    rw [key]
    exact hx i

/-- **Two half-spaces.**  Suppose that the wall is an affine hyperplane of the space of closed
two-forms of the Sobolev class: a function `p` on two-forms, affine along the segments between
closed forms, and a real number `a` are such that a closed form is a restricted perturbation
exactly when `p η ≠ a`.  Then two forms lie in the same chamber if and only if both are closed
forms of the Sobolev class and `p η - a`, `p η' - a` are non-zero of the same sign: a segment
which avoids the wall has both ends on one side, and the segment between two forms on one side
avoids the wall. -/
theorem sameComponent_iff_of_wall_eq_affine {u : (x : M) → TangentSpace I x}
    (p : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) → ℝ) (a : ℝ)
    (haff : ∀ b c : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, b ∈ closedTwoForms he k →
      c ∈ closedTwoForms he k → ∀ s : ℝ, p ((1 - s) • b + s • c) = (1 - s) * p b + s * p c)
    (hwall : ∀ b ∈ closedTwoForms he k, b ∈ restrictedPerturbations he u k ↔ p b ≠ a) :
    chamber.SameComponent he u k η η' ↔
      η ∈ closedTwoForms he k ∧ η' ∈ closedTwoForms he k ∧ 0 < (p η - a) * (p η' - a) := by
  -- the value of `p - a` at a point of a segment
  have hval : ∀ b c : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, b ∈ closedTwoForms he k →
      c ∈ closedTwoForms he k → ∀ s : ℝ,
        p ((1 - s) • b + s • c) - a = (1 - s) * (p b - a) + s * (p c - a) := by
    intro b c hb hc s
    rw [haff b c hb hc s]
    ring
  -- a segment off the wall has its ends on the same side
  have hstep : ∀ b c : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • b + s • c ∈ restrictedPerturbations he u k) →
      b ∈ closedTwoForms he k ∧ c ∈ closedTwoForms he k ∧ 0 < (p b - a) * (p c - a) := by
    intro b c h
    have hb0 := h 0 ⟨le_refl 0, zero_le_one⟩
    rw [sub_zero, one_smul, zero_smul, add_zero] at hb0
    have hc0 := h 1 ⟨zero_le_one, le_refl 1⟩
    rw [sub_self, zero_smul, one_smul, zero_add] at hc0
    have hx : p b - a ≠ 0 := sub_ne_zero.mpr ((hwall b hb0.1).mp hb0)
    have hy : p c - a ≠ 0 := sub_ne_zero.mpr ((hwall c hc0.1).mp hc0)
    refine ⟨hb0.1, hc0.1, ?_⟩
    by_contra hneg
    have hlt : (p b - a) * (p c - a) < 0 := lt_of_le_of_ne (not_lt.mp hneg) (mul_ne_zero hx hy)
    -- the point of the segment where `p = a`
    have hd : p b - a - (p c - a) ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at hlt
      exact absurd hlt (not_lt.mpr (mul_self_nonneg _))
    have hs : (p b - a) / (p b - a - (p c - a)) ∈ Icc (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 : 0 < p b - a - (p c - a) := by linarith
        exact ⟨div_nonneg h1.le h3.le, (div_le_one h3).mpr (by linarith)⟩
      · have h3 : p b - a - (p c - a) < 0 := by linarith
        exact ⟨div_nonneg_of_nonpos h1.le h3.le, (div_le_one_of_neg h3).mpr (by linarith)⟩
    have h4 := (h _ hs)
    have h5 := (hwall _ h4.1).mp h4
    apply h5
    have h6 := hval b c hb0.1 hc0.1 ((p b - a) / (p b - a - (p c - a)))
    have h7 : (1 - (p b - a) / (p b - a - (p c - a))) * (p b - a) +
        (p b - a) / (p b - a - (p c - a)) * (p c - a) = 0 := by
      field_simp
      ring
    rw [h7] at h6
    exact sub_eq_zero.mp h6
  constructor
  · intro h
    have h' : Relation.TransGen (fun η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ =>
        ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • η₁ + s • η₂ ∈ restrictedPerturbations he u k) η η' := h
    clear h
    induction h' with
    | single h1 => exact hstep _ _ h1
    | @tail b c _ h1 ih =>
      obtain ⟨-, hc, h2⟩ := hstep b c h1
      obtain ⟨hη, -, h3⟩ := ih
      refine ⟨hη, hc, ?_⟩
      have h4 : 0 < (p η - a) * (p c - a) * (p b - a) ^ 2 := by
        have h5 := mul_pos h3 h2
        have h6 : (p η - a) * (p c - a) * (p b - a) ^ 2 =
            (p η - a) * (p b - a) * ((p b - a) * (p c - a)) := by ring
        rwa [h6]
      exact pos_of_mul_pos_left h4 (sq_nonneg _)
  · rintro ⟨hη, hη', h⟩
    refine Relation.TransGen.single fun s hs => ?_
    have hcl : (1 - s) • η + s • η' ∈ closedTwoForms he k :=
      smul_add_smul_mem_closedTwoForms (1 - s) s hη hη'
    refine (hwall _ hcl).mpr fun h0 => ?_
    have h1 := hval η η' hη hη' s
    rw [h0, sub_self] at h1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rcases eq_or_lt_of_le hs.1 with h2 | h2
      · rw [← h2] at h1
        linarith
      · nlinarith [mul_nonneg hs1 hx.le, mul_pos h2 hy]
    · rcases eq_or_lt_of_le hs.1 with h2 | h2
      · rw [← h2] at h1
        linarith
      · nlinarith [mul_nonneg hs1 (neg_pos.mpr hx).le, mul_pos h2 (neg_pos.mpr hy)]

end General

/-- **The curvature form of the pillowcase field of the half-turn manifold is closed.**  The
two-form whose only component in the twisted frame is the Jacobian of the direction, on the
fields `e 1, e 2`, is a closed two-form of every Sobolev class: the Jacobian is smooth and does
not depend on the first coordinate, and the first field of the frame is divergence free.  It is
minus the curvature form `F_{A₀} / i` of the base gauge field of the spin-c structure of the
pillowcase field. -/
theorem frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ) :
    frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) ∈
      closedTwoForms hframe k := by
  have hsm : ∀ m : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun Q : HalfTurn => if m = 0 then halfTurnPillowJacobian Q else 0 := by
    intro m
    by_cases hm : m = 0
    · simp only [hm, if_true]
      exact contMDiff_halfTurnPillowJacobian
    · simp only [hm, if_false]
      exact contMDiff_const
  have hz : ∀ (i : Fin 3) (Q : HalfTurn),
      frameDeriv HalfTurn.frame i (fun _ : HalfTurn => (0 : ℝ)) Q = 0 := by
    intro i Q
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm hframe
    (fun m => memFrameL2Sobolev_of_contMDiff hframe k (hsm m)) i l, fun w hw hcs => ?_⟩
  simp only [frameTwoForm_apply_succ]
  obtain ⟨h1, h2⟩ := integral_sum_frameDeriv_mul_eq_neg hframe
    (c := fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)
    (fun m => (hsm m).of_le (by simp)) hw hcs
  refine ⟨h1, ?_⟩
  rw [h2]
  have h3 : ∀ Q : HalfTurn, ∑ i : Fin 3,
      (frameDeriv HalfTurn.frame i
          (fun y => if i = 0 then halfTurnPillowJacobian y else 0) Q +
        frameDivergence hframe i Q * if i = 0 then halfTurnPillowJacobian Q else 0) = 0 := by
    intro Q
    have hd : frameDivergence hframe 0 Q = 0 := HalfTurn.frameDivergence_frame 0 Q
    simp [Fin.sum_univ_three, frameDeriv_halfTurnPillowJacobian_zero, hz, hd]
  simp only [h3, mul_zero, integral_zero, neg_zero]

/-- **The wall of the pillowcase field of the half-turn manifold.**  The half-turn manifold is a
closed three-manifold with first Betti number one, and the class of the spin-c structure of its
pillowcase field is not torsion.  For this spin-c structure, with the twisted frame `e`, a
two-form `η` is a restricted perturbation if and only if it is a closed two-form of class
`L²_k` whose period, the integral of `η (e 1, e 2)`, is not the integral of the Jacobian of the
direction of the field, a positive number
(`SeibergWitten.integral_halfTurnPillowJacobian_pos`).  The wall is an affine hyperplane which
does not pass through the zero form. -/
theorem mem_restrictedPerturbations_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations hframe halfTurnPillowField k ↔
      η ∈ closedTwoForms hframe k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  have hω := frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k
  rw [mem_restrictedPerturbations_iff_sub_of_curvature_eq (j := 0)
    (c := fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)
    (fun Q a da i => curvature_halfTurnPillowField hframe Q a da i) hω]
  have hJ : Integrable halfTurnPillowJacobian (frameVolume HalfTurn.frame) :=
    contMDiff_halfTurnPillowJacobian.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hper : η ∈ closedTwoForms hframe k →
      ∫ Q, (η - frameTwoForm hframe
          (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)) Q
        ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
        ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    intro hη
    rw [← integral_sub (integrable_apply_halfTurn hη 1 2) hJ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
    have h1 := frameTwoForm_apply_succ hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q 0
    simp only [if_true] at h1
    change η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] - frameTwoForm hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q
        ![HalfTurn.frame (0 + 1) Q, HalfTurn.frame (0 + 2) Q] = _
    rw [h1]
  constructor
  · rintro ⟨hη, hζ⟩
    refine ⟨hη, fun heq => ?_⟩
    exact notMem_restrictedPerturbations_halfTurn_of_integral_eq_zero hframe k
      (sub_mem_closedTwoForms hη hω) (by rw [hper hη, heq, sub_self]) hζ
  · rintro ⟨hη, hne⟩
    refine ⟨hη, ?_⟩
    by_contra hζ
    have h0 := integral_halfTurn_eq_zero_of_notMem_restrictedPerturbations hframe k
      (sub_mem_closedTwoForms hη hω) hζ
    rw [hper hη] at h0
    exact hne (sub_eq_zero.1 h0)

/-- **The two chambers of the pillowcase field of the half-turn manifold.**  For the spin-c
structure of the pillowcase field, two perturbations lie in the same chamber if and only if both
are closed two-forms of the Sobolev class and their periods, the integrals of `η (e 1, e 2)`
for the twisted frame `e`, lie on the same side of the integral of the Jacobian of the direction
of the field: the chambers are the two open half-spaces bounded by an affine hyperplane which
does not pass through the zero form. -/
theorem sameComponent_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent hframe halfTurnPillowField k η η' ↔
      η ∈ closedTwoForms hframe k ∧ η' ∈ closedTwoForms hframe k ∧
        0 < ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) *
          ((∫ Q, η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) :=
  sameComponent_iff_of_wall_eq_affine
    (fun η => ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame)
    (∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame)
    (fun _ _ hb hc s => integral_add_smul_halfTurn hb hc s)
    (fun b hb => by
      rw [mem_restrictedPerturbations_halfTurnPillowField_iff]
      exact and_iff_right hb)

/-- **The chamber of the zero form.**  For the spin-c structure of the pillowcase field of the
half-turn manifold, a perturbation lies in the chamber of the zero form if and only if it is a
closed two-form of the Sobolev class whose period is less than the integral of the Jacobian of
the direction of the field, a positive number: the small perturbations fill an open half-space.
On a closed three-manifold with first Betti number one this is the chamber which the count of
monopoles for small perturbations refers to, and it exists because the class of the spin-c
structure is not torsion. -/
theorem sameComponent_zero_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent hframe halfTurnPillowField k 0 η ↔
      η ∈ closedTwoForms hframe k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame <
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
  have hω := frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k
  have h0 : (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) ∈
      closedTwoForms hframe k := by
    have h := sub_mem_closedTwoForms hω hω
    rwa [sub_self] at h
  have hz : ∫ Q, (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) Q
      ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0 :=
    integral_zero _ _
  have ha := integral_halfTurnPillowJacobian_pos
  rw [sameComponent_halfTurnPillowField_iff, hz, zero_sub]
  constructor
  · rintro ⟨-, hη, h⟩
    exact ⟨hη, by nlinarith⟩
  · rintro ⟨hη, h⟩
    exact ⟨h0, hη, by nlinarith⟩

/-- **The positive and the negative chamber of the pillowcase field of the half-turn manifold.**
The half-turn manifold has first Betti number one, and the class of the spin-c structure of its
pillowcase field is not torsion.  Write `per η` for the period of a closed two-form, the integral
of `η (e 1, e 2)` for the twisted frame `e`, and `a` for the integral of the Jacobian of the
direction of the field.  The sets of `SeibergWitten.chamber` for a wall point `η₀` and an
orienting form `μ` are not empty only if `η₀` is closed with `per η₀ = a` and `μ` is closed
with `per μ ≠ 0`; then the chamber of sign `s` is the open half-space of the closed forms `η`
with `0 < s * per μ * (per η - a)`: the positive chamber lies on the side of the wall to which
`μ` points, the negative chamber on the other side. -/
theorem mem_chamber_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (μ η₀ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ chamber hframe halfTurnPillowField k μ η₀ s ↔
      η₀ ∈ closedTwoForms hframe k ∧
        ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame ∧
        μ ∈ closedTwoForms hframe k ∧
        ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0 ∧
        η ∈ closedTwoForms hframe k ∧
        0 < ((s : ℤ) : ℝ) *
          (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) *
          ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  have hadd : ∀ {b c : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ},
      b ∈ closedTwoForms hframe k → c ∈ closedTwoForms hframe k →
      ∫ Q, (b + c) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
        (∫ Q, b Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) +
          ∫ Q, c Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    fun hb hc => integral_add (integrable_apply_halfTurn hb 1 2) (integrable_apply_halfTurn hc 1 2)
  have hclosed_add : ∀ {b c : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ},
      b ∈ closedTwoForms hframe k → c ∈ closedTwoForms hframe k →
      b + c ∈ closedTwoForms hframe k := by
    intro b c hb hc
    have h := smul_add_smul_mem_closedTwoForms 1 1 hb hc
    rwa [one_smul, one_smul] at h
  have hs : s = 1 ∨ s = -1 := Int.units_eq_one_or s
  simp only [chamber, mem_ofPred_eq, mem_restrictedPerturbations_halfTurnPillowField_iff,
    sameComponent_halfTurnPillowField_iff]
  constructor
  · rintro ⟨h0, h0w, ⟨hsum, hsumne⟩, ⟨hη, hηne⟩, hiff⟩
    have hper0 : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame = ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
      by_contra hne
      exact h0w ⟨h0, hne⟩
    have hμ : μ ∈ closedTwoForms hframe k := by
      have h := sub_mem_closedTwoForms hsum h0
      rwa [add_sub_cancel_left] at h
    rw [hadd h0 hμ, hper0] at hsumne hiff
    have hμne : ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame ≠ 0 := fun h => hsumne (by rw [h, add_zero])
    refine ⟨h0, hper0, hμ, hμne, hη, ?_⟩
    rw [add_sub_cancel_left] at hiff
    have hne : (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame) *
        ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) ≠ 0 :=
      mul_ne_zero hμne (sub_ne_zero.2 hηne)
    rcases hs with rfl | rfl
    · have h := (hiff.2 rfl).2.2
      simpa [mul_assoc] using h
    · have h : ¬ 0 < (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame) *
          ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := fun hpos =>
        absurd (hiff.1 ⟨hsum, hη, hpos⟩) (by decide)
      have hlt := lt_of_le_of_ne (not_lt.1 h) hne
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      linarith
  · rintro ⟨h0, hper0, hμ, hμne, hη, hpos⟩
    have hsum := hclosed_add h0 hμ
    have hηne : ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame ≠ ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
      intro h
      rw [h, sub_self, mul_zero] at hpos
      exact lt_irrefl _ hpos
    rw [hadd h0 hμ, hper0, add_sub_cancel_left]
    refine ⟨h0, fun h => h.2 rfl, ⟨hsum, fun h => hμne (by linarith)⟩, ⟨hη, hηne⟩, ?_⟩
    rcases hs with rfl | rfl
    · refine ⟨fun _ => rfl, fun _ => ⟨hsum, hη, ?_⟩⟩
      simpa [mul_assoc] using hpos
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        at hpos
      refine ⟨fun h => absurd h.2.2 (by linarith), fun h => absurd h (by decide)⟩

/-- **The chamber of small perturbations as a positive chamber.**  For the spin-c structure of
the pillowcase field of the half-turn manifold take as wall point the form `ω` whose only
component in the twisted frame is the Jacobian of the direction, on the fields `e 1, e 2`, and
orient by `μ = -ω`.  Then the positive chamber is the set of the closed two-forms whose period
is less than the integral `a > 0` of the Jacobian, the chamber which contains the zero form,
and the negative chamber is the set of the closed two-forms whose period is greater than
`a`. -/
theorem mem_chamber_neg_halfTurnPillowField_iff
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    (η ∈ chamber hframe halfTurnPillowField k
        (-frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0))
        (frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)) 1 ↔
      η ∈ closedTwoForms hframe k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame <
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) ∧
    (η ∈ chamber hframe halfTurnPillowField k
        (-frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0))
        (frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)) (-1) ↔
      η ∈ closedTwoForms hframe k ∧
        ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame <
          ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) := by
  have hω := frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k
  have hperω : ∫ Q, frameTwoForm hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q
        ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q => ?_)
    have h1 := frameTwoForm_apply_succ hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) Q 0
    simp only [if_true] at h1
    exact h1
  have hnegω : -frameTwoForm hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) ∈ closedTwoForms hframe k := by
    have h := smul_add_smul_mem_closedTwoForms (-1) 0 hω hω
    have h1 : -frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) =
        (-1 : ℝ) • frameTwoForm hframe
            (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) +
          (0 : ℝ) • frameTwoForm hframe
            (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0) := by
      funext x
      ext v
      simp
    rw [h1]
    exact h
  have hperneg : ∫ Q, (-frameTwoForm hframe
      (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0)) Q
        ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      -∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    rw [← hperω, ← integral_neg]
    rfl
  have ha := integral_halfTurnPillowJacobian_pos
  constructor
  · rw [mem_chamber_halfTurnPillowField_iff, hperω, hperneg]
    constructor
    · rintro ⟨-, -, -, -, hη, h⟩
      refine ⟨hη, ?_⟩
      simp only [Units.val_one, Int.cast_one, one_mul] at h
      nlinarith
    · rintro ⟨hη, h⟩
      refine ⟨hω, rfl, hnegω, neg_ne_zero.2 ha.ne', hη, ?_⟩
      simp only [Units.val_one, Int.cast_one, one_mul]
      nlinarith
  · rw [mem_chamber_halfTurnPillowField_iff, hperω, hperneg]
    constructor
    · rintro ⟨-, -, -, -, hη, h⟩
      refine ⟨hη, ?_⟩
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        neg_neg] at h
      nlinarith
    · rintro ⟨hη, h⟩
      refine ⟨hω, rfl, hnegω, neg_ne_zero.2 ha.ne', hη, ?_⟩
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        neg_neg]
      nlinarith

end SeibergWitten
