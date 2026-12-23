/-
The meridian of the boundary torus glued onto the empty solid torus is a trivial circle.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction

/-!
# The meridian on the empty solid torus

The band over the curve `(0, 1)` of the torus, glued into the collar of the solid torus, lies in
a meridian disc and runs around it once.  Its radial profile is changed linearly to the profile
of the flat ring, so it is a flat trivial circle and acts on the empty link by the value `δ` of
the circle.

## Main results

* `SkeinStructure.meridianBall`, `SkeinStructure.isOrientedBall_meridianBall`: a ball around a
  point of the core whose equatorial plane is a meridian disc.
* `SkeinStructure.isBandFamily_radialRing`: a ring with an increasing radial profile is a band.
* `SkeinStructure.collarAction_meridian_one`: the meridian acts on the empty link by `δ`.
* `SkeinStructure.boundaryAction_meridian_one`: the same for the action at `v` and `s`.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Set Function Real Skein Homfly

/-- A ring about the origin of a plane whose radius is positive and increases across it is a
band. -/
theorem isBandFamily_radialRing {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hd : ∀ t, 0 < deriv ρ t)
    (hpos : ∀ t, |t| ≤ 1 → 0 < ρ t) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun (_ : Fin 1) (p : ℝ × ℝ) =>
      (!₂[ρ p.2 * cos (2 * π * p.1), ρ p.2 * sin (2 * π * p.1), 0] :
        EuclideanSpace ℝ (Fin 3)) := by
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (!₂[ρ p.2 * cos (2 * π * p.1), ρ p.2 * sin (2 * π * p.1), 0] :
        EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨fun _ => hsm.contMDiff, fun _ s t => by simp [mul_add], fun _ s t ht => ?_,
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ s t _ => BoundarylessManifold.isInteriorPoint⟩
  · rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨v₁, v₂⟩ := v
    have key := hasDerivAt_apply_line_of_fderiv_eq_zero (hsm.differentiable (by simp) (s, t)) hv
    have hr : HasDerivAt (fun τ : ℝ => ρ (t + τ * v₂)) (deriv ρ t * v₂) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => t + τ * v₂) v₂ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v₂).const_add t
      have h2 : HasDerivAt ρ (deriv ρ t) (t + 0 * v₂) := by
        simpa using ((hρ.differentiable (by simp)) t).hasDerivAt
      exact h2.comp 0 h1
    have hθ : HasDerivAt (fun τ : ℝ => 2 * π * (s + τ * v₁)) (2 * π * v₁) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v₁).const_add s).const_mul (2 * π)
    have k0 := (key 0).unique (by simpa using hr.fun_mul hθ.cos)
    have k1 := (key 1).unique (by simpa using hr.fun_mul hθ.sin)
    have hcs := cos_sq_add_sin_sq (2 * π * s)
    have hrad : deriv ρ t * v₂ * (cos (2 * π * s) ^ 2 + sin (2 * π * s) ^ 2) = 0 := by
      linear_combination (-cos (2 * π * s)) * k0 - sin (2 * π * s) * k1
    have hang : ρ t * (2 * π * v₁) * (cos (2 * π * s) ^ 2 + sin (2 * π * s) ^ 2) = 0 := by
      linear_combination sin (2 * π * s) * k0 - cos (2 * π * s) * k1
    rw [hcs, mul_one] at hrad hang
    simp only [mul_eq_zero, (hd t).ne', (hpos t ht).ne', pi_ne_zero, false_or,
      OfNat.ofNat_ne_zero] at hrad hang
    rw [hrad, hang]
    rfl
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsq : ρ t ^ 2 = ρ t' ^ 2 := by
      linear_combination (ρ t * cos (2 * π * s) + ρ t' * cos (2 * π * s')) * h0 +
        (ρ t * sin (2 * π * s) + ρ t' * sin (2 * π * s')) * h1 -
        ρ t ^ 2 * cos_sq_add_sin_sq (2 * π * s) + ρ t' ^ 2 * cos_sq_add_sin_sq (2 * π * s')
    have he : ρ t = ρ t' := (sq_eq_sq₀ (hpos t ht).le (hpos t' ht').le).1 hsq
    obtain rfl : t = t' := (strictMono_of_deriv_pos hd).injective he
    have hc := mul_left_cancel₀ (hpos t ht).ne' h0
    have hs := mul_left_cancel₀ (hpos t ht).ne' h1
    have hexp : Circle.exp (2 * π * s) = Circle.exp (2 * π * s') := by
      refine Circle.ext (Complex.ext ?_ ?_)
      · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_re]
        exact hc
      · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
          Complex.exp_ofReal_mul_I_im]
        exact hs
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hexp
    refine ⟨rfl, -k, ?_⟩
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero) ?_
    push_cast
    linear_combination -hk

/-- A ball around a point of the core of the solid torus: `(x, y, z)` goes to the angle `-z` and
to the point `(x, -y)` of the plane, so that the plane `z = 0` goes onto a meridian disc. -/
def meridianBall (p : EuclideanSpace ℝ (Fin 3)) : (Circle × ℝ) × ℝ :=
  Skein.Lens.solidCover 1 (Matrix.toLpLin 2 2 !![(0 : ℝ), 0, -1; 1, 0, 0; 0, -1, 0] p)

/-- The ball around a point of the core, in coordinates. -/
theorem meridianBall_apply (p : EuclideanSpace ℝ (Fin 3)) :
    meridianBall p = ((Circle.exp (-p 2), p 0), -p 1) := by
  rw [meridianBall, Skein.Lens.solidCover_apply]
  simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The ball around a point of the core is smooth. -/
theorem contMDiff_meridianBall :
    ContMDiff (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ meridianBall :=
  (Skein.Lens.contMDiff_solidCover 1).comp
    (ContinuousLinearMap.contDiff (n := ∞)
      (Matrix.toLpLin 2 2
        !![(0 : ℝ), 0, -1; 1, 0, 0; 0, -1, 0]).toContinuousLinearMap).contMDiff

/-- The coordinates around a point of the core keep the orientation. -/
theorem preserves_meridianBall :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation annulusOrientation)
      meridianBall := by
  intro p
  set A := (Matrix.toLpLin 2 2 !![(0 : ℝ), 0, -1; 1, 0, 0; 0, -1, 0]).toContinuousLinearMap with hA
  have hdet : 0 < (fderiv ℝ (⇑A) p).det := by
    have h : (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Matrix.toLpLin 2 2 !![(0 : ℝ), 0, -1; 1, 0, 0; 0, -1, 0] := rfl
    rw [A.fderiv, ContinuousLinearMap.det, h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
      Matrix.det_fin_three]
    simp
  exact Manifold.Orientation.PreservesAt.comp (Skein.Lens.preserves_solidCover one_pos (A p))
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet)
    ((Skein.Lens.contMDiff_solidCover 1).mdifferentiableAt (by simp))
    ((A.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

/-- The coordinates around a point of the core form an oriented ball. -/
theorem isOrientedBall_meridianBall :
    IsOrientedBall (thickenedOrientation annulusOrientation) meridianBall := by
  refine ⟨contMDiff_meridianBall, preserves_meridianBall, fun p hp q hq h => ?_⟩
  simp only [meridianBall_apply, Prod.mk.injEq, neg_inj] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.1.1
  have h2 := abs_le.1 (hp 2)
  have h2' := abs_le.1 (hq 2)
  obtain rfl : m = 0 := by
    have hpi := pi_gt_three
    have hlt : (m : ℝ) < 1 := by nlinarith
    have hgt : (-1 : ℝ) < m := by nlinarith
    have : m < 1 := by exact_mod_cast hlt
    have : -1 < m := by exact_mod_cast hgt
    omega
  ext i
  fin_cases i
  · exact h.1.2
  · exact h.2
  · simpa using hm

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The meridian band of the boundary torus acts on the empty link of the solid torus by the
value of the trivial circle. -/
theorem collarAction_meridian_one :
    FramedSkein.collarAction a z δ Skein.Lens.isCollarOfEnd_shell
        (FramedSkein.mk _ a z δ (slopeBand 0 1) (isBandFamily_slopeBand isCoprime_one_right))
        (1 : FramedSkeinAlgebra annulusOrientation a z δ) =
      δ • (1 : FramedSkeinAlgebra annulusOrientation a z δ) := by
  let ρ : ℝ → ℝ → ℝ := fun u t => (1 - u) * exp (1 + exp t) + u * (3 / 2 + t / 2)
  let G : ℝ → Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ := fun u _ p =>
    meridianBall !₂[ρ u p.2 * cos (2 * π * p.1), ρ u p.2 * sin (2 * π * p.1), 0]
  have hG : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily _ (G u) := fun u hu => by
    refine (isBandFamily_radialRing (ρ := ρ u) (by fun_prop) (fun t => ?_)
      fun t ht => ?_).comp_of_preservesAt contMDiff_meridianBall
      (V := {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0}) (fun p hp q hq h => ?_)
      (fun y _ => preserves_meridianBall y) ?_
    · have h : HasDerivAt (ρ u) ((1 - u) * (exp (1 + exp t) * exp t) + u * (1 / 2)) t :=
        (((hasDerivAt_exp t).const_add 1).exp.const_mul (1 - u)).add
          ((((hasDerivAt_id t).div_const 2).const_add (3 / 2)).const_mul u)
      rw [h.deriv]
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using mul_pos (exp_pos _) (exp_pos t)
      · have := mul_pos (exp_pos (1 + exp t)) (exp_pos t)
        nlinarith [hu.2]
    · have := abs_le.1 ht
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa [ρ] using exp_pos _
      · have := exp_pos (1 + exp t)
        simp only [ρ]
        nlinarith [hu.2]
    · simp only [meridianBall_apply, Prod.mk.injEq, neg_inj] at h
      have hp : p 2 = 0 := hp
      have hq : q 2 = 0 := hq
      ext i
      fin_cases i
      · exact h.1.2
      · exact h.2
      · simp [hp, hq]
    · rintro x ⟨i, s, t, -, rfl⟩
      simp
  have hG0 : (fun i p => Collar.outer Skein.Lens.shell (slopeBand 0 1 i p)) = G 0 := by
    funext i p
    simp only [G, meridianBall_apply, Collar.outer, Collar.lift, slopeBand, Torus.slopeParam,
      Skein.Lens.shell_exp]
    simp [ρ]
  have hG1 : G 1 = circleBand meridianBall := by
    funext i p
    simp [G, ρ, circleBand, flatRing]
  have hemp := IsBandFamily.of_fin_zero (I := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (Fin.elim0 : Fin 0 → ℝ × ℝ → (Circle × ℝ) × ℝ)
  have h0 := hG 0 ⟨le_rfl, zero_le_one⟩
  have h1 : IsBandFamily _ (circleBand meridianBall) := hG1 ▸ hG 1 ⟨zero_le_one, le_rfl⟩
  have happ : IsBandFamily _ (Fin.append Fin.elim0 (circleBand meridianBall)) :=
    hemp.append h1 (Set.disjoint_left.2 fun _ ⟨i, _⟩ => i.elim0)
  refine (FramedSkein.pushUnion_mk (j := Collar.outer Skein.Lens.shell)
    (j' := Collar.shrink Skein.Lens.shell) a z δ _ _ _ _ _ _ _ _ _ Fin.elim0 hemp).trans ?_
  refine Eq.trans (FramedSkein.mk_congr _ a z δ ?_)
    (FramedSkein.mk_circle (δ := δ) hemp happ isOrientedBall_meridianBall
      (Set.disjoint_left.2 fun _ _ ⟨i, _⟩ => i.elim0))
  refine (OrientedLinkClass.mk_eq_of_reindex (b' := G 0) _ h0 (Equiv.refl _) fun i => ?_).trans
    ((Quotient.sound (OrientedFramedLink.isotopic_of_family h0 h1 (F := G) (fun i => ?_) hG rfl
      hG1)).trans (OrientedLinkClass.mk_eq_of_reindex h1 happ (finCongr (Nat.zero_add 1).symm)
        fun i => ?_))
  · rw [Subsingleton.elim i (Fin.castAdd 0 0), ← hG0, Fin.append_left]
    rfl
  · have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (!₂[ρ q.1 q.2.2 * cos (2 * π * q.2.1), ρ q.1 q.2.2 * sin (2 * π * q.2.1), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [contDiff_piLp]
      intro k
      fin_cases k <;> simp [ρ] <;> fun_prop
    exact contMDiff_meridianBall.comp hc.contMDiff
  · have hi : finCongr (Nat.zero_add 1).symm i = Fin.natAdd 0 i := Fin.ext (Nat.zero_add _).symm
    rw [hi, Fin.append_right]

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The meridian band of the boundary torus acts on the empty link of the solid torus by
`(v⁻¹ - v) / (s - s⁻¹)`. -/
theorem boundaryAction_meridian_one :
    FramedAnnulus.boundaryAction v s
        (FramedSkein.mk _ _ _ _ (slopeBand 0 1) (isBandFamily_slopeBand isCoprime_one_right))
        (1 : FramedAnnulus.AnnulusAlgebra v s) =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • (1 : FramedAnnulus.AnnulusAlgebra v s) := by
  rw [FramedAnnulus.boundaryAction_eq_collarAction]
  exact collarAction_meridian_one _ _ _

end SkeinStructure
