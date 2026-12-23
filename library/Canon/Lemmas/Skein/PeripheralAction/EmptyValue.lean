/-
The coloured value of the empty skein of a knot complement in the skein module of the sphere.
-/
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Skein.KnotPairing.Pairing
import Canon.Lemmas.Skein.Satellite.Bracket
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.AlgebraCoeffChange
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.Knot.SatelliteFramedTube

/-!
# The longitude on the empty skein

For a knot of the 3-sphere isotopic to a knot `K₀` of space, `S_n` of the longitude applied to
the empty skein of the complement has in the skein module of the sphere the value of the bracket
of `S_n` of the core in a zero-framed tube of `K₀`, that is the coloured bracket of a code of
`K₀` corrected by the writhe.

## Main results

* `Skein.exists_solidChart_tubeFill`: the thin solid torus as a chart of a tube in space.
* `Skein.inclusion_collarAction_chebyshevS_empty`: the value.
-/

open Set Function Polynomial Metric
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein

/-- The reversal `((l, u), v) ↦ ((l⁻¹, u), -v)` of the open solid torus. -/
def solidFlip (x : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ := ((x.1.1⁻¹, x.1.2), -x.2)

theorem solidFlip_solidFlip (x : (Circle × ℝ) × ℝ) : solidFlip (solidFlip x) = x := by
  simp [solidFlip]

theorem contMDiff_solidFlip :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      solidFlip :=
  (((contMDiff_fst.comp contMDiff_fst).inv).prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk
    (contDiff_neg.contMDiff.comp contMDiff_snd)

theorem injective_solidFlip : Injective solidFlip :=
  (show LeftInverse solidFlip solidFlip from solidFlip_solidFlip).injective

/-- The reversal of the solid torus on the shell is the inversion of the two circles. -/
theorem solidFlip_comp_shell :
    solidFlip ∘ Lens.shell = Lens.shell ∘ (Lens.gluing (-1) 0 0 1 ∘ Lens.gluing 1 0 0 (-1)) := by
  funext ⟨⟨l, m⟩, t⟩
  simp [solidFlip, Lens.shell, Lens.gluing_apply]

theorem preserves_gluing_comp_gluing :
    (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation Surface.torusOrientation)
      (Lens.gluing (-1) 0 0 1 ∘ Lens.gluing 1 0 0 (-1)) := fun x =>
  (Lens.preserves_gluing (a := -1) (b := 0) (p := 0) (q := 1) (by norm_num) _).comp
    (Lens.preserves_gluing (a := 1) (b := 0) (p := 0) (q := -1) (by norm_num) x)
    ((Lens.contMDiff_gluing (-1) 0 0 1).mdifferentiableAt (by simp))
    ((Lens.contMDiff_gluing 1 0 0 (-1)).mdifferentiableAt (by simp))

/-- The reversal of the solid torus preserves orientation. -/
theorem preserves_solidFlip :
    (thickenedOrientation annulusOrientation).Preserves (thickenedOrientation annulusOrientation)
      solidFlip := by
  set x₀ : (Circle × Circle) × ℝ := ((1, 1), 0)
  have hd := contMDiff_solidFlip.mdifferentiable (by simp)
  have hsh := Lens.contMDiff_shell.mdifferentiable (n := ∞) (by simp)
  have hg : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Lens.gluing (-1) 0 0 1 ∘ Lens.gluing 1 0 0 (-1)) :=
    (Lens.contMDiff_gluing _ _ _ _).comp (Lens.contMDiff_gluing _ _ _ _)
  have h1 : (thickenedOrientation Surface.torusOrientation).PreservesAt
      (thickenedOrientation annulusOrientation) (solidFlip ∘ Lens.shell) x₀ := by
    rw [solidFlip_comp_shell]
    exact (Lens.preserves_shell _).comp (preserves_gluing_comp_gluing x₀) (hsh _)
      (hg.mdifferentiableAt (by simp))
  have h0 := (Lens.preserves_shell x₀).of_comp_right h1 (hd _) (hsh _)
  let D : ((Circle × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ),
      ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ ((Circle × ℝ) × ℝ) :=
    { toEquiv := ⟨solidFlip, solidFlip, solidFlip_solidFlip, solidFlip_solidFlip⟩
      contMDiff_toFun := contMDiff_solidFlip
      contMDiff_invFun := contMDiff_solidFlip }
  intro x
  exact h0.of_isPreconnected isPreconnected_univ
    (fun y _ => (contMDiff_solidFlip.of_le (by simp)).contMDiffAt)
    (fun y _ => (D.mfderivToContinuousLinearEquiv (by simp) y).bijective) (mem_univ _) (mem_univ x)

/-- The reversal of the solid torus fixes every polynomial in the core. -/
theorem map_solidFlip_push_aeval (R : Type*) [CommRing R] (A : Rˣ) (P : R[X]) :
    SkeinModule.map (thickenedOrientation annulusOrientation)
        (thickenedOrientation annulusOrientation) R A solidFlip
        (solidTorusPush R A (aeval (torusThreaded R A (1, 0)) P)) =
      solidTorusPush R A (aeval (torusThreaded R A (1, 0)) P) := by
  have d₁ : (1 : ℤ) * (-1) - 0 * ((0 : ℕ) : ℤ) = -1 := by norm_num
  have d₂ : (-1 : ℤ) * 1 - 0 * ((0 : ℕ) : ℤ) = -1 := by norm_num
  unfold solidTorusPush
  rw [← LinearMap.comp_apply, ← SkeinModule.map_comp contMDiff_solidFlip injective_solidFlip
      preserves_solidFlip Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell,
    solidFlip_comp_shell,
    SkeinModule.map_comp Lens.contMDiff_shell Lens.injective_shell Lens.preserves_shell
      ((Lens.contMDiff_gluing _ _ _ _).comp (Lens.contMDiff_gluing _ _ _ _))
      ((Lens.injective_gluing d₂).comp (Lens.injective_gluing d₁)) preserves_gluing_comp_gluing,
    SkeinModule.map_comp (Lens.contMDiff_gluing _ _ _ _) (Lens.injective_gluing d₂)
      (Lens.preserves_gluing d₂) (Lens.contMDiff_gluing _ _ _ _) (Lens.injective_gluing d₁)
      (Lens.preserves_gluing d₁),
    LinearMap.comp_apply, LinearMap.comp_apply, Lens.map_gluing_aeval R A d₁,
    Lens.map_gluing_torusThreaded R A d₁, Lens.map_gluing_aeval R A d₂,
    Lens.map_gluing_torusThreaded R A d₂]
  norm_num only [mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero, Nat.cast_zero,
    neg_mul, mul_neg, neg_zero]
  rw [show ((-1 : ℤ), (0 : ℤ)) = -(1, 0) by simp, torusThreaded_neg]

/-- In the solid torus a polynomial in the longitude `(1, 0)` is the polynomial in the core. -/
theorem solidTorusPush_aeval (R : Type*) [CommRing R] (A : Rˣ) (P : R[X]) :
    solidTorusPush R A (aeval (torusThreaded R A (1, 0)) P) =
      aeval (curveClass annulusOrientation R A (range fun a : Circle => (a, (0 : ℝ)))) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial k r =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
    exact congrArg (r • ·) (Lens.map_shell_torusThreaded_one_zero_pow R A k)

/-- The gluing that exchanges the two circles turns the longitude into `(1, 0)`. -/
theorem map_gluing_aeval_longitude (R : Type*) [CommRing R] (A : Rˣ) (P : R[X]) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation Surface.torusOrientation) R A (Lens.gluing 0 1 1 0)
        (aeval (torusThreaded R A (0, 1)) P) = aeval (torusThreaded R A (1, 0)) P := by
  have hdet : (0 : ℤ) * 0 - 1 * ((1 : ℕ) : ℤ) = -1 := by norm_num
  rw [Lens.map_gluing_aeval R A hdet, Lens.map_gluing_torusThreaded R A hdet]
  norm_num

/-- A tube read through a linear map of the disc coordinate is a tube, with the same framing. -/
theorem exists_tube_comp_cle {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube L) (e : ℂ ≃L[ℝ] ℂ) :
    ∃ U : Knot.Tube L, (∀ t w, U 0 (t, w) = T 0 (t, e w)) ∧
      (U.IsZeroFramed ↔ T.IsZeroFramed) := by
  let E : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr e
  let U : Knot.Tube L :=
    { toFun := fun i p => T i (E p)
      contMDiff' := fun i => Knot.Tube.contMDiff_comp_cle (T.contMDiff i) E
      periodic' := fun i t w => T.periodic i t _
      mfderiv_injective' := fun i p =>
        Knot.Tube.mfderiv_comp_cle_injective (T.contMDiff i) E p (T.mfderiv_injective i _)
      injective' := fun i j s t w w' h => by
        obtain ⟨hij, hw, hk⟩ := T.injective (s := s) (t := t) (w := e w) (w' := e w') h
        exact ⟨hij, e.injective hw, hk⟩
      core' := fun i t => by
        show T i (t, e 0) = L i t
        rw [map_zero, T.core] }
  refine ⟨U, fun t w => rfl, forall_congr' fun i => ?_⟩
  obtain rfl := Subsingleton.elim i 0
  set a₁ : ℂ := e 1 with ha₁
  have hne : a₁ ≠ 0 := e.map_ne_zero_iff.2 one_ne_zero
  let a : ℝ → ℝ → ℂ := fun u _ => Complex.exp ((u : ℂ) * Complex.log a₁)
  have hac : ContDiff ℝ ∞ fun x : ℝ × ℝ => a x.1 x.2 :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hΓ := Knot.isCoreFamily_of_frame hac (contDiff_const.mul hac) (fun _ _ => rfl)
    (fun _ _ => rfl) (b := fun u t => Complex.I * a u t) fun u t => by
      rw [← mul_assoc, mul_comm (_ : ℂ) Complex.I, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
      simp [a]
  obtain ⟨F, hF, hFt⟩ := T.exists_isSmoothFamily_of_isCoreFamily 0 hΓ
    (c := fun t => (t, 1)) (contDiff_id.prodMk contDiff_const) 0 (D := T.parallel 0)
    (fun t => by simp [Knot.Tube.parallel, a])
  refine (T.parallelHomology_eq_one_iff_of_isSmoothFamily U 0 F hF (fun u t => ?_) (fun t => ?_)
    fun t => ?_).symm
  · rw [hFt]
    exact T.apply_isCoreFamily_notMem_range 0 hΓ u (p := (t, 1)) one_ne_zero
  · simp [hFt, a]
  · show F 1 0 t = T 0 (t, e 1)
    simp [hFt, a, ← ha₁, Complex.exp_log hne]

/-- The stereographic projection preserves orientation away from the pole. -/
theorem preservesAt_stereoProj {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ≠ Knot.spherePole) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Knot.stereoProj y) y := by
  have hx : Knot.stereoInv (Knot.stereoProj y) = y :=
    Knot.stereoInv_stereoProj_of_ne_spherePole hy
  set x := Knot.stereoProj (y : EuclideanSpace ℝ (Fin 4))
  rw [← hx]
  refine (Knot.preserves_stereoInv x).of_comp_right ?_ ?_
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
  · have e : (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Knot.stereoProj y) ∘
        Knot.stereoInv = id := funext Knot.stereoProj_stereoInv
    rw [e]
    exact (Manifold.Orientation.euclidean 3).preservesAt_id x
  · exact (Knot.contMDiffOn_stereoProj_coe.contMDiffAt
      (isOpen_compl_singleton.mem_nhds (Knot.stereoInv_ne_spherePole x))).mdifferentiableAt
      (by simp)

/-- **The thin solid torus as a chart.** A zero-framed tube of the image of a knot of space, thin
enough, is, after the reversal of the solid torus, the image of the chart of an unlinked tube of
that knot. -/
theorem exists_solidChart_tubeFill {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : Knot.Tube K₀.toSphere) (hz : T.IsZeroFramed)
    (hT : ∀ ℓ : ℝ, (thickenedOrientation annulusOrientation).Preserves
      (Manifold.sphereOrientation 3) (tubeFill T (Real.exp (-ℓ)))) :
    ∃ (ℓ : ℝ) (A : Knot.Tube K₀) (S : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)),
      1 ≤ ℓ ∧ Knot.linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0 ∧
      ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ S ∧ Injective S ∧
      (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3) S ∧
      (∀ θ u v : ℝ, S ((Circle.exp θ, u), v) = A 0 (θ, ⟨v, -u⟩)) ∧
      Knot.stereoInv ∘ S = tubeFill T (Real.exp (-ℓ)) ∘ solidFlip := by
  -- the radius
  obtain ⟨ℓ, hℓ, hmiss⟩ : ∃ ℓ : ℝ, 1 ≤ ℓ ∧
      ∀ t w, ‖w‖ < Real.exp (-ℓ) → T 0 (t, w) ≠ Knot.spherePole := by
    by_cases h : ∃ t w, T 0 (t, w) = Knot.spherePole
    · obtain ⟨t₀, w₀, h₀⟩ := h
      have hw₀ : w₀ ≠ 0 := by
        rintro rfl
        exact Knot.stereoInv_ne_spherePole _ ((T.core 0 t₀).symm.trans h₀)
      refine ⟨max 1 (-Real.log ‖w₀‖), le_max_left _ _, fun t w hw h1 => ?_⟩
      rw [T.disc_eq_of_apply_eq (h1.trans h₀.symm)] at hw
      refine absurd hw (not_lt.2 ?_)
      calc Real.exp (-max 1 (-Real.log ‖w₀‖)) ≤ Real.exp (Real.log ‖w₀‖) :=
            Real.exp_le_exp.2 (neg_le.1 (le_max_right _ _))
        _ = ‖w₀‖ := Real.exp_log (norm_pos_iff.2 hw₀)
    · exact ⟨1, le_rfl, fun t w _ h1 => h ⟨t, w, h1⟩⟩
  set c := Real.exp (-ℓ) with hcdef
  have hc : 0 < c := Real.exp_pos _
  -- the tube
  let T₁ := T.squeeze (fun _ => (c⁻¹) ^ 2) fun _ => by positivity
  let e : ℂ ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => ⟨-(c * w.im), -(c * w.re)⟩
      map_add' := fun w z => by apply Complex.ext <;> simp [mul_add, add_comm]
      map_smul' := fun r w => by apply Complex.ext <;> simp [mul_left_comm]
      invFun := fun w => ⟨-(w.im / c), -(w.re / c)⟩
      left_inv := fun w => by apply Complex.ext <;> simp [neg_div, hc.ne']
      right_inv := fun w => by apply Complex.ext <;> simp <;> field_simp }
  obtain ⟨T₂, hT₂, hz₂⟩ := exists_tube_comp_cle T₁ e
  have hne : ∀ t w, T₂ 0 (t, w) ≠ Knot.spherePole := fun t w => by
    rw [hT₂, Knot.Tube.squeeze_apply]
    refine hmiss _ _ ?_
    have h := Knot.mul_normSq_radialShrink_lt (sq_nonneg c⁻¹) (e w)
    rw [Complex.normSq_eq_norm_sq, inv_pow, inv_mul_lt_iff₀ (pow_pos hc 2), mul_one] at h
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hc.le two_ne_zero).1 (by rwa [inv_pow])
  obtain ⟨A, hA⟩ := Knot.Tube.exists_toSphere_eq T₂ fun i p => by
    obtain rfl := Subsingleton.elim i 0
    exact hne p.1 p.2
  have hAv : ∀ p, Knot.stereoInv (A 0 p) = T₂ 0 p := fun p => by rw [← hA]; rfl
  have hlink : Knot.linkingIntegral (fun t => A 0 (t, 0)) (fun t => A 0 (t, 1)) = 0 := by
    refine A.isZeroFramed_toSphere_iff.1 ?_
    rw [hA]
    exact hz₂.2 ((Knot.Tube.isZeroFramed_squeeze_iff T _ _).2 hz)
  -- the chart
  set g := tubeFill T c ∘ solidFlip with hgdef
  have hrad : ∀ u v : ℝ, discPoint c u (-v) =
      Knot.radialShrink ((c⁻¹) ^ 2) (e ⟨v, -u⟩) := fun u v => by
    have e1 : e ⟨v, -u⟩ = (⟨c * u, -(c * v)⟩ : ℂ) := by
      show (⟨-(c * -u), -(c * v)⟩ : ℂ) = _
      simp
    have e2 : (c⁻¹) ^ 2 * Complex.normSq (⟨c * u, -(c * v)⟩ : ℂ) = u ^ 2 + (-v) ^ 2 := by
      rw [Complex.normSq_mk]
      field_simp
    rw [e1, Knot.radialShrink, e2, discPoint]
    apply Complex.ext <;> simp <;> ring
  have hg : ∀ θ u v : ℝ, g ((Circle.exp θ, u), v) = Knot.stereoInv (A 0 (θ, ⟨v, -u⟩)) :=
    fun θ u v => by
      rw [hAv, hT₂, Knot.Tube.squeeze_apply, ← hrad]
      show tubeFill T c (((Circle.exp θ)⁻¹, u), -v) = _
      rw [← Circle.exp_neg, tubeFill_exp, neg_neg]
  have hgs : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g :=
    (contMDiff_tubeFill T c).comp contMDiff_solidFlip
  have hgne : ∀ x, g x ≠ Knot.spherePole := fun x => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1.1
    rw [show x = ((Circle.exp θ, x.1.2), x.2) by rw [hθ], hg]
    exact Knot.stereoInv_ne_spherePole _
  refine ⟨ℓ, A, fun x => Knot.stereoProj (g x : EuclideanSpace ℝ (Fin 4)), hℓ, hlink,
    Knot.contMDiffOn_stereoProj_coe.comp_contMDiff hgs fun x => hgne x, fun x y hxy => ?_,
    fun x => ?_, fun θ u v => by
      show Knot.stereoProj (g ((Circle.exp θ, u), v) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hg, Knot.stereoProj_stereoInv],
    funext fun x => Knot.stereoInv_stereoProj_of_ne_spherePole (hgne x)⟩
  · replace hxy : Knot.stereoProj (g x : EuclideanSpace ℝ (Fin 4)) =
        Knot.stereoProj (g y : EuclideanSpace ℝ (Fin 4)) := hxy
    refine ((injective_tubeFill T hc).comp injective_solidFlip) ?_
    show g x = g y
    rw [← Knot.stereoInv_stereoProj_of_ne_spherePole (hgne x), hxy,
      Knot.stereoInv_stereoProj_of_ne_spherePole (hgne y)]
  · exact (preservesAt_stereoProj (hgne x)).comp
      ((hT ℓ (solidFlip x)).comp (preserves_solidFlip x)
        ((contMDiff_tubeFill T c).mdifferentiableAt (by simp))
        (contMDiff_solidFlip.mdifferentiableAt (by simp)))
      ((Knot.contMDiffOn_stereoProj_coe.contMDiffAt
        (isOpen_compl_singleton.mem_nhds (hgne x))).mdifferentiableAt (by simp))
      (hgs.mdifferentiableAt (by simp))

/-- A linear functional of the skein module of the sphere which is `1` on the empty link reads
the image of a skein of space as its bracket. -/
theorem apply_map_stereoInv {R : Type*} [CommRing R] (A : Rˣ)
    (φ : SphereSkeinModule R A →ₗ[R] R)
    (hφ : φ (SkeinModule.mk (Manifold.sphereOrientation 3) R A ∅) = 1)
    (z : SkeinModule (Manifold.Orientation.euclidean 3) R A) :
    φ (SkeinModule.map (Manifold.Orientation.euclidean 3) (Manifold.sphereOrientation 3) R A
      Knot.stereoInv z) = SkeinModule.bracket A z := by
  induction z using SkeinModule.induction_on with
  | hmk L =>
    rw [SkeinModule.bracket_mk, SkeinModule.mk_eq_bracket_smul, map_smul,
      SkeinModule.map_mk Knot.contMDiff_stereoInv Knot.stereoInv_injective
        Knot.preserves_stereoInv, FramedLink.map_empty, map_smul]
    exact (congrArg (_ • ·) hφ).trans (by rw [smul_eq_mul, mul_one])
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- An orientation-preserving diffeomorphism of the sphere changes no linear functional of its
skein module, which is spanned by the empty link. -/
theorem apply_map_diffeomorph {R : Type*} [CommRing R] (A : Rˣ)
    (φ : SphereSkeinModule R A →ₗ[R] R)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (z : SphereSkeinModule R A) :
    φ (SkeinModule.map (Manifold.sphereOrientation 3) (Manifold.sphereOrientation 3) R A g z) =
      φ z := by
  obtain ⟨e, ε, -, he, -⟩ :=
    SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  have hz : z = e z • SkeinModule.mk (Manifold.sphereOrientation 3) R A ∅ :=
    e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
  rw [hz, map_smul, SkeinModule.map_mk g.contMDiff g.injective hg, FramedLink.map_empty]

/-- A homomorphism of rings carries the bracket of a framed link at `A` to that at its image. -/
theorem map_bracket {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {A : Rˣ} {A' : R'ˣ}
    (hA : f (A : R) = (A' : R')) (L : FramedLink 𝓘(ℝ, KauffmanSphere.E3) KauffmanSphere.E3) :
    f (L.bracket A) = L.bracket A' := by
  have h : A' = Units.map (f : R →* R') A := Units.ext hA.symm
  obtain ⟨P, hP⟩ := KauffmanSphere.exists_isCode L
  rw [FramedLink.bracket_eq_of_isCode A hP, FramedLink.bracket_eq_of_isCode A' hP, map_mul,
    LinkPoly.map_bracketAt, h]
  have hu : Units.map (f : R →* R') (-A ^ 3) = -(Units.map (f : R →* R') A) ^ 3 :=
    Units.ext (by simp)
  refine congrArg (· * _) ?_
  rw [← hu, ← map_zpow]
  rfl

/-- The change of coefficients commutes with polynomials in an element. -/
theorem coeffChange_aeval {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {A : Rˣ}
    {A' : R'ˣ} (hA : f (A : R) = (A' : R')) (x : SkeinAlgebra annulusOrientation R A) (P : R[X]) :
    SkeinModule.coeffChange (thickenedOrientation annulusOrientation) f hA (aeval x P) =
      aeval (SkeinModule.coeffChange (thickenedOrientation annulusOrientation) f hA x)
        (P.map f) := by
  induction P using Polynomial.induction_on with
  | C r =>
    rw [aeval_C, Polynomial.map_C, aeval_C, Algebra.algebraMap_eq_smul_one, map_smulₛₗ,
      SkeinAlgebra.coeffChange_one, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n r h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, SkeinAlgebra.coeffChange_mul, h]
    simp only [Polynomial.map_mul, Polynomial.map_X, map_mul, aeval_X]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  (h : IsCollarOfEnd Surface.torusOrientation
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T))
  {R : Type*} [CommRing R] {A : Rˣ}

include h in
/-- **The coloured value of the empty skein.** -/
theorem inclusion_collarAction_chebyshevS_empty (hz : T.IsZeroFramed)
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB K₀.toSphere)
    {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram 1} {comp : P.Dart → Fin 1}
    {par : P.Dart → ℝ} (hP : P.IsMarking o D comp par) (ε : P.Component ≃ Fin 1)
    (hD : D.IsProjectionOf K₀) {A₀ : ℤ[T;T⁻¹]ˣ}
    (hA₀ : A₀ = (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit) (f : ℤ[T;T⁻¹] →+* R)
    (hf : f (A₀ : ℤ[T;T⁻¹]) = (A : R)) (φ : SphereSkeinModule R A →ₗ[R] R)
    (hφ : φ (SkeinModule.mk (Manifold.sphereOrientation 3) R A ∅) = 1) (n : ℕ) :
    φ (inclusionToSphere K R A (collarAction h R A
        (aeval (torusThreaded R A (0, 1)) (Chebyshev.S R (n : ℤ)))
        (KnotSkeinModule.empty K R A))) =
      f (((((-1) ^ n * A₀ ^ (n * (n + 2))) ^ (-LinkPoly.KauffmanDescent.selfWrithe P) :
          ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.multiBracketAt A₀ P fun _ => Chebyshev.S ℤ[T;T⁻¹] n) := by
  -- carry the tube to the image of the knot of space
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  have hψo := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1
  let T' : Knot.Tube K₀.toSphere := (T.mapDiffeo (ψ 1)).copy _ fun i t => (hψ1 i t).symm
  have hz' : T'.IsZeroFramed :=
    (Knot.Tube.isZeroFramed_copy_iff _ _ _).2 ((T.isZeroFramed_mapDiffeo_iff (ψ 1)).2 hz)
  have hfill : ∀ c, tubeFill T' c = ψ 1 ∘ tubeFill T c := fun c => rfl
  have hψd := (ψ 1).contMDiff.mdifferentiable (n := ∞) (by simp)
  obtain ⟨ℓ, At, S, hℓ, hlink, hS, hSi, hSo, hSA, hSg⟩ :=
    exists_solidChart_tubeFill T' hz' fun ℓ x => by
      rw [hfill]
      exact (hψo _).comp (preserves_tubeFill T h ℓ x) (hψd _)
        ((contMDiff_tubeFill T _).mdifferentiableAt (by simp))
  set c := Real.exp (-ℓ)
  have hc : 0 < c := Real.exp_pos _
  -- the skein in the tube, in the sphere and in space
  have h1 := inclusion_collarAction_mk_empty h R A hℓ
    (aeval (torusThreaded R A (0, 1)) (Chebyshev.S R (n : ℤ)))
  rw [map_gluing_aeval_longitude] at h1
  have h2 : SkeinModule.map (thickenedOrientation annulusOrientation)
      (Manifold.sphereOrientation 3) R A (tubeFill T' c)
      (solidTorusPush R A (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R (n : ℤ)))) =
      SkeinModule.map (Manifold.Orientation.euclidean 3) (Manifold.sphereOrientation 3) R A
        Knot.stereoInv (SkeinModule.map (thickenedOrientation annulusOrientation)
          (Manifold.Orientation.euclidean 3) R A S
          (solidTorusPush R A (aeval (torusThreaded R A (1, 0)) (Chebyshev.S R (n : ℤ))))) := by
    rw [← LinearMap.comp_apply (SkeinModule.map (Manifold.Orientation.euclidean 3) _ R A _),
      ← SkeinModule.map_comp Knot.contMDiff_stereoInv Knot.stereoInv_injective
        Knot.preserves_stereoInv hS hSi hSo, hSg,
      SkeinModule.map_comp (contMDiff_tubeFill T' c) (injective_tubeFill T' hc)
        (fun x => by
          rw [hfill]
          exact (hψo _).comp (preserves_tubeFill T h ℓ x) (hψd _)
            ((contMDiff_tubeFill T _).mdifferentiableAt (by simp)))
        contMDiff_solidFlip injective_solidFlip preserves_solidFlip,
      LinearMap.comp_apply, map_solidFlip_push_aeval]
  rw [hfill, SkeinModule.map_comp (ψ 1).contMDiff (ψ 1).injective hψo (contMDiff_tubeFill T c)
    (injective_tubeFill T hc) (preserves_tubeFill T h ℓ), LinearMap.comp_apply] at h2
  rw [h1, ← apply_map_diffeomorph A φ (ψ 1) hψo, h2, apply_map_stereoInv A φ hφ,
    solidTorusPush_aeval,
    ← Satellite.bracket_map_aeval_chebyshevS hA₀ At hlink hP ε hD hS hSi hSo hSA n]
  -- change of coefficients
  have hnat : ∀ z : SkeinModule (thickenedOrientation annulusOrientation) ℤ[T;T⁻¹] A₀,
      f (SkeinModule.bracket A₀ (SkeinModule.map (thickenedOrientation annulusOrientation)
          (Manifold.Orientation.euclidean 3) ℤ[T;T⁻¹] A₀ S z)) =
        SkeinModule.bracket A (SkeinModule.map (thickenedOrientation annulusOrientation)
          (Manifold.Orientation.euclidean 3) R A S
          (SkeinModule.coeffChange (thickenedOrientation annulusOrientation) f hf z)) := fun z => by
    induction z using SkeinModule.induction_on with
    | hmk L =>
      rw [SkeinModule.coeffChange_mk, SkeinModule.map_mk hS hSi hSo,
        SkeinModule.map_mk hS hSi hSo, SkeinModule.bracket_mk, SkeinModule.bracket_mk]
      exact map_bracket f hf _
    | hadd u v hu hv => simp only [map_add, hu, hv]
    | hsmul r u hu => simp only [map_smul, map_smulₛₗ, smul_eq_mul, map_mul, hu]
  rw [hnat, coeffChange_aeval, Chebyshev.map_S]
  unfold curveClass
  rw [SkeinModule.coeffChange_mk]

end Skein

end
