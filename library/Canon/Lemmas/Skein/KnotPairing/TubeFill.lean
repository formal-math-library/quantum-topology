/-
The solid torus that fills the thin end of a tube of a knot.
-/
import Canon.Skein.PeripheralAction
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Skein.LensSpace.Swap
import Canon.Lemmas.Skein.LensSpace.Shell

/-!
# The thin solid torus of a tube

For a tube `T` of a knot of a 3-manifold and `c > 0` the map `Skein.tubeFill T c` sends the point
`((l, u), v)` of the open solid torus to `T 0 (arg l⁻¹, c (1 + u² + v²)^{-1/2} (u + i v))`.  It
embeds the solid torus onto the image of the open disc bundle of radius `c`.  Composed with the
shell and with the exchange of the two circles it is the collar of the tube followed by a change
of heights.

## Main results

* `Skein.contMDiff_tubeFill`, `Skein.injective_tubeFill`, `Skein.range_tubeFill_subset`.
* `Skein.tubeFill_shell_gluing`: the relation with the collar.
* `Skein.preserves_tubeFill`: it preserves orientation, as the collar does.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1}

/-- The point `u + i v` moved into the disc of radius `c` along its ray. -/
def discPoint (c u v : ℝ) : ℂ :=
  (c * (Real.sqrt (1 + (u ^ 2 + v ^ 2)))⁻¹) • (⟨u, v⟩ : ℂ)

/-- The height change of the collar that corresponds to filling the disc of radius `exp (-ℓ)`. -/
def fillHeight (ℓ t : ℝ) : ℝ := ℓ + Real.log (Real.exp (2 * t) + 1) / 2

/-- The open solid torus mapped onto the disc bundle of radius `c` of a tube. -/
def tubeFill (T : Knot.Tube L) (c : ℝ) (p : (Circle × ℝ) × ℝ) : M :=
  T 0 (Complex.arg ((p.1.1⁻¹ : Circle) : ℂ), discPoint c p.1.2 p.2)

/-- The disc point depends smoothly on the coordinates `(u, v)`. -/
theorem contDiff_discPoint (c : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => discPoint c q.1 q.2 := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => c * (Real.sqrt (1 + (q.1 ^ 2 + q.2 ^ 2)))⁻¹ := by
    refine contDiff_const.mul (ContDiff.inv ?_ fun q => ?_)
    · exact (contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).sqrt
        fun q => by positivity
    · positivity
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) := by
    have h : (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) = Complex.equivRealProdCLM.symm := by
      funext q
      apply Complex.ext <;> simp
    rw [h]
    exact ContinuousLinearEquiv.contDiff _
  exact hs.smul hz

/-- The inverse of `discPoint`: the ray coordinate is recovered from the point of the disc. -/
theorem discPoint_inverse {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    (Real.sqrt (c ^ 2 - Complex.normSq (discPoint c u v)))⁻¹ • discPoint c u v =
      (⟨u, v⟩ : ℂ) := by
  set r : ℝ := 1 + (u ^ 2 + v ^ 2) with hr
  have hr0 : 0 < r := by positivity
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hn : c ^ 2 - Complex.normSq (discPoint c u v) = (c * (Real.sqrt r)⁻¹) ^ 2 := by
    simp only [discPoint, ← hr, Complex.normSq_apply, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hr0.le]
    rw [hr]
    ring
  rw [hn, Real.sqrt_sq (by positivity)]
  simp only [discPoint, ← hr]
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The squared norm of a disc point is less than `c ^ 2` when `c` is positive. -/
theorem sub_normSq_discPoint_pos {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    0 < c ^ 2 - Complex.normSq (discPoint c u v) := by
  have hr0 : (0 : ℝ) < 1 + (u ^ 2 + v ^ 2) := by positivity
  have hs : 0 < Real.sqrt (1 + (u ^ 2 + v ^ 2)) := Real.sqrt_pos.2 hr0
  simp only [discPoint, Complex.normSq_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hr0.le]
  nlinarith [pow_pos hc 2]

/-- A disc point of positive radius `c` lies in the open disc of radius `c`. -/
theorem norm_discPoint_lt {c : ℝ} (hc : 0 < c) (u v : ℝ) : ‖discPoint c u v‖ < c := by
  have h := sub_normSq_discPoint_pos hc u v
  rw [Complex.normSq_eq_norm_sq] at h
  exact lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith)

/-- The thin solid torus lies in the open disc bundle of radius `c`. -/
theorem range_tubeFill_subset (T : Knot.Tube L) {c : ℝ} (hc : 0 < c) :
    range (tubeFill T c) ⊆ T 0 '' (univ ×ˢ ball (0 : ℂ) c) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨_, ⟨mem_univ _, mem_ball_zero_iff.2 (norm_discPoint_lt hc _ _)⟩, rfl⟩

/-- The filling map at the circle point `exp θ` is the tube at angle `-θ` and the disc point. -/
theorem tubeFill_exp (T : Knot.Tube L) (c θ u v : ℝ) :
    tubeFill T c ((Circle.exp θ, u), v) = T 0 (-θ, discPoint c u v) := by
  have h : (Circle.exp θ)⁻¹ = Circle.exp (-θ) := (Circle.exp_neg θ).symm
  simp only [tubeFill, h]
  exact T.apply_arg_exp 0 (-θ) _

/-- The filling map of a tube is smooth. -/
theorem contMDiff_tubeFill (T : Knot.Tube L) (c : ℝ) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (tubeFill T c) := by
  rintro ⟨⟨l₀, u₀⟩, v₀⟩
  have h : tubeFill T c = T 0 ∘ fun p : (Circle × ℝ) × ℝ =>
      (-Manifold.circleSection l₀ p.1.1, discPoint c p.1.2 p.2) := by
    funext p
    conv_lhs => rw [show p = ((Circle.exp (Manifold.circleSection l₀ p.1.1), p.1.2), p.2) by
      rw [Manifold.circleExp_circleSection]]
    exact tubeFill_exp T c _ _ _
  rw [h]
  have h1 : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Circle × ℝ) × ℝ => -Manifold.circleSection l₀ p.1.1) ((l₀, u₀), v₀) :=
    (ContMDiffAt.comp (x := ((l₀, u₀), v₀)) (Manifold.contMDiffAt_circleSection l₀)
      (contMDiffAt_fst.comp _ contMDiffAt_fst)).neg
  have h2 : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun p : (Circle × ℝ) × ℝ => discPoint c p.1.2 p.2) ((l₀, u₀), v₀) := by
    have hq : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : (Circle × ℝ) × ℝ => (p.1.2, p.2)) ((l₀, u₀), v₀) :=
      (contMDiffAt_snd.comp _ contMDiffAt_fst).prodMk_space contMDiffAt_snd
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun p : (Circle × ℝ) × ℝ => (p.1.2, p.2))
      (g := fun q : ℝ × ℝ => discPoint c q.1 q.2) (x := ((l₀, u₀), v₀))
      ((contDiff_discPoint c).contMDiff _) hq
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℂ)) (g := T 0) (x := ((l₀, u₀), v₀))
    ((T.contMDiff_self 0) _) (h1.prodMk_space h2)

/-- The filling map of a tube of positive radius is injective. -/
theorem injective_tubeFill (T : Knot.Tube L) {c : ℝ} (hc : 0 < c) :
    Injective (tubeFill T c) := by
  rintro ⟨⟨l, u⟩, v⟩ ⟨⟨l', u'⟩, v'⟩ h
  obtain ⟨-, hw, k, hk⟩ := T.injective h
  simp only at hw hk
  have hz : (⟨u, v⟩ : ℂ) = ⟨u', v'⟩ := by
    rw [← discPoint_inverse hc u v, ← discPoint_inverse hc u' v', hw]
  have hl : l⁻¹ = l'⁻¹ := by
    rw [← Circle.exp_arg l⁻¹, ← Circle.exp_arg l'⁻¹, Circle.exp_eq_exp]
    exact ⟨k, by linarith⟩
  have hu : u = u' := congrArg Complex.re hz
  have hv : v = v' := congrArg Complex.im hz
  rw [inv_injective hl, hu, hv]

/-! ### The relation with the collar -/

/-- The height change `fillHeight ℓ` is smooth. -/
theorem contDiff_fillHeight (ℓ : ℝ) : ContDiff ℝ ∞ (fillHeight ℓ) :=
  contDiff_const.add (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
    contDiff_const).log (fun _ => ne_of_gt (add_pos (Real.exp_pos _) one_pos))
    |>.div_const 2)

/-- The height change `fillHeight ℓ` has positive derivative everywhere. -/
theorem deriv_fillHeight_pos (ℓ t : ℝ) : 0 < deriv (fillHeight ℓ) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (2 * s) + 1) (Real.exp (2 * t) * (2 * 1)) t :=
    (((hasDerivAt_id t).const_mul (2 : ℝ)).exp).add_const 1
  have h : HasDerivAt (fillHeight ℓ)
      (Real.exp (2 * t) * (2 * 1) / (Real.exp (2 * t) + 1) / 2) t :=
    ((h1.log (ne_of_gt (add_pos (Real.exp_pos _) one_pos))).div_const 2).const_add ℓ
  rw [h.deriv]
  positivity

/-- The height change `fillHeight ℓ` takes values above `ℓ`. -/
theorem lt_fillHeight (ℓ t : ℝ) : ℓ < fillHeight ℓ t := by
  have h : 0 < Real.log (Real.exp (2 * t) + 1) :=
    Real.log_pos (lt_add_of_pos_left _ (Real.exp_pos _))
  rw [fillHeight]
  linarith

/-- The radius `exp (-fillHeight ℓ t)` is `exp (-ℓ)` times `exp (-t)` moved into the unit interval
along its ray. -/
theorem exp_neg_fillHeight (ℓ t : ℝ) : Real.exp (-fillHeight ℓ t) =
    Real.exp (-ℓ) * (Real.sqrt (1 + Real.exp (-t) ^ 2))⁻¹ * Real.exp (-t) := by
  have e1 : Real.exp (2 * t) + 1 = Real.exp (2 * t) * (1 + Real.exp (-t) ^ 2) := by
    rw [mul_add, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have hp : (0 : ℝ) < 1 + Real.exp (-t) ^ 2 := by positivity
  have e2 : fillHeight ℓ t = ℓ + t + Real.log (1 + Real.exp (-t) ^ 2) / 2 := by
    rw [fillHeight, e1, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    ring
  rw [e2, neg_add, neg_add, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _ / 2),
    Real.exp_half, Real.exp_log hp]
  ring

/-- The thin solid torus, read on its shell through the exchange of the two circles, is the
collar followed by the change of heights `fillHeight`. -/
theorem tubeFill_shell_gluing (T : Knot.Tube K) (ℓ : ℝ) (p : (Circle × Circle) × ℝ) :
    tubeFill T (Real.exp (-ℓ)) (Lens.shell (Lens.gluing 0 1 1 0 p)) =
      (tubeCollar T (p.1, fillHeight ℓ p.2) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨⟨a, b⟩, t⟩ := p
  have hg : Lens.gluing 0 1 1 0 ((a, b), t) = ((b⁻¹, a⁻¹), -t) := by
    simp [Lens.gluing_apply]
  rw [hg, coe_tubeCollar]
  simp only [tubeFill, Lens.shell, inv_inv]
  refine congrArg (fun w => T 0 (Complex.arg (b : ℂ), w)) ?_
  have hsq : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe a
    rw [Complex.normSq_apply] at h
    linarith
  have hn : (Real.exp (-t) * ((a⁻¹ : Circle) : ℂ).re) ^ 2 +
      (-(Real.exp (-t) * ((a⁻¹ : Circle) : ℂ).im)) ^ 2 = Real.exp (-t) ^ 2 := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
    linear_combination (Real.exp (-t) ^ 2) * hsq
  rw [exp_neg_fillHeight]
  simp only [discPoint, hn]
  rw [Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im]
  generalize Real.exp (-ℓ) * (Real.sqrt (1 + Real.exp (-t) ^ 2))⁻¹ = k
  generalize Real.exp (-t) = e
  apply Complex.ext <;> simp <;> ring

/-! ### Orientation -/

/-- The thin solid torus has bijective differentials. -/
theorem bijective_mfderiv_tubeFill (T : Knot.Tube L) {c : ℝ} (hc : 0 < c)
    (x : (Circle × ℝ) × ℝ) :
    Bijective (mfderiv (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (tubeFill T c) x) := by
  set φ : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ := fun p => (-p 0, discPoint c (p 1) (p 2)) with hφ
  set ψ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun q => (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![-q.1, ((Real.sqrt (c ^ 2 - Complex.normSq q.2))⁻¹ • q.2).re,
      ((Real.sqrt (c ^ 2 - Complex.normSq q.2))⁻¹ • q.2).im] with hψ
  obtain ⟨p, rfl⟩ : ∃ p, Lens.solidCover 1 p = x := by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective x.1.1
    refine ⟨!₂[θ, x.1.2, x.2], ?_⟩
    rw [Lens.solidCover_apply]
    simp [hθ]
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hφs : ContDiff ℝ ∞ φ :=
    (hcoord 0).neg.prodMk ((contDiff_discPoint c).comp ((hcoord 1).prodMk (hcoord 2)))
  have hψφ : ψ ∘ φ = id := by
    funext r
    simp only [comp_apply, hφ, hψ, discPoint_inverse hc, neg_neg, id]
    ext i
    fin_cases i <;> simp
  have hψd : DifferentiableAt ℝ ψ (φ p) := by
    have hpos := sub_normSq_discPoint_pos hc (p 1) (p 2)
    have hns : DifferentiableAt ℝ (fun q : ℝ × ℂ => c ^ 2 - Complex.normSq q.2) (φ p) := by
      have hre : DifferentiableAt ℝ (fun q : ℝ × ℂ => q.2.re) (φ p) :=
        Complex.reCLM.differentiableAt.comp _ differentiableAt_snd
      have him : DifferentiableAt ℝ (fun q : ℝ × ℂ => q.2.im) (φ p) :=
        Complex.imCLM.differentiableAt.comp _ differentiableAt_snd
      simp only [Complex.normSq_apply]
      exact (differentiableAt_const _).sub ((hre.mul hre).add (him.mul him))
    have hs : DifferentiableAt ℝ
        (fun q : ℝ × ℂ => (Real.sqrt (c ^ 2 - Complex.normSq q.2))⁻¹ • q.2) (φ p) :=
      ((hns.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul differentiableAt_snd
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiableAt.comp (φ p) ?_
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    · exact differentiableAt_fst.neg
    · exact Complex.reCLM.differentiableAt.comp _ hs
    · exact Complex.imCLM.differentiableAt.comp _ hs
  have hφinj : Injective (fderiv ℝ φ p) := by
    have h : (fderiv ℝ ψ (φ p)).comp (fderiv ℝ φ p) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp p hψd (hφs.differentiable (by simp) p), hψφ, fderiv_id]
    intro v w hvw
    have := congrArg (fderiv ℝ ψ (φ p)) hvw
    rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h] at this
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (ℝ × ℂ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self,
      Complex.finrank_real_complex]
  have hφbij : Bijective (fderiv ℝ φ p) := ⟨hφinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ φ p).toLinearMap) hfin).mp hφinj⟩
  have hcomp : tubeFill T c ∘ Lens.solidCover 1 = T 0 ∘ φ := by
    funext r
    simp [Lens.solidCover_apply, tubeFill_exp, hφ]
  obtain ⟨B, hB, -⟩ := Lens.preserves_solidCover one_pos p
  have h1 : Bijective (mfderiv (𝓡 3) (𝓡 3) (tubeFill T c ∘ Lens.solidCover 1) p) := by
    rw [hcomp, mfderiv_comp p ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      (hφs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (T.mfderiv_self_bijective 0 _).comp hφbij
  rw [mfderiv_comp p ((contMDiff_tubeFill T c).mdifferentiableAt (by simp))
    ((Lens.contMDiff_solidCover 1).mdifferentiableAt (by simp))] at h1
  have hBbij : Bijective (mfderiv (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (Lens.solidCover 1) p) := by
    have e : (B : _ → _) = mfderiv (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (Lens.solidCover 1) p := funext hB
    exact e ▸ B.bijective
  exact (Bijective.of_comp_iff _ hBbij).1 h1

/-- If the collar of the tube preserves the orientations, so does the thin solid torus. -/
theorem preserves_tubeFill (T : Knot.Tube K)
    (h : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T)) (ℓ : ℝ) :
    (thickenedOrientation annulusOrientation).Preserves (Manifold.sphereOrientation 3)
      (tubeFill T (Real.exp (-ℓ))) := by
  have hc := Real.exp_pos (-ℓ)
  have hdet : (0 : ℤ) * 0 - 1 * ((1 : ℕ) : ℤ) = -1 := by norm_num
  have hlev := Collar.preserves_level h.1.contMDiff h.2.2.1 (contDiff_fillHeight ℓ)
    (deriv_fillHeight_pos ℓ)
  have hlevc := Collar.contMDiff_level h.1.contMDiff (contDiff_fillHeight ℓ)
  set x₀ : (Circle × Circle) × ℝ := ((1, 1), 0)
  set s : (Circle × Circle) × ℝ → (Circle × ℝ) × ℝ := Lens.shell ∘ Lens.gluing 0 1 1 0 with hs
  have hsc : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      s := Lens.contMDiff_shell.comp (Lens.contMDiff_gluing 0 1 1 0)
  have hsp : (thickenedOrientation Surface.torusOrientation).PreservesAt
      (thickenedOrientation annulusOrientation) s x₀ :=
    (Lens.preserves_shell _).comp (Lens.preserves_gluing hdet x₀)
      (Lens.contMDiff_shell.mdifferentiableAt (by simp))
      ((Lens.contMDiff_gluing 0 1 1 0).mdifferentiableAt (by simp))
  have hval : (thickenedOrientation Surface.torusOrientation).PreservesAt
      (Manifold.sphereOrientation 3)
      (Subtype.val ∘ fun p : (Circle × Circle) × ℝ => tubeCollar T (p.1, fillHeight ℓ p.2)) x₀ :=
    ((Manifold.sphereOrientation 3).restrictOpens_preserves K.complement _).comp (hlev x₀)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) (hlevc.mdifferentiableAt (by simp))
  have e : (Subtype.val ∘ fun p : (Circle × Circle) × ℝ => tubeCollar T (p.1, fillHeight ℓ p.2)) =
      tubeFill T (Real.exp (-ℓ)) ∘ s := funext fun p => (tubeFill_shell_gluing T ℓ p).symm
  rw [e] at hval
  have h0 := hsp.of_comp_right hval ((contMDiff_tubeFill T _).mdifferentiableAt (by simp))
    (hsc.mdifferentiableAt (by simp))
  intro x
  have hconn : IsPreconnected (univ : Set ((Circle × ℝ) × ℝ)) := by
    have := (isPreconnected_univ (α := EuclideanSpace ℝ (Fin 3))).image (Lens.solidCover 1)
      (Lens.contMDiff_solidCover 1).continuous.continuousOn
    rwa [image_univ_of_surjective] at this
    rintro ⟨⟨l, u⟩, v⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective l
    exact ⟨!₂[θ, u, v], by simp [Lens.solidCover_apply]⟩
  exact h0.of_isPreconnected hconn
    (fun y _ => ((contMDiff_tubeFill T _).of_le (by simp)).contMDiffAt)
    (fun y _ => bijective_mfderiv_tubeFill T hc y) (mem_univ _) (mem_univ x)

end Skein
