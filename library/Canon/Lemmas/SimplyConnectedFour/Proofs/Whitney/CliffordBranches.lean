/-
The two sheets of a folded Clifford sphere over the cap.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordModel

/-!
# The sheets of a folded sphere over the cap

Over the open disc of the second factor the folded sphere `foldCore (τ ^ 2)` consists of the
images of its two hemispheres, read by the plane through the central projection scaled by `|τ|`.
So parametrised the two sheets depend smoothly on `τ` and at `τ = 0` both are the cap.

## Main definitions

* `SimplyConnectedFour.hemisphere`: the two hemispheres as planes.
* `SimplyConnectedFour.foldBranch`: the sheets.
* `SimplyConnectedFour.eastPoint`, `SimplyConnectedFour.eastBranch`: the half of the folded sphere
  about the point over `(1, 1)`.

## Main results

* `SimplyConnectedFour.exists_preserves_hemisphere`: the hemispheres have opposite orientations.
* `SimplyConnectedFour.foldCore_hemisphere`: the sheets are parts of the folded sphere.
-/

open Set Function Filter Topology Metric Module Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.HalfSpace.SphereModel.fact_finrank

/-- The height of a hemisphere. -/
def hemisphereSign (b : Bool) : ℝ := cond b 1 (-1)

theorem sq_hemisphereSign (b : Bool) : hemisphereSign b ^ 2 = 1 := by
  cases b <;> simp [hemisphereSign]

/-- The point of space over a point of the plane. -/
private def ambientPoint (b : Bool) (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (√(1 + Complex.normSq w))⁻¹ • WithLp.toLp 2 ![w.re, w.im, hemisphereSign b]

/-- It is on the unit sphere. -/
private theorem ambientPoint_mem (b : Bool) (w : ℂ) :
    ambientPoint b w ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have h : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [ambientPoint, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, one_pow, mul_pow, inv_pow,
    Real.sq_sqrt h.le, sq_hemisphereSign]
  field_simp
  rw [Complex.normSq_apply]
  ring

/-- A hemisphere parametrised by the plane, by central projection. -/
def hemisphere (b : Bool) (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨ambientPoint b w, ambientPoint_mem b w⟩

theorem hemisphere_apply (b : Bool) (w : ℂ) :
    (hemisphere b w : EuclideanSpace ℝ (Fin 3)) 0 = w.re / √(1 + Complex.normSq w) ∧
    (hemisphere b w : EuclideanSpace ℝ (Fin 3)) 1 = w.im / √(1 + Complex.normSq w) ∧
    (hemisphere b w : EuclideanSpace ℝ (Fin 3)) 2 =
      hemisphereSign b / √(1 + Complex.normSq w) := by
  simp [hemisphere, ambientPoint, div_eq_inv_mul]

theorem contMDiff_hemisphere (b : Bool) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (hemisphere b) := by
  refine ContMDiff.codRestrict_sphere ?_ _
  refine ContDiff.contMDiff (contDiff_iff_contDiffAt.2 fun w => ?_)
  have h : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  have hn : ContDiff ℝ ∞ fun z : ℂ => 1 + Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  refine ((hn.contDiffAt.sqrt h.ne').inv (Real.sqrt_ne_zero'.2 h)).smul ?_
  refine (contDiff_euclidean.2 fun i => ?_).contDiffAt
  fin_cases i
  exacts [Complex.reCLM.contDiff, Complex.imCLM.contDiff, contDiff_const]

/-- The central projection of the sphere. -/
private def centralProj (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  (|x 2|⁻¹ : ℝ) • (⟨x 0, x 1⟩ : ℂ)

/-- It inverts the hemisphere. -/
private theorem centralProj_hemisphere (b : Bool) (w : ℂ) :
    centralProj (hemisphere b w : EuclideanSpace ℝ (Fin 3)) = w := by
  have h : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  have hs := Real.sqrt_pos.2 h
  obtain ⟨h0, h1, h2⟩ := hemisphere_apply b w
  have ha : |hemisphereSign b| = 1 := by cases b <;> simp [hemisphereSign]
  rw [centralProj, h0, h1, h2, abs_div, ha, abs_of_pos hs, one_div, inv_inv]
  exact Complex.ext (by simp; field_simp) (by simp; field_simp)

theorem injective_hemisphere (b : Bool) : Injective (hemisphere b) := fun w w' h => by
  rw [← centralProj_hemisphere b w, h, centralProj_hemisphere]

theorem hemisphere_ne {b b' : Bool} (h : b ≠ b') (w w' : ℂ) :
    hemisphere b w ≠ hemisphere b' w' := fun e => by
  have h' := congrArg (fun x : S2 => (x : EuclideanSpace ℝ (Fin 3)) 2) e
  simp only [(hemisphere_apply _ _).2.2] at h'
  have hp : ∀ z : ℂ, 0 < √(1 + Complex.normSq z) := fun z =>
    Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg z])
  cases b <;> cases b' <;> simp [hemisphereSign, neg_div] at h h' <;>
    linarith [inv_pos.2 (hp w), inv_pos.2 (hp w')]

/-- Every point off the equator is in one of the hemispheres. -/
theorem exists_hemisphere_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0) : ∃ b w, hemisphere b w = x := by
  set a := (x : EuclideanSpace ℝ (Fin 3)) 2 with ha
  set u : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ with hu
  have hn : Complex.normSq u + a ^ 2 = 1 := normSq_add_sq x
  have hz : √(1 + Complex.normSq (centralProj (x : EuclideanSpace ℝ (Fin 3)))) = |a|⁻¹ := by
    rw [show centralProj (x : EuclideanSpace ℝ (Fin 3)) = (|a|⁻¹ : ℝ) • u from rfl,
      Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal,
      show 1 + |a|⁻¹ * |a|⁻¹ * Complex.normSq u = |a|⁻¹ ^ 2 by
        rw [eq_sub_of_add_eq hn]; field_simp; rw [sq_abs]; ring,
      Real.sqrt_sq (by positivity)]
  refine ⟨decide (0 < a), centralProj (x : EuclideanSpace ℝ (Fin 3)), Subtype.ext (PiLp.ext
    fun i => ?_)⟩
  obtain ⟨h0, h1, h2⟩ := hemisphere_apply (decide (0 < a))
    (centralProj (x : EuclideanSpace ℝ (Fin 3)))
  have hne : |a| ≠ 0 := abs_ne_zero.2 hx
  fin_cases i
  · show (hemisphere _ _ : EuclideanSpace ℝ (Fin 3)) 0 = _
    rw [h0, hz]; simp [centralProj, ← ha]; field_simp; rw [sq_abs]
  · show (hemisphere _ _ : EuclideanSpace ℝ (Fin 3)) 1 = _
    rw [h1, hz]; simp [centralProj, ← ha]; field_simp; rw [sq_abs]
  · show (hemisphere _ _ : EuclideanSpace ℝ (Fin 3)) 2 = _
    rw [h2, hz, div_inv_eq_mul]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [hemisphereSign, not_lt.2 hlt.le, abs_of_neg hlt, ← ha]
    · simp [hemisphereSign, hgt, abs_of_pos hgt, ← ha]

theorem bijective_mfderiv_hemisphere (b : Bool) (w : ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (hemisphere b) w) := by
  have hne : (hemisphere b w : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
    rw [(hemisphere_apply b w).2.2]
    exact div_ne_zero (by cases b <;> simp [hemisphereSign])
      (Real.sqrt_ne_zero'.2 (by linarith [Complex.normSq_nonneg w]))
  have hc : DifferentiableAt ℝ centralProj (hemisphere b w : EuclideanSpace ℝ (Fin 3)) := by
    have hp : ∀ i, DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x i)
        (hemisphere b w : EuclideanSpace ℝ (Fin 3)) :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    exact (((hp 2).abs hne).inv (abs_ne_zero.2 hne)).smul
      (Complex.equivRealProdCLM.symm.differentiableAt.comp _ ((hp 0).prodMk (hp 1)))
  have hcs : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ)
      (fun x : S2 => centralProj (x : EuclideanSpace ℝ (Fin 3))) (hemisphere b w) :=
    hc.mdifferentiableAt.comp (hemisphere b w)
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp))
  have hh := (contMDiff_hemisphere b).mdifferentiableAt (x := w) (by simp)
  have hid := mfderiv_comp w hcs hh
  rw [show (fun x : S2 => centralProj (x : EuclideanSpace ℝ (Fin 3))) ∘ hemisphere b = id from
    funext (centralProj_hemisphere b), mfderiv_id] at hid
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (hemisphere b) w) := fun u v e => by
    have hu := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hid
    have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hid
    exact hu.trans ((congrArg _ e).trans hv.symm)
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (hemisphere b) w
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex]) (f := D.toLinearMap)).1 hinj⟩

/-- The reflection of space in the plane of the equator. -/
private def heightReflection : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection

/-- It exchanges the hemispheres. -/
private theorem sphereEquiv_hemisphere (w : ℂ) :
    sphereEquiv heightReflection (hemisphere true w) = hemisphere false w := by
  refine Subtype.ext ?_
  show (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.reflection
    (ambientPoint true w) = ambientPoint false w
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [ambientPoint, hemisphereSign, EuclideanSpace.inner_single_left, div_eq_inv_mul]; ring

/-- The reflection reverses the sphere. -/
private theorem preservesAt_neg_heightReflection (x : S2) :
    (sphereOrientation 2).PreservesAt (-sphereOrientation 2) (sphereEquiv heightReflection) x := by
  refine ((reverses_sphereEquiv_iff 2 heightReflection).2 ?_) x
  have h1 := (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h1
  exact lt_of_eq_of_lt h1 (by norm_num)

/-- **The hemispheres have opposite orientations**, at every positive scale. -/
theorem exists_preserves_hemisphere : ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, ∀ (b : Bool) (r : ℝ),
    0 < r → o.Preserves (cond b (sphereOrientation 2) (-sphereOrientation 2))
      (fun w => hemisphere b (r • w)) := by
  let o₀ := Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation
  have hscale : ∀ r : ℝ, 0 < r → o₀.Preserves o₀ (fun w : ℂ => r • w) := fun r hr w => by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [show (fun v : ℂ => r • v) = r • id from rfl,
      ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul r).fderiv]
    show 0 < LinearMap.det (r • LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex]
    positivity
  obtain ⟨o, ho, hos⟩ : ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
      o.Preserves (sphereOrientation 2) (hemisphere true) ∧
      ∀ r : ℝ, 0 < r → o.Preserves o (fun w : ℂ => r • w) := by
    rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o₀ (sphereOrientation 2) (n := ∞)
      (by simp) isPreconnected_univ (fun w _ => isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
        (by simp) BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun v => contMDiff_hemisphere true v)
        (bijective_mfderiv_hemisphere true w)) with h | h
    · exact ⟨o₀, fun w => h w trivial, hscale⟩
    · refine ⟨-o₀, fun w => ?_, fun r hr w =>
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (hscale r hr w)⟩
      have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h w trivial)
      rwa [Manifold.Orientation.neg_neg] at h'
  refine ⟨o, fun b r hr w => ?_⟩
  have hsd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => r • w) w :=
    (differentiableAt_id.const_smul r).mdifferentiableAt
  have hd : ∀ b, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (hemisphere b) (r • w) := fun b =>
    (contMDiff_hemisphere b).mdifferentiableAt (by simp)
  cases b
  · have h := Manifold.Orientation.PreservesAt.comp (g := sphereEquiv heightReflection)
      (preservesAt_neg_heightReflection (hemisphere true (r • w))) (ho (r • w))
      ((contMDiff_sphereEquiv (n := 2) heightReflection).mdifferentiableAt (by simp)) (hd true)
    rw [show sphereEquiv heightReflection ∘ hemisphere true = hemisphere false from
      funext sphereEquiv_hemisphere] at h
    exact Manifold.Orientation.PreservesAt.comp h (hos r hr w) (hd false) hsd
  · exact Manifold.Orientation.PreservesAt.comp (ho (r • w)) (hos r hr w) (hd true) hsd

/-! ### The sheets -/

/-- A sheet of the folded sphere of parameter `τ ^ 2` over the open disc. -/
def foldBranch (b : Bool) (z : ℂ) (τ : ℝ) : ℂ × ℂ :=
  (Complex.exp ((π * (1 - τ ^ 2) * (hemisphereSign b / √(1 + τ ^ 2 * Complex.normSq z)) : ℝ) *
    Complex.I), ((√(1 + (1 + τ ^ 2) * Complex.normSq z))⁻¹ : ℝ) * z)

theorem contDiff_foldBranch (b : Bool) :
    ContDiff ℝ ∞ fun p : ℂ × ℝ => foldBranch b p.1 p.2 := by
  have hN : ContDiff ℝ ∞ fun p : ℂ × ℝ => Complex.normSq p.1 := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp contDiff_fst).mul (Complex.reCLM.contDiff.comp contDiff_fst))
      |>.add ((Complex.imCLM.contDiff.comp contDiff_fst).mul
        (Complex.imCLM.contDiff.comp contDiff_fst))
  have hT : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.2 ^ 2 := contDiff_snd.pow 2
  have hA : ∀ p : ℂ × ℝ, 0 < 1 + p.2 ^ 2 * Complex.normSq p.1 := fun p => by
    nlinarith [mul_nonneg (sq_nonneg p.2) (Complex.normSq_nonneg p.1)]
  have hB : ∀ p : ℂ × ℝ, 0 < 1 + (1 + p.2 ^ 2) * Complex.normSq p.1 := fun p => by
    nlinarith [mul_nonneg (sq_nonneg p.2) (Complex.normSq_nonneg p.1), Complex.normSq_nonneg p.1]
  refine ContDiff.prodMk ?_ ?_
  · exact (Complex.contDiff_exp (𝕜 := ℝ)).comp ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub hT)).mul (contDiff_const.div
        ((contDiff_const.add (hT.mul hN)).sqrt fun p => (hA p).ne')
        fun p => Real.sqrt_ne_zero'.2 (hA p)))).mul contDiff_const)
  · exact (Complex.ofRealCLM.contDiff.comp (((contDiff_const.add
      ((contDiff_const.add hT).mul hN)).sqrt fun p => (hB p).ne').inv
      fun p => Real.sqrt_ne_zero'.2 (hB p))).mul contDiff_fst

/-- At `τ = 0` both sheets are the cap. -/
theorem foldBranch_zero (b : Bool) (z : ℂ) :
    foldBranch b z 0 = (-1, ((√(1 + Complex.normSq z))⁻¹ : ℝ) * z) := by
  cases b <;> simp [foldBranch, hemisphereSign, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- The sheets are parts of the folded sphere. -/
theorem foldCore_hemisphere (b : Bool) (z : ℂ) {τ : ℝ} (hτ : τ ≠ 0) :
    foldCore (τ ^ 2) (hemisphere b (|τ| • z)) = foldBranch b z τ := by
  obtain ⟨h0, h1, h2⟩ := hemisphere_apply b (|τ| • z)
  have hN : Complex.normSq (|τ| • z) = τ ^ 2 * Complex.normSq z := by
    rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq, sq_abs]
  rw [hN] at h0 h1 h2
  set n := Complex.normSq z
  have hn : 0 ≤ n := Complex.normSq_nonneg z
  have hA : 0 < 1 + τ ^ 2 * n := by positivity
  have hB : 0 < 1 + (1 + τ ^ 2) * n := by positivity
  rw [foldCore_apply, foldBranch, h2]
  refine Prod.ext rfl ?_
  have hkey : √(1 + τ ^ 2 - (hemisphereSign b / √(1 + τ ^ 2 * n)) ^ 2) =
      |τ| * √(1 + (1 + τ ^ 2) * n) / √(1 + τ ^ 2 * n) := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity), div_pow, sq_hemisphereSign,
      Real.sq_sqrt hA.le]
    field_simp
    rw [Real.sq_sqrt hA.le, Real.sq_sqrt hB.le, sq_abs]
    ring
  have ht : |τ| ≠ 0 := abs_ne_zero.2 hτ
  show ((√(1 + τ ^ 2 - (hemisphereSign b / √(1 + τ ^ 2 * n)) ^ 2))⁻¹ : ℝ) *
    (⟨(hemisphere b (|τ| • z) : EuclideanSpace ℝ (Fin 3)) 0,
      (hemisphere b (|τ| • z) : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) = _
  have hu : (⟨(hemisphere b (|τ| • z) : EuclideanSpace ℝ (Fin 3)) 0,
      (hemisphere b (|τ| • z) : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) =
      ((|τ| / √(1 + τ ^ 2 * n) : ℝ) : ℂ) * z := by
    rw [h0, h1]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.real_smul, Complex.re_ofReal_mul]; ring
    · rw [Complex.im_ofReal_mul, Complex.real_smul, Complex.im_ofReal_mul]; ring
  rw [hu, ← mul_assoc, ← Complex.ofReal_mul, hkey, inv_div, div_mul_div_comm]
  congr 2
  rw [show Complex.normSq z = n from rfl]
  field_simp

/-- A sheet determines its point. -/
theorem injective_snd_foldBranch (b : Bool) (τ : ℝ) :
    Injective fun z => (foldBranch b z τ).2 := fun z z' h => by
  simp only [foldBranch] at h
  have hp : ∀ w : ℂ, 0 < 1 + (1 + τ ^ 2) * Complex.normSq w := fun w =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) (Complex.normSq_nonneg w))
  have hn := congrArg Complex.normSq h
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, inv_pow] at hn
  rw [Real.sq_sqrt (hp z).le, Real.sq_sqrt (hp z').le, inv_mul_eq_div, inv_mul_eq_div,
    div_eq_div_iff (hp z).ne' (hp z').ne'] at hn
  have he : Complex.normSq z = Complex.normSq z' := by linarith
  rw [he] at h
  exact mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 (hp z')))) h

/-! ### The half about the point over `(1, 1)` -/

/-- The cyclic change of the coordinates of space. -/
private def cyclicTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)

/-- The half of the sphere about `(1, 0, 0)` as a plane. -/
def eastPoint (w : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphereEquiv cyclicTurn (hemisphere true w)

/-- Its coordinates. -/
theorem eastPoint_apply (w : ℂ) :
    (eastPoint w : EuclideanSpace ℝ (Fin 3)) 0 = 1 / √(1 + Complex.normSq w) ∧
    (eastPoint w : EuclideanSpace ℝ (Fin 3)) 1 = w.re / √(1 + Complex.normSq w) ∧
    (eastPoint w : EuclideanSpace ℝ (Fin 3)) 2 = w.im / √(1 + Complex.normSq w) := by
  obtain ⟨h0, h1, h2⟩ := hemisphere_apply true w
  rw [show hemisphereSign true = 1 from rfl] at h2
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [eastPoint, cyclicTurn, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, finRotate_symm_apply]
  exacts [by rw [show (-1 : Fin 3) = 2 from rfl]; simpa using h2, h0, h1]

theorem injective_eastPoint : Injective eastPoint :=
  (sphereEquiv cyclicTurn).injective.comp (injective_hemisphere true)

/-- Every point of positive first coordinate is in the half. -/
theorem exists_eastPoint_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : 0 < (x : EuclideanSpace ℝ (Fin 3)) 0) : ∃ w, eastPoint w = x := by
  set y := (sphereEquiv cyclicTurn).symm x with hy
  have hxy : sphereEquiv cyclicTurn y = x := Equiv.apply_symm_apply _ _
  have hy2 : (y : EuclideanSpace ℝ (Fin 3)) 2 = (x : EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [← hxy]
    simp [cyclicTurn, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      finRotate_symm_apply]
    rfl
  obtain ⟨b, w, hw⟩ := exists_hemisphere_eq (x := y) (by rw [hy2]; exact hx.ne')
  cases b
  · have h := (hemisphere_apply false w).2.2
    rw [hw, hy2, show hemisphereSign false = -1 from rfl] at h
    have hn : 0 < 1 / √(1 + Complex.normSq w) :=
      div_pos one_pos (Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg w]))
    rw [neg_div] at h
    linarith
  · exact ⟨w, by rw [eastPoint, hw, hxy]⟩

theorem contMDiff_eastPoint : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ eastPoint :=
  ((contMDiff_sphereEquiv (n := 2) cyclicTurn).of_le (by simp)).comp (contMDiff_hemisphere true)

theorem bijective_mfderiv_eastPoint (w : ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) eastPoint w) := by
  have hd := (sphereDiffeomorph (n := 2) cyclicTurn).mfderivToContinuousLinearEquiv (by simp)
    (hemisphere true w)
  rw [show eastPoint = sphereDiffeomorph (n := 2) cyclicTurn ∘ hemisphere true from rfl,
    mfderiv_comp w ((sphereDiffeomorph (n := 2) cyclicTurn).mdifferentiable (by simp) _)
      ((contMDiff_hemisphere true).mdifferentiableAt (by simp))]
  exact ((sphereDiffeomorph (n := 2) cyclicTurn).mfderivToContinuousLinearEquiv (by simp)
    (hemisphere true w)).bijective.comp (bijective_mfderiv_hemisphere true w)

/-- The folded sphere of parameter `s ^ 2` about the point over `(1, 1)`. -/
def eastBranch (w : ℂ) (s : ℝ) : ℂ × ℂ :=
  (Complex.exp ((π * (1 - s ^ 2) * (w.im / √(1 + Complex.normSq w)) : ℝ) * Complex.I),
    ((√(s ^ 2 * (1 + Complex.normSq w) + 1 + w.re ^ 2))⁻¹ : ℝ) * (⟨1, w.re⟩ : ℂ))

theorem contDiff_eastBranch : ContDiff ℝ ∞ fun p : ℂ × ℝ => eastBranch p.1 p.2 := by
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hN : ContDiff ℝ ∞ fun p : ℂ × ℝ => 1 + Complex.normSq p.1 := by
    simp only [Complex.normSq_apply]
    exact contDiff_const.add ((hre.mul hre).add (him.mul him))
  have hT : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.2 ^ 2 := contDiff_snd.pow 2
  have hA : ∀ p : ℂ × ℝ, 0 < 1 + Complex.normSq p.1 := fun p => by
    linarith [Complex.normSq_nonneg p.1]
  have hB : ∀ p : ℂ × ℝ, 0 < p.2 ^ 2 * (1 + Complex.normSq p.1) + 1 + p.1.re ^ 2 := fun p => by
    nlinarith [mul_nonneg (sq_nonneg p.2) (hA p).le, sq_nonneg p.1.re]
  refine ContDiff.prodMk ?_ ?_
  · exact (Complex.contDiff_exp (𝕜 := ℝ)).comp ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul (contDiff_const.sub hT)).mul (him.div (hN.sqrt fun p => (hA p).ne')
        fun p => Real.sqrt_ne_zero'.2 (hA p)))).mul contDiff_const)
  · exact (Complex.ofRealCLM.contDiff.comp ((((hT.mul hN).add contDiff_const).add
      (hre.pow 2)).sqrt (fun p => (hB p).ne') |>.inv
      fun p => Real.sqrt_ne_zero'.2 (hB p))).mul
      (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk hre))

/-- It is a part of the folded sphere. -/
theorem foldCore_eastPoint (w : ℂ) (s : ℝ) :
    foldCore (s ^ 2) (eastPoint w) = eastBranch w s := by
  obtain ⟨h0, h1, h2⟩ := eastPoint_apply w
  rw [foldCore_apply, eastBranch, h2]
  set N := 1 + Complex.normSq w with hN
  have hN0 : 0 < N := by linarith [Complex.normSq_nonneg w]
  have hB : 0 < s ^ 2 * N + 1 + w.re ^ 2 := by nlinarith [sq_nonneg w.re, mul_nonneg (sq_nonneg s) hN0.le]
  have hkey : √(1 + s ^ 2 - (w.im / √N) ^ 2) = √(s ^ 2 * N + 1 + w.re ^ 2) / √N := by
    rw [← Real.sqrt_div hB.le, div_pow, Real.sq_sqrt hN0.le]
    congr 1
    field_simp
    rw [hN, Complex.normSq_apply]
    ring
  refine Prod.ext rfl ?_
  show ((√(1 + s ^ 2 - (w.im / √N) ^ 2))⁻¹ : ℝ) *
    (⟨(eastPoint w : EuclideanSpace ℝ (Fin 3)) 0, (eastPoint w : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) =
      _
  have hu : (⟨(eastPoint w : EuclideanSpace ℝ (Fin 3)) 0,
      (eastPoint w : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) = ((√N)⁻¹ : ℝ) * (⟨1, w.re⟩ : ℂ) := by
    rw [h0, h1]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, one_div, mul_one]
    · rw [Complex.im_ofReal_mul, inv_mul_eq_div]
  rw [hu, ← mul_assoc, ← Complex.ofReal_mul, hkey, inv_div, div_mul_eq_mul_div,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hN0), one_div]

end SimplyConnectedFour
