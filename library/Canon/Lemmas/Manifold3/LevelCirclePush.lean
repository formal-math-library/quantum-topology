/-
Pushing a smooth circle off itself within a regular level of a function on three-space.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing a circle off itself in a regular level

Let `φ` be a smooth function on `ℝ³` and `C` a smoothly embedded circle in a regular part of the
level `φ = 0`.  A vector field tangent to every level and transverse to `C` in its level has a
flow, and its maps at small nonzero times carry `C` off itself while preserving `φ`.

* `Manifold3.exists_diffeomorph_push_circle`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace CirclePush

/-- Three-space. -/
abbrev E₃ := EuclideanSpace ℝ (Fin 3)

/-- The dot product of two triples. -/
def dot (a b : E₃) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The cross product of two triples. -/
def cross (a b : E₃) : E₃ :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The gradient of a function on space, by its three partial derivatives. -/
def grad (φ : E₃ → ℝ) (x : E₃) : E₃ :=
  !₂[fderiv ℝ φ x (EuclideanSpace.single 0 1), fderiv ℝ φ x (EuclideanSpace.single 1 1),
    fderiv ℝ φ x (EuclideanSpace.single 2 1)]

/-- The derivative is the dot product with the gradient. -/
theorem fderiv_eq_dot (φ : E₃ → ℝ) (x v : E₃) : fderiv ℝ φ x v = dot (grad φ x) v := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
      v 2 • EuclideanSpace.single 2 1 := by
    ext k
    fin_cases k <;> simp
  conv_lhs => rw [hv]
  simp [dot, grad]
  ring

/-- The gradient of a smooth function is smooth. -/
theorem contDiff_grad {φ : E₃ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (grad φ) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.1 hφ).2
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [grad] <;> exact h.clm_apply contDiff_const

/-- The velocity of the circle through `z` in the parameter of a map of the plane. -/
def velocity (f : ℂ → E₃) (z : ℂ) : E₃ := fderiv ℝ f z (Complex.I * z)

variable {φ : E₃ → ℝ} {f : ℂ → E₃} {U : Set ℂ}

/-- The velocity is continuous along the circle. -/
theorem continuousOn_velocity (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (velocity f) U :=
  (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
    (continuous_const.mul continuous_id).continuousOn

/-- The velocity of an immersed circle does not vanish. -/
theorem velocity_ne_zero {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (himm : Injective (fderiv ℝ f z)) : velocity f z ≠ 0 := fun h => by
  have h0 : Complex.I * z = 0 := himm (h.trans (map_zero _).symm)
  rw [mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact Complex.I_ne_zero h0
  · simp [h0] at hz

/-- A circle in a level moves tangentially to it. -/
theorem fderiv_velocity (hφ : ContDiff ℝ ∞ φ) (hU : IsOpen U) (hsub : sphere 0 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hlev : ∀ z ∈ sphere (0 : ℂ) 1, φ (f z) = 0) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) : fderiv ℝ φ (f z) (velocity f z) = 0 := by
  let e : ℝ → ℂ := fun s => z * Complex.exp ((s : ℂ) * Complex.I)
  have he : ∀ s, e s ∈ sphere (0 : ℂ) 1 := fun s => by
    rw [mem_sphere_zero_iff_norm, norm_mul, mem_sphere_zero_iff_norm.1 hz,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have he0 : e 0 = z := by simp [e]
  have hed : HasDerivAt e (Complex.I * z) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul z
    simpa [e, mul_comm] using h
  have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)).hasFDerivAt
  have hφd : HasFDerivAt φ (fderiv ℝ φ (f z)) (f z) :=
    (hφ.differentiable (by simp) _).hasFDerivAt
  have h1 : HasDerivAt (fun s => φ (f (e s))) (fderiv ℝ φ (f z) (velocity f z)) 0 :=
    hφd.comp_hasDerivAt_of_eq 0 (hfd.comp_hasDerivAt_of_eq 0 hed he0.symm) (by rw [he0])
  have h2 : HasDerivAt (fun s => φ (f (e s))) 0 0 := by
    simp only [fun s => hlev _ (he s)]
    exact hasDerivAt_const 0 0
  exact h1.unique h2

/-- A field with compact support, tangent to all levels and nowhere along the circle a multiple
of its velocity. -/
theorem exists_field (hφ : ContDiff ℝ ∞ φ) (hU : IsOpen U) (hsub : sphere 0 1 ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f (sphere 0 1))
    (himm : ∀ z ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ f z))
    (hlev : ∀ z ∈ sphere (0 : ℂ) 1, φ (f z) = 0)
    (hreg : ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ φ (f z) ≠ 0) :
    ∃ v : E₃ → E₃, ContDiff ℝ ∞ v ∧ (∃ R : ℝ, ∀ x, x ∉ closedBall (0 : E₃) R → v x = 0) ∧
      (∀ x, fderiv ℝ φ x (v x) = 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ a : ℝ, v (f z) ≠ a • velocity f z := by
  have hfc : ContinuousOn f (sphere 0 1) := hf.continuousOn.mono hsub
  have hC : IsCompact (f '' sphere 0 1) := (isCompact_sphere _ _).image_of_continuousOn hfc
  have hT : ContinuousOn (velocity f) (sphere 0 1) := (continuousOn_velocity hU hf).mono hsub
  have hconv : ∀ x, Convex ℝ {w : E₃ | ∀ z ∈ sphere (0 : ℂ) 1, f z = x →
      0 < dot w (velocity f z)} := by
    intro x w₁ h₁ w₂ h₂ a b ha hb hab z hz hzx
    have e : dot (a • w₁ + b • w₂) (velocity f z) =
        a * dot w₁ (velocity f z) + b * dot w₂ (velocity f z) := by
      simp [dot]
      ring
    rw [e]
    rcases ha.eq_or_lt with ha' | ha'
    · have hb1 : b = 1 := by linarith
      simpa [← ha', hb1] using h₂ z hz hzx
    · have := mul_pos ha' (h₁ z hz hzx)
      nlinarith [h₂ z hz hzx]
  have hloc : ∀ x : E₃, ∃ V ∈ 𝓝 x, ∃ g : E₃ → E₃,
      ContMDiffOn (𝓡 3) 𝓘(ℝ, E₃) ∞ g V ∧
        ∀ y ∈ V, g y ∈ {w : E₃ | ∀ z ∈ sphere (0 : ℂ) 1, f z = y → 0 < dot w (velocity f z)} := by
    intro x
    by_cases hx : x ∈ f '' sphere 0 1
    · obtain ⟨z₀, hz₀, rfl⟩ := hx
      set w := velocity f z₀
      have hdot : ContinuousOn (fun z => dot w (velocity f z)) (sphere 0 1) := by
        have hd : Continuous fun q : E₃ => dot w q := by unfold dot; fun_prop
        exact hd.comp_continuousOn hT
      let B : Set ℂ := sphere 0 1 ∩ (fun z => dot w (velocity f z)) ⁻¹' Iic 0
      have hB : IsCompact B := (isCompact_sphere _ _).of_isClosed_subset
        (hdot.preimage_isClosed_of_isClosed isClosed_sphere isClosed_Iic) inter_subset_left
      have hno : f z₀ ∉ f '' B := by
        rintro ⟨z, hz, hze⟩
        obtain rfl : z = z₀ := hinj hz.1 hz₀ hze
        have hw : w ≠ 0 := velocity_ne_zero hz₀ (himm z hz₀)
        have h0 : dot w w ≤ 0 := hz.2
        refine hw ?_
        ext k
        simp only [dot] at h0
        have := mul_self_nonneg (w 0)
        have := mul_self_nonneg (w 1)
        have := mul_self_nonneg (w 2)
        fin_cases k <;> simp <;> nlinarith
      exact ⟨(f '' B)ᶜ, ((hB.image_of_continuousOn (hfc.mono inter_subset_left)).isClosed
        |>.isOpen_compl.mem_nhds hno), fun _ => w, contMDiffOn_const, fun y hy z hz hzy =>
        not_le.1 fun h => hy ⟨z, ⟨hz, h⟩, hzy⟩⟩
    · exact ⟨(f '' sphere 0 1)ᶜ, hC.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0,
        contMDiffOn_const, fun y hy z hz hzy => absurd ⟨z, hz, hzy⟩ hy⟩
  obtain ⟨w, hw⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3) hconv hloc
  have hws : ContDiff ℝ ∞ (w : E₃ → E₃) := w.contMDiff.contDiff
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E₃)
  let χ : ContDiffBump (0 : E₃) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hg := contDiff_grad hφ
  refine ⟨fun x => χ x • cross (grad φ x) (w x), χ.contDiff.smul ?_, ⟨|R| + 2, fun x hx => ?_⟩,
    fun x => ?_, fun z hz a heq => ?_⟩
  · have hk : ∀ k : Fin 3, ContDiff ℝ ∞ (fun x => grad φ x k) ∧ ContDiff ℝ ∞ (fun x => w x k) :=
      fun k => ⟨contDiff_euclidean.1 hg k, contDiff_euclidean.1 hws k⟩
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [cross]
    · exact ((hk 1).1.mul (hk 2).2).sub ((hk 2).1.mul (hk 1).2)
    · exact ((hk 2).1.mul (hk 0).2).sub ((hk 0).1.mul (hk 2).2)
    · exact ((hk 0).1.mul (hk 1).2).sub ((hk 1).1.mul (hk 0).2)
  · show χ x • cross (grad φ x) (w x) = 0
    rw [χ.zero_of_le_dist (not_le.1 fun h => hx (mem_closedBall.2 h)).le, zero_smul]
  · rw [fderiv_eq_dot]
    simp [dot, cross]
    ring
  · have hχ : χ (f z) = 1 := χ.one_of_mem_closedBall
      (closedBall_subset_closedBall ((le_abs_self R).trans (by linarith : |R| ≤ |R| + 1))
        (hR (mem_image_of_mem f hz)))
    simp only [hχ, one_smul] at heq
    have hpos := hw (f z) z hz rfl
    have htan := fderiv_velocity hφ hU hsub hf hlev hz
    rw [fderiv_eq_dot] at htan
    have hG : grad φ (f z) ≠ 0 := fun h0 => hreg z hz (ContinuousLinearMap.ext fun v => by
      rw [fderiv_eq_dot, h0]
      simp [dot])
    have hGG : 0 < dot (grad φ (f z)) (grad φ (f z)) := by
      by_contra hc
      refine hG ?_
      ext k
      simp only [dot, not_lt] at hc
      have := mul_self_nonneg (grad φ (f z) 0)
      have := mul_self_nonneg (grad φ (f z) 1)
      have := mul_self_nonneg (grad φ (f z) 2)
      fin_cases k <;> simp <;> nlinarith
    set G := grad φ (f z)
    set T := velocity f z
    have key : dot (cross G T) (cross G (w (f z))) =
        dot G G * dot (w (f z)) T - dot G (w (f z)) * dot G T := by
      simp [dot, cross]
      ring
    have hzero : dot (cross G T) (cross G (w (f z))) = 0 := by
      rw [heq]
      simp [dot, cross]
      ring
    rw [hzero, htan, mul_zero, sub_zero] at key
    exact (mul_pos hGG hpos).ne key

/-- The map carrying a point and a time to the flowed point and the squared size of the
parameter. -/
def track (Θ : ℝ → E₃ → E₃) (f : ℂ → E₃) (p : ℂ × ℝ) : E₃ × ℝ := (Θ p.2 (f p.1), ‖p.1‖ ^ 2)

/-- A point orthogonal to `z` of norm one is a real multiple of `I * z`. -/
theorem exists_eq_smul_of_inner_eq_zero {z a : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (h : inner ℝ z a = (0 : ℝ)) : ∃ μ : ℝ, a = μ • (Complex.I * z) := by
  refine ⟨(a * starRingEnd ℂ z).im, ?_⟩
  have hz1 : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz]
    simp
  rw [Complex.inner] at h
  have hre : (a * starRingEnd ℂ z).re = 0 := h
  calc a = a * starRingEnd ℂ z * z := by rw [mul_assoc, mul_comm (starRingEnd ℂ z), hz1, mul_one]
    _ = _ := by
      rw [← Complex.re_add_im (a * starRingEnd ℂ z), hre]
      simp [Complex.real_smul, mul_assoc]

end CirclePush

open CirclePush

variable {φ : E₃ → ℝ} {f : ℂ → E₃} {U : Set ℂ}

/-- A smoothly embedded circle in a regular part of the zero level of a smooth function on space
is carried off itself by some diffeomorphism of space which preserves the function. -/
theorem exists_diffeomorph_push_circle (hφ : ContDiff ℝ ∞ φ) (hU : IsOpen U)
    (hsub : sphere 0 1 ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f (sphere 0 1))
    (himm : ∀ z ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ f z))
    (hlev : ∀ z ∈ sphere (0 : ℂ) 1, φ (f z) = 0)
    (hreg : ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ φ (f z) ≠ 0) :
    ∃ Φ : E₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ E₃, (∀ x, φ (Φ x) = φ x) ∧
      Disjoint (Φ '' (f '' sphere 0 1)) (f '' sphere 0 1) := by
  obtain ⟨v, hv, ⟨R, hvR⟩, hvt, hvT⟩ := exists_field hφ hU hsub hf hinj himm hlev hreg
  obtain ⟨Θ, hΘs, hΘ0, hΘ, hΘadd, -, -, -⟩ := Manifold.exists_contMDiff_flow
    (I := 𝓡 3) (M := E₃) (v := v)
    (fun x => contMDiffAt_vectorSpace_iff_contDiffAt.2 hv.contDiffAt) (isCompact_closedBall 0 R)
    (fun x _ => BoundarylessManifold.isInteriorPoint) hvR
  have hd : ∀ x t, HasDerivAt (fun s => Θ s x) (v (Θ t x)) t := fun x t => by
    have h : HasFDerivAt (fun s => Θ s x)
        (ContinuousLinearMap.toSpanSingleton ℝ (v (Θ t x))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hΘ x t)
    simpa using h.hasDerivAt
  have hΘc : ContDiff ℝ ∞ (fun p : ℝ × E₃ => Θ p.1 p.2) := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hΘs
  have hconst : ∀ t x, φ (Θ t x) = φ x := by
    intro t x
    have hz : ∀ s, HasDerivAt (fun s => φ (Θ s x)) 0 s := fun s => by
      have h := ((hφ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hd x s)
      rwa [hvt] at h
    have := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv)
      t 0
    rwa [hΘ0] at this
  -- the track is injective near the circle at time zero
  have hsmooth : ∀ z ∈ sphere (0 : ℂ) 1, ContDiffAt ℝ ∞ (track Θ f) (z, 0) := fun z hz =>
    (hΘc.contDiffAt.comp (z, 0) (contDiffAt_snd.prodMk
      ((hf.contDiffAt (hU.mem_nhds (hsub hz))).comp (z, 0) contDiffAt_fst))).prodMk
      ((contDiff_norm_sq ℝ).contDiffAt.comp (z, 0) contDiffAt_fst)
  have hker : ∀ z ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ (track Θ f) (z, 0)) := by
    intro z hz
    set D := fderiv ℝ (track Θ f) (z, 0)
    have hD : HasFDerivAt (track Θ f) D (z, 0) :=
      ((hsmooth z hz).differentiableAt (by simp)).hasFDerivAt
    have hfd : HasFDerivAt f (fderiv ℝ f z) z :=
      ((hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)).hasFDerivAt
    have h₁ : D.comp (ContinuousLinearMap.inl ℝ ℂ ℝ) =
        (fderiv ℝ f z).prod (2 • (innerSL ℝ z)) := by
      refine (hD.comp z (hasFDerivAt_prodMk_left z 0)).unique ?_
      refine (hfd.prodMk (hasFDerivAt_id z).norm_sq).congr_of_eventuallyEq
        (Eventually.of_forall fun a => ?_) |>.congr_fderiv (by ext <;> simp)
      simp [track, hΘ0]
    have h₂ : D (0, 1) = (v (f z), 0) := by
      have hl : HasDerivAt (fun s : ℝ => ((z, s) : ℂ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const 0 z).prodMk (hasDerivAt_id 0)
      refine (hD.comp_hasDerivAt 0 hl).unique ?_
      have := (hd (f z) 0).prodMk (hasDerivAt_const (0 : ℝ) (‖z‖ ^ 2))
      rwa [hΘ0] at this
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, s⟩ h0
    have hsplit : D (a, s) = D.comp (ContinuousLinearMap.inl ℝ ℂ ℝ) a + s • D (0, 1) := by
      rw [ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
      simp
    rw [hsplit, h₁, h₂] at h0
    have e₁ : fderiv ℝ f z a + s • v (f z) = 0 := by simpa using congrArg Prod.fst h0
    have e₂ : inner ℝ z a = (0 : ℝ) := by
      have h2 := congrArg Prod.snd h0
      simp at h2 ⊢
      linarith
    obtain ⟨μ, rfl⟩ := exists_eq_smul_of_inner_eq_zero hz e₂
    rw [map_smul] at e₁
    by_cases hs : s = 0
    · subst hs
      rw [zero_smul, add_zero, smul_eq_zero] at e₁
      rcases e₁ with h | h
      · simp [h]
      · exact absurd h (velocity_ne_zero hz (himm z hz))
    · refine absurd ?_ (hvT z hz (-(μ / s)))
      have h : s • v (f z) = -(μ • velocity f z) := eq_neg_of_add_eq_zero_right e₁
      rw [← inv_smul_smul₀ hs (v (f z)), h, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  have hloc : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ), ∃ V ∈ 𝓝 p, InjOn (track Θ f) V := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (fderiv ℝ (track Θ f) (z, 0) : ℂ × ℝ →ₗ[ℝ] E₃ × ℝ) (LinearMap.ker_eq_bot.2 (hker z hz))
    let Lc : E₃ × ℝ →L[ℝ] ℂ × ℝ := LinearMap.toContinuousLinearMap L
    have hid : Lc.comp (fderiv ℝ (track Θ f) (z, 0)) =
        (ContinuousLinearEquiv.refl ℝ (ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℂ × ℝ) :=
      ContinuousLinearMap.ext fun p => LinearMap.congr_fun hL p
    have hs : HasStrictFDerivAt (Lc ∘ track Θ f)
        (ContinuousLinearEquiv.refl ℝ (ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℂ × ℝ) (z, 0) :=
      hid ▸ Lc.hasStrictFDerivAt.comp (z, 0) ((hsmooth z hz).hasStrictFDerivAt (by simp))
    refine ⟨_, (hs.toOpenPartialHomeomorph _).open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source, InjOn.of_comp (g := Lc) ?_⟩
    have := (hs.toOpenPartialHomeomorph _).injOn
    rwa [hs.toOpenPartialHomeomorph_coe] at this
  obtain ⟨V, hV, hVinj⟩ := InjOn.exists_mem_nhdsSet (f := track Θ f)
    (s := sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ))
    (by
      rintro ⟨z, t⟩ ⟨hz, rfl⟩ ⟨z', t'⟩ ⟨hz', rfl⟩ h
      have := congrArg Prod.fst h
      simp only [track, hΘ0] at this
      exact Prod.ext (hinj hz hz' this) rfl)
    ((isCompact_sphere _ _).prod isCompact_singleton)
    (fun ⟨z, t⟩ ⟨hz, ht⟩ => by
      obtain rfl : t = 0 := ht
      exact (hsmooth z hz).continuousAt) hloc
  rw [(isCompact_sphere _ _).nhdsSet_prod_eq isCompact_singleton, nhdsSet_singleton] at hV
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 hV
  obtain ⟨t, ht, ht0⟩ :=
    ((Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      (show ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ B from hB)).and
      (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0}ᶜ : Set ℝ))).exists
  have hsph : sphere (0 : ℂ) 1 ⊆ A := subset_of_mem_nhdsSet hA
  have hsm : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ s) := fun s =>
    (hΘc.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  refine ⟨{ toFun := Θ t, invFun := Θ (-t),
            left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0],
            right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0],
            contMDiff_toFun := hsm t, contMDiff_invFun := hsm (-t) }, hconst t, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨z', hz', he⟩
  have h : track Θ f (z, t) = track Θ f (z', 0) := by
    simp only [track, hΘ0]
    rw [mem_sphere_zero_iff_norm.1 hz, mem_sphere_zero_iff_norm.1 hz', he]
    rfl
  have := hVinj (hAB ⟨hsph hz, ht⟩) (hAB ⟨hsph hz', mem_of_mem_nhds hB⟩) h
  exact ht0 (congrArg Prod.snd this)

end Manifold3
