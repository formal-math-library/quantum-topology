/-
Lifting the framed links of the thickened torus to the universal cover.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.RibbonGridLink
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Lifting bands of the thickened torus to the universal cover

The thickened torus is covered by `ℝ³`, with deck group the lattice `ℤ² × 0`, in two guises: as
the manifold `(S¹ × S¹) × ℝ` (`Skein.RibbonGrid.torusCover`) and as the subset of the normed
space `(ℂ × ℂ) × ℝ` whose first two coordinates have modulus `1` (`Skein.Shadow.torusExp`).
This file shows that bands downstairs lift to bands modulo the lattice upstairs: the two angular
coordinates of a band are smooth maps of the plane to the circle, and such maps have smooth
angle functions.

## Main results

* `Skein.IsBandFamily.of_eq_on_strip`: smooth periodic maps into a normed space which agree on
  the closed strips with a family of bands form a family of bands.
* `Skein.exists_contDiff_coe_circleExp_eq`, `Skein.exists_contDiff_circleExp_eq`: a smooth map
  from the plane to the circle has a smooth angle function.
* `Skein.Shadow.isLatticeCover_torusExp`: the covering `torusExp` is an immersion whose fibres
  are the cosets of the lattice.
* `Skein.Shadow.exists_isBandFamilyMod_of_torusExp`: a family of bands of `(ℂ × ℂ) × ℝ` lying on
  the thickened torus is the image of a family of bands modulo the lattice.
* `Skein.Shadow.exists_isBandFamilyMod_torusCover`: every framed link of the thickened torus is
  the link of a family of bands modulo the lattice.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth maps into a normed space which have period `1` in the first variable and agree on the
closed strips `ℝ × [-1, 1]` with a family of bands form a family of bands: the strip determines
the derivatives at its points. -/
theorem IsBandFamily.of_eq_on_strip {n : ℕ} {b b' : Fin n → ℝ × ℝ → V}
    (hb : IsBandFamily 𝓘(ℝ, V) b) (hsm : ∀ i, ContDiff ℝ ∞ (b' i))
    (hper : ∀ i s t, b' i (s + 1, t) = b' i (s, t))
    (heq : ∀ i s t, |t| ≤ 1 → b' i (s, t) = b i (s, t)) : IsBandFamily 𝓘(ℝ, V) b' := by
  obtain ⟨h1, -, h3, h4⟩ := isBandFamily_iff_fderiv.1 hb
  refine isBandFamily_iff_fderiv.2 ⟨hsm, hper, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_⟩
  · have hS : UniqueDiffWithinAt ℝ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) ((s, t) : ℝ × ℝ) :=
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) _ ⟨mem_univ _, abs_le.1 ht⟩
    have e : fderiv ℝ (b' i) (s, t) = fderiv ℝ (b i) (s, t) := by
      rw [← ((hsm i).differentiable (by simp) _).fderivWithin hS,
        ← ((h1 i).differentiable (by simp) _).fderivWithin hS]
      exact fderivWithin_congr (fun p hp => heq i p.1 p.2 (abs_le.2 hp.2)) (heq i s t ht)
    rw [e]
    exact h3 i s t ht
  · rw [heq i s t ht, heq j s' t' ht'] at h
    exact h4 i j s t s' t' ht ht' h

end General

/-! ### Angle functions -/

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous angle function of a smooth map to the unit circle of `ℂ` is smooth. -/
theorem contDiff_of_contDiff_coe_circleExp_comp {θ : E → ℝ} (hθ : Continuous θ)
    (h : ContDiff ℝ ∞ fun p => (Circle.exp (θ p) : ℂ)) : ContDiff ℝ ∞ θ := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  have hopen : IsOpen (θ ⁻¹' Ioo (θ p₀ - Real.pi) (θ p₀ + Real.pi)) :=
    isOpen_Ioo.preimage hθ
  have hmem : p₀ ∈ θ ⁻¹' Ioo (θ p₀ - Real.pi) (θ p₀ + Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq : θ =ᶠ[𝓝 p₀] fun p =>
      Complex.arg ((Circle.exp (θ p) : ℂ) * (Circle.exp (θ p₀) : ℂ)⁻¹) + θ p₀ := by
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact (Manifold.arg_circleExp_mul_inv_add hp).symm
  have harg : ContDiffAt ℝ ∞ (fun p =>
      Complex.arg ((Circle.exp (θ p) : ℂ) * (Circle.exp (θ p₀) : ℂ)⁻¹) + θ p₀) p₀ :=
    ((Manifold.contDiffAt_arg (Manifold.circleExp_mul_inv_mem_slitPlane hmem)).comp p₀
      (h.contDiffAt.mul contDiffAt_const)).add contDiffAt_const
  exact harg.congr_of_eventuallyEq heq

/-- A smooth map from the plane to the complex numbers of modulus `1` has a smooth angle
function. -/
theorem exists_contDiff_coe_circleExp_eq {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (hn : ∀ p, ‖w p‖ = 1) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ p, (Circle.exp (θ p) : ℂ) = w p := by
  set f : C(ℝ × ℝ, Circle) :=
    ⟨fun p => ⟨w p, mem_sphere_zero_iff_norm.2 (hn p)⟩, Continuous.subtype_mk hw.continuous _⟩
    with hf
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (0, 0))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f (0, 0) e₀ he₀
  have hθ' : ∀ p, (Circle.exp (θ p) : ℂ) = w p := fun p =>
    congrArg (fun z : Circle => (z : ℂ)) (congrFun hθ p)
  refine ⟨θ, contDiff_of_contDiff_coe_circleExp_comp θ.continuous ?_, hθ'⟩
  have e : (fun p => (Circle.exp (θ p) : ℂ)) = w := funext hθ'
  rw [e]
  exact hw

/-- A smooth map from the plane to the circle has a smooth angle function. -/
theorem exists_contDiff_circleExp_eq {f : ℝ × ℝ → Circle}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ f) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ p, Circle.exp (θ p) = f p := by
  obtain ⟨θ, hθ, h⟩ := exists_contDiff_coe_circleExp_eq (w := fun p => (f p : ℂ))
    (contMDiff_iff_contDiff.1 (Manifold.contMDiff_circle_coe.comp hf))
    (fun p => Circle.norm_coe _)
  exact ⟨θ, hθ, fun p => Circle.coe_injective (h p)⟩

/-- A smooth nowhere vanishing complex function on the plane has a smooth angle function: a
smooth real function whose exponential is the function divided by its modulus. -/
theorem exists_contDiff_coe_circleExp_eq_smul {w : ℝ × ℝ → ℂ} (hw : ContDiff ℝ ∞ w)
    (h0 : ∀ p, w p ≠ 0) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ p, (Circle.exp (θ p) : ℂ) = ‖w p‖⁻¹ • w p := by
  refine exists_contDiff_coe_circleExp_eq (w := fun p => ‖w p‖⁻¹ • w p) ?_ (fun p => ?_)
  · exact ((hw.norm ℝ h0).inv (fun p => norm_ne_zero_iff.2 (h0 p))).smul hw
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 p))]

end Circle

/-! ### Strips -/

/-- An open set of the plane which contains the closed strip `ℝ × [-1, 1]` and is invariant
under the integer translations of the first coordinate contains a wider strip. -/
theorem exists_pos_forall_mem_of_strip_subset {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hper : ∀ (k : ℤ) (s t : ℝ), (s, t) ∈ U → (s + k, t) ∈ U)
    (hstrip : ∀ s t : ℝ, |t| ≤ 1 → (s, t) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, |t| < 1 + δ → (s, t) ∈ U := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU
    (fun p hp => hstrip p.1 p.2 (abs_le.2 hp.2))
  refine ⟨δ, hδ, fun s t ht => ?_⟩
  have h3 : |t - max (-1) (min 1 t)| < δ := by
    rw [abs_lt] at ht ⊢
    rcases le_total t 1 with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total t (-1) with h2 | h2
      · rw [max_eq_left h2]
        constructor <;> linarith
      · rw [max_eq_right h2]
        constructor <;> linarith
    · rw [min_eq_left h1, max_eq_right (by norm_num)]
      constructor <;> linarith
  have hmem : ((Int.fract s, t) : ℝ × ℝ) ∈
      Metric.thickening δ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(Int.fract s, max (-1) (min 1 t)), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    exact h3
  have h := hper ⌊s⌋ _ _ (hsub hmem)
  rwa [Int.fract_add_floor] at h

/-- A smooth function of the line which is the identity on `[-1, 1]` and takes its values in a
slightly larger interval. -/
theorem exists_contDiff_clamp {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, |t| ≤ 1 → ρ t = t) ∧ ∀ t, |ρ t| < 1 + δ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 1 + δ, one_pos, by linarith⟩
  refine ⟨fun t => f t * t, f.contDiff.mul contDiff_id, fun t ht => ?_, fun t => ?_⟩
  · have h1 : f t = 1 := f.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact ht)
    show f t * t = t
    rw [h1, one_mul]
  · show |f t * t| < 1 + δ
    rcases lt_or_ge |t| (1 + δ) with h | h
    · rw [abs_mul, abs_of_nonneg f.nonneg]
      calc f t * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right f.le_one (abs_nonneg t)
        _ < 1 + δ := by rwa [one_mul]
    · have h1 : f t = 0 := f.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact h)
      rw [h1, zero_mul, abs_zero]
      linarith

namespace Shadow

/-! ### The covering of the thickened torus in `(ℂ × ℂ) × ℝ` -/

/-- The covering of the thickened torus by `ℝ³`, seen in the normed space `(ℂ × ℂ) × ℝ`. -/
def torusExp (q : EuclideanSpace ℝ (Fin 3)) : (ℂ × ℂ) × ℝ :=
  ((((Circle.exp (2 * Real.pi * q 0) : Circle) : ℂ),
    ((Circle.exp (2 * Real.pi * q 1) : Circle) : ℂ)), q 2)

/-- Two points of `ℝ³` have the same image in `(ℂ × ℂ) × ℝ` exactly when they have the same
image in the thickened torus. -/
theorem torusExp_eq_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    torusExp p = torusExp q ↔ RibbonGrid.torusCover p = RibbonGrid.torusCover q := by
  rw [RibbonGrid.torusCover_apply, RibbonGrid.torusCover_apply]
  simp only [torusExp, Prod.mk.injEq, Circle.coe_inj]

/-- The covering `torusExp` is smooth. -/
theorem contDiff_torusExp : ContDiff ℝ ∞ torusExp := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (Circle.exp (2 * Real.pi * q k) : ℂ) := by
    intro k
    have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
        ((2 * Real.pi * q k : ℝ) : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (EuclideanSpace.proj k).contDiff)).mul contDiff_const
    exact h1.cexp
  exact ((h 0).prodMk (h 1)).prodMk (contDiff_euclidean.1 contDiff_id 2)

/-- The derivative of `t ↦ exp (2π i t)`. -/
theorem hasDerivAt_coe_circleExp (t : ℝ) :
    HasDerivAt (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ))
      ((Circle.exp (2 * Real.pi * t) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := h1.ofReal_comp.mul_const Complex.I
  exact h2.cexp

/-- The differential of the covering `torusExp` is injective at every point. -/
theorem injective_fderiv_torusExp (q : EuclideanSpace ℝ (Fin 3)) :
    Function.Injective (fderiv ℝ torusExp q) := by
  have hk : ∀ k : Fin 3, HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 3) => (Circle.exp (2 * Real.pi * q k) : ℂ))
      (((1 : ℝ →L[ℝ] ℝ).smulRight
        ((Circle.exp (2 * Real.pi * q k) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I))).comp
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q := fun k => by
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    exact (hasDerivAt_coe_circleExp (q k)).hasFDerivAt.comp q h1
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt torusExp _ q := ((hk 0).prodMk (hk 1)).prodMk h2
  rw [hd.fderiv]
  have hw : ∀ k : Fin 3, (Circle.exp (2 * Real.pi * q k) : ℂ) *
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 := fun k =>
    mul_ne_zero (Circle.coe_ne_zero _) (mul_ne_zero
      (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero)
  intro v v' hv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Prod.mk.injEq] at hv
  obtain ⟨⟨e0, e1⟩, e2⟩ := hv
  ext k
  fin_cases k
  · exact smul_left_injective ℝ (hw 0) e0
  · exact smul_left_injective ℝ (hw 1) e1
  · exact e2

/-- The covering `torusExp` of the thickened torus in `(ℂ × ℂ) × ℝ` is a smooth
immersion whose fibres are the cosets of the lattice `ℤ² × 0`. -/
theorem isLatticeCover_torusExp :
    IsLatticeCover 𝓘(ℝ, (ℂ × ℂ) × ℝ) torusExp gridLattice := by
  refine ⟨contDiff_torusExp.contMDiff, fun q => ?_,
    fun _ => BoundarylessManifold.isInteriorPoint, fun x y => ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact injective_fderiv_torusExp q
  · rw [torusExp_eq_iff]
    exact RibbonGrid.isLatticeCover_torusCover.2.2.2 x y

/-! ### Lifting bands -/

/-- A smooth map of the plane into `(ℂ × ℂ) × ℝ` which has period `1` in the first variable and
maps the closed strip `ℝ × [-1, 1]` into the thickened torus agrees on the strip with the image
of a smooth map into `ℝ³` which is periodic modulo the lattice. -/
theorem exists_contDiff_torusExp_eq {β : ℝ × ℝ → (ℂ × ℂ) × ℝ} (hβ : ContDiff ℝ ∞ β)
    (hper : ∀ s t, β (s + 1, t) = β (s, t))
    (hsub : ∀ s t, |t| ≤ 1 → β (s, t) ∈ range torusExp) :
    ∃ b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ b ∧
      (∀ s t, torusExp (b (s + 1, t)) = torusExp (b (s, t))) ∧
      ∀ s t, |t| ≤ 1 → torusExp (b (s, t)) = β (s, t) := by
  -- the open set on which the two circle coordinates do not vanish contains a wider strip
  have hU : IsOpen {p : ℝ × ℝ | (β p).1.1 ≠ 0 ∧ (β p).1.2 ≠ 0} :=
    (isOpen_ne_fun hβ.continuous.fst.fst continuous_const).inter
      (isOpen_ne_fun hβ.continuous.fst.snd continuous_const)
  obtain ⟨δ, hδ, hne⟩ := exists_pos_forall_mem_of_strip_subset hU
    (fun k s t h => by
      show (β (s + k, t)).1.1 ≠ 0 ∧ (β (s + k, t)).1.2 ≠ 0
      rw [apply_add_int_of_periodic hper k s t]
      exact h)
    (fun s t ht => by
      obtain ⟨q, hq⟩ := hsub s t ht
      show (β (s, t)).1.1 ≠ 0 ∧ (β (s, t)).1.2 ≠ 0
      rw [← hq]
      exact ⟨Circle.coe_ne_zero _, Circle.coe_ne_zero _⟩)
  -- squeeze the transverse parameter into the wider strip
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_contDiff_clamp hδ
  set β₁ : ℝ × ℝ → (ℂ × ℂ) × ℝ := fun p => β (p.1, ρ p.2) with hβ₁
  have hβ₁sm : ContDiff ℝ ∞ β₁ := hβ.comp (contDiff_fst.prodMk (hρ.comp contDiff_snd))
  have hβ₁ne : ∀ p, (β₁ p).1.1 ≠ 0 ∧ (β₁ p).1.2 ≠ 0 := fun p => hne p.1 (ρ p.2) (hρ2 p.2)
  -- angle functions of the two circle coordinates
  obtain ⟨θ₁, hθ₁, hθ₁'⟩ := exists_contDiff_coe_circleExp_eq_smul (w := fun p => (β₁ p).1.1)
    hβ₁sm.fst.fst (fun p => (hβ₁ne p).1)
  obtain ⟨θ₂, hθ₂, hθ₂'⟩ := exists_contDiff_coe_circleExp_eq_smul (w := fun p => (β₁ p).1.2)
    hβ₁sm.fst.snd (fun p => (hβ₁ne p).2)
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hkey : ∀ p, torusExp !₂[θ₁ p / (2 * Real.pi), θ₂ p / (2 * Real.pi), (β₁ p).2] =
      ((‖(β₁ p).1.1‖⁻¹ • (β₁ p).1.1, ‖(β₁ p).1.2‖⁻¹ • (β₁ p).1.2), (β₁ p).2) := by
    intro p
    simp only [torusExp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi, hθ₁', hθ₂']
  refine ⟨fun p => !₂[θ₁ p / (2 * Real.pi), θ₂ p / (2 * Real.pi), (β₁ p).2],
    contDiff_vec3 (hθ₁.div_const _) (hθ₂.div_const _) hβ₁sm.snd, fun s t => ?_,
    fun s t ht => ?_⟩
  · have e : β₁ (s + 1, t) = β₁ (s, t) := hper s (ρ t)
    rw [hkey, hkey, e]
  · have e : β₁ (s, t) = β (s, t) := by
      simp only [hβ₁]
      rw [hρ1 t ht]
    obtain ⟨q, hq⟩ := hsub s t ht
    have n1 : ‖((Circle.exp (2 * Real.pi * q 0) : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have n2 : ‖((Circle.exp (2 * Real.pi * q 1) : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    rw [hkey, e, ← hq]
    simp only [torusExp, n1, n2, inv_one, one_smul]

/-- A family of bands of `(ℂ × ℂ) × ℝ` which lies on the thickened torus is the image of
a family of bands modulo the lattice upstairs. -/
theorem exists_isBandFamilyMod_of_torusExp {n : ℕ} {b' : Fin n → ℝ × ℝ → (ℂ × ℂ) × ℝ}
    (hb' : IsBandFamily 𝓘(ℝ, (ℂ × ℂ) × ℝ) b') (hsub : bandSet b' ⊆ range torusExp) :
    ∃ b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsBandFamilyMod gridLattice b ∧
      ∀ i s t, |t| ≤ 1 → torusExp (b i (s, t)) = b' i (s, t) := by
  obtain ⟨h1, h2, -, -⟩ := isBandFamily_iff_fderiv.1 hb'
  have h : ∀ i, ∃ b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ b ∧
      (∀ s t, torusExp (b (s + 1, t)) = torusExp (b (s, t))) ∧
      ∀ s t, |t| ≤ 1 → torusExp (b (s, t)) = b' i (s, t) := fun i =>
    exists_contDiff_torusExp_eq (h1 i) (h2 i) (fun s t ht => hsub ⟨i, s, t, ht, rfl⟩)
  choose b hb1 hb2 hb3 using h
  refine ⟨b, isLatticeCover_torusExp.isBandFamilyMod_of_isBandFamily hb1 ?_, hb3⟩
  exact hb'.of_eq_on_strip (fun i => contDiff_torusExp.comp (hb1 i)) hb2 hb3

/-- Every family of bands of the thickened torus is the image under the standard covering of a
family of bands of `ℝ³` modulo the lattice `ℤ² × 0`. -/
theorem exists_isBandFamilyMod_of_torusCover {n : ℕ}
    {b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b) :
    ∃ b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsBandFamilyMod gridLattice b' ∧ ∀ i p, RibbonGrid.torusCover (b' i p) = b i p := by
  have h1 : ∀ i, ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ p, Circle.exp (θ p) = (b i p).1.1 :=
    fun i => exists_contDiff_circleExp_eq (hb.1 i).fst.fst
  have h2 : ∀ i, ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ ∀ p, Circle.exp (θ p) = (b i p).1.2 :=
    fun i => exists_contDiff_circleExp_eq (hb.1 i).fst.snd
  choose θ₁ hθ₁ hθ₁' using h1
  choose θ₂ hθ₂ hθ₂' using h2
  have h3 : ∀ i, ContDiff ℝ ∞ fun p => (b i p).2 := fun i =>
    contMDiff_iff_contDiff.1 (hb.1 i).snd
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcov : ∀ i p, RibbonGrid.torusCover
      !₂[θ₁ i p / (2 * Real.pi), θ₂ i p / (2 * Real.pi), (b i p).2] = b i p := by
    intro i p
    rw [RibbonGrid.torusCover_apply]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [Matrix.cons_val_zero]
      rw [mul_div_cancel₀ _ hpi, hθ₁']
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_div_cancel₀ _ hpi, hθ₂']
    · simp
  refine ⟨fun i p => !₂[θ₁ i p / (2 * Real.pi), θ₂ i p / (2 * Real.pi), (b i p).2], ?_, hcov⟩
  refine RibbonGrid.isLatticeCover_torusCover.isBandFamilyMod_of_isBandFamily
    (fun i => contDiff_vec3 ((hθ₁ i).div_const _) ((hθ₂ i).div_const _) (h3 i)) ?_
  have e : (fun i p => RibbonGrid.torusCover
      !₂[θ₁ i p / (2 * Real.pi), θ₂ i p / (2 * Real.pi), (b i p).2]) = b := by
    funext i p
    exact hcov i p
  rw [e]
  exact hb

/-- Every framed link of the thickened torus is the image of a family of bands modulo
the lattice upstairs. -/
theorem exists_isBandFamilyMod_torusCover
    (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
      (hb : IsBandFamilyMod gridLattice b),
      L = RibbonGrid.isLatticeCover_torusCover.link hb := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨b', hb', hcov⟩ := exists_isBandFamilyMod_of_torusCover hb
  refine ⟨n, b', hb', FramedLink.ext ?_⟩
  have e : (fun i p => RibbonGrid.torusCover (b' i p)) = b := by
    funext i p
    exact hcov i p
  rw [IsLatticeCover.coe_link, ← bandSet_comp, e]
  exact hL

end Shadow

end Skein

